/-
Brackets of links isotopic to closures of pure braids.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetBrackets
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchingReduction
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.EdgeFlips
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchedBoxes
import Canon.Manifold3.TrivalentGraphLink

/-!
# Brackets of links isotopic to closures of pure braids

A link isotopic, component by component, to the closure of a pure braid in the first term of the
lower central series has a tube with all framings one in the sphere, and the bracket of this tube
is, up to sign, the alternating sum over forgotten strands of the classes of the braid. So once
these alternating classes of the signed boxes along the matchings lie among the brackets of the
links along trivalent graphs, these brackets span the step `3 n` of Ohtsuki's filtration modulo
the next one.

## Main results

* `Canon.BraidGroup.exists_tube_bracket_of_isIsotopicMatching`
* `Manifold3.fullAlternation_mem_graphBrackets`
* `Manifold3.iSup_asFiltration_le_of_matchedAlternation`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BraidGroup

open BraidWord Link Link.IsOpenTubeFamily

variable {N : ℕ}

/-- A link isotopic to the closed link of a word, the names kept, is a labelled closure of the
braid with some framing. -/
theorem exists_isLabelledClosure_of_isIsotopicMatching {w : BraidWord N} {L : Canon.Link}
    {g : Fin N → Fin L.numComponents}
    (hiso : w.closedLink.IsIsotopicMatching L w.componentAt g) :
    ∃ (ν : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hν : ∀ i, IsFraming (L.curve i) (ν i)),
      IsLabelledClosure (ofWord w) ⟨L, ν, hν⟩ g := by
  obtain ⟨hg, w', hw', L₀, hg', strand, e₀, hs, hl, he₀⟩ :=
    w.exists_isLabelledClosure_closedLink
  obtain ⟨e, ψ, r, hr, he⟩ := hiso
  obtain ⟨ν, hν, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L fun j =>
    SpatialFramedLink.framingNumber (w.closedLink.blackboard hg.immersed) (e.symm j)
  have hvia : (w.closedLink.blackboard hg.immersed).IsIsotopicVia ⟨L, ν, hν⟩ e :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
      (F := w.closedLink.blackboard hg.immersed) (G := ⟨L, ν, hν⟩) e ψ r hr
      fun i => (hn (e i)).trans (congrArg _ (e.symm_apply_apply i))
  refine ⟨ν, hν, w', hw', L₀, hg', strand, e₀.trans e, hs, ?_, he₀.trans hvia⟩
  rwa [show (e₀.trans e).symm ∘ g = e₀.symm ∘ w.componentAt from
    funext fun p => congrArg e₀.symm (e.symm_apply_eq.2 (he p).symm)]

/-- The core of a tube in the sphere is the component, placed in the sphere. -/
theorem coreCircle_sphereTube_eq {L : Canon.Link}
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT : L.IsOpenTubeFamily T)
    (i : Fin L.numComponents) :
    coreCircle (sphereTube T i) = toSphereThree '' range (L.curve i) := by
  have hcore : ∀ t, sphereTube T i (tubeCover (t, 0)) = toSphereThree (L.curve i t) := fun t =>
    congrArg toSphereThree ((onSolidTorus_tubeCover (hT.periodic i) (t, 0)).trans (hT.core i t))
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨L.curve i (Complex.arg z / (2 * Real.pi)), mem_range_self _, ?_⟩
    rw [← hcore, tubeCover, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), hcore t⟩

/-- A link isotopic, the names kept, to the closure of a pure braid in the first term of the
lower central series has a tube with all framings one, and the bracket of this tube is, up to a
nonzero factor, the alternating sum over the forgotten strands. -/
theorem exists_tube_bracket_of_isIsotopicMatching (β : pureBraidGroup N)
    (hβ : (β : BraidGroup N) ∈ pureSeries N 1) {w : BraidWord N} (hw : ofWord w = β)
    (L' : Canon.Link) (e : Fin N ≃ Fin L'.numComponents)
    (hiso : w.closedLink.IsIsotopicMatching L' w.componentAt e) :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N) (T : Knot.Tube L),
      (∀ i, range (L i) = Knot.stereoInv '' range (L'.curve (e i))) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ i, T.HasFraming i 1) ∧
      ∃ x, Manifold3.IsLinkBracket ℚ
          (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                  orientation := Manifold.sphereOrientation 3 }) T x ∧
        ∃ c : ℚ, c ≠ 0 ∧
          Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv x =
            c • classMap N (fun _ => 1) (forgetSum Finset.univ β) := by
  classical
  obtain ⟨ν, hν, hc⟩ := exists_isLabelledClosure_of_isIsotopicMatching hiso
  rw [hw] at hc
  have hlk : ∀ i j (h : i ≠ j), L'.linkingNumber h = 0 := fun i j h => by
    have h₁ := (crossingCount_eq_zero_of_mem_commutator
      ((commutator_eq_pureSeries N).ge hβ) e s(i, j)).symm.trans
        ((hc.crossingCount_eq h).trans (congrArg (2 * ·) ((dif_neg h).trans rfl)))
    exact (mul_eq_zero.1 h₁.symm).resolve_left two_ne_zero
  obtain ⟨T', hT', hl⟩ := L'.exists_orientedTubes fun _ => 1
  -- surgery on the components of the strands that are not forgotten
  have hex : ∀ U : Finset (Fin N), ∃ W : OrientedHomologySphere,
      IsFramedSurgery (ManifoldOrientation.sphere 3) W.orientation
        (fun i : ↥Uᶜ => sphereTube T' (e i)) ∧
      closureClass (forgetStrands U β : BraidGroup N) (fun _ => 1) =
        Finsupp.single W.toClass 1 := fun U => by
    let C := Uᶜ.map e.toEmbedding
    obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (L'.sublink C)
      fun _ => 1
    let G : SpatialFramedLink := ⟨L'.sublink C, v, hv⟩
    have hTG : G.toLink.HasTubeFramings (fun a => T' (C.orderEmbOfFin rfl a)) G.framingNumber :=
      (show G.framingNumber = _ from funext hn) ▸ hT'.sublink C
    have hG : IsUnit G.linkingMatrix.det := by
      rw [show G.linkingMatrix = 1 from Matrix.ext fun a b => by
        rcases eq_or_ne a b with rfl | hab
        · exact ((dif_pos rfl).trans (hn a)).trans (Matrix.one_apply_eq a).symm
        · exact ((dif_neg hab).trans
            (hlk _ _ ((C.orderEmbOfFin rfl).injective.ne hab))).trans
              (Matrix.one_apply_ne hab).symm, Matrix.det_one]
      exact isUnit_one
    obtain ⟨M, ψ, σ, g⟩ := hTG.1.exists_isSurgeryGluing
    refine ⟨⟨M, G.isIntegralHomologySphere_of_isUnit_det hTG g hG⟩, ?_, ?_⟩
    · let r : ↥Uᶜ ≃ Fin C.card :=
        (e.subtypeEquiv fun a => (Finset.mem_map' e.toEmbedding).symm).trans
          (C.orderIsoOfFin rfl).symm.toEquiv
      have h := (g.isFramedSurgery (isFramedLinkTubes_sublink hl C)).reindex r
      convert h using 1
      funext i
      show sphereTube T' (e i) = sphereTube T' (C.orderEmbOfFin rfl (r i))
      congr 1
      exact (congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply
        ⟨e i, Finset.mem_map_of_mem e.toEmbedding i.2⟩)).symm
    · refine closureClass_forgetStrands_eq β (fun _ => 1) U (fun _ _ => Or.inl rfl) hc G
        (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl).injective (fun _ => rfl) (fun p => ?_)
        (fun i p _ => hn i) _
        ⟨G, SpatialFramedLink.isIsotopicUnoriented_refl G, _, ψ, σ, hTG, g⟩
      refine (Iff.of_eq (congrArg (e p ∈ ·) (Finset.range_orderEmbOfFin C rfl))).trans ?_
      exact (Finset.mem_map' e.toEmbedding).trans Finset.mem_compl
  choose W hW hcls using hex
  -- the tube in the sphere
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  have hlτ : IsFramedLinkTubes (Manifold.sphereOrientation 3).toOther
      (fun i : Fin N => sphereTube T' (e i)) := by
    rw [Manifold.toOther_sphereOrientation]
    exact ⟨fun i => hl.tube _, fun a b hab => hl.disjoint (e.injective.ne hab), inferInstance⟩
  obtain ⟨L, T, hTo, hTe, hTc⟩ := hlτ.exists_tube
  have hseif := (hT'.isSplit_sphereTube hlk hl).2
  refine ⟨L, T, fun i => ?_, hTo, fun i => ?_, ?_⟩
  · rw [← T.coreCircle_circleTube i, hTc, coreCircle_sphereTube_eq hT'.1,
      Knot.toSphereThree_eq_stereoInv]
  · refine (T.hasFraming_iff_isSeifertFramedTube hTo i 1).2 ?_
    rw [hTc, Manifold.toOther_sphereOrientation]
    exact hseif (e i)
  let V : Finset (Fin N) → BordismB.ClosedOrientedManifold 3 := fun s =>
    BordismB.ClosedOrientedManifold.ofOther (W sᶜ).toClosedOrientedManifold
  have hV : ∀ s, Manifold3.IsIntegralHomologySphere (𝓡 3) (V s).carrier := fun s =>
    OrientedHomologySphere.isIntegralHomologySphere_ofOther (W sᶜ)
  refine ⟨_, ⟨V, hV, fun s => ?_, rfl⟩, (-1 : ℚ) ^ N,
    pow_ne_zero _ (neg_ne_zero.2 one_ne_zero), ?_⟩
  · have h₁ : IsFramedSurgery S.orientation.toOther (W sᶜ).orientation
        fun i : s => sphereTube T' (e i) := by
      have h := hW sᶜ
      rw [compl_compl] at h
      rwa [Manifold.toOther_sphereOrientation]
    simp only [hTe]
    exact Clasper.isTubeSurgery_of_isFramedSurgery (oM := S.orientation)
      (oN := (V s).orientation) h₁
  · rw [Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum, surgeryAlternatingSum, forgetSum,
      map_sum, Finset.smul_sum, Finset.powerset_univ]
    refine Fintype.sum_bijective compl compl_bijective _ _ fun s => ?_
    rw [map_smul, classMap_of, hcls, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h
    congr 1
    rw [← pow_add, show N + sᶜ.card = s.card + 2 * sᶜ.card by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]

end Canon.BraidGroup

namespace Manifold3

open Canon Canon.BraidGroup

/-- The span of the brackets of the links along trivalent graphs with `2 n` vertices. -/
def graphBrackets (n : ℕ) : Submodule ℚ (HomologySphereClass →₀ ℚ) :=
  Submodule.span ℚ {x | ∃
    (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
    (T : Knot.Tube L) (ends : _) (marked : _),
    G.numNodes = 2 * n ∧ G.IsTrivalentGraphLink ends marked T ∧
      IsLinkBracket ℚ
        (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                orientation := Manifold.sphereOrientation 3 }) T x}

/-- The alternating class of a pure braid whose closure is a link along a trivalent graph is a
bracket of such a link. -/
theorem fullAlternation_mem_graphBrackets {n : ℕ}
    {G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
    (hG : G.numNodes = 2 * n) {β : pureBraidGroup (3 * n)}
    (hβ : (β : BraidGroup (3 * n)) ∈ pureSeries (3 * n) 1) {w : BraidWord (3 * n)}
    (hw : ofWord w = β) {L' : Canon.Link} {e : Fin (3 * n) ≃ Fin L'.numComponents}
    (hiso : w.closedLink.IsIsotopicMatching L' w.componentAt e)
    (hTriv : ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
      (T : Knot.Tube L),
      (∀ i, range (L i) = Knot.stereoInv '' range (L'.curve (e i))) →
      T.PreservesOrientation (Manifold.sphereOrientation 3) →
      (∀ i, T.HasFraming i 1) → G.IsTrivalentGraphLink ends marked T) :
    fullAlternation β ∈
      (graphBrackets n).map (Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) := by
  obtain ⟨L, T, hr, hTo, hfr, y, hy, c, hc, hyc⟩ :=
    exists_tube_bracket_of_isIsotopicMatching _ hβ hw L' e hiso
  refine ⟨c⁻¹ • y, Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨G, L, T, ends, marked, hG, hTriv L T hr hTo hfr, hy⟩), ?_⟩
  rw [map_smul, hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rfl

/-- If, for every matching without loops, the alternating classes of the signed boxes lie in the
image of a space and the next step, this space spans the step `3 n` of the filtration by
algebraically split links modulo the next one, the comparisons with the filtration by Y-graphs
given. -/
theorem iSup_asFiltration_le_of_matchedAlternation (n : ℕ)
    (hT1 : algebraicallySplitFiltration ℚ (3 * n) ≤ yGraphFiltration ℚ (2 * n))
    (hT2 : yGraphFiltration ℚ (2 * n + 1) ≤ algebraicallySplitFiltration ℚ (3 * n + 1))
    (P : Submodule ℚ (HomologySphereClass →₀ ℚ))
    (hclose : ∀ τ : Equiv.Perm (Fin (2 * n) × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
      (∀ a, (τ a).1 ≠ a.1) → ∀ t : Fin (2 * n) → Fin 3 → Fin (3 * n),
      (∀ a b : Fin (2 * n) × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) →
      (∀ p, ∃ v k, t v k = p) → ∀ ε, matchedAlternation t ε ∈
        P.map (Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) ⊔
          yGraphFiltration ℚ (2 * n + 1)) :
    (⨆ j ≥ 3 * n, asFiltration ℚ j) ≤ (⨆ j ≥ 3 * n + 1, asFiltration ℚ j) ⊔ P := by
  refine iSup₂_le fun j hj => ?_
  rcases eq_or_lt_of_le (hj : 3 * n ≤ j) with rfl | hj'
  swap
  · exact le_sup_of_le_left (le_iSup₂_of_le j hj' le_rfl)
  refine le_trans ?_ (sup_le_sup_right (le_iSup₂_of_le (3 * n + 1) le_rfl le_rfl) _)
  refine (Submodule.map_le_map_iff_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective HomologySphereClass.otherEquiv.injective) _ _).1 ?_
  rw [Submodule.map_sup]
  refine (map_asFiltration_eq ℚ _).le.trans ?_
  refine (algebraicallySplitFiltration_le_sup_of_matchings hT1 hT2
    (P.map (Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) ⊔
      yGraphFiltration ℚ (2 * n + 1)) fun τ hτ hne hloop t ht hsurj => ?_).trans
    (sup_le (sup_le le_sup_right ?_) ?_)
  · refine ⟨fun v b => signedBox (t v) b, fun v => ⟨?_, ?_⟩,
      fun ε => hclose τ hτ hne hloop t ht hsurj ε⟩
    · rw [coe_signedBox, cond_true, mul_inv_cancel]; exact one_mem _
    · rw [coe_signedBox, cond_false, inv_mul_cancel]; exact one_mem _
  · exact hT2.trans ((map_asFiltration_eq ℚ _).symm.le.trans le_sup_left)
  · exact (map_asFiltration_eq ℚ _).symm.le.trans le_sup_left

end Manifold3

end
