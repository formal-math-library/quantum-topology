/-
The bounded frame of a piece and its image.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspTranslate
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCusps
import Canon.Diagram.MoveBound.Proofs.Tower.PieceOrientation
import Canon.Diagram.MoveBound.Proofs.Tower.PiecePeriphery

/-!
# The bounded frame of a piece and its image

Let a triangulated piece of space with tori as its frontier have a hyperbolic interior, and let a
homeomorphism of space carry it to a triangulated piece, boundedly on the frontier.  With one
structure for both pieces there are lifts of all their points so that inside every simplex the
elements between the lifts move one base point boundedly, cusp data indexed by the boundary tori
with bounded coordinates, and the cusps of the tori at the lifts have labels near the base point on
both sides and are carried into one another by elements that move the base point boundedly.

## Main results

* `LowDimensionalTopology.Tower.exists_piece_transport`
-/

noncomputable section

open Set Topology TopManifold Diagram Hyperbolic Hyperbolic.CompleteStructure
open Manifold3.Straighten
open Canon (IsCuspData)
open Canon.UpperHalfSpace3 (toIsometryEquiv)
open scoped unitInterval MatrixGroups

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- An end moves the elements of loops to its level. -/
theorem exists_liftsTo_level {B : Type*} [TopologicalSpace B] {f e : C(B, X)}
    (hfe : f.Homotopic e) {b : B} {q : UpperHalfSpace} (hq : S.proj q = f b) :
    ∃ q', S.proj q' = e b ∧ ∀ (γ : Path b b) (g : S.Γ),
      LiftsTo S (γ.map f.continuous) q g.1 → LiftsTo S (γ.map e.continuous) q' g.1 := by
  obtain ⟨F⟩ := hfe
  obtain ⟨q', V, hV⟩ := exists_lift_path S (F.evalAt b) hq
  refine ⟨q', by simpa using hV 1, fun γ g h => h.square g.2
    (F.toContinuousMap.comp ⟨fun z => (z.1, γ z.2), by fun_prop⟩) (fun u => by simp)
    (fun s => F.apply_zero _) (fun s => F.apply_one _) V fun u => (hV u).trans ?_⟩
  show F (u, b) = F (u, γ 0)
  rw [γ.source]

/-- Loops of bounded length in bounded generators move the base point boundedly. -/
theorem exists_short_element {n K L : ℕ} (ψ : FreeGroup (Fin n) →* S.Γ) {q₀ : UpperHalfSpace}
    {R D : ℝ} (hψ : ∀ i, dist ((ψ (FreeGroup.of i)).1 q₀) q₀ ≤ R) (hR : 0 ≤ R) (hL : L ≤ K)
    (hD : (K : ℝ) * R ≤ D) {w : FreeGroup (Fin n)} (hw : w.toWord.length ≤ L) :
    dist ((ψ w⁻¹).1 q₀) q₀ ≤ D := by
  refine (dist_word_le ψ q₀ hψ w⁻¹).trans (le_trans ?_ hD)
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hR
  exact ((FreeGroup.norm_inv_eq (x := w)).trans_le hw).trans hL

/-- **The bounded frame of a piece and its image.** -/
theorem exists_piece_transport {P : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hM : IsTopologicalManifold 3 P) (hc : IsConnected P)
    {T T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hT' : ∀ s ∈ T', s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T')
    (hint' : ∀ s ∈ T', ∀ u ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP' : H '' P = ⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {N : ℕ} {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    (S : CompleteStructure ↥(univ \ boundary 3 P : Set P)) (hS : S.volume < ⊤)
    (j : C(P, ↥(univ \ boundary 3 P : Set P)))
    (hj : (ContinuousMap.id P).Homotopic
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(univ \ boundary 3 P : Set P), P)).comp j))
    (hj' : (ContinuousMap.id ↥(univ \ boundary 3 P : Set P)).Homotopic
      (j.comp ⟨Subtype.val, continuous_subtype_val⟩)) :
    let D : ℕ := iteratedExp 40 (T.card + T'.card + N + 10)
    ∃ (k : ℕ) (gc : Fin k → SL(2, ℂ)) (h : Fin k → ℝ) (m l : Fin k → otherGroup S.Γ)
      (τ : Fin k → ℂ) (i₀ : Fin k) (w₀ : ℂ)
      (E : Fin k ≃ ConnectedComponents ↥(boundary 3 P))
      (x : P → UpperHalfSpace) (x' : ↥(H '' P) → UpperHalfSpace)
      (b : ∀ i, BoundaryPart (M := ↥P) (E i)) (d : Fin k → S.Γ),
      let q₀ : UpperHalfSpace :=
        (gc i₀ * Canon.UpperHalfSpace3.translationMatrix w₀) • UpperHalfSpace.mk 0 1 one_pos
      IsCuspData (otherGroup S.Γ) gc h m l τ ∧ S.Γ ≤ orientationPreserving ∧
      (∀ i, ‖τ i‖ ≤ D ∧ |(τ i).im|⁻¹ ≤ D) ∧
      (∀ v, S.proj (x v) = j v) ∧ (∀ v, S.proj (x' v) = j ((H.image P).symm v)) ∧
      (∀ s ∈ T, ∀ (u v : P) (γ : Path u v),
        (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ e : S.Γ, (∃ G : Path (x u) (e.1 (x v)), ∀ t, S.proj (G t) = j (γ t)) ∧
          dist (e.1 q₀) q₀ ≤ D) ∧
      (∀ s ∈ T', ∀ (u v : ↥(H '' P)) (γ : Path u v),
        (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ e : S.Γ, (∃ G : Path (x' u) (e.1 (x' v)),
            ∀ t, S.proj (G t) = j ((H.image P).symm (γ t))) ∧
          dist (e.1 q₀) q₀ ≤ D) ∧
      (∀ i, ∃ s ∈ T, (b i).1.1.1 ∈ s) ∧
      (∀ i, ∃ γ₀ γ₁ : Path (b i) (b i),
        (∀ z : FundamentalGroup (BoundaryPart (E i)) (b i), z ∈ Subgroup.closure
          ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀),
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)} : Set _)) ∧
        LiftsTo S (γ₀.map (j.comp (boundaryPartIncl (E i))).continuous)
          (x (boundaryPartIncl (E i) (b i))) ((otherGroupEquiv S.Γ).symm (m i)).1 ∧
        LiftsTo S (γ₁.map (j.comp (boundaryPartIncl (E i))).continuous)
          (x (boundaryPartIncl (E i) (b i))) ((otherGroupEquiv S.Γ).symm (l i)).1) ∧
      (∀ i, x' (H.image P (boundaryPartIncl (E i) (b i))) =
        (d i).1 (x (boundaryPartIncl (E i) (b i)))) ∧
      (∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (gc i)),
        dist (g₀.1 q₀) q₀ ≤ D) ∧
      (∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (lorentzRep (d i).1 (cuspVector (gc i))),
        dist (g₀.1 q₀) q₀ ≤ D) ∧
      (∀ i, ∃ p q : ℤ,
        dist ((d i * (otherGroupEquiv S.Γ).symm (m i ^ p * l i ^ q)).1 q₀) q₀ ≤ D) ∧
      ∀ M : ℕ, ∃ F : Finset S.Γ, F.card ≤ iteratedExp 3 (D + M + 10) ∧
        ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ M → γ ∈ F := by
  classical
  intro D
  have hcpt : IsCompact P :=
    hP ▸ T.finite_toSet.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace P := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨hfin, hcptc, e, he, hecl, hedisj, herest, helev⟩ := exists_ends hM
  have hor₀ := exists_toIsometryEquiv_eq_of_piece hM S
  have hor : S.Γ ≤ orientationPreserving := fun γ hγ =>
    let ⟨A, hA⟩ := hor₀ (otherGroupEquiv S.Γ ⟨γ, hγ⟩)
    ⟨A, moebius_eq_of_toIsometryEquiv_eq (S := S) hA⟩
  -- the two sides
  let incl : C(↥(univ \ boundary 3 P : Set P), P) := ⟨Subtype.val, continuous_subtype_val⟩
  let Hi : C(P, ↥(H '' P)) := ⟨H.image P, (H.image P).continuous⟩
  let Hs : C(↥(H '' P), P) := ⟨(H.image P).symm, (H.image P).symm.continuous⟩
  have hs1 : Hs.comp Hi = ContinuousMap.id P :=
    ContinuousMap.ext (H.image P).symm_apply_apply
  have hs2 : Hi.comp Hs = ContinuousMap.id _ :=
    ContinuousMap.ext (H.image P).apply_symm_apply
  obtain ⟨n, a, φ, p, ψ, x, hn, hψ, ⟨R, hR, hRK⟩, hx, hp, hW⟩ :=
    exists_pieceSide (S := S) (fun s hs => hT s hs) hint hP hc j incl hj'.symm hj.symm
  obtain ⟨n', a', φ', p', ψ', x₁, hn', hψ', ⟨R', hR', hRK'⟩, hx₁, hp', hW'⟩ :=
    exists_pieceSide (S := S) (fun s hs => hT' s hs) hint' hP'
      (hc.image _ H.continuous.continuousOn) (j.comp Hs) (Hi.comp incl)
      (by rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc Hs, hs1]; exact hj'.symm)
      (by
        rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc incl]
        refine ((ContinuousMap.Homotopic.refl Hi).comp
          (hj.symm.comp (ContinuousMap.Homotopic.refl Hs))).trans ?_
        rw [ContinuousMap.id_comp, hs2])
  set K := wordBound T.card T'.card N
  -- the tori
  have hper := fun c => exists_periphery (S := S) H hM hcpt.isClosed
    (fun s hs => ⟨(hT s hs).1, (hT s hs).2.1, (hT s hs).2.2.1⟩) hint hfr htor hP' hg hgH j
    (x := x) (x' := x₁) hx hx₁ hp hp' hW hW' c
  choose b γ δ γe μ μ' hbv hgen hlift hδ hμ hμ' hlen using hper
  -- the loops on the levels
  have hlevel : ∀ c, ∃ q, S.proj q = e c (b c, 0) ∧ ∀ i,
      LiftsTo S (loopAt (he c).continuous (γ c i) 0) q (γe c i).1 := fun c => by
    obtain ⟨f, hf, hιf⟩ := helev c 0
    let e₀ : C(BoundaryPart c, ↥(univ \ boundary 3 P : Set P)) :=
      ⟨fun a => e c (a, 0), (he c).continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hhom : (j.comp (boundaryPartIncl c)).Homotopic e₀ := by
      refine ((ContinuousMap.Homotopic.refl j).comp hιf).trans ?_
      rw [show f = incl.comp e₀ from ContinuousMap.ext hf, ← ContinuousMap.comp_assoc]
      exact (hj'.symm.comp (ContinuousMap.Homotopic.refl e₀)).trans (by
        rw [ContinuousMap.id_comp])
    obtain ⟨q, hq, hmove⟩ := exists_liftsTo_level (S := S) hhom
      (hx (boundaryPartIncl c (b c)))
    exact ⟨q, hq, fun i => LiftsTo.of_apply_eq (hmove _ _ (hlift c i)) fun s => rfl⟩
  choose q hq hloop using hlevel
  have := hfin
  obtain ⟨g₁, h₁, τ₁, hD₁⟩ := exists_isCuspData_of_ends hor hS he hecl hedisj herest b
    (fun _ => 0) q hq (fun c => γ c 0) (fun c => γ c 1) hgen (fun c => γe c 0) (fun c => γe c 1)
    (fun c => hloop c 0) (fun c => hloop c 1)
  have hne : Nonempty (ConnectedComponents ↥(boundary 3 P)) := by
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨hc.nonempty, hcpt.ne_univ⟩
    exact ⟨ConnectedComponents.mk ⟨⟨y, hcpt.isClosed.frontier_subset hy⟩,
      (Set.ext_iff.1 (boundary_eq_preimage_frontier hM) _).2 hy⟩⟩
  have := Fintype.ofFinite (ConnectedComponents ↥(boundary 3 P))
  let E := (Fintype.equivFin (ConnectedComponents ↥(boundary 3 P))).symm
  have hD := isCuspData_comp_equiv hD₁ E
  let i₀ : Fin (Fintype.card (ConnectedComponents ↥(boundary 3 P))) := E.symm hne.some
  have hnK : 2 ^ ((4 * T.card + 10) ^ 4) ≤ K := le_trans
    (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by positivity) _)) (Nat.le_add_right _ _)
  have hnK' : 2 ^ ((4 * T'.card + 10) ^ 4) ≤ K :=
    le_trans (Nat.le_mul_of_pos_left _ three_pos) (Nat.le_add_left _ _)
  have h3K : 3 * 2 ^ ((4 * T.card + 10) ^ 4) ≤ K :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.le_add_right _ _)
  obtain ⟨a₀, γ₀, w, w', ha₀, hA, hA', hcusp⟩ := exists_bounded_isometry hD hor₀ ψ hψ R hR
    (hn.trans hnK) (fun r hr => (hRK r hr).trans hnK) (fun i => μ (E i) 0) (fun i => μ (E i) 1)
    (fun i => hμ _ 0) (fun i => hμ _ 1) (fun i => (hlen _ 0).1) (fun i => (hlen _ 1).1)
    ψ' hψ' R' hR' (hn'.trans hnK') (fun r hr => (hRK' r hr).trans hnK')
    (fun i => otherGroupEquiv S.Γ (δ (E i))) (fun i => μ' (E i) 0) (fun i => μ' (E i) 1)
    (fun i => by rw [hμ']; simp only [Function.comp_apply, map_mul, map_inv])
    (fun i => by rw [hμ']; simp only [Function.comp_apply, map_mul, map_inv])
    (fun i => (hlen _ 0).2) (fun i => (hlen _ 1).2) i₀
  obtain ⟨hZD, hKD⟩ := transport_bound T.card T'.card N
  set Z := iteratedExp 5 (K + 9)
  clear_value Z
  obtain ⟨hgenR, hcuspR, hcount⟩ := exists_orbit_bounds hD hor i₀ (w i₀) (Z := Z)
    fun i => ⟨(hcusp i).2.2.1, (hcusp i).2.2.2⟩
  set q₀ : UpperHalfSpace := ((g₁ ∘ E) i₀ * Canon.UpperHalfSpace3.translationMatrix (w i₀)) •
    UpperHalfSpace.mk 0 1 one_pos
  set r : ℝ := ((Z : ℝ) + 3) ^ 12
  have hr : 0 ≤ r := pow_nonneg (add_nonneg (Nat.cast_nonneg Z) zero_le_three) 12
  have hrD : r ≤ D := le_trans (le_mul_of_one_le_left hr (by
    exact_mod_cast (Nat.one_le_two_pow.trans hnK : 1 ≤ K))) hKD
  let back : otherGroup S.Γ →* S.Γ := (otherGroupEquiv S.Γ).symm.toMonoidHom
  let γS : S.Γ := back γ₀
  let ψS : FreeGroup (Fin n) →* S.Γ := back.comp ψ
  let ψS' : FreeGroup (Fin n') →* S.Γ :=
    (MulAut.conj γS).toMonoidHom.comp (back.comp ψ')
  have hψS : ∀ i, dist ((ψS (FreeGroup.of i)).1 q₀) q₀ ≤ r := fun i => by
    obtain ⟨A, hA1, hA2⟩ := hA i
    refine hgenR _ A ?_ hA2
    rw [← ha₀, hA1]
    simp [ψS, back]
  have hψS' : ∀ i, dist ((ψS' (FreeGroup.of i)).1 q₀) q₀ ≤ r := fun i => by
    obtain ⟨A, hA1, hA2⟩ := hA' i
    refine hgenR _ A ?_ hA2
    rw [← ha₀, hA1]
    simp [ψS', back, γS]
  refine ⟨_, g₁ ∘ E, h₁ ∘ E, _, _, τ₁ ∘ E, i₀, w i₀, E, x, fun v => γS.1 (x₁ v), fun i => b (E i),
    fun i => γS * δ (E i), hD, hor,
    fun i => ⟨(hcusp i).2.2.1.trans (Nat.cast_le.2 hZD),
      (hcusp i).2.2.2.trans (Nat.cast_le.2 hZD)⟩,
    hx, fun v => (S.proj_apply_of_mem γS.2 _).trans (hx₁ v), fun s hs u v c hc => ?_,
    fun s hs u v c hc => ?_, fun i => hbv (E i),
    fun i => ⟨γ (E i) 0, γ (E i) 1, hgen (E i), ?_, ?_⟩,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun M => ?_⟩
  · obtain ⟨z, hz, hzφ⟩ := hp s hs u v c hc
    obtain ⟨d, hd, hdψ⟩ := hW u v c z hzφ
    refine ⟨d, hd, ?_⟩
    have := exists_short_element ψS hψS hr h3K hKD hz
    rwa [show ψS z⁻¹ = d from (MulEquiv.symm_apply_eq _).2 hdψ.symm] at this
  · obtain ⟨z, hz, hzφ⟩ := hp' s hs u v c hc
    obtain ⟨d, ⟨G, hG⟩, hdψ⟩ := hW' u v c z hzφ
    refine ⟨γS * d * γS⁻¹, ⟨(G.map γS.1.continuous).cast rfl ?_, fun t =>
      (S.proj_apply_of_mem γS.2 _).trans (hG t)⟩, ?_⟩
    · show γS.1 (d.1 (γS.1.symm (γS.1 (x₁ v)))) = γS.1 (d.1 (x₁ v))
      rw [IsometryEquiv.symm_apply_apply]
    · have := exists_short_element ψS' hψS' hr (Nat.le_add_left _ _) hKD hz
      rwa [show ψS' z⁻¹ = γS * d * γS⁻¹ by
        show γS * back (ψ' z⁻¹) * γS⁻¹ = _
        rw [show back (ψ' z⁻¹) = d from (MulEquiv.symm_apply_eq _).2 hdψ.symm]] at this
  · simpa using hlift (E i) 0
  · simpa using hlift (E i) 1
  · exact congrArg γS.1 (hδ (E i))
  · obtain ⟨g₀, hg₀, hd⟩ := hcuspR i 1 _ (hcusp i).1 ⟨w i, by
      rw [map_one, OneMemClass.coe_one, one_mul, ← ha₀]
      congr 1
      group⟩
    refine ⟨g₀, ?_, hd.trans hrD⟩
    rw [OneMemClass.coe_one, map_one] at hg₀
    exact hg₀
  · obtain ⟨-, ⟨β, hβ, hβK⟩, -, -⟩ := hcusp i
    obtain ⟨g₀, hg₀, hd⟩ := hcuspR i (γS * δ (E i)) β hβK ⟨w' i, by
      rw [← ha₀, hβ]
      simp [γS, back]⟩
    exact ⟨g₀, hg₀, hd.trans hrD⟩
  · obtain ⟨hw, ⟨β, hβ, hβK⟩, hτ, -⟩ := hcusp i
    obtain ⟨p, q, hpq⟩ := exists_dist_mul_lattice_le hD a₀ i (γS * δ (E i)) hτ hw (β := β)
      (w' := w' i) (by rw [hβ]; simp [γS, back]) hβK
    refine ⟨p, q, le_trans ?_ hrD⟩
    rw [ha₀] at hpq
    exact hpq
  · obtain ⟨F, hF, hmem⟩ := hcount M
    exact ⟨F, hF.trans (iteratedExp_mono_right 3 (by omega)), hmem⟩

end LowDimensionalTopology.Tower

end
