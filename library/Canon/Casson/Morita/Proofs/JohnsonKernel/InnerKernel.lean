/-
An automorphism fixing the surface word that is trivial on the closed surface group is a power of
the conjugation by the word.
-/
import Canon.Bridge.Proofs.Surface.ClosedFamilySetting
import Canon.Bridge.Proofs.Surface.GenusTwo.PointFixed
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Marking
import Canon.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Handles

/-!
# The kernel of capping on the stabiliser of the surface word

Off a point of the closed surface of genus `g` the fundamental group is free with the word as the
circle about the point, and an automorphism fixing the word is induced by a homeomorphism that is
the identity on a disc about the point, exactly at a base point on its rim.  If the automorphism
is trivial on the closed surface, then for `g ≥ 2` the homeomorphism is isotopic to the identity
fixing the point, so off the point it is a conjugation, by an element that commutes with the word.

## Main results

* `exists_homeomorph_fixing_disc`: the exact realisation off the point;
* `mem_zpowers_surfaceRelator_of_commute`: the centraliser of the word;
* `mem_zpowers_relatorConj_of_trivial`: the kernel.
-/

open Set Function Topology Metric
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (relatorConj)

/-- Carried back along its path, a tied loop is the loop. -/
private theorem mulEquivOfPath_tie {X : Type*} [TopologicalSpace X] {x b : X} (w : Path x b)
    (ℓ : Path b b) :
    fundamentalGroupMulEquivOfPath w
        (FundamentalGroup.fromPath (.mk ((w.trans ℓ).trans w.symm))) =
      FundamentalGroup.fromPath (.mk ℓ) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  show (Path.Homotopic.Quotient.mk w.symm).trans
    ((Path.Homotopic.Quotient.mk ((w.trans ℓ).trans w.symm)).trans (.mk w)) = .mk ℓ
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The circle about the centre of an embedded plane, in the surface less the centre. -/
def centreCircle {S : Type} [TopologicalSpace S] {φ : ℂ → S} (hφ : IsOpenEmbedding φ) :
    C(Circle, ↥({φ 0}ᶜ : Set S)) :=
  ⟨fun z => ⟨φ z, fun h => Circle.coe_ne_zero z (hφ.injective h)⟩,
    (hφ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **Realisation off the centre of a disc.**  In a closed oriented surface with a marking off
the centre of a disc, at a point of the rim, an automorphism fixing the class of the rim is
induced, at that point, by a homeomorphism which fixes the disc. -/
theorem exists_homeomorph_of_rim {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hC : Canon.IsClosedTopologicalManifold 2 S) (hCo : Canon.IsOrientableManifold 2 S)
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {X : Type} [Group X]
    (θ : X ≃* FundamentalGroup ↥({φ 0}ᶜ : Set S) (centreCircle hφ 1)) {R : X}
    (hθ : θ R = FundamentalGroup.map (centreCircle hφ) 1
      (Circle.powerLoopHom (Multiplicative.ofAdd 1))) {a : MulAut X} (hα : a R = R) :
    ∃ (h : S ≃ₜ S) (F : C(↥({φ 0}ᶜ : Set S), ↥({φ 0}ᶜ : Set S)))
      (hF : F (centreCircle hφ 1) = centreCircle hφ 1),
      (∀ v ∈ closedBall (0 : ℂ) 1, h (φ v) = φ v) ∧ (∀ y, (F y : S) = h y) ∧
      ∀ u, FundamentalGroup.mapOfEq F hF (θ u) = θ (a u) := by
  classical
  have := hC.compactSpace
  have := hC.t2Space
  have := hC.secondCountable
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hC.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨hUc, -⟩ := Canon.isPathConnected_compl_point_and_surjective
    (hC.interior_eq_univ ▸ mem_univ (φ 0) : φ 0 ∈ Canon.manifoldInterior 2 S)
  set Q : Set S := (φ '' ball 0 1)ᶜ
  let κ : Circle × ℝ → S := fun p => φ (Canon.expPolarPoint p)
  have hmem : ∀ p, κ p ∈ Q ↔ 0 ≤ p.2 := fun p => by
    simp only [Q, κ, mem_compl_iff, hφ.injective.mem_set_image, mem_ball_zero_iff,
      Canon.norm_expPolarPoint, Real.exp_lt_one_iff, not_lt]
  have hdisc : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isClosed
  have hrimPoint : ∀ z ∈ Q, z ∈ φ '' closedBall 0 1 → ∃ p, κ (p, 0) = z := by
    rintro _ hz ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
      (not_lt.1 fun hl => hz ⟨v, mem_ball_zero_iff.2 hl, rfl⟩)
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1⟩, by simp [κ, Canon.expPolarPoint]⟩
  have hrim : Canon.RimCollar κ Q := ⟨hφ.comp Canon.isOpenEmbedding_expPolarPoint, hmem,
    fun z hz => (em (z ∈ φ '' closedBall 0 1)).symm.imp
      (fun h => interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        hdisc.isOpen_compl h) (hrimPoint z hz)⟩
  have hQ : IsCompact Q := (hφ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  set i := hrim.rimIncl
  set j := Canon.complBallToPunctured φ
  have hc : centreCircle hφ = j.comp i := ContinuousMap.ext fun z => Subtype.ext (by
    show φ z = φ (Canon.expPolarPoint (z, 0))
    simp [Canon.expPolarPoint])
  revert θ
  rw [hc]
  intro θ hθ
  let Ej := MulEquiv.ofBijective (FundamentalGroup.map j (i 1))
    (Canon.bijective_map_compl_image_ball hφ (i 1))
  let θQ : X ≃* FundamentalGroup Q (i 1) := θ.trans Ej.symm
  have hRQ : θQ (R) =
      FundamentalGroup.map i 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) := by
    refine Ej.injective ?_
    simp only [θQ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [MulEquiv.ofBijective_apply, hθ]
    exact FundamentalGroup.map_comp_apply j i 1 _
  have hfix : ∀ z, MulAut.congr θQ a (FundamentalGroup.map i 1 z) =
      FundamentalGroup.map i 1 z := fun z => by
    obtain ⟨k, rfl⟩ := Circle.bijective_powerLoopHom.2 z
    refine DFunLike.congr_fun (MonoidHom.ext_mint
      (f := (MulAut.congr θQ a).toMonoidHom.comp
        ((FundamentalGroup.map i 1).comp Circle.powerLoopHom))
      (g := (FundamentalGroup.map i 1).comp Circle.powerLoopHom) ?_) k
    show θQ (a (θQ.symm (FundamentalGroup.map i 1
      (Circle.powerLoopHom (Multiplicative.ofAdd 1))))) = _
    rw [← hRQ, θQ.symm_apply_apply]
    exact (congrArg θQ hα).trans hRQ
  obtain ⟨Θ, hΘ⟩ := Canon.exists_boundaryPathIso (i := i) (i' := i)
    (b := ((Homeomorph.refl Circle : Circle ≃ₜ Circle) : C(Circle, Circle))) 1
    (MulAut.congr θQ a) fun z =>
      (hfix z).trans (congrArg _ (FundamentalGroup.map_id_apply 1 z).symm)
  obtain ⟨G, hG, hGΘ⟩ := hrim.exists_homeomorph_of_boundaryPathIso hrim hY hY hCo hCo
    (Homeomorph.punitProd Circle : Unit × Circle ≃ₜ Circle) hQ hQ
    (Canon.isConnected_compl_image_ball hφ hUc.isConnected)
    (Canon.isConnected_compl_image_ball hφ hUc.isConnected) Θ
  let H : S → S := fun z => if hz : z ∈ Q then (G ⟨z, hz⟩ : S) else z
  let H' : S → S := fun z => if hz : z ∈ Q then (G.symm ⟨z, hz⟩ : S) else z
  have hHQ : ∀ z : Q, H z = G z := fun z => dif_pos z.2
  have hleft : LeftInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G ⟨z, hz⟩).2, Subtype.coe_eta, G.symm_apply_apply]
    · simp [H, H', dif_neg hz]
  have hright : RightInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G.symm ⟨z, hz⟩).2, Subtype.coe_eta,
        G.apply_symm_apply]
    · simp [H, H', dif_neg hz]
  have hdiscId : EqOn H id (φ '' closedBall 0 1) := fun z hz => by
    by_cases hzQ : z ∈ Q
    · obtain ⟨p, rfl⟩ := hrimPoint z hzQ hz
      exact (hHQ ⟨_, hzQ⟩).trans (congrArg Subtype.val (hG p))
    · exact dif_neg hzQ
  have hcont : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set S) = Q ∪ φ '' closedBall 0 1 from
      (eq_univ_of_forall fun z => (em (z ∈ Q)).imp id fun h =>
        image_mono ball_subset_closedBall (not_not.1 h)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hdiscId) hQ.isClosed hdisc
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr fun z => (hHQ z).symm
  let h : S ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := ⟨H, H', hleft, hright⟩) hcont
  have hy : h (φ 0) = φ 0 := hdiscId ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  let F : C(↥({φ 0}ᶜ : Set S), ↥({φ 0}ᶜ : Set S)) :=
    ⟨fun z => ⟨h z, fun he' => z.2 (h.injective ((show h z = φ 0 from he').trans hy.symm))⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hFj : ∀ q : Q, F (j q) = j (G q) := fun q => Subtype.ext (hHQ q)
  have hFc : F (j (i 1)) = j (i 1) := (hFj (i 1)).trans (congrArg j (hG 1))
  refine ⟨h, F, hFc, fun v hv => hdiscId ⟨v, hv, rfl⟩, fun _ => rfl, fun u => ?_⟩
  -- the effect at the point of the rim
  have key : ∀ (z : Q) (e : G (i 1) = z) (p : FundamentalGroup Q (i 1)),
      Canon.quotientHomeomorphEquiv G e e (FundamentalGroup.toPath p) =
        FundamentalGroup.mapOfEq (G : C(Q, Q)) e p := by
    rintro z rfl p
    refine (Path.Homotopic.Quotient.cast_rfl_rfl _).trans ?_
    exact (FundamentalGroup.mapOfEq_rfl_apply _ p).symm
  have hQu : FundamentalGroup.mapOfEq (G : C(Q, Q)) (hG 1) (θQ u) = θQ (a u) := by
    rw [show θQ (a u) = MulAut.congr θQ a (θQ u) by simp [MulAut.congr]]
    exact ((hΘ (θQ u)).symm.trans ((hGΘ 1 1 (θQ u)).trans (key _ (hG 1) (θQ u)))).symm
  have hθj : ∀ u, θ u = FundamentalGroup.map j (i 1) (θQ u) := fun u =>
    (Ej.apply_symm_apply (θ u)).symm
  rw [hθj, hθj, ← hQu]
  generalize θQ u = q
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg _ (Path.ext (funext fun t => hFj (p t)))

variable {g : ℕ}

/-- **Exact realisation.**  A closed surface of genus at least two has a disc and a marking off
its centre at a point of the rim, with the rim the surface word, such that every automorphism
fixing the word is induced, at that point, by a homeomorphism which fixes the disc. -/
theorem exists_homeomorph_fixing_disc {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) :
    ∃ (φ : ℂ → S) (x : ↥({φ 0}ᶜ : Set S))
      (θ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup ↥({φ 0}ᶜ : Set S) x),
      IsOpenEmbedding φ ∧ (x : S) = φ 1 ∧
      ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥({φ 0}ᶜ : Set S), S)) x).comp θ.toMonoidHom).ker =
        Subgroup.normalClosure {Surface.surfaceRelator g} ∧
      ∀ α : wordStabilizer g, ∃ (h : S ≃ₜ S) (F : C(↥({φ 0}ᶜ : Set S), ↥({φ 0}ᶜ : Set S)))
        (hF : F x = x), (∀ v ∈ closedBall (0 : ℂ) 1, h (φ v) = φ v) ∧ (∀ y, (F y : S) = h y) ∧
        ∀ u, FundamentalGroup.mapOfEq F hF (θ u) =
          θ ((α : MulAut (FreeGroup (Fin g ⊕ Fin g))) u) := by
  classical
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hC : Canon.IsClosedTopologicalManifold 2 S := ⟨inferInstance, inferInstance, inferInstance,
    Canon.manifoldInterior_eq_univ_of_chartedSpace⟩
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hCo : Canon.IsOrientableManifold 2 S :=
    Canon.isOrientableManifold_of_manifoldOrientation Sg.orientation.toOther
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hC.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y, e, x', x'', θ₀, w, ℓ, he, he0, hℓ, hR, -, hker⟩ :=
    MoritaCore.exists_puncturedWordMarking Sg hg
  let φ : ℂ → S := e ∘ Complex.orthonormalBasisOneI.repr
  have hφ : IsOpenEmbedding φ :=
    he.comp Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding
  have hy : φ 0 = y := by simp [φ, he0]
  subst hy
  have hcirc : ∀ t : ℝ, φ (Circle.exp t : ℂ) = e !₂[Real.cos t, Real.sin t] := fun t => by
    refine congrArg e ?_
    ext i
    fin_cases i <;> simp [Circle.coe_exp]
  obtain rfl : x'' = centreCircle hφ 1 := Subtype.ext (by
    rw [← ℓ.source, hℓ, ← hcirc]
    simp [centreCircle, φ])
  let θ := θ₀.trans (fundamentalGroupMulEquivOfPath w)
  have hθ : θ (Surface.surfaceRelator g) =
      FundamentalGroup.map (centreCircle hφ) 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) := by
    show fundamentalGroupMulEquivOfPath w (θ₀ _) = _
    rw [hR, mulEquivOfPath_tie]
    refine congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_)))
    rw [hℓ, ← hcirc]
    show _ = (centreCircle hφ (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t)) : S)
    rw [Int.cast_one, mul_one]
    rfl
  refine ⟨φ, centreCircle hφ 1, θ, hφ, congrArg φ Circle.coe_one, ?_, fun α => ?_⟩
  · rw [← hker]
    ext u
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, θ,
      MulEquiv.trans_apply]
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, map_eq_one_iff _
      (fundamentalGroupMulEquivOfPath _).injective]
  exact exists_homeomorph_of_rim hC hCo hφ θ hθ α.2

/-- The generators as pairs of a handle and a side. -/
private def pairEquiv (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun j := ![Sum.inl j.1, Sum.inr j.1] j.2
  invFun := Sum.elim (·, 0) (·, 1)
  left_inv := fun ⟨i, s⟩ => by fin_cases s <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- **The centraliser of the surface word** consists of its powers. -/
theorem mem_zpowers_surfaceRelator_of_commute (hg : 1 ≤ g) {u : FreeGroup (Fin g ⊕ Fin g)}
    (hu : Commute u (Surface.surfaceRelator g)) :
    u ∈ Subgroup.zpowers (Surface.surfaceRelator g) := by
  let ρ := FreeGroup.freeGroupCongr (pairEquiv g)
  have hρ : ρ (Canon.SurfaceWord.orientableWord g) = Surface.surfaceRelator g := by
    simp [ρ, Canon.SurfaceWord.orientableWord, Surface.surfaceRelator, map_list_prod,
      List.map_ofFn, Function.comp_def, pairEquiv, ← commutatorElement_def,
      map_commutatorElement]
  obtain ⟨k, hk⟩ := Canon.CharacterVariety.CharacterRigidity.orientableWord_centralizer hg
    (w := ρ.symm u) (by
      have := hu.map ρ.symm.toMonoidHom
      rwa [MulEquiv.coe_toMonoidHom, ← hρ, ρ.symm_apply_apply] at this)
  refine ⟨k, ?_⟩
  have := congrArg ρ hk
  simpa [hρ] using this

/-- **The kernel of capping.**  An automorphism fixing the surface word which is trivial modulo
the normal closure of the word is a power of the conjugation by the word. -/
theorem mem_zpowers_relatorConj_of_trivial (hg : 2 ≤ g) (α : wordStabilizer g)
    (hα : ∀ u, (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) u * u⁻¹ ∈
      Subgroup.normalClosure {Surface.surfaceRelator g}) :
    α ∈ Subgroup.zpowers (relatorConj g) := by
  let Sg : Surface.ClosedOriented (Canon.HandlebodyProfile.Surface g) g :=
    ⟨QuantumRep.closedModelOrientation g,
      Surface.isOfType_of_homeomorph_standard
        (Surface.nonempty_homeomorph_closedModel_standard g).some⟩
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.compactSpace
  have := (Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
    (X := Canon.HandlebodyProfile.Surface g)
    Canon.manifoldInterior_eq_univ_of_chartedSpace).locallyPathConnectedSpace
  have := Sg.isOfType.pathConnectedSpace
  obtain ⟨φ, x, θ, hφ, hx, hker, hreal⟩ := exists_homeomorph_fixing_disc Sg hg
  obtain ⟨h, F, hFx, hdisc, hF, hθ⟩ := hreal α
  let ι : C(↥({φ 0}ᶜ : Set (Canon.HandlebodyProfile.Surface g)),
    Canon.HandlebodyProfile.Surface g) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : Path (x : Canon.HandlebodyProfile.Surface g) (φ 0) :=
    { toFun := fun t => φ (1 - (t : ℝ) : ℝ)
      continuous_toFun := hφ.continuous.comp (by fun_prop)
      source' := by simp [hx]
      target' := by simp }
  have hw : ∀ t, h (r t) = r t := fun t => hdisc _ (by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [t.2.2])]
    linarith [t.2.1])
  have hx' : h x = x := (hF x).symm.trans (congrArg Subtype.val hFx)
  have hval : ∀ a, FundamentalGroup.mapOfEq (h : C(Canon.HandlebodyProfile.Surface g,
      Canon.HandlebodyProfile.Surface g)) hx' (FundamentalGroup.map ι x a) =
      FundamentalGroup.map ι x (FundamentalGroup.mapOfEq F hFx a) := fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => (hF (p t)).symm))
  have htriv : ∀ a, FundamentalGroup.mapOfEq (h : C(Canon.HandlebodyProfile.Surface g,
      Canon.HandlebodyProfile.Surface g)) hx' a = a := fun a => by
    have hsurj : Surjective (FundamentalGroup.map ι x) :=
      (Canon.isPathConnected_compl_point_and_surjective
        ((Canon.manifoldInterior_eq_univ_of_chartedSpace
          (n := 2) (M := Canon.HandlebodyProfile.Surface g)).symm ▸ mem_univ (φ 0))).2 x
    obtain ⟨b, rfl⟩ := hsurj a
    obtain ⟨u, rfl⟩ := θ.surjective b
    rw [hval, hθ]
    refine mul_inv_eq_one.1 ?_
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
    exact (hker.symm ▸ hα u : _ ∈ ((FundamentalGroup.map ι x).comp θ.toMonoidHom).ker)
  obtain ⟨d, hd⟩ := Surface.GenusTwo.exists_conj_of_mapOfEq_eq Sg hg h
    (hdisc 0 (mem_closedBall_self zero_le_one)) hx' r hw htriv F hF hFx
  obtain ⟨u, rfl⟩ := θ.surjective d
  have hconj : ∀ v, (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) v = u * v * u⁻¹ := fun v =>
    θ.injective (by rw [← hθ, hd, map_mul, map_mul, map_inv])
  have hcomm : Commute u (Surface.surfaceRelator g) := by
    have hz : u * Surface.surfaceRelator g * u⁻¹ = Surface.surfaceRelator g :=
      (hconj _).symm.trans α.2
    exact mul_inv_eq_iff_eq_mul.1 hz
  obtain ⟨k, hk⟩ := mem_zpowers_surfaceRelator_of_commute (by omega) hcomm
  refine ⟨k, Subtype.ext (MulEquiv.ext fun v => ?_)⟩
  rw [SubgroupClass.coe_zpow, relatorConj, ← map_zpow, MulAut.conj_apply, hconj, ← hk]

end FiniteTypeFoundations.JohnsonKernel

end
