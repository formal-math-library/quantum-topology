import Canon.Lemmas.HQFT.CirclePush
import Canon.Lemmas.HQFT.Cover.Deck
import Canon.Lemmas.HQFT.Cover.FoldedTorus
import Canon.Lemmas.HQFT.SignTwist

/-!
# The pairing of a circle with itself given by the folded annulus

The annulus over the circle with a constant map, folded so that both of its ends are incoming, is a
cobordism from the disjoint union of two circles to the empty manifold: a reflection of the circle
identifies the second end, whose orientation is the opposite one, with the circle. So every homotopy
quantum field theory of dimension `1 + 1` has a bilinear form on the module of the circle with the
constant map, and isomorphic theories have isometric forms.

In the theory of lifts through a covering map the basis of lifts is orthonormal. The twist of this
theory by a deck transformation has the same modules and homomorphisms, but its form has the
opposite sign on odd vectors, so over an ordered ring the twist is another theory.

## Main definitions and results

* `ComplementaryLemmas.foldPairing`: the form, with `ComplementaryLemmas.foldPairing_app`: morphisms of theories
  preserve it.
* `ComplementaryLemmas.foldPairing_single`: the lifts on the circle are orthonormal.
* `ComplementaryLemmas.isEmpty_iso_signTwist`: over an ordered ring the theory of the double cover of the
  circle is not isomorphic to its twist.
-/

open Set HQFT HQFT.Model FieldTheoryResults.HQFTUnique Canon.Models.Annulus Bordism.HQFTBridge
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace ComplementaryLemmas

universe v w

/-- The reflection `θ ↦ -θ` of the circle. -/
def reflectCirc : Circ ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circ where
  toEquiv := Equiv.neg Circ
  contMDiff_toFun := contMDiff_of_lift contDiff_neg fun _ => rfl
  contMDiff_invFun := contMDiff_of_lift contDiff_neg fun _ => rfl

/-- The reflection of the circle reverses its orientation. -/
theorem isPreserving_reflectCirc :
    oddRowCircOrientation.IsPreserving oddRowCircOrientation.reverse reflectCirc := fun θ => by
  have hm : (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) reflectCirc θ) = (-1 : ℝ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine (mfderiv_of_lift (φ := fun r => -r) contDiff_neg
      (fun _ => rfl) θ).trans ?_
    rw [deriv_neg]
  have h : LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) reflectCirc θ).toLinearMap = -1 := by
    rw [hm, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  exact lt_of_lt_of_eq one_pos ((congrArg (fun r : ℝ => (((1 * -1 : ℤˣ) : ℤ) : ℝ) * r) h).trans
    (by simp)).symm

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The circle with the constant map. -/
abbrev constCircle : XManifold.{0} X x 1 := circleX (.const Circ x) rfl

/-- The annulus with a constant map, folded so that both ends are incoming. -/
def foldedAnnulus : XCobordism.{0} X x 1 := cap (annulusX (.const Ann x) rfl rfl)

/-- The incoming manifold of the folded annulus is the disjoint union of two copies of the circle,
the second one included through the reflection. -/
def foldedAnnulusUnion :
    (constCircle x).DisjointUnion (constCircle x) (foldedAnnulus x).xBase₀ where
  i := Sum.inl
  j := Sum.inr ∘ reflectCirc
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j :=
    isLocalDiffeomorph_comp isLocalDiffeomorph_inr reflectCirc.isLocalDiffeomorph
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective.comp reflectCirc.injective
  isPreserving_i := oddRowCircOrientation.isPreserving_inl _
  isPreserving_j := (oddRowCircOrientation.isPreserving_inr _).comp isPreserving_reflectCirc
    (fun m => (isLocalDiffeomorph_inr.contMDiff m).mdifferentiableAt (by simp))
    (reflectCirc.mdifferentiable (by simp))
  isCompl_range := (Function.Surjective.range_comp reflectCirc.surjective
    (Sum.inr : Circ → Circ ⊕ Circ)) ▸ isCompl_range_inl_range_inr
  basepoints := by
    have h' : reflectCirc '' {0} = {0} := by
      rw [image_singleton]
      exact congrArg _ neg_zero
    exact congrArg (fun s => Sum.inl '' {(0 : Circ)} ∪ s)
      ((congrArg (Sum.inr '' ·) h'.symm).trans (image_comp _ _ _).symm)
  charMap_i _ := rfl
  charMap_j _ := rfl

variable {x} {K : Type w} [CommRing K]

/-- The bilinear form on the module of the circle with the constant map that a homotopy quantum
field theory gives to the folded annulus. -/
def foldPairing (H : HQFT.{0} X x 1 K) :
    H.space (constCircle x) ⊗[K] H.space (constCircle x) →ₗ[K] K :=
  (H.unitIso (foldedAnnulus x).xBase₁
      (inferInstanceAs (IsEmpty (emptyX X x 1).M))).toLinearMap ∘ₗ
    H.τ (foldedAnnulus x) ∘ₗ (H.tensorIso (foldedAnnulusUnion x)).symm.toLinearMap

/-- Morphisms of homotopy quantum field theories preserve the form. -/
theorem foldPairing_app {H H' : HQFT.{0} X x 1 K} (ρ : HQFT.Hom H H')
    (v w : H.space (constCircle x)) :
    foldPairing H' (ρ.app _ v ⊗ₜ ρ.app _ w) = foldPairing H (v ⊗ₜ w) := by
  have h₁ := LinearMap.congr_fun (ρ.app_tensor (foldedAnnulusUnion x))
    ((H.tensorIso (foldedAnnulusUnion x)).symm (v ⊗ₜ w))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul] at h₁
  have h₂ := (LinearEquiv.symm_apply_eq _).2 h₁.symm
  refine (congrArg (fun t => H'.unitIso (foldedAnnulus x).xBase₁ _ (H'.τ (foldedAnnulus x) t))
    h₂).trans ?_
  refine (congrArg (H'.unitIso (foldedAnnulus x).xBase₁ _)
    (LinearMap.congr_fun (ρ.app_τ (foldedAnnulus x)) _).symm).trans ?_
  exact LinearMap.congr_fun (ρ.app_unit (foldedAnnulus x).xBase₁ _) _

/-- The form of the twist of a theory by an involution has the opposite sign on two odd vectors. -/
theorem foldPairing_signTwist [Invertible (2 : K)] (H : HQFT.{0} X x 1 K) (σ : HQFT.Hom H H)
    (hσ : ∀ M v, σ.app M (σ.app M v) = v) (v w : H.space (constCircle x)) :
    foldPairing (signTwist H σ hσ) (v ⊗ₜ w) =
      ⅟(2 : K) * (foldPairing H (v ⊗ₜ w) + foldPairing H (σ.app _ v ⊗ₜ w) +
        foldPairing H (v ⊗ₜ σ.app _ w) - foldPairing H (σ.app _ v ⊗ₜ σ.app _ w)) := by
  refine Eq.trans (b := foldPairing H (oddSign (σ.app _) (σ.app _) (v ⊗ₜ w))) rfl ?_
  rw [oddSign_tmul, map_smul, map_sub, map_add, map_add, smul_eq_mul]

section Cover

variable {E : Type} [TopologicalSpace E] {p : C(E, X)}

instance : PreconnectedSpace (constCircle x).M :=
  inferInstanceAs (PreconnectedSpace Circ)

instance : PreconnectedSpace (foldedAnnulus x).W :=
  inferInstanceAs (PreconnectedSpace Ann)

open Classical in
/-- **Lifts on the circle are orthonormal** for the form of the theory of lifts. -/
theorem foldPairing_single (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    (a b : Lifts p (constCircle x).charMap) (r : K) :
    foldPairing (coverHQFT p hp hfin K) (Finsupp.single a 1 ⊗ₜ Finsupp.single b r) =
      if a = b then r else 0 := by
  let G₀ := (liftsProdEquiv p (foldedAnnulusUnion x)).symm (a, b)
  have h0 : liftsProdMap (foldedAnnulusUnion x) G₀ = (a, b) :=
    (liftsProdEquiv p (foldedAnnulusUnion x)).apply_symm_apply (a, b)
  have h1 : (coverTensorIso p K (foldedAnnulusUnion x)).symm
      (Finsupp.single a 1 ⊗ₜ Finsupp.single b r) = Finsupp.single G₀ r := by
    rw [LinearEquiv.symm_apply_eq, coverTensorIso_single, h0]
  have hc : ∀ (G : Lifts p (foldedAnnulus x).charMap) w w', G.1 w = G.1 w' :=
    Lifts.apply_eq_of_const hp (fun _ => rfl)
  have hG : ∀ G : Lifts p (foldedAnnulus x).charMap, G.res₀ = G₀ ↔
      ∀ w m, G.1 w = a.1 m ∧ G.1 w = b.1 m := by
    refine fun G => ⟨fun h w m => ?_,
      fun h => (liftsProdEquiv p (foldedAnnulusUnion x)).injective ?_⟩
    · have e := (congrArg (liftsProdMap (foldedAnnulusUnion x)) h).trans h0
      exact ⟨(hc G w _).trans (congrArg (fun c => c.1.1 m) e),
        (hc G w _).trans (congrArg (fun c => c.2.1 m) e)⟩
    · exact Eq.trans (Prod.ext (Lifts.ext fun m => (h _ m).1) (Lifts.ext fun m => (h _ m).2))
        h0.symm
  refine (congrArg (fun t => coverUnitIso p K (foldedAnnulus x).xBase₁ _
    (coverTau p K (foldedAnnulus x) t)) h1).trans ?_
  rw [coverTau_single, map_smul, coverTauVec]
  split_ifs with hab
  · subst hab
    let G : Lifts p (foldedAnnulus x).charMap :=
      ⟨ContinuousMap.const _ (a.1 (0 : Circ)), fun _ => a.2 (0 : Circ)⟩
    have hGa : G.res₀ = G₀ := (hG G).2 fun _ m =>
      ⟨Lifts.apply_eq_of_const hp (fun _ => rfl) a (0 : Circ) m,
        Lifts.apply_eq_of_const hp (fun _ => rfl) a (0 : Circ) m⟩
    rw [finsum_eq_single _ ⟨G, hGa⟩ fun G' hne => absurd (Subtype.ext (Lifts.ext fun w =>
      ((hG G'.1).1 G'.2 w (0 : Circ)).1)) hne]
    refine (congrArg (r • ·) (coverUnitIso_single _ _ _ _)).trans ?_
    rw [smul_eq_mul, mul_one]
  · have : IsEmpty {G : Lifts p (foldedAnnulus x).charMap // G.res₀ = G₀} := ⟨fun G => hab <|
      Lifts.ext fun m => ((hG G.1).1 G.2 ((0, 0) : Ann) m).1.symm.trans ((hG G.1).1 G.2 _ m).2⟩
    rw [finsum_of_isEmpty, map_zero, smul_zero]

end Cover

/-- A bilinear form for which a basis is orthonormal is the standard one. -/
theorem pairing_tmul {ι : Type*} [DecidableEq ι] (φ : (ι →₀ K) ⊗[K] (ι →₀ K) →ₗ[K] K)
    (h : ∀ a b r, φ (Finsupp.single a 1 ⊗ₜ Finsupp.single b r) = if a = b then r else 0)
    (v w : ι →₀ K) : φ (v ⊗ₜ w) = v.sum fun a r => r * w a := by
  induction v using Finsupp.induction_linear with
  | zero => rw [TensorProduct.zero_tmul, map_zero, Finsupp.sum_zero_index]
  | add v v' h h' =>
    rw [TensorProduct.add_tmul, map_add, h, h', Finsupp.sum_add_index' (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _]
  | single a r =>
    rw [Finsupp.sum_single_index (zero_mul _), ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single,
      ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    congr 1
    induction w using Finsupp.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, Finsupp.zero_apply]
    | add w w' h h' => rw [TensorProduct.tmul_add, map_add, h, h', Finsupp.add_apply]
    | single b s =>
      rw [h, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl

/-- The shift by half a turn is an involution of the theory of the double cover of the circle. -/
theorem dblDeckHom_app_app (M : XManifold.{0} Circ 0 1) (v : (dblHQFT K).space M) :
    (dblDeckHom K).app M ((dblDeckHom K).app M v) = v :=
  LinearMap.congr_fun (congrFun (congrArg HQFT.Hom.app (dblDeckHom_comp_self K)) M) v

/-- **Isomorphisms respect disjoint unions.** Over an ordered ring the theory of the double cover of
the circle is not isomorphic to its twist by the exchange of the two sheets, though the modules and
homomorphisms of the two theories are the same. -/
theorem isEmpty_iso_signTwist [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)] :
    IsEmpty (dblHQFT K ≅ signTwist (dblHQFT K) (dblDeckHom K) dblDeckHom_app_app) := ⟨fun e => by
  classical
  have hp := isCoveringMap_windCirc two_ne_zero
  let a : Lifts (windCirc 2) (constCircle (0 : Circ)).charMap :=
    ⟨ContinuousMap.const _ 0, fun _ => smul_zero _⟩
  let b := a.deck halfShift windCirc_two_halfShift
  have hab : b ≠ a := fun e => half_ne_zero (by
    have := congrArg (fun c : Lifts _ (constCircle (0 : Circ)).charMap => c.1 (0 : Circ)) e
    exact (zero_add _).symm.trans this)
  let v : (dblHQFT K).space (constCircle (0 : Circ)) := Finsupp.single a (1 : K)
  have hv : foldPairing (signTwist (dblHQFT K) (dblDeckHom K) dblDeckHom_app_app) (v ⊗ₜ v) = 0 := by
    have hb : (dblDeckHom K).app _ v = Finsupp.single b (1 : K) := coverDeck_single _ _ _ _ _
    refine (foldPairing_signTwist _ _ _ v v).trans ?_
    rw [hb]
    refine (congrArg (⅟(2 : K) * ·) ?_).trans (mul_zero _)
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (foldPairing_single hp _ a a 1)
      (foldPairing_single hp _ b a 1)) (foldPairing_single hp _ a b 1))
        (foldPairing_single hp _ b b 1)).trans ?_
    rw [if_pos rfl, if_pos rfl, if_neg hab, if_neg hab.symm, add_zero, add_zero, sub_self]
  have h0 := (foldPairing_app e.inv v v).trans hv
  let w : CoverSpace (windCirc 2) K (constCircle (0 : Circ)) := (HQFT.Hom.app e.inv _) v
  have h1 := (pairing_tmul (foldPairing (dblHQFT K)) (foldPairing_single hp _) w w).symm.trans h0
  have hw : w = 0 := Finsupp.ext fun c => by
    by_contra hc
    exact hc (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      mul_self_nonneg (w c)).1 h1 c (Finsupp.mem_support_iff.2 hc)))
  have h2 := LinearMap.congr_fun (congrFun (congrArg HQFT.Hom.app e.inv_hom_id)
    (constCircle (0 : Circ))) v
  have h3 : HQFT.Hom.app e.hom _ w = 0 := (congrArg (HQFT.Hom.app e.hom _) hw).trans (map_zero _)
  exact Finsupp.single_ne_zero.2 one_ne_zero (h2.symm.trans h3)⟩

end ComplementaryLemmas

end
