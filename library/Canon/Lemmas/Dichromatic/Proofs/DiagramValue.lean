/-
The dichromatic invariant is read from every diagram of a presentation.
-/
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ColourEvaluation
import Canon.Lemmas.Links3.Proofs.Tangle.ColourEvaluation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariant

/-!
# The dichromatic invariant and diagrams of links

The dichromatic invariant of a closed 4-manifold is defined through closed braids.  The evaluation
of a dotted framed link is the value of every diagram of the link, its components directed in any
way, and the invariant is the normalised value of every diagram of every dotted framed link that
presents the manifold.

## Main results

* `Dichromatic.colourEvaluation_eq_endScalar`: the evaluation of a closed braid for two colours.
* `Dichromatic.kirbyEvaluation_eq_colourEvaluation`: the evaluation for the Kirby colours.
* `Dichromatic.linkInvariant_eq_colourEvaluation`: the normalised value of a dotted framed link.
* `Dichromatic.isInvariant_iff_colourEvaluation`: the invariant of a 4-manifold.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat HandleCalculus
open Canon.SlicedTangle (NoCoupon)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold ContDiff

namespace Dichromatic

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

section Colours

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {G : Canon.SpatialFramedLink} {a : Fin m ≃ Fin G.numComponents}
  {T : Canon.SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}

/-- **The evaluation of a framed link for two colours** is the value of every diagram of the link
with all components reversed, whose components in `d` carry the first colour and whose other
components the second one. -/
theorem colourEvaluation_eq_endScalar (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ D)))) (hG : SpatialModel L G a)
    (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents fun _ => true) T)
    {I J : Type*} [Fintype I] [Fintype J] (V : I ⊕ J → D) (c : I ⊕ J → k) [HasBiproduct V]
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L e) (d : Set (Fin m)) [DecidablePred (· ∈ d)] :
    colourEvaluation k θ V c w (e '' d) = endScalar k ((slicedTangleEquiv T).colourEvaluation θ V
      fun i j => if j.isLeft = true ↔ a.symm i ∈ d then c j else 0) := by
  classical
  let _ := toOtherRibbonCategory θ hθ
  have : Canon.HasScalarEnd_o k (𝟙_ D) := hasScalarEnd_other k h1
  let E : Fin m ≃ ReshetikhinTuraev.Component w := Equiv.ofBijective e hw.bijective
  refine Eq.trans ?_ (((Published3.Links.ColourEvaluation.isValue_iff hG hT V
    (fun i j => if j.isLeft = true ↔ i ∈ d then c j else 0) _).1 ⟨hθ, n, w, e, hw, rfl⟩).trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_ite_zero, ite_mul, zero_mul]
    have hiff : (∀ x, (f x).isLeft = true ↔ x ∈ e '' d) ↔
        ∀ i ∈ Finset.univ, (f (e i)).isLeft = true ↔ i ∈ d := by
      refine ⟨fun h i _ => (h (e i)).trans hw.bijective.injective.mem_set_image, fun h x => ?_⟩
      obtain ⟨i, rfl⟩ := hw.bijective.surjective x
      exact (h i (Finset.mem_univ i)).trans hw.bijective.injective.mem_set_image.symm
    by_cases h : ∀ x, (f x).isLeft = true ↔ x ∈ e '' d
    · refine (if_pos h).trans (Eq.trans ?_ (if_pos (hiff.1 h)).symm)
      exact congrArg (· * _) (Fintype.prod_equiv E _ _ fun _ => rfl).symm
    · exact (if_neg h).trans (if_neg (hiff.not.1 h)).symm
  · rw [Published3.SlicedTangle.colourEvaluation, endScalar_sum h1]
    refine Fintype.sum_equiv (a.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
    rw [endScalar_smul h1]
    refine congrArg₂ (· * ·) (Fintype.prod_equiv a _ _ fun i => ?_) ?_
    · simp only [Equiv.arrowCongr_apply, Function.comp_apply, a.symm_apply_apply, Equiv.refl_apply]
    · refine (otherEndScalar_eq k _).trans (congrArg _ ?_)
      refine (Published3.Links.Evaluation.eval_eq _ _ T).trans
        ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
      exact congrArg (fun G => (slicedTangleEquiv T).evaluation θ _ G) (Subsingleton.elim _ _)

end Colours

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)] {θ : 𝟭 D ≅ 𝟭 D}
  (hD : IsPremodular k θ) {F : C ⥤ D} [F.Monoidal] {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {G : Canon.SpatialFramedLink} {a : Fin m ≃ Fin G.numComponents} (hG : SpatialModel L G a)
  {r : Fin G.numComponents → Bool}
  {T : Canon.SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
  (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents r) T)

include hD hG hT

omit [CharZero k] in
/-- **The evaluation of a dotted framed link** is the value of every diagram `T` of the link, its
components directed in any way, when the dotted components carry the Kirby colour of `D` and the
others the image of the Kirby colour of `C`. -/
theorem kirbyEvaluation_eq_colourEvaluation [Fintype (SimpleClass C)] [HasBiproduct (colour F)]
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L e) (d : Set (Fin m)) [DecidablePred (· ∈ d)] :
    kirbyEvaluation k θ F w (e '' d) =
      endScalar k ((slicedTangleEquiv T).colourEvaluation θ (fun s : SimpleClass D => s.out)
        fun i s => if a.symm i ∈ d then ribbonScalarDim k θ s.out else imageKirbyColour k F s) := by
  classical
  have := hD.1
  let _ := toOtherRibbonCategory θ hD.2
  have : Canon.HasScalarEnd_o k (𝟙_ D) := hasScalarEnd_other k IsFusion.unit_end
  let _ : Fintype (Canon.SimpleClass D) := Fintype.ofEquiv _ otherSimpleClassEquiv.symm
  obtain ⟨t, ht, hv, hu⟩ := exists_dualClasses (k := k) (F := F) hD
  have : HasBiproduct fun s : SimpleClass D => s.out := by
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    have := Abelian.hasFiniteBiproducts (C := D)
    infer_instance
  have hT' : Canon.SlicedTangle.IsNumberedDiagram (F := G) (T.redirect _root_.id r) :=
    isNumberedDiagram_congr
      ((G.reverseComponents_reverseComponents r r).trans
        ((congrArg G.reverseComponents (funext fun _ => Bool.xor_self _)).trans
          G.reverseComponents_false))
      HEq.rfl (hT.redirect r)
  set W : Fin m → Canon.SimpleClass D → k := fun i s =>
    dotWeights d (fun a : SimpleClass D => ribbonScalarDim k θ a.out) (imageKirbyColour k F) i
      (otherSimpleClassEquiv s) with hW
  have hWt : ∀ i s, W i (t s) = W i s := fun i s => by
    by_cases hi : i ∈ d
    · simp only [hW, dotWeights_of_mem _ _ hi, out_otherSimpleClassEquiv]
      exact hv s
    · simp only [hW, dotWeights_of_not_mem _ _ hi]
      exact hu s
  rw [kirbyEvaluation_eq_linkSum θ hD.2 F t ht hv hu hw d, linkSum_eq W hG hT',
    weightedSum_redirect t ht (W ∘ a.symm) r fun i _ s => hWt _ s]
  have h1 : 𝟙 (𝟙_ D) ≠ 0 := id_ne_zero_of_bijective_algebraMap (k := k) IsFusion.unit_end
  refine (endScalar_smul_id k h1 _).symm.trans
    (congrArg _ ((Published3.Links.DiagramColours.weightedSum_smul_id _ T).trans ?_))
  rw [Published3.SlicedTangle.colourEvaluation, Published3.SlicedTangle.colourEvaluation]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => otherSimpleClassEquiv) _ _ fun f =>
    congrArg₂ (· • ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
  by_cases hi : a.symm i ∈ d
  · exact (congrFun (dotWeights_of_mem _ _ hi) _).trans (if_pos hi).symm
  · exact (congrFun (dotWeights_of_not_mem _ _ hi) _).trans (if_neg hi).symm

omit [CharZero k] in
/-- **The normalised value of a dotted framed link**, read from a closed braid, is the formula of
its definition in every diagram `T` of the link, its components directed in any way. -/
theorem linkInvariant_eq_colourEvaluation [Fintype (SimpleClass C)] [HasBiproduct (colour F)]
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L e) (d : Set (Fin m)) [DecidablePred (· ∈ d)] :
    linkInvariant k θ F w (e '' d) =
      endScalar k ((slicedTangleEquiv T).colourEvaluation θ (fun s : SimpleClass D => s.out)
          fun i s => if a.symm i ∈ d then ribbonScalarDim k θ s.out else imageKirbyColour k F s) /
        (kirbyDim k C ^ ((dᶜ.ncard : ℤ) - d.ncard) *
          (premodularDim k θ * transparentDim k θ F) ^ d.ncard) := by
  rw [linkInvariant, kirbyEvaluation_eq_colourEvaluation hD hG hT hw d,
    Set.ncard_image_of_injective d hw.bijective.injective, ← Set.image_compl_eq hw.bijective,
    Set.ncard_image_of_injective dᶜ hw.bijective.injective]

variable (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) in
include hF in
/-- **The dichromatic invariant is read from every diagram.**  Let the dotted framed link `(L, d)`
present the closed oriented 4-manifold `(W, o)`, and let `T` be a diagram of `L`, its components
directed in any way.  The dichromatic invariant of `(W, o)` is the value of `T` with the Kirby
colour of `D` on the dotted components and the image of the Kirby colour of `C` on the others,
divided by the factors of the definition. -/
theorem isInvariant_iff_colourEvaluation
    (hθ : ∀ Y : D, Simple Y → TensorCat.mugerCenter D Y → θ.hom.app Y = 𝟙 Y)
    [F.Additive] [F.Linear k]
    {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] {o : Manifold.Orientation (𝓡 4) W} {d : Set (Fin m)}
    [DecidablePred (· ∈ d)] (hP : Kirby.IsDottedPresentation L d W o) (z : k) :
    IsInvariant k θ F W o z ↔
      z = endScalar k ((slicedTangleEquiv T).colourEvaluation θ (fun s : SimpleClass D => s.out)
          fun i s => if a.symm i ∈ d then ribbonScalarDim k θ s.out else imageKirbyColour k F s) /
        (kirbyDim k C ^ ((dᶜ.ncard : ℤ) - d.ncard) *
          (premodularDim k θ * transparentDim k θ F) ^ d.ncard) := by
  classical
  have := hD.1
  obtain ⟨hc, hp, ht, h⟩ := existsUnique_isInvariant_proved θ hD hθ F hF
  obtain ⟨⟨z₀, hz₀, hu⟩, -⟩ := h W o
  obtain ⟨n, w, e, hw⟩ := HandleCalculus.exists_isFramedClosure L
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : HasBiproduct (colour F) := by
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    have := Abelian.hasFiniteBiproducts (C := D)
    infer_instance
  have key : IsInvariant k θ F W o (linkInvariant k θ F w (e '' d)) :=
    ⟨inferInstance, inferInstance, inferInstance, ⟨hD, hF⟩,
      fun Y hY => hom_app_eq_id_of_mugerCenter k θ hθ Y hY,
      fun X _ => isSimpleObject_of_isFusion k X, fun X _ => isSimpleObject_of_isFusion k X,
      hc, hp, ht, ModelWithCorners.Boundaryless.boundary_eq_empty, n, w, m, L, e, d, hw, hP,
      inferInstance, inferInstance, this, rfl⟩
  rw [linkInvariant_eq_colourEvaluation hD hG hT hw d] at key
  exact ⟨fun h => (hu z h).trans (hu _ key).symm, fun h => h ▸ key⟩

end Dichromatic

end
