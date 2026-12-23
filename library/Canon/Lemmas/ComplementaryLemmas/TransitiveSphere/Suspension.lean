import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere.Spectra
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Morphisms out of the suspension spectrum of a space of embeddings

A morphism `Σ^∞_+ L_{G,V} ⟶ X` is the same as a based `G`-map `S^V → X(V)`.
-/

open CategoryTheory Topology OrthogonalEmbeddingSpace
open scoped OnePoint

universe u

noncomputable section

namespace ComplementaryLemmas

section Product

variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The vector `w - φ φ† w` of `W` orthogonal to the image of `φ : V → W`. -/
def complementPart (p : EmbeddingProduct V W) : OrthogonalComplementBundle V W :=
  ⟨(p.1.1, p.2 - p.1.1 (ContinuousLinearMap.adjoint p.1.1 p.2)), p.1.2, fun v => by
    have h : ∀ a b, inner ℝ (p.1.1 a) (p.1.1 b) = inner ℝ a b :=
      (⟨p.1.1.toLinearMap, p.1.2⟩ : V →ₗᵢ[ℝ] W).inner_map_map
    rw [inner_sub_right, h, ContinuousLinearMap.adjoint_inner_right, sub_self]⟩

/-- `φ† (φ v + w) = v` for `w` orthogonal to the image of `φ`. -/
theorem adjoint_apply_add (p : OrthogonalComplementBundle V W) (v : V) :
    ContinuousLinearMap.adjoint p.1.1 (p.1.1 v + p.1.2) = v := by
  have h : ∀ a b, inner ℝ (p.1.1 a) (p.1.1 b) = inner ℝ a b :=
    (⟨p.1.1.toLinearMap, p.2.1⟩ : V →ₗᵢ[ℝ] W).inner_map_map
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, p.2.2, h, add_zero]

/-- The map `S^V × O(V, W) → S^W ∧ L(V, W)₊`, `(v, (φ, w)) ↦ (φ v + w) ∧ φ`. -/
def untwist (x : OnePoint V) (f : OrthogonalEmbeddingSpace V W) : OnePoint (EmbeddingProduct V W) :=
  EmbeddingProduct.act (OnePoint.map
    (fun w => (⟨ContinuousLinearMap.id ℝ V, fun _ => rfl⟩, w)) x) f

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem untwist_coe (v : V) (p : OrthogonalComplementBundle V W) :
    untwist (v : OnePoint V) (OnePoint.some p) = OnePoint.some (⟨p.1.1, p.2.1⟩, p.1.1 v + p.1.2) :=
  congrArg OnePoint.some (Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)) rfl)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem untwist_infty (f : OrthogonalEmbeddingSpace V W) : untwist (∞ : OnePoint V) f = ∞ := by
  induction f using OnePoint.rec <;> rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem untwist_infty_right (x : OnePoint V) :
    untwist x (∞ : OrthogonalEmbeddingSpace V W) = ∞ := by
  induction x using OnePoint.rec <;> rfl

theorem untwist_complementPart (p : EmbeddingProduct V W) :
    untwist (ContinuousLinearMap.adjoint p.1.1 p.2 : OnePoint V)
      (OnePoint.some (complementPart p)) = OnePoint.some p := by
  rw [untwist_coe]
  exact congrArg OnePoint.some (Prod.ext rfl (add_sub_cancel _ _))

theorem continuous_untwist : Continuous fun q : OnePoint V × OrthogonalEmbeddingSpace V W =>
    untwist q.1 q.2 := by
  have h : Continuous (OnePoint.map fun w : V =>
      ((⟨ContinuousLinearMap.id ℝ V, fun _ => rfl⟩, w) : EmbeddingProduct V V)) := by
    refine continuous_onePointMap_of_le (n := fun v : V => ‖v‖)
      (n' := fun p : EmbeddingProduct V V => ‖p.2‖) (continuous_const.prodMk continuous_id)
      continuous_snd.norm (fun _ => le_rfl) fun R => ?_
    have h : {x : V | ‖x‖ ≤ R} = Metric.closedBall 0 R := by
      ext x
      simp
    rw [h]
    exact ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
  exact (EmbeddingProduct.continuous_act V V W).comp
    ((h.comp continuous_fst).prodMk continuous_snd)

theorem isQuotientMap_untwist : IsQuotientMap fun q : OnePoint V × OrthogonalEmbeddingSpace V W =>
    untwist q.1 q.2 := by
  have : LocallyCompactSpace {φ : V →L[ℝ] W // ∀ v, ‖φ v‖ = ‖v‖} :=
    (isClosed_isometries V W).locallyCompactSpace
  refine IsClosedMap.isQuotientMap continuous_untwist.isClosedMap continuous_untwist fun y => ?_
  induction y using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe p => exact ⟨(_, _), untwist_complementPart p⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem untwist_comp {W' : Type u} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (x : OnePoint V)
    (e : OrthogonalEmbeddingSpace V W) (e' : OrthogonalEmbeddingSpace W W') :
    EmbeddingProduct.act (untwist x e) e' = untwist x (e.comp e') := by
  induction x using OnePoint.rec <;> induction e using OnePoint.rec <;>
    induction e' using OnePoint.rec
  case coe.coe.coe v p q =>
    refine congrArg OnePoint.some (Prod.ext (Subtype.ext rfl) ?_)
    exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
  all_goals rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem untwist_precomp (g : V ≃ₗᵢ[ℝ] V) (x : OnePoint V) (e : OrthogonalEmbeddingSpace V W) :
    OnePoint.map (EmbeddingProduct.precomp g) (untwist (OnePoint.map g x) e) =
      untwist x (precomp g e) := by
  induction x using OnePoint.rec <;> induction e using OnePoint.rec <;> rfl

end Product

section Lift

variable {V : LinearIsometryEquivCat.{u}} {G : Type*} [Group G]
  {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} (X : CoordinateFreeOrthogonalSpectrum.{u})
  (f : C(OnePoint V.carrier, X.X V))

/-- The map `S^W ∧ L(V, W)₊ → X(W)` of a map `f : S^V → X(V)`: it sends `(φ v + w) ∧ φ`, with
`w` orthogonal to the image of `φ`, to the image of `f(v)` under `(φ, w)`. -/
def productLift (W : LinearIsometryEquivCat.{u}) :
    OnePoint (EmbeddingProduct V.carrier W.carrier) → X.X W
  | OnePoint.some p => X.act V W (f (ContinuousLinearMap.adjoint p.1.1 p.2 : V.carrier))
      (OnePoint.some (complementPart p))
  | _ => X.base W

theorem productLift_untwist (hf : f ∞ = X.base V) (W : LinearIsometryEquivCat.{u})
    (x : OnePoint V.carrier) (e : OrthogonalEmbeddingSpace V.carrier W.carrier) :
    productLift X f W (untwist x e) = X.act V W (f x) e := by
  induction x using OnePoint.rec with
  | infty => rw [untwist_infty, hf, X.act_base]; rfl
  | coe v =>
    induction e using OnePoint.rec with
    | infty => rw [untwist_infty_right, X.act_infty]; rfl
    | coe p =>
      rw [untwist_coe]
      change X.act V W (f (ContinuousLinearMap.adjoint p.1.1 (p.1.1 v + p.1.2) : V.carrier)) _ = _
      rw [adjoint_apply_add]
      refine congrArg (fun q => X.act V W (f v) (OnePoint.some q)) (Subtype.ext (Prod.ext rfl ?_))
      change p.1.1 v + p.1.2 - p.1.1 (ContinuousLinearMap.adjoint p.1.1 (p.1.1 v + p.1.2)) = p.1.2
      rw [adjoint_apply_add, add_sub_cancel_left]

theorem continuous_productLift (hf : f ∞ = X.base V) (W : LinearIsometryEquivCat.{u}) :
    Continuous (productLift X f W) := by
  refine isQuotientMap_untwist.continuous_iff.2 ?_
  have h : productLift X f W ∘ (fun q : OnePoint V.carrier ×
      OrthogonalEmbeddingSpace V.carrier W.carrier => untwist q.1 q.2) =
        fun q => X.act V W (f q.1) q.2 :=
    funext fun q => productLift_untwist X f hf W q.1 q.2
  rw [h]
  exact (X.continuous_act V W).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)

/-- The morphism `Σ^∞_+ L_{G,V} ⟶ X` of a based `G`-map `f : S^V → X(V)`. -/
def suspensionLift (hf : f ∞ = X.base V) (hfG : ∀ g x, X.act V V (f x)
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) =
        f (OnePoint.map (ρ g) x)) :
    embeddingSuspension ρ ⟶ X where
  f W := Quot.lift (productLift X f W) fun y y' ⟨g, hg⟩ => by
    subst hg
    obtain ⟨⟨x, e⟩, rfl⟩ := isQuotientMap_untwist.surjective y
    have hx : x = OnePoint.map (ρ g) (OnePoint.map (ρ g⁻¹) x) := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some ?_
        rw [map_inv]
        exact ((ρ g).apply_symm_apply v).symm
    generalize OnePoint.map (ρ g⁻¹) x = x' at hx
    subst hx
    change productLift X f W (untwist _ _) = productLift X f W (OnePoint.map _ (untwist _ _))
    rw [untwist_precomp, productLift_untwist X f hf, productLift_untwist X f hf, ← hfG]
    exact (X.act_comp V V W (f x') _ e).trans
      (congrArg (X.act V W (f x')) (isometry_comp (show V ⟶ V from ρ g) e))
  continuous_f W := continuous_quot_lift _ (continuous_productLift X f hf W)
  f_base W := rfl
  f_act W W' x e := by
    obtain ⟨y⟩ := x
    obtain ⟨⟨x, e'⟩, rfl⟩ := isQuotientMap_untwist.surjective y
    change productLift X f W' (EmbeddingProduct.act (untwist x e') e) =
      X.act W W' (productLift X f W (untwist x e')) e
    rw [untwist_comp, productLift_untwist X f hf, productLift_untwist X f hf, X.act_comp]

theorem suspensionLift_suspensionPoint (hf : f ∞ = X.base V) (hfG : ∀ g x, X.act V V (f x)
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) =
        f (OnePoint.map (ρ g) x)) (x : OnePoint V.carrier) :
    (suspensionLift X f hf hfG).f V (suspensionPoint ρ x) = f x := by
  have h : OnePoint.map (fun w => ((⟨ContinuousLinearMap.id ℝ V.carrier, fun _ => rfl⟩, w) :
      EmbeddingProduct V.carrier V.carrier)) x =
        untwist x (OrthogonalEmbeddingSpace.id V.carrier) := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Prod.ext rfl (add_zero _).symm)
  change productLift X f V (OnePoint.map _ x) = f x
  rw [h, productLift_untwist X f hf, X.act_id]

variable {X} in
/-- A morphism `Σ^∞_+ L_{G,V} ⟶ X` is determined by its values at the points `v ∧ Id·G`. -/
theorem embeddingSuspension_hom_ext {φ ψ : embeddingSuspension ρ ⟶ X}
    (h : ∀ x, φ.f V (suspensionPoint ρ x) = ψ.f V (suspensionPoint ρ x)) : φ = ψ := by
  have hf : φ.f = ψ.f := by
    funext W y
    obtain ⟨y⟩ := y
    obtain ⟨⟨x, e⟩, rfl⟩ := isQuotientMap_untwist.surjective y
    exact (φ.f_act V W (suspensionPoint ρ x) e).trans
      ((congrArg (fun z => X.act V W z e) (h x)).trans (ψ.f_act V W (suspensionPoint ρ x) e).symm)
  cases φ
  cases ψ
  congr

end Lift

end ComplementaryLemmas
