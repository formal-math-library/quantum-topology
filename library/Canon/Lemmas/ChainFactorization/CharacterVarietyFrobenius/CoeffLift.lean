/-
Algebra maps out of an algebra of matrix coefficients.
-/
import Canon.Lemmas.Hopf.MatrixCoefficient
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# Maps out of an algebra of matrix coefficients

Let `P` be a class of finite-dimensional representations of a Hopf algebra `A` that is monoidal
and closed under stable subspaces and binary products.  A family that attaches an element
`e M v φ` of an algebra `B` to every vector and functional of every `M` in `P`, naturally in `M`,
comes from one linear map on the span of the matrix coefficients, and from an algebra map when it
is multiplicative for tensor products.

* `ChainFactorization.coeffPair_mem_graph`: the linear relations of coefficients are relations
  of every natural family.
* `ChainFactorization.exists_algHom_coeff`: the algebra map.
-/

open WithConv CategoryTheory MonoidalCategory Hopf
open scoped TensorProduct

noncomputable section

namespace ChainFactorization

universe u v w

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
  {P : ObjectProperty (FDRep k A)} {B : Type w}

/-- The product of two representations. -/
abbrev coeffProd (M N : FDRep k A) : FDRep k A where
  V := M.V × N.V
  ρ := Hopf.prodRep M.ρ N.ρ

section Linear

variable [AddCommGroup B] [Module k B]
  (e : ∀ M : FDRep k A, P M → M.V →ₗ[k] Module.Dual k M.V →ₗ[k] B)

/-- The span of the pairs of a coefficient and the value of the family at it. -/
def coeffPairs : Submodule k (WithConv (A →ₗ[k] k) × B) :=
  Submodule.span k {p | ∃ (M : FDRep k A) (hM : P M) (v : M.V) (φ : Module.Dual k M.V),
    p = (toConv (M.coeff v φ), e M hM v φ)}

variable [P.IsMonoidal]
  (hsub : ∀ M, P M → ∀ (W : Submodule k M.V) (hW : M.IsStable W), P (FDRep.sub M W hW))
  (hprod : ∀ M N, P M → P N → P (coeffProd M N))
  (hnat : ∀ M N (hM : P M) (hN : P N) (f : M ⟶ N) (v : M.V) (φ : Module.Dual k N.V),
    e N hN (f.1 v) φ = e M hM v (φ ∘ₗ f.1))

include hprod hnat in
/-- A combination of coefficients is one coefficient, of a product, for every natural family. -/
theorem exists_coeff_of_mem_coeffPairs {p : WithConv (A →ₗ[k] k) × B} (hp : p ∈ coeffPairs e) :
    ∃ (M : FDRep k A) (hM : P M) (v : M.V) (φ : Module.Dual k M.V),
      p = (toConv (M.coeff v φ), e M hM v φ) := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact hp
  | zero => exact ⟨_, P.prop_unit, 0, 0, Prod.ext
      (WithConv.ext (LinearMap.ext fun x => rfl)) (by simp)⟩
  | add p p' _ _ h h' =>
    obtain ⟨M, hM, v, φ, rfl⟩ := h
    obtain ⟨N, hN, w, ψ, rfl⟩ := h'
    have hMN := hprod M N hM hN
    let fstHom : coeffProd M N ⟶ M := ⟨LinearMap.fst k M.V N.V, Hopf.isRepHom_fst M.ρ N.ρ⟩
    let sndHom : coeffProd M N ⟶ N := ⟨LinearMap.snd k M.V N.V, Hopf.isRepHom_snd M.ρ N.ρ⟩
    refine ⟨_, hMN, ((v, w) : M.V × N.V),
      φ ∘ₗ LinearMap.fst k M.V N.V + ψ ∘ₗ LinearMap.snd k M.V N.V, Prod.ext ?_ ?_⟩
    · refine WithConv.ext (LinearMap.ext fun x => ?_)
      rfl
    · rw [Prod.snd_add, map_add]
      exact congrArg₂ (· + ·) (hnat _ _ hMN hM fstHom (v, w) φ) (hnat _ _ hMN hN sndHom (v, w) ψ)
  | smul c p _ h =>
    obtain ⟨M, hM, v, φ, rfl⟩ := h
    exact ⟨M, hM, v, c • φ, Prod.ext (WithConv.ext (LinearMap.ext fun x => rfl)) (by simp)⟩

include hsub hprod hnat in
/-- The linear relations of coefficients are relations of every natural family. -/
theorem coeffPair_mem_graph {b : B} (hp : (0, b) ∈ coeffPairs e) : b = 0 := by
  obtain ⟨M, hM, v, φ, h⟩ := exists_coeff_of_mem_coeffPairs e hprod hnat hp
  have hφ : ∀ a, φ (M.ρ a v) = 0 := fun a =>
    (LinearMap.congr_fun (congrArg WithConv.ofConv (congrArg Prod.fst h)) a).symm
  set W := LinearMap.range (M.ρ.toLinearMap.flip v) with hWdef
  have hW : M.IsStable W := by
    rintro a _ ⟨c, rfl⟩
    exact ⟨a * c, by simp⟩
  have hv : v ∈ W := ⟨1, by simp⟩
  have h0 : φ ∘ₗ W.subtype = 0 := LinearMap.ext fun ⟨x, a, hx⟩ => by
    subst hx
    exact hφ a
  rw [show b = e M hM v φ from congrArg Prod.snd h]
  exact (hnat _ _ (hsub M hM W hW) hM (FDRep.subInclusion M W hW) ⟨v, hv⟩ φ).trans
    ((congrArg _ h0).trans (map_zero _))

end Linear

variable [Ring B] [Algebra k B] [P.IsMonoidal]
  (e : ∀ M : FDRep k A, P M → M.V →ₗ[k] Module.Dual k M.V →ₗ[k] B)
  (hsub : ∀ M, P M → ∀ (W : Submodule k M.V) (hW : M.IsStable W), P (FDRep.sub M W hW))
  (hprod : ∀ M N, P M → P N → P (coeffProd M N))
  (hnat : ∀ M N (hM : P M) (hN : P N) (f : M ⟶ N) (v : M.V) (φ : Module.Dual k N.V),
    e N hN (f.1 v) φ = e M hM v (φ ∘ₗ f.1))
  (hone : e (𝟙_ (FDRep k A)) P.prop_unit (1 : k) (LinearMap.id : k →ₗ[k] k) = 1)
  (hmul : ∀ M N (hM : P M) (hN : P N) (v : M.V) (φ : Module.Dual k M.V) (w : N.V)
    (ψ : Module.Dual k N.V),
    e (M ⊗ N) (ObjectProperty.prop_tensor hM hN) (v ⊗ₜ[k] w)
      (TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ)) = e M hM v φ * e N hN w ψ)

include hsub hprod hnat hone hmul in
/-- A natural multiplicative family is the restriction of an algebra map on coefficients. -/
theorem exists_algHom_coeff : ∃ L : FDRep.coeffSubalgebra P →ₐ[k] B,
    ∀ M (hM : P M) (v : M.V) (φ : Module.Dual k M.V),
      L ⟨toConv (M.coeff v φ), FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ = e M hM v φ := by
  classical
  have hex : ∀ f : FDRep.coeffSubalgebra P, ∃ b,
      ((f : WithConv (A →ₗ[k] k)), b) ∈ coeffPairs e := by
    intro f
    have hle : FDRep.coeffSpan P ≤ (coeffPairs e).map (LinearMap.fst k _ B) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, v, φ, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨M, hM, v, φ, rfl⟩, rfl⟩
    obtain ⟨⟨f', b⟩, hb, rfl : f' = _⟩ := hle f.2
    exact ⟨b, hb⟩
  choose val hval using hex
  have huniq : ∀ (f : FDRep.coeffSubalgebra P) b,
      ((f : WithConv (A →ₗ[k] k)), b) ∈ coeffPairs e → val f = b := fun f b hb =>
    sub_eq_zero.1 (coeffPair_mem_graph e hsub hprod hnat (by
      simpa using (coeffPairs e).sub_mem (hval f) hb))
  let L : FDRep.coeffSubalgebra P →ₗ[k] B :=
    { toFun := val
      map_add' := fun f g => huniq _ _ ((coeffPairs e).add_mem (hval f) (hval g))
      map_smul' := fun c f => huniq _ _ ((coeffPairs e).smul_mem c (hval f)) }
  have hL : ∀ M (hM : P M) (v : M.V) (φ : Module.Dual k M.V),
      L ⟨toConv (M.coeff v φ), FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ = e M hM v φ :=
    fun M hM v φ => huniq _ _ (Submodule.subset_span ⟨M, hM, v, φ, rfl⟩)
  refine ⟨AlgHom.ofLinearMap L ?_ fun f g => ?_, hL⟩
  · refine huniq _ _ (Submodule.subset_span
      ⟨𝟙_ (FDRep k A), P.prop_unit, (1 : k), LinearMap.id, Prod.ext ?_ hone.symm⟩)
    exact FDRep.one_eq_toConv_coeff
  · obtain ⟨M, hM, v, φ, hf⟩ := exists_coeff_of_mem_coeffPairs e hprod hnat (hval f)
    obtain ⟨N, hN, w, ψ, hg⟩ := exists_coeff_of_mem_coeffPairs e hprod hnat (hval g)
    refine huniq _ _ (Submodule.subset_span ⟨_, ObjectProperty.prop_tensor hM hN, v ⊗ₜ[k] w,
      TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ), Prod.ext ?_ ?_⟩)
    · exact (congrArg₂ (· * ·) (congrArg Prod.fst hf) (congrArg Prod.fst hg)).trans
        (FDRep.toConv_coeff_mul_toConv_coeff M N v φ w ψ)
    · exact (congrArg₂ (· * ·) (congrArg Prod.snd hf) (congrArg Prod.snd hg)).trans
        (hmul M N hM hN v φ w ψ).symm

end ChainFactorization

end
