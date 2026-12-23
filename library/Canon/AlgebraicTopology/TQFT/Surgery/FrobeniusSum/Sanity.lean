/-
Tests for the functor of a Frobenius algebra on closed oriented one-manifolds.
-/
import Canon.AlgebraicTopology.TQFT.Surgery.FrobeniusSum
import Canon.AlgebraicTopology.TQFT.Surgery.Frobenius
import Canon.Bordism.Empty
import Canon.Bordism.Witnesses.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tests for `FrobeniusTQFT.functor`

* The spaces `F(M)`: evaluation at a labelling is a bijection with `A^{⊗k}`; the values at two
  labellings differ by the source's action; `F(M)` has dimension `(dim A)^k`.
* The maps `F(d)`: the source's formula `(F(d)(a))(d ∘ φ) = a(φ)`; they depend on the map of
  components only.
* The maps `Φ_{M,N}`: the source's formula, which determines them; they are isomorphisms,
  natural for orientation-preserving diffeomorphisms, and symmetric.
* The empty manifold goes to the ground field and the circle to `A`.  On two circles
  `Φ(a ⊗ b)` is `x ⊗ y` at the labelling that numbers the first circle first and `y ⊗ x` at the
  other one; for the real algebra `ℂ` the two differ, so the map that puts `a(φ) ⊗ b(ψ)` at the
  other labelling is not `Φ`, `Φ` is not zero, and a family with the same value `1 ⊗ i` at
  both labellings is not in `F(S¹ ⊔ S¹)`.
* The library's earlier declarations: at a fixed number `k` of labels the space is
  `FrobeniusTQFT.space`, the map of a diffeomorphism is `FrobeniusTQFT.map`, and `Φ` is the
  element that `FrobeniusTQFT.ofLabeling` makes from the juxtaposed values at `φ` and `ψ`, for
  every choice of the labellings `φ` and `ψ`.
-/

noncomputable section

namespace FrobeniusTQFT.FunctorSanity

universe u

open TensorProduct PiTensorProduct CategoryTheory
open scoped Manifold ContDiff

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A]
variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-! ### The spaces `F(X)` -/

/-- If `X` has no labelling, that is, infinitely many components, `F(X)` is zero. -/
theorem subsingleton_family (h : IsEmpty (Labelling X)) : Subsingleton (family K A X) :=
  ⟨fun _ _ => Subtype.ext (funext fun p => (h.false p).elim)⟩

/-- Evaluation at a labelling identifies `F(X)` with `A^{⊗k}`: an element is determined by its
value at a single labelling, and every value occurs. -/
def evalEquiv (p : Labelling X) : family K A X ≃ₗ[K] ⨂[K]^p.1 A where
  toFun a := a.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := generate K A p
  left_inv _ := family_ext p (generate_apply_self p _)
  right_inv x := generate_apply_self p x

/-- The source's action on `A^{⊗k}`: a permutation `τ` moves the factor in slot `i` to slot
`τ(i)`; so the value at `φ'` of a family is the value at `φ` with the factor in slot `i` moved
to the slot `φ'⁻¹ (φ i)`. -/
theorem family_apply_tprod {k : ℕ} (a : family K A X) (φ φ' : Fin k ≃ ConnectedComponents X)
    (f : Fin k → A) (h : a.1 ⟨k, φ⟩ = tprod K f) :
    a.1 ⟨k, φ'⟩ = tprod K fun i => f (φ.symm (φ' i)) := by
  rw [a.2 ⟨k, φ⟩ ⟨k, φ'⟩, h, reindex_tprod]
  rfl

/-! ### The maps `Φ` -/

variable (K A X Y) in
/-- The defining property: `Φ(a ⊗ b)` takes the value `a(φ) ⊗ b(ψ)` at `φ ⊔ ψ`, for all
labellings `φ` and `ψ`. -/
theorem unionHom_apply (k l : ℕ) (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) (a : family K A X) (b : family K A Y) :
    (unionHom K A X Y (a ⊗ₜ[K] b)).1 ⟨k + l, labelSum φ ψ⟩ =
      TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩) :=
  (exists_forall_apply_labelSum K A X Y).choose_spec k l φ ψ a b

/-- Uniqueness: a linear map with the defining property of `Φ` is `Φ`.  When a labelling is
missing, the source space is zero. -/
theorem eq_unionHom (Φ : family K A X ⊗[K] family K A Y →ₗ[K] family K A (X ⊕ Y))
    (h : ∀ (k l : ℕ) (φ : Fin k ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y)
      (a : family K A X) (b : family K A Y),
      (Φ (a ⊗ₜ[K] b)).1 ⟨k + l, labelSum φ ψ⟩ =
        TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩)) :
    Φ = unionHom K A X Y := by
  refine TensorProduct.ext' fun a b => ?_
  by_cases hX : Nonempty (Labelling X)
  · by_cases hY : Nonempty (Labelling Y)
    · obtain ⟨k, φ⟩ := hX
      obtain ⟨l, ψ⟩ := hY
      exact family_ext ⟨k + l, labelSum φ ψ⟩
        ((h k l φ ψ a b).trans (unionHom_apply K A X Y k l φ ψ a b).symm)
    · have := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hY)
      rw [Subsingleton.elim b 0, tmul_zero, map_zero, map_zero]
  · have := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hX)
    rw [Subsingleton.elim a 0, zero_tmul, map_zero, map_zero]

/-- A labelling of a disjoint union gives labellings of the two parts. -/
theorem nonempty_labelling_of_sum (h : Nonempty (Labelling (X ⊕ Y))) :
    Nonempty (Labelling X) ∧ Nonempty (Labelling Y) := by
  obtain ⟨m, χ⟩ := h
  have hfin : Finite (ConnectedComponents (X ⊕ Y)) := Finite.of_equiv _ χ
  have hb := bijective_sumElim_connectedComponentsMap (X := X) (Y := Y)
  have h1 : Function.Injective (continuous_inl (X := X) (Y := Y)).connectedComponentsMap :=
    fun c c' hc => Sum.inl_injective (hb.1 hc)
  have h2 : Function.Injective (continuous_inr (X := X) (Y := Y)).connectedComponentsMap :=
    fun c c' hc => Sum.inr_injective (hb.1 hc)
  have hX : Finite (ConnectedComponents X) := Finite.of_injective _ h1
  have hY : Finite (ConnectedComponents Y) := Finite.of_injective _ h2
  exact ⟨⟨⟨_, (Finite.equivFin _).symm⟩⟩, ⟨⟨_, (Finite.equivFin _).symm⟩⟩⟩

/-- A tensor product with a zero space on the left is zero. -/
theorem tmul_eq_zero_of_subsingleton_left {M N : Type u} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] [Subsingleton M] (t : M ⊗[K] N) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y => rw [Subsingleton.elim x 0, zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A tensor product with a zero space on the right is zero. -/
theorem tmul_eq_zero_of_subsingleton_right {M N : Type u} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] [Subsingleton N] (t : M ⊗[K] N) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y => rw [Subsingleton.elim y 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Between spaces with labellings, `Φ` is the composite of three isomorphisms: evaluation at
labellings, juxtaposition of tensors, and generation of a family. -/
theorem unionHom_eq_trans {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) :
    unionHom K A X Y = ((TensorProduct.congr (evalEquiv ⟨k, φ⟩) (evalEquiv ⟨l, ψ⟩)).trans
      (TensorPower.mulEquiv.trans
        (evalEquiv (⟨k + l, labelSum φ ψ⟩ : Labelling (X ⊕ Y))).symm)).toLinearMap := by
  refine (eq_unionHom _ fun k' l' φ' ψ' a b => ?_).symm
  have ha : a.1 ⟨k', φ'⟩ = reindex K (fun _ => A) (φ.trans φ'.symm) (a.1 ⟨k, φ⟩) :=
    a.2 ⟨k, φ⟩ ⟨k', φ'⟩
  have hb : b.1 ⟨l', ψ'⟩ = reindex K (fun _ => A) (ψ.trans ψ'.symm) (b.1 ⟨l, ψ⟩) :=
    b.2 ⟨l, ψ⟩ ⟨l', ψ'⟩
  rw [ha, hb, mulEquiv_reindex_tmul_reindex, ← labelSum_trans_symm]
  rfl

/-- `Φ` is an isomorphism, for all spaces: between spaces with finitely many components it is a
composite of isomorphisms, and otherwise both sides are zero. -/
theorem bijective_unionHom : Function.Bijective (unionHom K A X Y) := by
  by_cases hX : Nonempty (Labelling X)
  · by_cases hY : Nonempty (Labelling Y)
    · obtain ⟨k, φ⟩ := hX
      obtain ⟨l, ψ⟩ := hY
      rw [unionHom_eq_trans φ ψ]
      exact LinearEquiv.bijective _
    · have h1 := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hY)
      have h2 := subsingleton_family (K := K) (A := A) (X := X ⊕ Y)
        (not_nonempty_iff.1 fun h => hY (nonempty_labelling_of_sum h).2)
      exact ⟨fun s t _ => (tmul_eq_zero_of_subsingleton_right s).trans
        (tmul_eq_zero_of_subsingleton_right t).symm, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
  · have h1 := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hX)
    have h2 := subsingleton_family (K := K) (A := A) (X := X ⊕ Y)
      (not_nonempty_iff.1 fun h => hX (nonempty_labelling_of_sum h).1)
    exact ⟨fun s t _ => (tmul_eq_zero_of_subsingleton_left s).trans
      (tmul_eq_zero_of_subsingleton_left t).symm, fun c => ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### The maps `F(d)` and naturality -/

/-- Transporting labellings along homeomorphisms commutes with their sum. -/
theorem labelSum_trans_componentsEquiv_symm {k l : ℕ} (d : X ≃ₜ X') (e : Y ≃ₜ Y')
    (φ : Fin k ≃ ConnectedComponents X') (ψ : Fin l ≃ ConnectedComponents Y') :
    (labelSum φ ψ).trans (componentsEquiv (d.sumCongr e)).symm =
      labelSum (φ.trans (componentsEquiv d).symm) (ψ.trans (componentsEquiv e).symm) := by
  refine Equiv.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (φ i)
    rw [Equiv.trans_apply, labelSum_castAdd, labelSum_castAdd, Equiv.trans_apply, ← hx]
    rfl
  · obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (ψ j)
    rw [Equiv.trans_apply, labelSum_natAdd, labelSum_natAdd, Equiv.trans_apply, ← hy]
    rfl

/-- `Φ` is natural: for homeomorphisms `d : X ≅ X'` and `e : Y ≅ Y'`,
`F(d ⊔ e) (Φ_{X,Y}(a ⊗ b)) = Φ_{X',Y'}(F(d) a ⊗ F(e) b)`. -/
theorem familyMap_unionHom (d : X ≃ₜ X') (e : Y ≃ₜ Y') (a : family K A X) (b : family K A Y) :
    familyMap K A (componentsEquiv (d.sumCongr e)) (unionHom K A X Y (a ⊗ₜ[K] b)) =
      unionHom K A X' Y' (familyMap K A (componentsEquiv d) a ⊗ₜ[K]
        familyMap K A (componentsEquiv e) b) := by
  by_cases hX : Nonempty (Labelling X')
  · by_cases hY : Nonempty (Labelling Y')
    · obtain ⟨k, φ⟩ := hX
      obtain ⟨l, ψ⟩ := hY
      refine family_ext ⟨k + l, labelSum φ ψ⟩ ?_
      rw [unionHom_apply]
      change (unionHom K A X Y (a ⊗ₜ[K] b)).1
        ⟨k + l, (labelSum φ ψ).trans (componentsEquiv (d.sumCongr e)).symm⟩ = _
      rw [labelSum_trans_componentsEquiv_symm, unionHom_apply]
      rfl
    · have : Subsingleton (family K A Y) := subsingleton_family
        ⟨fun q => hY ⟨⟨q.1, q.2.trans (componentsEquiv e)⟩⟩⟩
      rw [Subsingleton.elim b 0, tmul_zero, map_zero, map_zero, map_zero, tmul_zero, map_zero]
  · have : Subsingleton (family K A X) := subsingleton_family
      ⟨fun p => hX ⟨⟨p.1, p.2.trans (componentsEquiv d)⟩⟩⟩
    rw [Subsingleton.elim a 0, zero_tmul, map_zero, map_zero, map_zero, zero_tmul, map_zero]

/-! ### The functor: the spaces `F(M)` -/

/-- A closed one-manifold has finitely many components. -/
theorem finite_connectedComponents (M : Man₁) :
    Finite (ConnectedComponents M.manifold.carrier) := by
  have : LocallyConnectedSpace M.manifold.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : DiscreteTopology (ConnectedComponents M.manifold.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  exact finite_of_compact_of_discrete

/-- The components of a closed one-manifold have a labelling by `1, …, k`, where `k` is their
number. -/
theorem nonempty_labelling (M : Man₁) :
    Nonempty (Fin (Nat.card (ConnectedComponents M.manifold.carrier)) ≃
      ConnectedComponents M.manifold.carrier) := by
  have := finite_connectedComponents M
  exact ⟨(Finite.equivFin _).symm⟩

/-- **Each family is determined by its value at any single labelling, and every value occurs**:
for a labelling `φ` of the components of `M` by `1, …, k`, evaluation at `φ` is a bijection of
`F(M)` with `A^{⊗k}`. -/
theorem bijective_functor_obj_eval (M : Man₁) {k : ℕ}
    (φ : Fin k ≃ ConnectedComponents M.manifold.carrier) :
    Function.Bijective fun a : (functor K A).1.obj M => a.1 ⟨k, φ⟩ :=
  (evalEquiv (K := K) (A := A) (⟨k, φ⟩ : Labelling M.manifold.carrier)).bijective

/-- **The source's action**: the value at `φ'` of a family in `F(M)` is its value at `φ` with
the factor in slot `i` moved to slot `σ(i)`, where `σ = φ'⁻¹ ∘ φ`; so if the value at `φ` is
`x_1 ⊗ ⋯ ⊗ x_k`, the factor in slot `j` of the value at `φ'` is `x_{σ⁻¹(j)}`. -/
theorem functor_obj_apply_tprod (M : Man₁) {k : ℕ} (a : (functor K A).1.obj M)
    (φ φ' : Fin k ≃ ConnectedComponents M.manifold.carrier) (x : Fin k → A)
    (h : a.1 ⟨k, φ⟩ = tprod K x) :
    a.1 ⟨k, φ'⟩ = tprod K fun j => x ((φ.trans φ'.symm).symm j) :=
  family_apply_tprod (show family K A M.manifold.carrier from a) φ φ' x h

/-- `F(M)` is a copy of `A^{⊗k}`, where `k` is the number of components of `M`. -/
theorem nonempty_functor_obj_linearEquiv (M : Man₁) :
    Nonempty ((functor K A).1.obj M ≃ₗ[K]
      ⨂[K]^(Nat.card (ConnectedComponents M.manifold.carrier)) A) := by
  obtain ⟨φ⟩ := nonempty_labelling M
  exact ⟨evalEquiv (K := K) (A := A) (⟨_, φ⟩ : Labelling M.manifold.carrier)⟩

/-- **The values are finite-dimensional** when the algebra is, as a Frobenius algebra is: the
functor takes its values in the finite-dimensional vector spaces of the source. -/
theorem finite_functor_obj [Module.Finite K A] (M : Man₁) :
    Module.Finite K ((functor K A).1.obj M) := by
  obtain ⟨e⟩ := nonempty_functor_obj_linearEquiv (K := K) (A := A) M
  exact Module.Finite.equiv e.symm

/-! ### The functor: the maps `F(d)` -/

/-- **The source's formula for `F(d)`**: for an orientation-preserving diffeomorphism
`d : M → M'`, a labelling `φ` of `M` and the labelling `d ∘ φ` of `M'`, which sends a label to
the image under `d` of its component, `(F(d)(a))(d ∘ φ) = a(φ)`. -/
theorem functor_map_apply {M M' : Man₁} (d : M ⟶ M') (a : (functor K A).1.obj M) {k : ℕ}
    (φ : Fin k ≃ ConnectedComponents M.manifold.carrier)
    (ψ : Fin k ≃ ConnectedComponents M'.manifold.carrier)
    (h : ∀ i, ψ i = (Man₁.diffeomorph d).continuous.connectedComponentsMap (φ i)) :
    (((functor K A).1.map d).hom a).1 ⟨k, ψ⟩ = a.1 ⟨k, φ⟩ := by
  change a.1 ⟨k, ψ.trans (componentsEquiv (Man₁.diffeomorph d).toHomeomorph).symm⟩ =
    a.1 ⟨k, φ⟩
  have he : ψ.trans (componentsEquiv (Man₁.diffeomorph d).toHomeomorph).symm = φ :=
    Equiv.ext fun i => by
      rw [Equiv.trans_apply, Equiv.symm_apply_eq, h i]
      rfl
  rw [he]

/-- `F(d)` depends on the map of components only: two diffeomorphisms that send every
component to the same component, as isotopic ones do, have the same image. -/
theorem functor_map_eq_of_connectedComponentsMap_eq {M M' : Man₁} (d d' : M ⟶ M')
    (h : (Man₁.diffeomorph d).continuous.connectedComponentsMap =
      (Man₁.diffeomorph d').continuous.connectedComponentsMap) :
    (functor K A).1.map d = (functor K A).1.map d' := by
  have he : componentsEquiv (Man₁.diffeomorph d).toHomeomorph =
      componentsEquiv (Man₁.diffeomorph d').toHomeomorph :=
    Equiv.ext fun c => congrFun h c
  refine ModuleCat.hom_ext ?_
  change familyMap K A (componentsEquiv (Man₁.diffeomorph d).toHomeomorph) =
    familyMap K A (componentsEquiv (Man₁.diffeomorph d').toHomeomorph)
  rw [he]

/-! ### The functor: the maps `Φ` -/

/-- **The source's formula for `Φ_{M,N}`**: `Φ(a ⊗ b)` takes the value `a(φ) ⊗ b(ψ)` at the
labelling `φ ⊔ ψ`. -/
theorem functor_snd_apply (M N : Man₁) {k l : ℕ}
    (φ : Fin k ≃ ConnectedComponents M.manifold.carrier)
    (ψ : Fin l ≃ ConnectedComponents N.manifold.carrier) (a : (functor K A).1.obj M)
    (b : (functor K A).1.obj N) :
    ((functor K A).2 M N (a ⊗ₜ[K] b)).1 ⟨k + l, labelSum φ ψ⟩ =
      TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩) :=
  unionHom_apply K A _ _ k l φ ψ a b

/-- **The choice is harmless**: a linear map with the values of `Φ_{M,N}` at the labellings
`φ ⊔ ψ` is `Φ_{M,N}`. -/
theorem eq_functor_snd (M N : Man₁)
    (Φ : (functor K A).1.obj M ⊗[K] (functor K A).1.obj N →ₗ[K]
      (functor K A).1.obj (Man₁.of (M.manifold.sum N.manifold)))
    (h : ∀ (k l : ℕ) (φ : Fin k ≃ ConnectedComponents M.manifold.carrier)
      (ψ : Fin l ≃ ConnectedComponents N.manifold.carrier) (a : (functor K A).1.obj M)
      (b : (functor K A).1.obj N),
      (Φ (a ⊗ₜ[K] b)).1 ⟨k + l, labelSum φ ψ⟩ =
        TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩)) :
    Φ = (functor K A).2 M N :=
  eq_unionHom (X := M.manifold.carrier) (Y := N.manifold.carrier) Φ h

/-- **`Φ_{M,N}` is an isomorphism.** -/
theorem bijective_functor_snd (M N : Man₁) : Function.Bijective ((functor K A).2 M N) :=
  bijective_unionHom (X := M.manifold.carrier) (Y := N.manifold.carrier)

/-- The disjoint union of two orientation-preserving diffeomorphisms, a morphism of `Man₁`
between the disjoint unions. -/
def sumHom {M M' N N' : Man₁} (d : M ⟶ M') (e : N ⟶ N') :
    Man₁.of (M.manifold.sum N.manifold) ⟶ Man₁.of (M'.manifold.sum N'.manifold) :=
  Man₁.homMk
    (BordismB.ClosedOrientedManifold.sumCongr (Man₁.diffeomorph d) (Man₁.diffeomorph e))
    (BordismB.ClosedOrientedManifold.preserves_sumCongr (Man₁.preserves_diffeomorph d)
      (Man₁.preserves_diffeomorph e))

/-- **`Φ` is natural in `M` and `N`**: for orientation-preserving diffeomorphisms `d : M → M'`
and `e : N → N'`, `F(d ⊔ e) (Φ_{M,N}(a ⊗ b)) = Φ_{M',N'}(F(d) a ⊗ F(e) b)`. -/
theorem functor_snd_natural {M M' N N' : Man₁} (d : M ⟶ M') (e : N ⟶ N')
    (a : (functor K A).1.obj M) (b : (functor K A).1.obj N) :
    ((functor K A).1.map (sumHom d e)).hom ((functor K A).2 M N (a ⊗ₜ[K] b)) =
      (functor K A).2 M' N'
        (((functor K A).1.map d).hom a ⊗ₜ[K] ((functor K A).1.map e).hom b) :=
  familyMap_unionHom (Man₁.diffeomorph d).toHomeomorph (Man₁.diffeomorph e).toHomeomorph a b

/-! ### Symmetry -/

/-- Juxtaposing two tensors in the other order rotates the slots. -/
theorem reindex_mulEquiv_tmul {k l : ℕ} (x : ⨂[K]^k A) (y : ⨂[K]^l A) :
    reindex K (fun _ => A)
        (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin k) (Fin l)).trans finSumFinEquiv))
        (TensorPower.mulEquiv (x ⊗ₜ[K] y)) = TensorPower.mulEquiv (y ⊗ₜ[K] x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      rw [smul_tmul_smul, smul_tmul_smul, map_smul, map_smul, map_smul,
        mulEquiv_tprod_tmul_tprod, mulEquiv_tprod_tmul_tprod, reindex_tprod, mul_comm]
      congr 2
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, tmul_add, add_tmul, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, tmul_add, add_tmul, h₁, h₂]

/-- The sum `ψ ⊔ φ`, read through the exchange of the two parts, differs from `φ ⊔ ψ` by the
rotation of the labels. -/
theorem labelSum_trans_labelSum_symm {k l : ℕ} (s : X ⊕ Y ≃ₜ Y ⊕ X) (hs : ∀ z, s z = z.swap)
    (φ : Fin k ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y) :
    (labelSum φ ψ).trans ((labelSum ψ φ).trans (componentsEquiv s).symm).symm =
      finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin k) (Fin l)).trans finSumFinEquiv) := by
  refine Equiv.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (φ i)
    rw [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_eq,
      labelSum_castAdd, ← hx]
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply,
      Sum.swap_inl, finSumFinEquiv_apply_right, labelSum_natAdd, ← hx]
    exact congrArg ConnectedComponents.mk (hs (Sum.inl x))
  · obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (ψ j)
    rw [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_eq,
      labelSum_natAdd, ← hy]
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply,
      Sum.swap_inr, finSumFinEquiv_apply_left, labelSum_castAdd, ← hy]
    exact congrArg ConnectedComponents.mk (hs (Sum.inr y))

/-- `Φ` is symmetric: the exchange of the two parts takes `Φ_{X,Y}(a ⊗ b)` to
`Φ_{Y,X}(b ⊗ a)`. -/
theorem familyMap_unionHom_swap (s : X ⊕ Y ≃ₜ Y ⊕ X) (hs : ∀ z, s z = z.swap)
    (a : family K A X) (b : family K A Y) :
    familyMap K A (componentsEquiv s) (unionHom K A X Y (a ⊗ₜ[K] b)) =
      unionHom K A Y X (b ⊗ₜ[K] a) := by
  by_cases hX : Nonempty (Labelling X)
  · by_cases hY : Nonempty (Labelling Y)
    · obtain ⟨k, φ⟩ := hX
      obtain ⟨l, ψ⟩ := hY
      refine family_ext ⟨l + k, labelSum ψ φ⟩ ?_
      rw [unionHom_apply]
      change (unionHom K A X Y (a ⊗ₜ[K] b)).1
        ⟨l + k, (labelSum ψ φ).trans (componentsEquiv s).symm⟩ = _
      rw [(unionHom K A X Y (a ⊗ₜ[K] b)).2 ⟨k + l, labelSum φ ψ⟩
        ⟨l + k, (labelSum ψ φ).trans (componentsEquiv s).symm⟩, unionHom_apply]
      change reindex K (fun _ => A)
        ((labelSum φ ψ).trans ((labelSum ψ φ).trans (componentsEquiv s).symm).symm) _ = _
      rw [labelSum_trans_labelSum_symm s hs, reindex_mulEquiv_tmul]
    · have := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hY)
      rw [Subsingleton.elim b 0, tmul_zero, map_zero, map_zero, zero_tmul, map_zero]
  · have := subsingleton_family (K := K) (A := A) (not_nonempty_iff.1 hX)
    rw [Subsingleton.elim a 0, zero_tmul, map_zero, map_zero, tmul_zero, map_zero]

/-- The exchange of the two summands of a disjoint union, a morphism of `Man₁`. -/
def swapHom (M N : Man₁) :
    Man₁.of (M.manifold.sum N.manifold) ⟶ Man₁.of (N.manifold.sum M.manifold) :=
  Man₁.homMk (BordismB.ClosedOrientedManifold.sumComm M.manifold N.manifold)
    (BordismB.ClosedOrientedManifold.preserves_sumComm M.manifold N.manifold)

/-- **The maps `Φ` are symmetric**: the functor takes the exchange `M ⊔ N → N ⊔ M` to the map
sending `Φ_{M,N}(a ⊗ b)` to `Φ_{N,M}(b ⊗ a)`, as the symmetry of a symmetric monoidal functor
requires. -/
theorem functor_snd_symm (M N : Man₁) (a : (functor K A).1.obj M) (b : (functor K A).1.obj N) :
    ((functor K A).1.map (swapHom M N)).hom ((functor K A).2 M N (a ⊗ₜ[K] b)) =
      (functor K A).2 N M (b ⊗ₜ[K] a) :=
  familyMap_unionHom_swap (Man₁.diffeomorph (swapHom M N)).toHomeomorph (fun _ => rfl) a b

/-! ### Dimensions, the empty manifold and the circle -/

/-- The dimension of a tensor power. -/
theorem finrank_tensorPower [Module.Finite K A] (k : ℕ) :
    Module.finrank K (⨂[K]^k A) = Module.finrank K A ^ k := by
  rw [Module.finrank_eq_card_basis
    (_root_.Basis.piTensorProduct fun _ : Fin k => Module.finBasis K A)]
  simp

/-- **The dimension of `F(M)`** is `(dim A)^k`, where `k` is the number of components of
`M`. -/
theorem finrank_functor_obj [Module.Finite K A] (M : Man₁) :
    Module.finrank K ((functor K A).1.obj M) =
      Module.finrank K A ^ Nat.card (ConnectedComponents M.manifold.carrier) := by
  obtain ⟨e⟩ := nonempty_functor_obj_linearEquiv (K := K) (A := A) M
  rw [e.finrank_eq, finrank_tensorPower]

/-- The labelling of the components of an empty space by no labels. -/
def emptyLabelling (X : Type) [TopologicalSpace X] [IsEmpty X] :
    Fin 0 ≃ ConnectedComponents X :=
  have : IsEmpty (ConnectedComponents X) := ConnectedComponents.isEmpty_iff_isEmpty.2 ‹_›
  Equiv.equivOfIsEmpty _ _

/-- The labelling of the one component of a connected space. -/
def connectedLabelling (X : Type) [TopologicalSpace X] [ConnectedSpace X] :
    Fin 1 ≃ ConnectedComponents X :=
  have : Unique (ConnectedComponents X) := (nonempty_unique _).some
  Equiv.ofUnique _ _

/-- **The empty manifold goes to the ground field.** -/
theorem nonempty_functor_obj_empty :
    Nonempty ((functor K A).1.obj (Man₁.of (BordismB.ClosedOrientedManifold.empty 1)) ≃ₗ[K] K) :=
  ⟨(evalEquiv (K := K) (A := A) (⟨0, emptyLabelling _⟩ :
    Labelling (BordismB.ClosedOrientedManifold.empty 1).carrier)).trans
      (PiTensorProduct.isEmptyEquiv (Fin 0))⟩

instance : ConnectedSpace (Man₁.of (BordismB.unitSphere 1)).manifold.carrier :=
  BordismB.connectedSpace_unitSphere 0

/-- **The circle goes to the algebra `A`.** -/
theorem nonempty_functor_obj_circle :
    Nonempty ((functor K A).1.obj (Man₁.of (BordismB.unitSphere 1)) ≃ₗ[K] A) :=
  ⟨(evalEquiv (K := K) (A := A) (⟨1, connectedLabelling _⟩ :
    Labelling (Man₁.of (BordismB.unitSphere 1)).manifold.carrier)).trans
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1))⟩

/-- For the real algebra `ℂ`, the spaces of the empty manifold and of the circle are not
isomorphic: their dimensions are `1` and `2`. -/
theorem isEmpty_functor_obj_empty_linearEquiv_circle :
    IsEmpty ((functor ℝ ℂ).1.obj (Man₁.of (BordismB.ClosedOrientedManifold.empty 1)) ≃ₗ[ℝ]
      (functor ℝ ℂ).1.obj (Man₁.of (BordismB.unitSphere 1))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e₀⟩ := nonempty_functor_obj_empty (K := ℝ) (A := ℂ)
  obtain ⟨e₁⟩ := nonempty_functor_obj_circle (K := ℝ) (A := ℂ)
  have h := ((e₀.symm.trans e).trans e₁).finrank_eq
  rw [Module.finrank_self, Complex.finrank_real_complex] at h
  exact absurd h (by decide)

/-! ### Two circles -/

/-- A labelling and its composite with a permutation `τ` of the labels differ by `τ`. -/
theorem trans_perm_trans_symm_symm_apply {n : ℕ} {C : Type*} (χ : Fin n ≃ C)
    (τ : Equiv.Perm (Fin n)) (j : Fin n) : (χ.trans (τ.trans χ).symm).symm j = τ j := by
  simp

/-- **Two connected manifolds**: if `a` is `x` and `b` is `y` at the labellings of `M` and of
`N`, then `Φ(a ⊗ b)` is `x ⊗ y` at the labelling of `M ⊔ N` that numbers the component of `M`
first, and `y ⊗ x` at the labelling that numbers the component of `N` first. -/
theorem functor_snd_apply_tprod (M N : Man₁)
    (φ : Fin 1 ≃ ConnectedComponents M.manifold.carrier)
    (ψ : Fin 1 ≃ ConnectedComponents N.manifold.carrier)
    (a : (functor K A).1.obj M) (b : (functor K A).1.obj N) (x y : A)
    (ha : a.1 ⟨1, φ⟩ = tprod K fun _ => x) (hb : b.1 ⟨1, ψ⟩ = tprod K fun _ => y) :
    ((functor K A).2 M N (a ⊗ₜ[K] b)).1 ⟨1 + 1, labelSum φ ψ⟩ = tprod K ![x, y] ∧
      ((functor K A).2 M N (a ⊗ₜ[K] b)).1 ⟨1 + 1, (Equiv.swap 0 1).trans (labelSum φ ψ)⟩ =
        tprod K ![y, x] := by
  have h1 : ((functor K A).2 M N (a ⊗ₜ[K] b)).1 ⟨1 + 1, labelSum φ ψ⟩ = tprod K ![x, y] := by
    rw [functor_snd_apply, ha, hb, mulEquiv_tprod_tmul_tprod]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨h1, ?_⟩
  rw [functor_obj_apply_tprod _ _ (labelSum φ ψ) _ _ h1]
  congr 1
  funext i
  refine (congrArg ![x, y]
    (trans_perm_trans_symm_symm_apply (labelSum φ ψ) (Equiv.swap 0 1) i)).trans ?_
  fin_cases i <;> rfl

/-- The linear form `u ⊗ v ↦ Re u · Im v` on `ℂ ⊗ ℂ`, the tensor square over `ℝ`. -/
def reTmulIm : ⨂[ℝ]^(1 + 1) ℂ →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℝ (Fin (1 + 1)) ℝ).compLinearMap
    ![Complex.reLm, Complex.imLm])

/-- The form `Re ⊗ Im` on a pure tensor. -/
theorem reTmulIm_tprod (u v : ℂ) : reTmulIm (tprod ℝ ![u, v]) = u.re * v.im := by
  simp [reTmulIm, Fin.prod_univ_two]

/-- In `ℂ ⊗ ℂ` over `ℝ`, the tensors `1 ⊗ i` and `i ⊗ 1` differ. -/
theorem tprod_one_I_ne : tprod ℝ ![(1 : ℂ), Complex.I] ≠ tprod ℝ ![Complex.I, (1 : ℂ)] := by
  intro h
  have h' := congrArg reTmulIm h
  rw [reTmulIm_tprod, reTmulIm_tprod] at h'
  simp at h'

/-- **Two circles, for the real algebra `ℂ`**: there are elements `a` and `b` of `F(S¹)` such
that `Φ(a ⊗ b)` is `1 ⊗ i` at the labelling numbering the first circle first and `i ⊗ 1` at the
other one; the two values differ. -/
theorem exists_functor_snd_circle_apply :
    ∃ (φ : Fin 1 ≃ ConnectedComponents (Man₁.of (BordismB.unitSphere 1)).manifold.carrier)
      (a b : (functor ℝ ℂ).1.obj (Man₁.of (BordismB.unitSphere 1))),
      ((functor ℝ ℂ).2 _ _ (a ⊗ₜ[ℝ] b)).1 ⟨1 + 1, labelSum φ φ⟩ = tprod ℝ ![1, Complex.I] ∧
      ((functor ℝ ℂ).2 _ _ (a ⊗ₜ[ℝ] b)).1 ⟨1 + 1, (Equiv.swap 0 1).trans (labelSum φ φ)⟩ =
        tprod ℝ ![Complex.I, 1] ∧
      tprod ℝ ![(1 : ℂ), Complex.I] ≠ tprod ℝ ![Complex.I, (1 : ℂ)] := by
  have h := functor_snd_apply_tprod (K := ℝ) (A := ℂ) (Man₁.of (BordismB.unitSphere 1))
    (Man₁.of (BordismB.unitSphere 1)) (connectedLabelling _) (connectedLabelling _)
    (generate ℝ ℂ ⟨1, connectedLabelling _⟩ (tprod ℝ fun _ => 1))
    (generate ℝ ℂ ⟨1, connectedLabelling _⟩ (tprod ℝ fun _ => Complex.I)) 1 Complex.I
    (generate_apply_self (⟨1, connectedLabelling _⟩ :
      Labelling (Man₁.of (BordismB.unitSphere 1)).manifold.carrier) _)
    (generate_apply_self (⟨1, connectedLabelling _⟩ :
      Labelling (Man₁.of (BordismB.unitSphere 1)).manifold.carrier) _)
  exact ⟨_, _, _, h.1, h.2, tprod_one_I_ne⟩

/-- For the real algebra `ℂ` and two circles, `Φ` is not zero. -/
theorem functor_snd_circle_ne_zero :
    (functor ℝ ℂ).2 (Man₁.of (BordismB.unitSphere 1)) (Man₁.of (BordismB.unitSphere 1)) ≠ 0 := by
  intro h
  obtain ⟨φ, a, b, h1, -, -⟩ := exists_functor_snd_circle_apply
  rw [h] at h1
  have h2 := congrArg reTmulIm h1
  rw [reTmulIm_tprod] at h2
  change reTmulIm 0 = _ at h2
  simp at h2

/-- **A family that is not in `F(S¹ ⊔ S¹)`**: no element has the value `1 ⊗ i` at both
labellings of the two circles, for the real algebra `ℂ`. -/
theorem not_exists_functor_obj_apply_eq
    (φ : Fin 1 ≃ ConnectedComponents (Man₁.of (BordismB.unitSphere 1)).manifold.carrier) :
    ¬ ∃ c : (functor ℝ ℂ).1.obj (Man₁.of ((Man₁.of (BordismB.unitSphere 1)).manifold.sum
        (Man₁.of (BordismB.unitSphere 1)).manifold)),
      c.1 ⟨1 + 1, labelSum φ φ⟩ = tprod ℝ ![1, Complex.I] ∧
        c.1 ⟨1 + 1, (Equiv.swap 0 1).trans (labelSum φ φ)⟩ = tprod ℝ ![1, Complex.I] := by
  rintro ⟨c, h1, h2⟩
  rw [functor_obj_apply_tprod _ c (labelSum φ φ) _ _ h1] at h2
  refine tprod_one_I_ne (Eq.trans h2.symm ?_)
  congr 1
  funext i
  refine (congrArg ![(1 : ℂ), Complex.I]
    (trans_perm_trans_symm_symm_apply (labelSum φ φ) (Equiv.swap 0 1) i)).trans ?_
  fin_cases i <;> rfl

/-- **The map that puts `a(φ) ⊗ b(ψ)` at the other labelling is not `Φ`**: for the real
algebra `ℂ` and two circles, the formula of `Φ` fails at the labelling that numbers the second
circle first. -/
theorem exists_functor_snd_circle_apply_swap_ne :
    ∃ (φ : Fin 1 ≃ ConnectedComponents (Man₁.of (BordismB.unitSphere 1)).manifold.carrier)
      (a b : (functor ℝ ℂ).1.obj (Man₁.of (BordismB.unitSphere 1))),
      ((functor ℝ ℂ).2 _ _ (a ⊗ₜ[ℝ] b)).1 ⟨1 + 1, (Equiv.swap 0 1).trans (labelSum φ φ)⟩ ≠
        TensorPower.mulEquiv (a.1 ⟨1, φ⟩ ⊗ₜ[ℝ] b.1 ⟨1, φ⟩) := by
  obtain ⟨φ, a, b, h1, h2, hne⟩ := exists_functor_snd_circle_apply
  refine ⟨φ, a, b, ?_⟩
  rw [← functor_snd_apply, h1, h2]
  exact hne.symm

/-! ### The library's earlier declarations -/

/-- The values of a family at the labellings with `k` labels: an element of the library's
space `FrobeniusTQFT.space`, which keeps the number of labels fixed. -/
def restrict (k : ℕ) : family K A X →ₗ[K] space K A X k where
  toFun a := ⟨fun φ => a.1 ⟨k, φ⟩, fun φ φ' => a.2 ⟨k, φ⟩ ⟨k, φ'⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the library's space is determined by its value at one labelling. -/
theorem space_ext {k : ℕ} (φ : Fin k ≃ ConnectedComponents X) {c c' : space K A X k}
    (h : c.1 φ = c'.1 φ) : c = c' :=
  Subtype.ext (funext fun χ => by rw [c.2 φ χ, c'.2 φ χ, h])

/-- The sum of labellings is the library's `ComponentLabeling.sum`. -/
theorem labelSum_eq_sum {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) :
    labelSum φ ψ = ComponentLabeling.sum φ ψ := by
  refine Equiv.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [labelSum_castAdd]
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (φ i)
    simp only [ComponentLabeling.sum, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, ← hx]
    rfl
  · rw [labelSum_natAdd]
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (ψ j)
    simp only [ComponentLabeling.sum, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, ← hy]
    rfl

/-- The bijection of components of a homeomorphism is the library's
`Homeomorph.connectedComponentsCongr`. -/
theorem componentsEquiv_eq_connectedComponentsCongr (d : X ≃ₜ X') :
    componentsEquiv d = d.connectedComponentsCongr :=
  Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- **The library's space**: for a manifold `M` with `k` components, the values of the
elements of `F(M)` at the labellings with `k` labels make up the library's space
`FrobeniusTQFT.space`. -/
theorem bijective_restrict_functor_obj (M : Man₁) {k : ℕ}
    (φ : Fin k ≃ ConnectedComponents M.manifold.carrier) :
    Function.Bijective fun a : (functor K A).1.obj M =>
      restrict (K := K) (A := A) (X := M.manifold.carrier) k a := by
  refine ⟨fun a b h => family_ext (⟨k, φ⟩ : Labelling M.manifold.carrier)
    (congrArg (fun c : space K A M.manifold.carrier k => c.1 φ) h), fun c => ?_⟩
  refine ⟨generate K A (⟨k, φ⟩ : Labelling M.manifold.carrier) (c.1 φ), space_ext φ ?_⟩
  exact generate_apply_self (⟨k, φ⟩ : Labelling M.manifold.carrier) (c.1 φ)

/-- **The library's map of a homeomorphism**: at the labellings with `k` labels, `F(d)` is the
library's `FrobeniusTQFT.map`. -/
theorem restrict_functor_map {M M' : Man₁} (d : M ⟶ M') (k : ℕ) (a : (functor K A).1.obj M) :
    restrict (X := M'.manifold.carrier) k (((functor K A).1.map d).hom a) =
      map K A (Man₁.diffeomorph d).toHomeomorph (restrict (X := M.manifold.carrier) k a) := by
  refine Subtype.ext (funext fun ψ => ?_)
  change a.1 ⟨k, ψ.trans (componentsEquiv (Man₁.diffeomorph d).toHomeomorph).symm⟩ =
    a.1 ⟨k, ψ.trans (Man₁.diffeomorph d).toHomeomorph.connectedComponentsCongr.symm⟩
  rw [componentsEquiv_eq_connectedComponentsCongr]

/-- **The library's `ofLabeling`**: read at the labellings with `k + l` labels, `Φ_{M,N}(a ⊗ b)`
is the element that `ofLabeling` makes at `φ.sum ψ` from the juxtaposition of the values of `a`
at `φ` and of `b` at `ψ`, whatever the labellings `φ` and `ψ` with `k` and `l` labels are. -/
theorem restrict_functor_snd (M N : Man₁) {k l : ℕ}
    (φ : Fin k ≃ ConnectedComponents M.manifold.carrier)
    (ψ : Fin l ≃ ConnectedComponents N.manifold.carrier) (a : (functor K A).1.obj M)
    (b : (functor K A).1.obj N) :
    restrict (X := M.manifold.carrier ⊕ N.manifold.carrier) (k + l)
        ((functor K A).2 M N (a ⊗ₜ[K] b)) =
      ofLabeling K A (ComponentLabeling.sum φ ψ) (TensorPower.mulEquiv (n := k) (m := l)
        ((restrict (X := M.manifold.carrier) k a).1 φ ⊗ₜ[K]
          (restrict (X := N.manifold.carrier) l b).1 ψ)) := by
  refine space_ext (ComponentLabeling.sum φ ψ) ?_
  change ((functor K A).2 M N (a ⊗ₜ[K] b)).1 ⟨k + l, ComponentLabeling.sum φ ψ⟩ =
    reindex K (fun _ => A)
      ((ComponentLabeling.sum φ ψ).trans (ComponentLabeling.sum φ ψ).symm)
      (TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩))
  rw [← labelSum_eq_sum, functor_snd_apply, Equiv.self_trans_symm, reindex_refl]
  rfl

end FrobeniusTQFT.FunctorSanity

end
