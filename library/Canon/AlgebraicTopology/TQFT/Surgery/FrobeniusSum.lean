/-
The functor of a Frobenius algebra on closed oriented one-manifolds.
-/
import Canon.Bordism.DiffeoCategory
import Canon.Bordism.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The functor of a Frobenius algebra on closed oriented one-manifolds

For an algebra `A` over a field `K`, the functor `F` of Juhász sends a closed oriented
one-manifold `M` with `k` components to the space `F(M)` of families `(a(φ))` of elements of
`A^{⊗k}`, indexed by the labellings `φ` of the components of `M` by `1, …, k`, which are
compatible with the permutations of the labels; a diffeomorphism `d` moves the labellings, and
the maps `Φ_{M,N} : F(M) ⊗ F(N) → F(M ⊔ N)` juxtapose the values.

## Main definitions

* `FrobeniusTQFT.family`: the space `F(M)`.
* `FrobeniusTQFT.familyMap`: the map `F(d)`.
* `FrobeniusTQFT.labelSum`: the labelling `φ ⊔ ψ` of the components of a disjoint union.
* `FrobeniusTQFT.unionHom`: the map `Φ_{M,N}`.
* `FrobeniusTQFT.Man₁`: the closed oriented one-manifolds, with the category
  `BordismB.ClosedOrientedManifold.manCategory 1` of orientation-preserving diffeomorphisms.
* `FrobeniusTQFT.functor`: the functor `F` with the maps `Φ_{M,N}`.

## Main statements

* `FrobeniusTQFT.exists_forall_apply_labelSum`: a map with the values of `Φ_{M,N}` exists.
-/

universe u

open TensorProduct PiTensorProduct CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FrobeniusTQFT

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- The juxtaposition of two pure tensors is the pure tensor of the appended families. -/
theorem mulEquiv_tprod_tmul_tprod {k l : ℕ} (f : Fin k → A) (g : Fin l → A) :
    TensorPower.mulEquiv (tprod K f ⊗ₜ[K] tprod K g) = tprod K (Fin.append f g) :=
  (TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod K f g)

/-- Juxtaposition of tensors intertwines the action of two bijections of the slots with that of
their juxtaposition. -/
theorem mulEquiv_reindex_tmul_reindex {k k' l l' : ℕ} (σ : Fin k ≃ Fin k') (τ : Fin l ≃ Fin l')
    (x : ⨂[K]^k A) (y : ⨂[K]^l A) :
    TensorPower.mulEquiv (reindex K (fun _ => A) σ x ⊗ₜ[K] reindex K (fun _ => A) τ y) =
      reindex K (fun _ => A) (finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv))
        (TensorPower.mulEquiv (x ⊗ₜ[K] y)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      rw [map_smul, map_smul, smul_tmul_smul, smul_tmul_smul, map_smul, map_smul, map_smul,
        reindex_tprod, reindex_tprod, mulEquiv_tprod_tmul_tprod, mulEquiv_tprod_tmul_tprod,
        reindex_tprod]
      congr 2
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, add_tmul, h₁, h₂]

/-- The labellings of the components of the space `X`: the pairs of a number `k` and a bijection
of `1, …, k` with the set of components of `X`.  There is one only when `X` has finitely many
components, and then `k` is their number. -/
abbrev Labelling (X : Type) [TopologicalSpace X] : Type :=
  (k : ℕ) × (Fin k ≃ ConnectedComponents X)

/-- The space `F(X)` of a space `X`: the families `(a(φ))`, indexed by the labellings `φ` of the
components of `X` by `1, …, k`, of elements `a(φ)` of `A^{⊗k}`, such that
`a(φ') = σ(φ, φ') · a(φ)` for all labellings `φ`, `φ'`, where `σ(φ, φ') = φ'⁻¹ ∘ φ` and a
bijection `τ` of the labels acts by moving the factor in slot `i` to slot `τ(i)`. -/
def family (X : Type) [TopologicalSpace X] : Submodule K ((p : Labelling X) → ⨂[K]^p.1 A) where
  carrier := {a | ∀ p q, a q = reindex K (fun _ => A) (p.2.trans q.2.symm) (a p)}
  add_mem' ha hb p q := by simp only [Pi.add_apply, map_add, ha p q, hb p q]
  zero_mem' p q := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c a ha p q := by simp only [Pi.smul_apply, map_smul, ha p q]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reading a family of `F(X)` through a bijection `e` of the components of `X` with those of
`Y` gives a family of `F(Y)`. -/
theorem comp_symm_mem_family (e : ConnectedComponents X ≃ ConnectedComponents Y)
    (a : family K A X) :
    (fun q : Labelling Y => a.1 ⟨q.1, q.2.trans e.symm⟩) ∈ family K A Y := fun p q => by
  have h := a.2 ⟨p.1, p.2.trans e.symm⟩ ⟨q.1, q.2.trans e.symm⟩
  have he : (p.2.trans e.symm).trans (q.2.trans e.symm).symm = p.2.trans q.2.symm :=
    Equiv.ext fun i => by simp
  rw [he] at h
  exact h

/-- The map `F(X) → F(Y)` of a bijection `e` of the components of `X` with those of `Y`: the
value of the image of `a` at a labelling `ψ` of `Y` is the value of `a` at the labelling
`e⁻¹ ∘ ψ` of `X`, so that `(F(e)(a))(e ∘ φ) = a(φ)`. -/
def familyMap (e : ConnectedComponents X ≃ ConnectedComponents Y) :
    family K A X →ₗ[K] family K A Y where
  toFun a := ⟨fun q => a.1 ⟨q.1, q.2.trans e.symm⟩, comp_symm_mem_family K A e a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The bijection of the components of `X` with those of `Y` induced by a homeomorphism. -/
def componentsEquiv (d : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (d.symm_apply_apply x)
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (d.apply_symm_apply y)

/-- The components of a disjoint union are those of the two spaces: the maps induced by the two
inclusions are jointly bijective. -/
theorem bijective_sumElim_connectedComponentsMap :
    Function.Bijective (Sum.elim (continuous_inl (X := X) (Y := Y)).connectedComponentsMap
      (continuous_inr (X := X) (Y := Y)).connectedComponentsMap) := by
  have key : ∀ z : X ⊕ Y, connectedComponent z ⊆ Set.range Sum.inl ∨
      connectedComponent z ⊆ Set.range Sum.inr := by
    intro z
    rcases Sum.isConnected_iff.1 (isConnected_connectedComponent (x := z)) with
      ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · exact Or.inl (ht ▸ Set.image_subset_range _ _)
    · exact Or.inr (ht ▸ Set.image_subset_range _ _)
  constructor
  · rintro (c | c) (c' | c') h
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inl x' : X ⊕ Y) ∈ connectedComponent (Sum.inl x : X ⊕ Y) :=
        (ConnectedComponents.coe_eq_coe'.1 h.symm)
      rcases Sum.isConnected_iff.1 (isConnected_connectedComponent (x := (Sum.inl x : X ⊕ Y)))
        with ⟨t, ht, hc⟩ | ⟨t, -, hc⟩
      · have hx : x ∈ t := by
          have := hc ▸ (mem_connectedComponent (x := (Sum.inl x : X ⊕ Y)))
          obtain ⟨y, hy, hyx⟩ := this
          exact Sum.inl_injective hyx ▸ hy
        have hx' : x' ∈ t := by
          have := hc ▸ h1
          obtain ⟨y, hy, hyx⟩ := this
          exact Sum.inl_injective hyx ▸ hy
        exact congrArg Sum.inl (ConnectedComponents.coe_eq_coe'.2
          (ht.isPreconnected.subset_connectedComponent hx hx')).symm
      · have := hc ▸ (mem_connectedComponent (x := (Sum.inl x : X ⊕ Y)))
        obtain ⟨y, -, hyx⟩ := this
        exact absurd hyx (by simp)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inr y' : X ⊕ Y) ∈ connectedComponent (Sum.inl x : X ⊕ Y) :=
        (ConnectedComponents.coe_eq_coe'.1 h.symm)
      rcases key (Sum.inl x) with hk | hk
      · obtain ⟨w, hw⟩ := hk h1
        exact absurd hw (by simp)
      · obtain ⟨w, hw⟩ := hk (mem_connectedComponent (x := (Sum.inl x : X ⊕ Y)))
        exact absurd hw (by simp)
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inl x' : X ⊕ Y) ∈ connectedComponent (Sum.inr y : X ⊕ Y) :=
        (ConnectedComponents.coe_eq_coe'.1 h.symm)
      rcases key (Sum.inr y) with hk | hk
      · obtain ⟨w, hw⟩ := hk (mem_connectedComponent (x := (Sum.inr y : X ⊕ Y)))
        exact absurd hw (by simp)
      · obtain ⟨w, hw⟩ := hk h1
        exact absurd hw (by simp)
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inr y' : X ⊕ Y) ∈ connectedComponent (Sum.inr y : X ⊕ Y) :=
        (ConnectedComponents.coe_eq_coe'.1 h.symm)
      rcases Sum.isConnected_iff.1 (isConnected_connectedComponent (x := (Sum.inr y : X ⊕ Y)))
        with ⟨t, -, hc⟩ | ⟨t, ht, hc⟩
      · have := hc ▸ (mem_connectedComponent (x := (Sum.inr y : X ⊕ Y)))
        obtain ⟨w, -, hw⟩ := this
        exact absurd hw (by simp)
      · have hy : y ∈ t := by
          have := hc ▸ (mem_connectedComponent (x := (Sum.inr y : X ⊕ Y)))
          obtain ⟨w, hw, hwy⟩ := this
          exact Sum.inr_injective hwy ▸ hw
        have hy' : y' ∈ t := by
          have := hc ▸ h1
          obtain ⟨w, hw, hwy⟩ := this
          exact Sum.inr_injective hwy ▸ hw
        exact congrArg Sum.inr (ConnectedComponents.coe_eq_coe'.2
          (ht.isPreconnected.subset_connectedComponent hy hy')).symm
  · intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases z with x | y
    · exact ⟨Sum.inl (ConnectedComponents.mk x), rfl⟩
    · exact ⟨Sum.inr (ConnectedComponents.mk y), rfl⟩

/-- The underlying map of the sum of two labellings is bijective. -/
theorem bijective_addCases {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) :
    Function.Bijective (Fin.addCases (motive := fun _ => ConnectedComponents (X ⊕ Y))
      (fun i => (continuous_inl (X := X) (Y := Y)).connectedComponentsMap (φ i))
      (fun j => (continuous_inr (X := X) (Y := Y)).connectedComponentsMap (ψ j))) := by
  have h : Fin.addCases (motive := fun _ => ConnectedComponents (X ⊕ Y))
      (fun i => (continuous_inl (X := X) (Y := Y)).connectedComponentsMap (φ i))
      (fun j => (continuous_inr (X := X) (Y := Y)).connectedComponentsMap (ψ j)) =
      Sum.elim (continuous_inl (X := X) (Y := Y)).connectedComponentsMap
        (continuous_inr (X := X) (Y := Y)).connectedComponentsMap ∘ Sum.map φ ψ ∘
          finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  rw [h]
  exact bijective_sumElim_connectedComponentsMap.comp
    ((Equiv.bijective (φ.sumCongr ψ)).comp finSumFinEquiv.symm.bijective)

/-- The labelling `φ ⊔ ψ` of the components of `X ⊔ Y` by `1, …, k + l`: the label `i ≤ k` goes
to the component of `X` labelled `i` by `φ`, and the label `k + j` to the component of `Y`
labelled `j` by `ψ`. -/
def labelSum {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y) :
    Fin (k + l) ≃ ConnectedComponents (X ⊕ Y) :=
  Equiv.ofBijective
    (Fin.addCases (fun i => (continuous_inl (X := X) (Y := Y)).connectedComponentsMap (φ i))
      fun j => (continuous_inr (X := X) (Y := Y)).connectedComponentsMap (ψ j))
    (bijective_addCases φ ψ)

/-- The label `i ≤ k` of `φ ⊔ ψ` goes to the image in `X ⊔ Y` of the component `φ i` of `X`. -/
theorem labelSum_castAdd {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) (i : Fin k) :
    labelSum φ ψ (Fin.castAdd l i) =
      (continuous_inl (X := X) (Y := Y)).connectedComponentsMap (φ i) := by
  simp [labelSum]

/-- The label `k + j` of `φ ⊔ ψ` goes to the image in `X ⊔ Y` of the component `ψ j` of `Y`. -/
theorem labelSum_natAdd {k l : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (ψ : Fin l ≃ ConnectedComponents Y) (j : Fin l) :
    labelSum φ ψ (Fin.natAdd k j) =
      (continuous_inr (X := X) (Y := Y)).connectedComponentsMap (ψ j) := by
  simp [labelSum]

/-- The sum of two labellings differs from the sum of two others by the juxtaposition of the two
difference bijections. -/
theorem labelSum_trans_symm {k l k' l' : ℕ} (φ : Fin k ≃ ConnectedComponents X)
    (φ' : Fin k' ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y)
    (ψ' : Fin l' ≃ ConnectedComponents Y) :
    (labelSum φ ψ).trans (labelSum φ' ψ').symm =
      finSumFinEquiv.symm.trans
        (((φ.trans φ'.symm).sumCongr (ψ.trans ψ'.symm)).trans finSumFinEquiv) := by
  refine Equiv.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    simp [labelSum_castAdd]
  · rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    simp [labelSum_natAdd]

/-- The translates `σ(χ, χ') · z` of a tensor `z` form a family of `F(X)`. -/
theorem reindex_mem_family (r : Labelling X) (z : ⨂[K]^r.1 A) :
    (fun r' : Labelling X => reindex K (fun _ => A) (r.2.trans r'.2.symm) z) ∈ family K A X :=
  fun p q => by
    have h : (r.2.trans p.2.symm).trans (p.2.trans q.2.symm) = r.2.trans q.2.symm :=
      Equiv.ext fun i => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    have := LinearEquiv.congr_fun
      (reindex_trans (R := K) (s := fun _ : Fin r.1 => A) (r.2.trans p.2.symm)
        (p.2.trans q.2.symm)) z
    rw [h] at this
    exact this.symm

/-- The family generated by the tensor `z` at the labelling `χ`: its value at a labelling `χ'`
is `σ(χ, χ') · z`. -/
def generate (r : Labelling X) : ⨂[K]^r.1 A →ₗ[K] family K A X where
  toFun z := ⟨fun r' => reindex K (fun _ => A) (r.2.trans r'.2.symm) z,
    reindex_mem_family K A r z⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

variable {K A}

/-- An element of `F(X)` is determined by its value at one labelling. -/
theorem family_ext (p : Labelling X) {a b : family K A X} (h : a.1 p = b.1 p) : a = b :=
  Subtype.ext (funext fun q => by rw [a.2 p q, b.2 p q, h])

/-- The family generated by the tensor `z` at the labelling `χ` takes the value `z` at `χ`. -/
theorem generate_apply_self (r : Labelling X) (z : ⨂[K]^r.1 A) : (generate K A r z).1 r = z := by
  change reindex K (fun _ => A) (r.2.trans r.2.symm) z = z
  rw [Equiv.self_trans_symm, reindex_refl]
  rfl

variable (K A) (X Y)

/-- There is a linear map `F(X) ⊗ F(Y) → F(X ⊔ Y)` sending `a ⊗ b` to a family whose value at
every sum `φ ⊔ ψ` of labellings is the juxtaposition of `a(φ)` and `b(ψ)`. -/
theorem exists_forall_apply_labelSum :
    ∃ Φ : family K A X ⊗[K] family K A Y →ₗ[K] family K A (X ⊕ Y),
      ∀ (k l : ℕ) (φ : Fin k ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y)
        (a : family K A X) (b : family K A Y),
        (Φ (a ⊗ₜ[K] b)).1 ⟨k + l, labelSum φ ψ⟩ =
          TensorPower.mulEquiv (a.1 ⟨k, φ⟩ ⊗ₜ[K] b.1 ⟨l, ψ⟩) := by
  by_cases h : Nonempty (Labelling X × Labelling Y)
  · obtain ⟨⟨k₀, φ₀⟩, ⟨l₀, ψ₀⟩⟩ := h
    refine ⟨generate K A ⟨k₀ + l₀, labelSum φ₀ ψ₀⟩ ∘ₗ TensorPower.mulEquiv.toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.proj (⟨k₀, φ₀⟩ : Labelling X) ∘ₗ (family K A X).subtype)
        (LinearMap.proj (⟨l₀, ψ₀⟩ : Labelling Y) ∘ₗ (family K A Y).subtype),
      fun k l φ ψ a b => ?_⟩
    have ha : a.1 ⟨k, φ⟩ = reindex K (fun _ => A) (φ₀.trans φ.symm) (a.1 ⟨k₀, φ₀⟩) :=
      a.2 ⟨k₀, φ₀⟩ ⟨k, φ⟩
    have hb : b.1 ⟨l, ψ⟩ = reindex K (fun _ => A) (ψ₀.trans ψ.symm) (b.1 ⟨l₀, ψ₀⟩) :=
      b.2 ⟨l₀, ψ₀⟩ ⟨l, ψ⟩
    rw [ha, hb, mulEquiv_reindex_tmul_reindex, ← labelSum_trans_symm]
    rfl
  · exact ⟨0, fun k l φ ψ _ _ => absurd ⟨(⟨k, φ⟩, ⟨l, ψ⟩)⟩ h⟩

/-- The map `Φ_{X,Y} : F(X) ⊗ F(Y) → F(X ⊔ Y)`: the linear map sending `a ⊗ b` to the family
`a ⊔ b` whose value at the labelling `φ ⊔ ψ` of the components of `X ⊔ Y` is the juxtaposition
`a(φ) ⊗ b(ψ)`, for every labelling `φ` of `X` and every labelling `ψ` of `Y`.  A family is
determined by its value at one labelling, so there is exactly one such map. -/
def unionHom : family K A X ⊗[K] family K A Y →ₗ[K] family K A (X ⊕ Y) :=
  (exists_forall_apply_labelSum K A X Y).choose

/-- The objects of the category `Man₁` of closed oriented one-manifolds: the closed oriented
smooth manifolds of dimension one.  The type is a copy of `BordismB.ClosedOrientedManifold 1`,
which carries the bordism category; this copy carries the category
`BordismB.ClosedOrientedManifold.manCategory 1`, whose morphisms are the orientation-preserving
diffeomorphisms. -/
def Man₁ : Type 1 :=
  BordismB.ClosedOrientedManifold 1

/-- The closed oriented one-manifold that an object of `Man₁` is. -/
def Man₁.manifold (M : Man₁) : BordismB.ClosedOrientedManifold 1 :=
  M

/-- A closed oriented one-manifold as an object of `Man₁`. -/
def Man₁.of (M : BordismB.ClosedOrientedManifold 1) : Man₁ :=
  M

instance : Category Man₁ :=
  BordismB.ClosedOrientedManifold.manCategory 1

/-- The orientation-preserving diffeomorphism that a morphism of `Man₁` is. -/
def Man₁.diffeomorph {M N : Man₁} (d : M ⟶ N) :
    M.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.manifold.carrier :=
  d.1

/-- The diffeomorphism of a morphism of `Man₁` preserves orientation. -/
theorem Man₁.preserves_diffeomorph {M N : Man₁} (d : M ⟶ N) :
    M.manifold.orientation.Preserves N.manifold.orientation (Man₁.diffeomorph d) :=
  d.2

/-- An orientation-preserving diffeomorphism as a morphism of `Man₁`. -/
def Man₁.homMk {M N : Man₁} (f : M.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.manifold.carrier)
    (h : M.manifold.orientation.Preserves N.manifold.orientation f) : M ⟶ N :=
  Subtype.mk f h

/-- The identity homeomorphism induces the identity on components. -/
theorem componentsEquiv_refl (X : Type) [TopologicalSpace X] :
    componentsEquiv (Homeomorph.refl X) = Equiv.refl _ :=
  Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- The bijection of components induced by a composite is the composite of the bijections. -/
theorem componentsEquiv_trans {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (d : X ≃ₜ Y) (d' : Y ≃ₜ Z) :
    componentsEquiv (d.trans d') = (componentsEquiv d).trans (componentsEquiv d') :=
  Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- The map of the identity bijection of components is the identity. -/
theorem familyMap_refl (X : Type) [TopologicalSpace X] :
    familyMap K A (Equiv.refl (ConnectedComponents X)) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- The map of a composite of bijections of components is the composite of the maps. -/
theorem familyMap_trans {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : ConnectedComponents X ≃ ConnectedComponents Y)
    (e' : ConnectedComponents Y ≃ ConnectedComponents Z) :
    familyMap K A (e.trans e') = familyMap K A e' ∘ₗ familyMap K A e :=
  LinearMap.ext fun _ => rfl

/-- **The functor `F : Man₁ → Vect_K` of the algebra `A`, with its maps `Φ_{M,N}`.**  The pair
of

* the functor `F` from the category `Man₁` of closed oriented one-manifolds and
  orientation-preserving diffeomorphisms to the vector spaces over `K`: a manifold `M` with `k`
  components goes to the space `F(M)` of the families `(a(φ))` of elements of `A^{⊗k}`, indexed
  by the labellings `φ` of the components of `M` by `1, …, k`, such that
  `a(φ') = σ(φ, φ') · a(φ)` for all `φ`, `φ'`, where the permutation `σ(φ, φ') = φ'⁻¹ ∘ φ` acts
  by moving the factor in slot `i` to slot `σ(i)`; a diffeomorphism `d : M → M'` goes to the
  linear map `F(d)` with `(F(d)(a))(d ∘ φ) = a(φ)`;
* for all `M` and `N`, the linear map `Φ_{M,N} : F(M) ⊗ F(N) → F(M ⊔ N)` which sends `a ⊗ b` to
  the family `a ⊔ b` whose value at the labelling `φ ⊔ ψ` is `a(φ) ⊗ b(ψ)` in `A^{⊗(k+l)}`.

See more: juhasz-tqft-via-surgery p.31
See more: juhasz-tqft-via-surgery p.31
Convention: a class `φ` in `MCG(C_k, M)` is given as the bijection it induces from `1, …, k` to the components of `M`; `A` may be any algebra over the field `K`, of any dimension; the maps `Φ` are data, and that they are natural isomorphisms is proved, not assumed. -/
def functor : (F : Man₁ ⥤ ModuleCat.{u} K) ×
    ((M N : Man₁) → (F.obj M ⊗[K] F.obj N →ₗ[K] F.obj (Man₁.of (M.manifold.sum N.manifold)))) :=
  ⟨{ obj := fun M => ModuleCat.of K (family K A M.manifold.carrier)
     map := fun d =>
       ModuleCat.ofHom (familyMap K A (componentsEquiv (Man₁.diffeomorph d).toHomeomorph))
     map_id := fun M => by
       refine ModuleCat.hom_ext ?_
       change familyMap K A (componentsEquiv (Homeomorph.refl M.manifold.carrier)) = LinearMap.id
       rw [componentsEquiv_refl, familyMap_refl]
     map_comp := fun {M N P} d d' => by
       refine ModuleCat.hom_ext ?_
       change familyMap K A (componentsEquiv
           ((Man₁.diffeomorph d).toHomeomorph.trans (Man₁.diffeomorph d').toHomeomorph)) =
         familyMap K A (componentsEquiv (Man₁.diffeomorph d').toHomeomorph) ∘ₗ
           familyMap K A (componentsEquiv (Man₁.diffeomorph d).toHomeomorph)
       rw [componentsEquiv_trans, familyMap_trans] },
   fun M N => unionHom K A M.manifold.carrier N.manifold.carrier⟩

end FrobeniusTQFT
