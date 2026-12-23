/-
Points of the algebra of isomorphisms of two affine torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Mathlib.RingTheory.Flat.Stability

/-!
# Pairs of maps of torsors and points of the algebra of isomorphisms

Two torsors `P`, `Q` over `Spec B` have an algebra of isomorphisms inside `P ⊗[B] Q`.  A pair of
maps from `P` and `Q` into one torsor over `Spec D` gives a point with values in `D`, and for a
given map from `P` the maps from `Q` correspond to the points.  Along a map of bases that inverts
one element the restricted functions on isomorphisms are all functions up to powers of it.

## Main definitions

* `HopfAlgebra.AffineTorsor.pairing`: the map out of `P ⊗[B] Q` of two maps.
* `HopfAlgebra.AffineTorsor.isomMap`: restriction of functions on isomorphisms.

## Main results

* `HopfAlgebra.AffineTorsor.existsUnique_point`: the point of a pair of maps.
* `HopfAlgebra.AffineTorsor.exists_hom_of_point`, `HopfAlgebra.AffineTorsor.Hom.eq_of_point_eq`:
  the map of a point.
* `HopfAlgebra.AffineTorsor.exists_isomMap_eq`: restricted functions are all up to powers.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Pairing

variable {B A A' E : Type u} [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [Algebra B A]
  [IsScalarTower k B A] [CommRing A'] [Algebra k A'] [Algebra B A'] [IsScalarTower k B A']
  [CommRing E] [Algebra k E]

/-- The map out of a tensor product of two maps that agree on the base. -/
def pairing (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b)) : A ⊗[B] A' →ₐ[k] E :=
  letI : Algebra B E := (g.toRingHom.comp (algebraMap B A)).toAlgebra
  haveI : IsScalarTower k B E := .of_algebraMap_eq fun x ↦ by
    show algebraMap k E x = g (algebraMap B A (algebraMap k B x))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  let L : A ⊗[B] A' →ₐ[B] E :=
    Algebra.TensorProduct.lift ({ g.toRingHom with commutes' := fun _ ↦ rfl } : A →ₐ[B] E)
      ({ g'.toRingHom with commutes' := fun b ↦ (hgg b).symm } : A' →ₐ[B] E)
      fun _ _ ↦ Commute.all _ _
  L.restrictScalars k

omit [IsScalarTower k B A'] in
/-- The value on a pure tensor. -/
@[simp]
theorem pairing_tmul (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b)) (a : A) (a' : A') :
    pairing g g' hgg (a ⊗ₜ a') = g a * g' a' := by
  let _ : Algebra B E := (g.toRingHom.comp (algebraMap B A)).toAlgebra
  unfold pairing
  exact Algebra.TensorProduct.lift_tmul (S := B) _ _ (fun _ _ ↦ Commute.all _ _) a a'

/-- The map out of a tensor product of two equivariant maps is equivariant. -/
theorem isEquivariant_pairing {ρ : RightComodule k H A} {ρ' : RightComodule k H A'}
    {σ : RightComodule k H E} (hρ : ρ.IsAlgebraCoaction) (hρB : ρ.IsInvariantOver B)
    (hρ' : ρ'.IsAlgebraCoaction) (hρ'B : ρ'.IsInvariantOver B) (hσ : σ.IsAlgebraCoaction)
    (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b))
    (hg : ρ.IsEquivariant σ g.toLinearMap) (hg' : ρ'.IsEquivariant σ g'.toLinearMap) :
    (hρ.relTensor hρB hρ' hρ'B).IsEquivariant σ (pairing g g' hgg).toLinearMap := by
  refine hρ.isEquivariant_of_relTensor hρB hρ' hρ'B hσ _ ?_ ?_
  · rwa [show (pairing g g' hgg).comp _ = g from AlgHom.ext fun a ↦ by simp]
  · rwa [show (pairing g g' hgg).comp _ = g' from AlgHom.ext fun a ↦ by simp]

end Pairing

variable {B D D' : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] [CommRing D']
  [Algebra k D']

/-- The functions on the scheme of isomorphisms of two torsors. -/
abbrev isom (P Q : AffineTorsor k H B) : Subalgebra B (P.A ⊗[B] Q.A) :=
  P.isTorsor.isomAlgebra Q.isTorsor

/-- The base embeds in the functions on a torsor. -/
theorem injective_algebraMap (X : AffineTorsor k H D) : Function.Injective (algebraMap D X.A) :=
  have := X.isTorsor.faithfullyFlat
  FaithfulSMul.algebraMap_injective D X.A

variable {f : B →ₐ[k] D} {P Q : AffineTorsor k H B} {X : AffineTorsor k H D}

/-- Two maps over one map of bases agree on the base. -/
theorem Hom.algebraMap_eq (h : Hom f P X) (h' : Hom f Q X) (b : B) :
    h.toAlgHom (algebraMap B P.A b) = h'.toAlgHom (algebraMap B Q.A b) :=
  (h.map_algebraMap b).trans (h'.map_algebraMap b).symm

/-- A pair of maps into one torsor has a unique point of the algebra of isomorphisms. -/
theorem existsUnique_point (h : Hom f P X) (h' : Hom f Q X) :
    ∃! φ : isom P Q →ₐ[k] D, ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b := by
  let μ : isom P Q →ₐ[k] X.A :=
    (pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')).comp
      ((isom P Q).val.restrictScalars k)
  have heq := isEquivariant_pairing P.isAlgebraCoaction P.isTorsor.isInvariantOver
    Q.isAlgebraCoaction Q.isTorsor.isInvariantOver X.isAlgebraCoaction _ _ (h.algebraMap_eq h')
    h.isEquivariant h'.isEquivariant
  let ι := IsScalarTower.toAlgHom k D X.A
  have hmem : ∀ b, μ b ∈ ι.range := fun b ↦
    X.isTorsor.mem_range_algebraMap (heq.map_mem_invariants (m := (b : P.A ⊗[B] Q.A)) b.2)
  let φ : isom P Q →ₐ[k] D :=
    (AlgEquiv.ofInjective ι (injective_algebraMap X)).symm.toAlgHom.comp
      (μ.codRestrict ι.range hmem)
  have hφ : ∀ b, algebraMap D X.A (φ b) = μ b := fun b ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective ι (injective_algebraMap X)).apply_symm_apply _)
  exact ⟨φ, hφ, fun ψ hψ ↦ AlgHom.ext fun b ↦
    injective_algebraMap X ((hψ b).trans (hφ b).symm)⟩

/-- The point of a pair lies over the map of bases. -/
theorem point_algebraMap (h : Hom f P X) (h' : Hom f Q X) {φ : isom P Q →ₐ[k] D}
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b) (b : B) :
    φ (algebraMap B (isom P Q) b) = f b := by
  refine injective_algebraMap X ((hφ _).trans ?_)
  rw [Subalgebra.coe_algebraMap, Algebra.TensorProduct.algebraMap_apply, pairing_tmul, map_one,
    mul_one, h.map_algebraMap]

/-- Given one map, maps from the other torsor with one point agree. -/
theorem Hom.eq_of_point_eq {h : Hom f P X} {h' h'' : Hom f Q X}
    (hb : ∀ b : isom P Q, pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b =
      pairing h.toAlgHom h''.toAlgHom (h.algebraMap_eq h'') b) : h' = h'' := by
  let Λ := P.isTorsor.isomTrivialization Q.isTorsor
  have heq : (pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')).comp
      (Λ.toAlgHom.restrictScalars k) = (pairing h.toAlgHom h''.toAlgHom
        (h.algebraMap_eq h'')).comp (Λ.toAlgHom.restrictScalars k) := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_
    · simp [Λ]
    · simpa [Λ, ← Algebra.TensorProduct.one_def] using hb b
  refine Hom.ext (AlgHom.ext fun q ↦ ?_)
  have := DFunLike.congr_fun heq (Λ.symm (1 ⊗ₜ q))
  simpa using this

/-- Given one map, every point over the map of bases comes from a map from the other torsor. -/
theorem exists_hom_of_point (h : Hom f P X) (φ : isom P Q →ₐ[k] D)
    (hφ : ∀ b, φ (algebraMap B (isom P Q) b) = f b) :
    ∃ h' : Hom f Q X, ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b := by
  let Λ := P.isTorsor.isomTrivialization Q.isTorsor
  let c : isom P Q →ₐ[k] X.A := (IsScalarTower.toAlgHom k D X.A).comp φ
  have hc : ∀ b, h.toAlgHom (algebraMap B P.A b) = c (algebraMap B (isom P Q) b) := fun b ↦ by
    simp only [c, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hφ, h.map_algebraMap]
  let L : P.A ⊗[B] isom P Q →ₐ[k] X.A := pairing h.toAlgHom c hc
  have hLeq : (P.isTorsor.constTensor (isom P Q)).IsEquivariant X.coaction L.toLinearMap :=
    isEquivariant_pairing P.isAlgebraCoaction P.isTorsor.isInvariantOver
      isAlgebraCoaction_trivialAlgebra _ X.isAlgebraCoaction _ _ hc h.isEquivariant
      (LinearMap.ext fun b ↦ by
        simpa [trivialAlgebra_coact, c] using (X.isTorsor.isInvariantOver (φ b)).symm)
  let v : P.A ⊗[B] Q.A →ₐ[k] X.A := L.comp (Λ.symm.toAlgHom.restrictScalars k)
  have hv₀ : ∀ a, v (a ⊗ₜ 1) = h.toAlgHom a := fun a ↦ by
    have : Λ.symm (a ⊗ₜ 1) = a ⊗ₜ 1 := by
      rw [AlgEquiv.symm_apply_eq, P.isTorsor.isomTrivialization_tmul Q.isTorsor,
        OneMemClass.coe_one, mul_one]
    show L (Λ.symm (a ⊗ₜ 1)) = _
    rw [this, pairing_tmul, map_one, mul_one]
  have hv₁ : ∀ b : isom P Q, v b = c b := fun b ↦ by
    have : Λ.symm (b : P.A ⊗[B] Q.A) = 1 ⊗ₜ b := by
      rw [AlgEquiv.symm_apply_eq, P.isTorsor.isomTrivialization_tmul Q.isTorsor,
        ← Algebra.TensorProduct.one_def, one_mul]
    show L (Λ.symm (b : P.A ⊗[B] Q.A)) = _
    rw [this, pairing_tmul, map_one, one_mul]
  let h' : Hom f Q X :=
    { toAlgHom := v.comp
        ((Algebra.TensorProduct.includeRight : Q.A →ₐ[B] P.A ⊗[B] Q.A).restrictScalars k)
      isEquivariant := by
        have h₂ := IsAlgebraCoaction.isEquivariant_symm (e := Λ.restrictScalars k)
          (P.isTorsor.isEquivariant_isomTrivialization Q.isTorsor)
        have h₃ := P.isAlgebraCoaction.isEquivariant_relIncludeRight P.isTorsor.isInvariantOver
          Q.isAlgebraCoaction Q.isTorsor.isInvariantOver
        rw [AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap]
        exact (hLeq.comp h₂).comp h₃
      map_algebraMap := fun b ↦ by
        show v (1 ⊗ₜ algebraMap B Q.A b) = _
        rw [Algebra.TensorProduct.tmul_one_eq_one_tmul b |>.symm, hv₀, h.map_algebraMap] }
  have hpair : pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') = v := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun q ↦ ?_
    · rw [pairing_tmul, map_one, mul_one, hv₀]
    · rw [pairing_tmul, map_one, one_mul]
      rfl
  exact ⟨h', fun b ↦ by rw [hpair, hv₁]; rfl⟩

/-- Points of composed pairs are composed points. -/
theorem point_comp {X' : AffineTorsor k H D'} {χ : D →ₐ[k] D'} {f' : B →ₐ[k] D'}
    {h : Hom f P X} {h' : Hom f Q X} {φ : isom P Q →ₐ[k] D}
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b)
    (a : Hom χ X X') {g : Hom f' P X'} {g' : Hom f' Q X'}
    (hg : g.toAlgHom = a.toAlgHom.comp h.toAlgHom) (hg' : g'.toAlgHom = a.toAlgHom.comp h'.toAlgHom)
    (b : isom P Q) :
    algebraMap D' X'.A (χ (φ b)) = pairing g.toAlgHom g'.toAlgHom (g.algebraMap_eq g') b := by
  rw [← a.map_algebraMap, hφ]
  refine DFunLike.congr_fun (f := a.toAlgHom.comp (pairing h.toAlgHom h'.toAlgHom
    (h.algebraMap_eq h'))) (IsAlgebraCoaction.algHom_relTensor_ext (fun x ↦ ?_) fun x ↦ ?_)
    (b : P.A ⊗[B] Q.A) <;> simp [hg, hg']

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] {ψ : B₀ →ₐ[k] B}
  {P₀ Q₀ : AffineTorsor k H B₀}

/-- The map of tensor products of maps of torsors over one map of bases. -/
def tensorMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) : P₀.A ⊗[B₀] Q₀.A →ₐ[k] P.A ⊗[B] Q.A :=
  pairing
    (((Algebra.TensorProduct.includeLeft : P.A →ₐ[B] P.A ⊗[B] Q.A).restrictScalars k).comp
      a.toAlgHom)
    (((Algebra.TensorProduct.includeRight : Q.A →ₐ[B] P.A ⊗[B] Q.A).restrictScalars k).comp
      a'.toAlgHom)
    fun b ↦ by simp [a.map_algebraMap, a'.map_algebraMap]

/-- The value on a pure tensor. -/
@[simp]
theorem tensorMap_tmul (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) (p : P₀.A) (q : Q₀.A) :
    tensorMap a a' (p ⊗ₜ q) = a.toAlgHom p ⊗ₜ a'.toAlgHom q := by
  simp [tensorMap]

/-- The map of tensor products is equivariant. -/
theorem isEquivariant_tensorMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) :
    (P₀.isAlgebraCoaction.relTensor P₀.isTorsor.isInvariantOver Q₀.isAlgebraCoaction
      Q₀.isTorsor.isInvariantOver).IsEquivariant
    (P.isAlgebraCoaction.relTensor P.isTorsor.isInvariantOver Q.isAlgebraCoaction
      Q.isTorsor.isInvariantOver) (tensorMap a a').toLinearMap := by
  refine isEquivariant_pairing P₀.isAlgebraCoaction _ Q₀.isAlgebraCoaction _
    (P.isAlgebraCoaction.isAlgebraCoaction_relTensor _ Q.isAlgebraCoaction _) _ _ _ ?_ ?_
  · rw [AlgHom.comp_toLinearMap]
    exact (P.isAlgebraCoaction.isEquivariant_relIncludeLeft _ Q.isAlgebraCoaction _).comp
      a.isEquivariant
  · rw [AlgHom.comp_toLinearMap]
    exact (P.isAlgebraCoaction.isEquivariant_relIncludeRight _ Q.isAlgebraCoaction _).comp
      a'.isEquivariant

/-- Restriction of functions on isomorphisms along maps of torsors over one map of bases. -/
def isomMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) : isom P₀ Q₀ →ₐ[k] isom P Q :=
  ((tensorMap a a').comp ((isom P₀ Q₀).val.restrictScalars k)).codRestrict
    ((isom P Q).restrictScalars k) fun b ↦
      (isEquivariant_tensorMap a a').map_mem_invariants (m := (b : P₀.A ⊗[B₀] Q₀.A)) b.2

/-- Restriction of functions lies over the map of bases. -/
theorem isomMap_algebraMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) (b : B₀) :
    isomMap a a' (algebraMap B₀ (isom P₀ Q₀) b) = algebraMap B (isom P Q) (ψ b) :=
  Subtype.ext <| by
    show tensorMap a a' ((algebraMap B₀ (isom P₀ Q₀) b : isom P₀ Q₀) : P₀.A ⊗[B₀] Q₀.A) = _
    simp [a.map_algebraMap, Algebra.TensorProduct.algebraMap_apply]

/-- The point of a restricted pair is the point of the pair on restricted functions. -/
theorem point_isomMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) {h : Hom f P X} {h' : Hom f Q X}
    {φ : isom P Q →ₐ[k] D}
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b)
    {χ : B₀ →ₐ[k] D} {g : Hom χ P₀ X} {g' : Hom χ Q₀ X}
    (hg : g.toAlgHom = h.toAlgHom.comp a.toAlgHom)
    (hg' : g'.toAlgHom = h'.toAlgHom.comp a'.toAlgHom) (b : isom P₀ Q₀) :
    algebraMap D X.A (φ (isomMap a a' b)) =
      pairing g.toAlgHom g'.toAlgHom (g.algebraMap_eq g') b := by
  rw [hφ]
  refine DFunLike.congr_fun (f := (pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')).comp
    (tensorMap a a')) (IsAlgebraCoaction.algHom_relTensor_ext (fun x ↦ ?_) fun x ↦ ?_)
    (b : P₀.A ⊗[B₀] Q₀.A) <;> simp [hg, hg']

/-- In a commutative square of maps of torsors the points are compatible with restriction. -/
theorem point_square (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) {f₀ : B₀ →ₐ[k] D'} {ω : D' →ₐ[k] D}
    {X₀ : AffineTorsor k H D'} (c : Hom ω X₀ X) {h₀ : Hom f₀ P₀ X₀} {h₀' : Hom f₀ Q₀ X₀}
    {h : Hom f P X} {h' : Hom f Q X} (hbase : ∀ b, ω (f₀ b) = f (ψ b))
    (hh : h.toAlgHom.comp a.toAlgHom = c.toAlgHom.comp h₀.toAlgHom)
    (hh' : h'.toAlgHom.comp a'.toAlgHom = c.toAlgHom.comp h₀'.toAlgHom)
    {φ₀ : isom P₀ Q₀ →ₐ[k] D'} {φ : isom P Q →ₐ[k] D}
    (hφ₀ : ∀ b, algebraMap D' X₀.A (φ₀ b) =
      pairing h₀.toAlgHom h₀'.toAlgHom (h₀.algebraMap_eq h₀') b)
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b) (b : isom P₀ Q₀) :
    φ (isomMap a a' b) = ω (φ₀ b) := by
  refine injective_algebraMap X
    ((point_isomMap a a' hφ (g := c.comp h₀ (χ := f.comp ψ) fun x ↦ (hbase x).symm)
      (g' := c.comp h₀' (χ := f.comp ψ) fun x ↦ (hbase x).symm) hh.symm hh'.symm b).trans ?_)
  exact (point_comp hφ₀ c rfl rfl b).symm

/-- The functions on a base change are spanned by the restricted ones over the new base. -/
theorem Hom.span_range (a : Hom ψ P₀ P) :
    Submodule.span B (Set.range a.toAlgHom) = ⊤ := by
  let _ : Algebra B₀ B := ψ.toAlgebra
  obtain ⟨e, he, -⟩ := (P₀.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k B)
    (χ' := ψ) (fun _ ↦ rfl) a
  let g : B ⊗[B₀] P₀.A →ₐ[k] P.A := e.toAlgHom
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z, g z = x := (e.bijective fun _ ↦ rfl).2 x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | tmul c p =>
    have h1 : g (1 ⊗ₜ[B₀] p) = a.toAlgHom p := DFunLike.congr_fun he p
    have h2 : g (c ⊗ₜ[B₀] 1) = algebraMap B P.A c := e.map_algebraMap c
    rw [show c ⊗ₜ[B₀] p = c ⊗ₜ 1 * 1 ⊗ₜ p by simp, map_mul, h1, h2, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The map of tensor products is injective over an injective map of bases. -/
theorem injective_tensorMap (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) (hψ : Function.Injective ψ) :
    Function.Injective (tensorMap a a') := by
  let _ : Algebra B₀ B := ψ.toAlgebra
  let _ : Algebra B₀ P.A := ((algebraMap B P.A).comp ψ.toRingHom).toAlgebra
  have : IsScalarTower k B₀ P.A := .of_algebraMap_eq fun x ↦ by
    show algebraMap k P.A x = algebraMap B P.A (ψ (algebraMap k B₀ x))
    rw [ψ.commutes, ← IsScalarTower.algebraMap_apply]
  obtain ⟨e, he, -⟩ := (Q₀.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k B)
    (χ' := ψ) (fun _ ↦ rfl) a'
  let w : B ⊗[B₀] Q₀.A →ₐ[k] P.A ⊗[B₀] Q₀.A :=
    (Algebra.TensorProduct.map
      ({ algebraMap B P.A with commutes' := fun _ ↦ rfl } : B →ₐ[B₀] P.A)
      (AlgHom.id B₀ Q₀.A)).restrictScalars k
  let ei : Q.A →ₐ[k] P.A ⊗[B₀] Q₀.A := w.comp (e.inv fun _ ↦ rfl).toAlgHom
  have hei : ∀ z : B ⊗[B₀] Q₀.A, ei (e.toAlgHom z) = w z := fun z ↦
    congrArg w (Hom.inv_apply_apply (fun _ ↦ rfl) e z)
  let N : P.A ⊗[B] Q.A →ₐ[k] P.A ⊗[B₀] Q₀.A :=
    pairing ((Algebra.TensorProduct.includeLeft :
        P.A →ₐ[B₀] P.A ⊗[B₀] Q₀.A).restrictScalars k) ei fun b ↦ by
      rw [← show e.toAlgHom (algebraMap B (B ⊗[B₀] Q₀.A) b) = algebraMap B Q.A b from
        e.map_algebraMap b, hei]
      simp [w, Algebra.TensorProduct.algebraMap_apply]
  let aB : P₀.A →ₐ[B₀] P.A := { a.toAlgHom.toRingHom with commutes' := a.map_algebraMap }
  have hN : N.comp (tensorMap a a') =
      (Algebra.TensorProduct.map aB (AlgHom.id B₀ Q₀.A)).restrictScalars k := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun p ↦ ?_) fun q ↦ ?_
    · simp [N, aB]
    · have h1 : e.toAlgHom (1 ⊗ₜ[B₀] q : B ⊗[B₀] Q₀.A) = a'.toAlgHom q :=
        DFunLike.congr_fun he q
      simp [N, aB, ← h1, hei, w]
  have := Q₀.isTorsor.faithfullyFlat
  have hinj : Function.Injective (Algebra.TensorProduct.map aB (AlgHom.id B₀ Q₀.A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap aB.toLinearMap (a.injective hψ)
  refine Function.Injective.of_comp (f := N) ?_
  rw [← AlgHom.coe_comp, hN]
  exact hinj

/-- Along a map of bases that inverts one element, restricted functions on isomorphisms are all
functions up to powers of it. -/
theorem exists_isomMap_eq (a : Hom ψ P₀ P) (a' : Hom ψ Q₀ Q) (hψ : Function.Injective ψ)
    {t : B₀} (ht : ∀ c : B, ∃ n : ℕ, ∃ c₀, ψ c₀ = ψ t ^ n * c) (z : isom P Q) :
    ∃ (n : ℕ) (b : isom P₀ Q₀), isomMap a a' b = algebraMap B (isom P Q) (ψ t ^ n) * z := by
  let T := tensorMap a a'
  let τ : P.A ⊗[B] Q.A := algebraMap B _ (ψ t)
  have hT : ∀ c : B₀, T (algebraMap B₀ _ c) = algebraMap B (P.A ⊗[B] Q.A) (ψ c) := fun c ↦ by
    simp [T, Algebra.TensorProduct.algebraMap_apply, a.map_algebraMap]
  let S : Submodule B (P.A ⊗[B] Q.A) :=
    { carrier := {x | ∃ (n : ℕ) (y : P₀.A ⊗[B₀] Q₀.A), T y = τ ^ n * x}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨n, y, hy⟩ ⟨n', y', hy'⟩ ↦ ⟨n + n',
        algebraMap B₀ _ t ^ n' * y + algebraMap B₀ _ t ^ n * y', by
          simp only [map_add, map_mul, map_pow, hT, hy, hy', τ]
          ring⟩
      smul_mem' := fun c x ⟨n, y, hy⟩ ↦ by
        obtain ⟨m, c₀, hc₀⟩ := ht c
        exact ⟨m + n, algebraMap B₀ _ c₀ * y, by
          simp only [map_mul, hT, hy, hc₀, map_pow, Algebra.smul_def, τ]
          ring⟩ }
  have hS : ∀ x, x ∈ S := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | add x y hx hy => exact S.add_mem hx hy
    | tmul p q =>
      have hp : p ∈ Submodule.span B (Set.range a.toAlgHom) := a.span_range ▸ Submodule.mem_top
      induction hp using Submodule.span_induction with
      | zero => rw [zero_tmul]; exact S.zero_mem
      | add x y _ _ hx hy => rw [add_tmul]; exact S.add_mem hx hy
      | smul c x _ hx => rw [← smul_tmul']; exact S.smul_mem _ hx
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        have hq : q ∈ Submodule.span B (Set.range a'.toAlgHom) := a'.span_range ▸ Submodule.mem_top
        induction hq using Submodule.span_induction with
        | zero => rw [tmul_zero]; exact S.zero_mem
        | add x y _ _ hx hy => rw [tmul_add]; exact S.add_mem hx hy
        | smul c x _ hx => rw [tmul_smul]; exact S.smul_mem _ hx
        | mem x hx =>
          obtain ⟨q, rfl⟩ := hx
          exact ⟨0, p ⊗ₜ q, by simp [T]⟩
  obtain ⟨n, y, hy⟩ := hS (z : P.A ⊗[B] Q.A)
  have hinv : T y ∈ (P.isAlgebraCoaction.relTensor P.isTorsor.isInvariantOver Q.isAlgebraCoaction
      Q.isTorsor.isInvariantOver).invariants := by
    have hmem : (algebraMap B (isom P Q) (ψ t ^ n) * z : isom P Q).1 ∈ isom P Q :=
      (algebraMap B (isom P Q) (ψ t ^ n) * z).2
    rw [hy]
    convert IsAlgebraCoaction.mem_invariantsOver .. |>.1 hmem using 1
    simp [τ]
  have hyinv : y ∈ (P₀.isAlgebraCoaction.relTensor P₀.isTorsor.isInvariantOver
      Q₀.isAlgebraCoaction Q₀.isTorsor.isInvariantOver).invariants := by
    refine RightComodule.mem_invariants.2 <| Module.Flat.rTensor_preserves_injective_linearMap
      (M := H) T.toLinearMap (injective_tensorMap a a' hψ) ?_
    rw [(isEquivariant_tensorMap a a').apply]
    exact (RightComodule.mem_invariants.1 hinv).trans (by simp [T])
  exact ⟨n, ⟨y, hyinv⟩, Subtype.ext (hy.trans (by simp [τ]))⟩

end HopfAlgebra.AffineTorsor
