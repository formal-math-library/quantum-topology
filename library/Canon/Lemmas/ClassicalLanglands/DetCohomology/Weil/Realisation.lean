import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The change of base of charts, bundles and maps of twists

For every algebra `S` over the base, charts, bundles with their determinants, line bundles with
their twists and maps of these have a change of base to `S`, built on the tensor product.

## Main definitions

* `DetCohomology.Weil.Charts.baseChange`, `DetCohomology.Weil.Bundle.baseChange`,
  `DetCohomology.Weil.Twisted.baseChange`, `DetCohomology.Weil.Map.baseChange`, with the changes of
  base to them.
-/

open Module TensorProduct

universe u

noncomputable section

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace DetCohomology.Weil

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S] {P : Type u} [CommRing P]
  [Algebra R P]

/-- The inclusion of the functions on the overlap in those over the new base. -/
abbrev overlapMap : P →ₐ[R] S ⊗[R] P :=
  Algebra.TensorProduct.includeRight

section Chart

/-- The change of base of a chart. -/
def Chart.baseChange {u : Pˣ} (C : Chart R u) :
    Chart S (Units.map (overlapMap S : P →ₐ[R] S ⊗[R] P).toMonoidHom u) where
  ring := (Algebra.TensorProduct.map (AlgHom.id S S) C.ring.val).range
  rank := C.rank
  basis := Algebra.TensorProduct.basis S C.basis
  basis_apply i k := by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, C.basis_apply,
      ← map_zpow]
    exact map_mul (overlapMap S : P →ₐ[R] S ⊗[R] P) _ _
  mem_iff p := by
    constructor
    · rintro ⟨z, rfl⟩ i k hk
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s q =>
        simp [Algebra.TensorProduct.basis_repr_tmul, (C.mem_iff q.1).1 q.2 i k hk]
      | add a b ha hb => simp_all
    · intro h
      rw [← (Algebra.TensorProduct.basis S C.basis).linearCombination_repr p,
        Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun ⟨i, k⟩ hx ↦ Subalgebra.smul_mem _ ?_ _
      refine ⟨1 ⊗ₜ ⟨C.basis (i, k), C.basis_mem (not_lt.1 fun hk ↦
        Finsupp.mem_support_iff.1 hx (h i k hk)) i⟩, ?_⟩
      simp

theorem Chart.spans_baseChange {u : Pˣ} (C : Chart R u) :
    Spans S (overlapMap S : P →ₐ[R] S ⊗[R] P) (C.ring : Set P)
      ((C.baseChange S).ring : Set (S ⊗[R] P)) where
  mapsTo x hx := ⟨1 ⊗ₜ ⟨x, hx⟩, by simp⟩
  mem_span y hy := by
    obtain ⟨z, rfl⟩ := hy
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s q =>
      have : (Algebra.TensorProduct.map (AlgHom.id S S) C.ring.val).toRingHom (s ⊗ₜ q) =
          s • overlapMap S (q : P) := by
        simp [TensorProduct.smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, q.2, rfl⟩)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The change of base of two charts. -/
def Charts.baseChange (Q : Charts R P) : Charts S (S ⊗[R] P) where
  t := Units.map (overlapMap S : P →ₐ[R] S ⊗[R] P).toMonoidHom Q.t
  zero := Q.zero.baseChange S
  infty := Q.infty.baseChange S

/-- The map to the change of base of two charts. -/
def Charts.baseChangeHom (Q : Charts R P) : Q.Hom S (Q.baseChange S) where
  φ := overlapMap S
  isBaseChange := TensorProduct.isBaseChange R P S
  map_t := rfl
  zero := Q.zero.spans_baseChange S
  infty := Q.infty.spans_baseChange S

end Chart

section Module

/-- The change of base of the sections on the overlap. -/
def Obj.baseChange (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {P : Type u} [CommRing P]
    [Algebra R P] (M : Obj P) : Obj (S ⊗[R] P) :=
  ⟨(S ⊗[R] P) ⊗[P] M.carrier⟩

/-- The change of base of a map of sections on the overlap. -/
def mapOverlap {M : Obj P} {N : Obj P} (σ : M.carrier →ₗ[P] N.carrier) :
    (M.baseChange R S).carrier →ₗ[S ⊗[R] P] (N.baseChange R S).carrier :=
  σ.baseChange (S ⊗[R] P)

/-- The sections on the overlap in those over the new base. -/
def Obj.baseChangeHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {P : Type u}
    [CommRing P] [Algebra R P] (M : Obj P) :
    BaseMap S (overlapMap S : P →ₐ[R] S ⊗[R] P) M (M.baseChange R S) where
  toLin :=
    { toFun := fun m ↦ (1 : S ⊗[R] P) ⊗ₜ[P] m
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun c m ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul P c m, TensorProduct.tmul_smul,
          ← algebraMap_smul (S ⊗[R] P) (algebraMap R P c), ← IsScalarTower.algebraMap_apply]
        rfl }
  map_smul p m := by
    show (1 : S ⊗[R] P) ⊗ₜ[P] (p • m) = _
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (S ⊗[R] P) p]
    rfl
  isBaseChange := by
    refine IsBaseChange.of_equiv
      { (Algebra.IsPushout.cancelBaseChange R S P (S ⊗[R] P) M.carrier).symm.toAddEquiv with
        map_smul' := fun c z ↦ ?_ } fun m ↦ ?_
    · show (Algebra.IsPushout.cancelBaseChange R S P (S ⊗[R] P) M.carrier).symm (c • z) =
        algebraMap S (S ⊗[R] P) c •
          (Algebra.IsPushout.cancelBaseChange R S P (S ⊗[R] P) M.carrier).symm z
      rw [map_smul, algebraMap_smul]
    · show (Algebra.IsPushout.cancelBaseChange R S P (S ⊗[R] P) M.carrier).symm (1 ⊗ₜ m) = _
      rw [← Algebra.IsPushout.cancelBaseChange_tmul R S P (S ⊗[R] P) M.carrier m,
        LinearEquiv.symm_apply_apply]
      rfl

/-- Every section over the new base is a sum of multiples of old sections. -/
theorem Obj.baseChange_induction {M : Obj P} {motive : (M.baseChange R S).carrier → Prop}
    (x : (M.baseChange R S).carrier) (zero : motive 0)
    (smul : ∀ (a : S ⊗[R] P) (m : M.carrier), motive (a • (M.baseChangeHom R S).toLin m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  TensorProduct.induction_on x zero
    (fun a m ↦ by
      have h : a • ((1 : S ⊗[R] P) ⊗ₜ[P] m) = a ⊗ₜ[P] m := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact h ▸ smul a m)
    add

variable {A : Subalgebra R P} {M : Obj P}

/-- The sections on a chart spanned by those of the old one. -/
def spanOverlap (A' : Subalgebra S (S ⊗[R] P)) (U : Submodule A M.carrier) :
    Submodule A' (M.baseChange R S).carrier :=
  Submodule.span A' ((M.baseChangeHom R S).toLin '' U)

theorem spans_spanOverlap {A' : Subalgebra S (S ⊗[R] P)}
    (hA : Spans S (overlapMap S : P →ₐ[R] S ⊗[R] P) (A : Set P) (A' : Set (S ⊗[R] P)))
    (U : Submodule A M.carrier) :
    Spans S (M.baseChangeHom R S).toLin (U : Set M.carrier)
      (spanOverlap S A' U : Set (M.baseChange R S).carrier) where
  mapsTo x hx := Submodule.subset_span ⟨x, hx, rfl⟩
  mem_span y hy := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Spans.smul_mem (M.baseChangeHom R S).map_smul hA U c.2 ha

/-- The change of base of a form. -/
def formOverlap (φ : M.carrier →ₗ[P] P) : (M.baseChange R S).carrier →ₗ[S ⊗[R] P] S ⊗[R] P :=
  ((Algebra.linearMap P (S ⊗[R] P)).comp φ).liftBaseChange (S ⊗[R] P)

@[simp]
theorem formOverlap_apply (φ : M.carrier →ₗ[P] P) (m : M.carrier) :
    formOverlap S φ ((M.baseChangeHom R S).toLin m) = overlapMap S (φ m) :=
  (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)

theorem formOverlap_mem (φ : M.carrier →ₗ[P] P) {U : Submodule A M.carrier}
    (hφ : ∀ x ∈ U, φ x ∈ A) {A' : Subalgebra S (S ⊗[R] P)}
    (hA : ∀ a ∈ A, overlapMap S a ∈ A') {x : (M.baseChange R S).carrier}
    (hx : x ∈ spanOverlap S A' U) : formOverlap S φ x ∈ A' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [formOverlap_apply]
    exact hA _ (hφ w hw)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul]
    exact mul_mem c.2 ha

theorem hom_ext_overlap {N : Type*} [AddCommGroup N] [Module (S ⊗[R] P) N]
    {f g : (M.baseChange R S).carrier →ₗ[S ⊗[R] P] N}
    (h : ∀ m, f ((M.baseChangeHom R S).toLin m) = g ((M.baseChangeHom R S).toLin m)) : f = g :=
  LinearMap.ext fun x ↦ by
    induction x using Obj.baseChange_induction with
    | zero => rw [map_zero, map_zero]
    | smul a m => rw [map_smul, map_smul, h]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The change of base of local frames. -/
def Cover.baseChange {A' : Subalgebra S (S ⊗[R] P)} (hA : ∀ a ∈ A, overlapMap S a ∈ A')
    {U : Submodule A M.carrier} {n : ℕ} (K : Cover A U n) :
    Cover A' (spanOverlap S A' U) n where
  size := K.size
  f k := ⟨overlapMap S (K.f k : P), hA _ (K.f k).2⟩
  span_f := by
    obtain ⟨c, hc⟩ := K.exists_coeff
    refine (Ideal.eq_top_iff_one _).2 ((Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun k ↦ ⟨overlapMap S (c k : P), hA _ (c k).2⟩, Subtype.ext ?_⟩)
    have := congrArg (fun a : A ↦ overlapMap (R := R) S (a : P)) hc
    simpa [Algebra.TensorProduct.one_def] using this
  e k j := (M.baseChangeHom R S).toLin (K.e k j)
  e_mem k j := Submodule.subset_span ⟨_, K.e_mem k j, rfl⟩
  φ k j := formOverlap S (K.φ k j)
  φ_mem k j _ hx := formOverlap_mem S _ (K.φ_mem k j) hA hx
  φ_e k i j := by
    rw [formOverlap_apply, K.φ_e]
    split <;> simp
  smul_eq k x := by
    have h : overlapMap (R := R) S (K.f k : P) • (LinearMap.id :
        (M.baseChange R S).carrier →ₗ[S ⊗[R] P] (M.baseChange R S).carrier) =
        ∑ j, (formOverlap S (K.φ k j)).smulRight ((M.baseChangeHom R S).toLin (K.e k j)) := by
      refine hom_ext_overlap S fun m ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← (M.baseChangeHom R S).map_smul, K.smul_eq,
        map_sum]
      simp [(M.baseChangeHom R S).map_smul]
    have h' := LinearMap.congr_fun h x
    rw [LinearMap.coe_sum, Finset.sum_apply] at h'
    exact h'

end Module

section Bilinear

variable {M N O : Obj P}

/-- The change of base of a product. -/
def productOverlap (β : M.carrier →ₗ[P] N.carrier →ₗ[P] O.carrier) :
    (M.baseChange R S).carrier →ₗ[S ⊗[R] P] (N.baseChange R S).carrier →ₗ[S ⊗[R] P]
      (O.baseChange R S).carrier :=
  LinearMap.liftBaseChange (S ⊗[R] P)
    ({ toFun := fun m ↦ mapOverlap S (β m)
       map_add' := fun m m' ↦ by
         show LinearMap.baseChange _ _ = LinearMap.baseChange _ _ + LinearMap.baseChange _ _
         rw [map_add, LinearMap.baseChange_add]
         rfl
       map_smul' := fun p m ↦ by
         show LinearMap.baseChange _ _ = p • LinearMap.baseChange _ _
         rw [map_smul, LinearMap.baseChange_smul]
         rfl } :
      M.carrier →ₗ[P] (N.baseChange R S).carrier →ₗ[S ⊗[R] P]
        (O.baseChange R S).carrier)

theorem productOverlap_apply (β : M.carrier →ₗ[P] N.carrier →ₗ[P] O.carrier) (m : M.carrier)
    (n : N.carrier) :
    productOverlap S β ((M.baseChangeHom R S).toLin m) ((N.baseChangeHom R S).toLin n) =
      (O.baseChangeHom R S).toLin (β m n) := by
  refine (LinearMap.congr_fun ((LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)) _).trans ?_
  exact LinearMap.baseChange_tmul _ _ _

theorem product_ext {Z : Type*} [AddCommGroup Z] [Module (S ⊗[R] P) Z]
    {B B' : (M.baseChange R S).carrier →ₗ[S ⊗[R] P] (N.baseChange R S).carrier →ₗ[S ⊗[R] P] Z}
    (h : ∀ m n, B ((M.baseChangeHom R S).toLin m) ((N.baseChangeHom R S).toLin n) =
      B' ((M.baseChangeHom R S).toLin m) ((N.baseChangeHom R S).toLin n)) : B = B' :=
  hom_ext_overlap S fun m ↦ hom_ext_overlap S (h m)

end Bilinear

section Wedge

variable {r : ℕ} {M K : Obj P}

/-- The map to the exterior algebra over the new base. -/
def wedgeMap : (M.baseChange R S).carrier →ₗ[S ⊗[R] P]
    (S ⊗[R] P) ⊗[P] ExteriorAlgebra P M.carrier :=
  (ExteriorAlgebra.ι P).baseChange (S ⊗[R] P)

theorem wedgeMap_sq (x : (M.baseChange R S).carrier) :
    wedgeMap S x * wedgeMap S x = 0 := by
  have h1 : ∀ m : M.carrier, wedgeMap S ((M.baseChangeHom R S).toLin m) =
      (1 : S ⊗[R] P) ⊗ₜ[P] ExteriorAlgebra.ι P m := fun m ↦ LinearMap.baseChange_tmul _ _ _
  have hswap : ∀ x y : (M.baseChange R S).carrier,
      wedgeMap S x * wedgeMap S y + wedgeMap S y * wedgeMap S x = 0 := by
    intro x y
    induction x using Obj.baseChange_induction with
    | zero => simp
    | smul a m =>
      induction y using Obj.baseChange_induction with
      | zero => simp
      | smul b n =>
        simp only [map_smul, h1, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm b a,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [← smul_add, ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap,
          TensorProduct.tmul_zero, smul_zero]
      | add y z hy hz => rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hz, add_zero]
    | add y z hy hz => rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hz, add_zero]
  induction x using Obj.baseChange_induction with
  | zero => simp
  | smul a m =>
    simp only [map_smul, h1, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero, smul_zero]
  | add y z hy hz =>
    rw [map_add, mul_add, add_mul, add_mul, hy, hz, zero_add, add_zero, add_comm]
    exact hswap y z

/-- The change of base of a wedge. -/
def wedgeOverlap (α : M.carrier [⋀^Fin r]→ₗ[P] K.carrier) :
    (M.baseChange R S).carrier [⋀^Fin r]→ₗ[S ⊗[R] P] (K.baseChange R S).carrier :=
  (((ExteriorAlgebra.liftAlternating (Pi.single (M := fun i ↦
      M.carrier [⋀^Fin i]→ₗ[P] K.carrier) r α)).baseChange (S ⊗[R] P)).comp
    (ExteriorAlgebra.lift (S ⊗[R] P) ⟨wedgeMap S, wedgeMap_sq S⟩).toLinearMap).compAlternatingMap
    (ExteriorAlgebra.ιMulti (S ⊗[R] P) r)

theorem wedgeOverlap_apply (α : M.carrier [⋀^Fin r]→ₗ[P] K.carrier) (v : Fin r → M.carrier) :
    wedgeOverlap S α (fun i ↦ (M.baseChangeHom R S).toLin (v i)) =
      (K.baseChangeHom R S).toLin (α v) := by
  have h : ExteriorAlgebra.lift (S ⊗[R] P) ⟨wedgeMap S, wedgeMap_sq S⟩
      (ExteriorAlgebra.ιMulti (S ⊗[R] P) r fun i ↦ (M.baseChangeHom R S).toLin (v i)) =
      (1 : S ⊗[R] P) ⊗ₜ[P] ExteriorAlgebra.ιMulti P r v := by
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    show _ = (Algebra.TensorProduct.includeRight : ExteriorAlgebra P M.carrier →ₐ[P]
      (S ⊗[R] P) ⊗[P] ExteriorAlgebra P M.carrier) _
    rw [map_list_prod, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    exact ExteriorAlgebra.lift_ι_apply _ _ _ _
  show LinearMap.baseChange _ _ (ExteriorAlgebra.lift _ _ _) = _
  erw [h]
  rw [LinearMap.baseChange_tmul, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same]
  rfl

end Wedge

variable {r : ℕ} {Q : Charts R P}

/-- The change of base of a bundle with its determinant. -/
def Bundle.baseChange (E : Bundle Q r) : Bundle (Q.baseChange S) r where
  S := ⟨E.S.E.baseChange R S, E.S.K.baseChange R S, wedgeOverlap S E.S.α⟩
  E₀ := spanOverlap S _ E.E₀
  E₁ := spanOverlap S _ E.E₁

/-- The map to the change of base of a bundle. -/
def Bundle.baseChangeHom (E : Bundle Q r) :
    Bundle.Hom (Q.baseChangeHom S) E (E.baseChange S) where
  mapE := E.S.E.baseChangeHom R S
  mapK := E.S.K.baseChangeHom R S
  map_α v := (wedgeOverlap_apply S E.S.α v).symm
  zero := spans_spanOverlap S (Q.zero.spans_baseChange S) E.E₀
  infty := spans_spanOverlap S (Q.infty.spans_baseChange S) E.E₁

section TripleCover

variable {E : Setting P r}

/-- The change of base of the products with a line bundle. -/
abbrev Triple.baseChange (T : Triple E) :
    Triple (⟨E.E.baseChange R S, E.K.baseChange R S, wedgeOverlap S E.α⟩ :
      Setting (S ⊗[R] P) r) :=
  ⟨T.Y.baseChange R S, T.X.baseChange R S, T.Z.baseChange R S, productOverlap S T.β,
    productOverlap S T.γ⟩

variable {T : Triple E} {A : Subalgebra R P} {SE : Submodule A E.E.carrier}
  {SY : Submodule A T.Y.carrier} {A' : Subalgebra S (S ⊗[R] P)}

/-- The change of base of frames of a bundle and a line bundle. -/
def TripleCover.baseChange (hA : ∀ a ∈ A, overlapMap S a ∈ A') (K : TripleCover T SE SY) :
    TripleCover (T.baseChange S) (spanOverlap S A' SE) (spanOverlap S A' SY) where
  coverE := K.coverE.baseChange S hA
  l k := (T.Y.baseChangeHom R S).toLin (K.l k)
  l_mem k := Submodule.subset_span ⟨_, K.l_mem k, rfl⟩
  ψ k := formOverlap S (K.ψ k)
  ψ_mem k _ hy := formOverlap_mem S _ (K.ψ_mem k) hA hy
  ψ_l k := (formOverlap_apply S _ _).trans (congrArg (overlapMap S) (K.ψ_l k))
  smul_eqY k y := by
    change Fin K.coverE.size at k
    have h : overlapMap (R := R) S (K.coverE.f k : P) • (LinearMap.id :
        (T.Y.baseChange R S).carrier →ₗ[S ⊗[R] P] (T.Y.baseChange R S).carrier) =
        (formOverlap S (K.ψ k)).smulRight ((T.Y.baseChangeHom R S).toLin (K.l k)) := by
      refine hom_ext_overlap S fun m ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← (T.Y.baseChangeHom R S).map_smul, K.smul_eqY]
      simp [(T.Y.baseChangeHom R S).map_smul]
    exact LinearMap.congr_fun h y
  ξ k j := formOverlap S (K.ξ k j)
  ξ_β k j v y := by
    change Fin K.coverE.size at k
    have h : (productOverlap S T.β).compr₂ (formOverlap S (K.ξ k j)) =
        (LinearMap.mul (S ⊗[R] P) (S ⊗[R] P)).compl₁₂ (formOverlap S (K.coverE.φ k j))
          (formOverlap S (K.ψ k)) := by
      refine product_ext S fun m n ↦ ?_
      simp [productOverlap_apply, K.ξ_β]
    exact LinearMap.congr_fun (LinearMap.congr_fun h v) y
  smul_eqX k x := by
    change Fin K.coverE.size at k
    have h : (overlapMap (R := R) S (K.coverE.f k : P)) ^ 2 • (LinearMap.id :
        (T.X.baseChange R S).carrier →ₗ[S ⊗[R] P] (T.X.baseChange R S).carrier) =
        ∑ j, (formOverlap S (K.ξ k j)).smulRight (productOverlap S T.β
          ((E.E.baseChangeHom R S).toLin (K.coverE.e k j))
          ((T.Y.baseChangeHom R S).toLin (K.l k))) := by
      refine hom_ext_overlap S fun m ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_pow, ← (T.X.baseChangeHom R S).map_smul,
        K.smul_eqX, map_sum]
      simp [productOverlap_apply, (T.X.baseChangeHom R S).map_smul]
    have h' := LinearMap.congr_fun h x
    rw [LinearMap.coe_sum, Finset.sum_apply] at h'
    exact h'
  η k := formOverlap S (K.η k)
  η_α k v := by
    change Fin K.coverE.size at k
    have h : (formOverlap (R := R) S (K.η k)).compAlternatingMap (wedgeOverlap (R := R) S E.α) =
        Matrix.detRowAlternating.compLinearMap
          (LinearMap.pi fun i ↦ formOverlap (R := R) S (K.coverE.φ k i)) := by
      refine AlternatingMap.coe_multilinearMap_injective (MultilinearMap.ext_of_span_eq_top
        (g := fun _ m ↦ (E.E.baseChangeHom R S).toLin m) (fun _ ↦ ?_) fun w ↦ ?_)
      · refine eq_top_iff.2 fun x hx ↦ ?_
        clear hx
        induction x using Obj.baseChange_induction with
        | zero => exact zero_mem _
        | smul a m => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
        | add a b ha hb => exact add_mem ha hb
      · show formOverlap S (K.η k) (wedgeOverlap S E.α _) = Matrix.det _
        rw [wedgeOverlap_apply, formOverlap_apply, K.η_α, AlgHom.map_det, ← Matrix.det_transpose]
        congr 1
        ext i j
        exact (formOverlap_apply S _ _).symm
    refine (AlternatingMap.congr_fun h v).trans ?_
    exact (Matrix.det_transpose _).symm
  smul_eqK k z := by
    change Fin K.coverE.size at k
    have h : (overlapMap (R := R) S (K.coverE.f k : P)) ^ r • (LinearMap.id :
        (E.K.baseChange R S).carrier →ₗ[S ⊗[R] P] (E.K.baseChange R S).carrier) =
        (formOverlap S (K.η k)).smulRight (wedgeOverlap S E.α
          fun j ↦ (E.E.baseChangeHom R S).toLin (K.coverE.e k j)) := by
      refine hom_ext_overlap S fun m ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_pow, ← (E.K.baseChangeHom R S).map_smul,
        K.smul_eqK, wedgeOverlap_apply]
      simp [(E.K.baseChangeHom R S).map_smul]
    exact LinearMap.congr_fun h z
  ζ k := formOverlap S (K.ζ k)
  ζ_γ k z y := by
    change Fin K.coverE.size at k
    have h : (productOverlap S T.γ).compr₂ (formOverlap S (K.ζ k)) =
        (LinearMap.mul (S ⊗[R] P) (S ⊗[R] P)).compl₁₂ (formOverlap S (K.η k))
          (formOverlap S (K.ψ k)) := by
      refine product_ext S fun m n ↦ ?_
      simp [productOverlap_apply, K.ζ_γ]
    exact LinearMap.congr_fun (LinearMap.congr_fun h z) y
  smul_eqZ k z := by
    change Fin K.coverE.size at k
    have h : (overlapMap (R := R) S (K.coverE.f k : P)) ^ (r + 1) • (LinearMap.id :
        (T.Z.baseChange R S).carrier →ₗ[S ⊗[R] P] (T.Z.baseChange R S).carrier) =
        (formOverlap S (K.ζ k)).smulRight (productOverlap S T.γ
          (wedgeOverlap S E.α fun j ↦ (E.E.baseChangeHom R S).toLin (K.coverE.e k j))
          ((T.Y.baseChangeHom R S).toLin (K.l k))) := by
      refine hom_ext_overlap S fun m ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_pow, ← (T.Z.baseChangeHom R S).map_smul,
        K.smul_eqZ, wedgeOverlap_apply]
      simp [productOverlap_apply, (T.Z.baseChangeHom R S).map_smul]
    exact LinearMap.congr_fun h z

end TripleCover

variable {E : Bundle Q r}

/-- The change of base of a line bundle with its twists. -/
def Twisted.baseChange (L : Twisted E) : Twisted (E.baseChange S) where
  T := L.T.baseChange S
  Y₀ := spanOverlap S _ L.Y₀
  Y₁ := spanOverlap S _ L.Y₁
  cover₀ := L.cover₀.baseChange S (Q.zero.spans_baseChange S).mapsTo
  cover₁ := L.cover₁.baseChange S (Q.infty.spans_baseChange S).mapsTo

/-- The map to the change of base of a line bundle. -/
def Twisted.baseChangeHom (L : Twisted E) :
    Twisted.Hom (E.baseChangeHom S) L (L.baseChange S) where
  mapY := L.T.Y.baseChangeHom R S
  mapX := L.T.X.baseChangeHom R S
  mapZ := L.T.Z.baseChangeHom R S
  map_β v y := (productOverlap_apply S L.T.β v y).symm
  map_γ z y := (productOverlap_apply S L.T.γ z y).symm
  zero := spans_spanOverlap S (Q.zero.spans_baseChange S) L.Y₀
  infty := spans_spanOverlap S (Q.infty.spans_baseChange S) L.Y₁

theorem mapOverlap_apply {M N : Obj P} (σ : M.carrier →ₗ[P] N.carrier) (m : M.carrier) :
    mapOverlap S σ ((M.baseChangeHom R S).toLin m) = (N.baseChangeHom R S).toLin (σ m) :=
  LinearMap.baseChange_tmul _ _ _

theorem mapOverlap_mem {M N : Obj P} (σ : M.carrier →ₗ[P] N.carrier) {A : Subalgebra R P}
    {A' : Subalgebra S (S ⊗[R] P)} {U : Submodule A M.carrier} {V : Submodule A N.carrier}
    (hσ : ∀ x ∈ U, σ x ∈ V) {x : (M.baseChange R S).carrier} (hx : x ∈ spanOverlap S A' U) :
    mapOverlap S σ x ∈ spanOverlap S A' V := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [mapOverlap_apply]
    exact Submodule.subset_span ⟨_, hσ w hw, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, map_smul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ c ha

variable {L L₂ : Twisted E}

/-- The change of base of a map of line bundles. -/
def Map.baseChange (f : Map L L₂) : Map (L.baseChange S) (L₂.baseChange S) where
  σ :=
    { Y := mapOverlap S f.σ.Y
      X := mapOverlap S f.σ.X
      Z := mapOverlap S f.σ.Z
      map_β := fun v y ↦ by
        have h : (productOverlap S L.T.β).compr₂ (mapOverlap S f.σ.X) =
            (productOverlap S L₂.T.β).compl₁₂ LinearMap.id (mapOverlap (R := R) S f.σ.Y) := by
          refine product_ext S fun m n ↦ ?_
          simp [productOverlap_apply, mapOverlap_apply, f.σ.map_β]
        exact LinearMap.congr_fun (LinearMap.congr_fun h v) y
      map_γ := fun z y ↦ by
        have h : (productOverlap S L.T.γ).compr₂ (mapOverlap S f.σ.Z) =
            (productOverlap S L₂.T.γ).compl₁₂ LinearMap.id (mapOverlap (R := R) S f.σ.Y) := by
          refine product_ext S fun m n ↦ ?_
          simp [productOverlap_apply, mapOverlap_apply, f.σ.map_γ]
        exact LinearMap.congr_fun (LinearMap.congr_fun h z) y }
  mapsTo₀ _ hy := mapOverlap_mem S _ f.mapsTo₀ hy
  mapsTo₁ _ hy := mapOverlap_mem S _ f.mapsTo₁ hy

theorem Map.comm_baseChange (f : Map L L₂) :
    Map.Comm (L.baseChangeHom S) (L₂.baseChangeHom S) f (f.baseChange S) :=
  ⟨fun x ↦ (mapOverlap_apply S f.σ.Y x).symm, fun x ↦ (mapOverlap_apply S f.σ.X x).symm,
    fun x ↦ (mapOverlap_apply S f.σ.Z x).symm⟩

end DetCohomology.Weil
