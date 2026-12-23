/-
Khovanov's topological field theory as a functor on Bar-Natan's cobordism category.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.KhovanovMatrix
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Khovanov's topological field theory on `Cob³/l(∅)`

The matrices of `Canon.Lemmas.BarNatan.KhovanovMatrix` respect the local relations `S`, `T` and
`4Tu`, so they define a functor from `BarNatan.Cob3l 0` to the category of abelian groups: the
topological field theory of Bar-Natan, *Khovanov's homology for tangles and cobordisms*,
Definition 7.1.  A smoothing `O` without boundary points is sent to the free module on its
states, a state being the set of the loops that carry the vector `v₋`.

## Main definitions and results

* `BarNatan.khovanovFunctor : Cob3l 0 ⥤ ModuleCat ℤ`, an additive functor.
* `BarNatan.khovanovFunctor_map_homMk`: a cobordism acts by its matrix of
  `Cobordism.khovanovEntry`.
* `BarNatan.Cob3l.zsmul_id_eq_zero_iff`: no nonzero multiple of the identity of a smoothing
  without boundary points vanishes in `Cob3l 0`.
* `BarNatan.Smoothing.stateDegree`, `BarNatan.Smoothing.statePart`: the grading of the module of a
  smoothing, in which `v₊` has degree `1` and `v₋` has degree `-1`.
* `BarNatan.Cobordism.stateDegree_eq_of_khovanovEntry_ne_zero`: a cobordism shifts the degrees
  by its degree.
-/

open CategoryTheory

namespace BarNatan

/-- The labelling that defines `Cobordism.tube` is the labelling of the tubes in the matrix
computation. -/
theorem tubeLabel_eq_inr_tubeLab {O : Smoothing 0} (a b : Fin 4) (x : Port O (O.addLoops 4)) :
    tubeLabel O a b x = Sum.inr (Cobordism.tubeLab (Equiv.refl (O.Loop ⊕ Fin 4)) a b x) := by
  rcases x with i | l | l | j
  · exact i.elim0
  · rfl
  · rfl
  · rfl

/-- The matrix of Khovanov's topological field theory on a formal combination of cobordisms
between two smoothings without boundary points. -/
noncomputable def Cob3.khovanovMatrix (O O' : Smoothing 0) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ Matrix (Finset O.Loop) (Finset O'.Loop) ℤ :=
  Cobordism.khovanovMatrix O O'

/-- The matrix of a cobordism has Khovanov's entries. -/
theorem Cob3.khovanovMatrix_freeMk {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    Cob3.khovanovMatrix O O' (Cob3.freeMk C) S S' = Cobordism.khovanovEntry C S S' :=
  (Cobordism.khovanovMatrix_single_apply C 1 S S').trans (one_mul _)

/-- Khovanov's matrices are functorial. -/
theorem Cob3.khovanovMatrix_comp {O O' O'' : Smoothing 0} (f : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (g : Cob3.freeOf O' ⟶ Cob3.freeOf O'') :
    Cob3.khovanovMatrix O O'' (f ≫ g) = Cob3.khovanovMatrix O O' f * Cob3.khovanovMatrix O' O'' g :=
  Cobordism.khovanovMatrix_comp f g

/-- The matrix of an identity is the identity matrix. -/
theorem Cob3.khovanovMatrix_id (O : Smoothing 0) :
    Cob3.khovanovMatrix O O (𝟙 (Cob3.freeOf O)) = 1 :=
  Cobordism.khovanovMatrix_single_id O

/-- Khovanov's matrices vanish on the combinations of cobordisms listed in `localGen`. -/
theorem Cob3.khovanovMatrix_eq_zero_of_mem_localGen {O O' : Smoothing 0}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    Cob3.khovanovMatrix O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · ext S S'
    rw [Cob3.khovanovMatrix_freeMk]
    exact Cobordism.khovanovEntry_eq_zero_of_zero_mem_closed C hC S S'
  · ext S S'
    rw [map_sub, map_add, Matrix.sub_apply, Matrix.add_apply, Cob3.khovanovMatrix_freeMk,
      Cob3.khovanovMatrix_freeMk,
      show Cobordism.khovanovEntry (C.addClosed 1) S S' =
        Cobordism.markFactor 1 0 * Cobordism.khovanovEntry C S S' from
        Cobordism.khovanovEntry_cons_closed C 1 S S']
    change (2 : ℤ) * _ - _ = 0
    ring
  · ext S S'
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, map_add, map_neg, Matrix.add_apply, Matrix.neg_apply,
      Cob3.khovanovMatrix_freeMk, Matrix.zero_apply]
    have h := Cobordism.khovanovEntry_fourTu_comp (Equiv.refl (O.Loop ⊕ Fin 4))
      (fun a b => Cobordism.tube O a b)
      (fun a b x y => by
        change tubeLabel O a b x = tubeLabel O a b y ↔ _
        rw [tubeLabel_eq_inr_tubeLab, tubeLabel_eq_inr_tubeLab]
        exact Sum.inr_injective.eq_iff)
      (fun _ _ _ => rfl) (fun _ _ => rfl) D S S'
    omega

/-- Formal combinations of cobordisms that are related by the local relations have the same
matrix. -/
theorem Cob3.khovanovMatrix_eq_of_localRel {O O' : Smoothing 0}
    (f g : Cob3.freeOf O ⟶ Cob3.freeOf O') (h : localRel 0 f g) :
    Cob3.khovanovMatrix O O' f = Cob3.khovanovMatrix O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => Cob3.khovanovMatrix O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h1 : Cob3.khovanovMatrix O O' (a ≫ x ≫ b) =
        Cob3.khovanovMatrix O P a * (Cob3.khovanovMatrix P P' x * Cob3.khovanovMatrix P' O' b) := by
      rw [Cob3.khovanovMatrix_comp, Cob3.khovanovMatrix_comp]
    rw [h1, Cob3.khovanovMatrix_eq_zero_of_mem_localGen hx, Matrix.zero_mul, Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

/-- Khovanov's topological field theory on the formal combinations of cobordisms between
smoothings without boundary points: a smoothing is sent to the free module on its states, and a
combination of cobordisms acts by its matrix. -/
noncomputable def khovanovFree : Free ℤ (Cob3 0) ⥤ ModuleCat ℤ where
  obj X := ModuleCat.of ℤ (Finset (Cob3.smoothing X).Loop → ℤ)
  map {X Y} f := ModuleCat.ofHom
    (Matrix.vecMulLinear (Cob3.khovanovMatrix (Cob3.smoothing X) (Cob3.smoothing Y) f))
  map_id X :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.khovanovMatrix_id (Cob3.smoothing X))).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_one v))
  map_comp {X Y Z} f g :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.khovanovMatrix_comp (O := Cob3.smoothing X) (O' := Cob3.smoothing Y)
        (O'' := Cob3.smoothing Z) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => (Matrix.vecMul_vecMul v _ _).symm))

/-- **Khovanov's topological field theory** on `Cob3l 0`: a smoothing without boundary points
is sent to the free module on its states, a state being the set of the loops that carry `v₋`,
and a cobordism acts by its matrix of `Cobordism.khovanovEntry`. -/
noncomputable def khovanovFunctor : Cob3l 0 ⥤ ModuleCat ℤ :=
  CategoryTheory.Quotient.lift (localRel 0) khovanovFree fun X Y f g h =>
    congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3.khovanovMatrix_eq_of_localRel (O := Cob3.smoothing X) (O' := Cob3.smoothing Y) f g h)

/-- The module of a smoothing is the free module on its states. -/
theorem khovanovFunctor_obj (O : Smoothing 0) :
    khovanovFunctor.obj (Cob3l.of O) = ModuleCat.of ℤ (Finset O.Loop → ℤ) :=
  rfl

/-- A cobordism acts by its matrix of `Cobordism.khovanovEntry`. -/
theorem khovanovFunctor_map_homMk {O O' : Smoothing 0} (C : Cobordism O O')
    (v : Finset O.Loop → ℤ) (S' : Finset O'.Loop) :
    (khovanovFunctor.map (Cob3l.homMk C)).hom v S' =
      ∑ S, v S * Cobordism.khovanovEntry C S S' := by
  change (Matrix.vecMulLinear (Cob3.khovanovMatrix O O' (Cob3.freeMk C))) v S' = _
  rw [Matrix.vecMulLinear_apply]
  exact Finset.sum_congr rfl fun S _ => congrArg (v S * ·) (Cob3.khovanovMatrix_freeMk C S S')

/-- Khovanov's topological field theory is additive on formal combinations of cobordisms. -/
instance khovanovFree_additive : khovanovFree.Additive where
  map_add {X Y f g} :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (map_add (Cob3.khovanovMatrix (Cob3.smoothing X) (Cob3.smoothing Y)) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_add _ _ v))

/-- Khovanov's topological field theory is an additive functor. -/
instance khovanovFunctor_additive : khovanovFunctor.Additive :=
  have : (CategoryTheory.Quotient.functor (localRel 0) ⋙ khovanovFunctor).Additive :=
    { map_add := fun {_ _ f g} => khovanovFree.map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel 0))
    khovanovFunctor

/-- No nonzero multiple of the identity of a smoothing without boundary points vanishes in
`Cob3l 0`: the local relations do not collapse the category. -/
theorem Cob3l.zsmul_id_eq_zero_iff (O : Smoothing 0) (n : ℤ) :
    n • 𝟙 (Cob3l.of O) = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 : (CategoryTheory.Quotient.functor (localRel 0)).map
      (n • Cob3.freeMk (Cobordism.id O)) =
      (CategoryTheory.Quotient.functor (localRel 0)).map 0 := by
    rw [Functor.map_zsmul, Functor.map_zero]
    exact (congrArg (n • ·) (Cob3l.homMk_id O)).trans h
  have h2 := Cob3.khovanovMatrix_eq_of_localRel _ _
    ((CategoryTheory.Quotient.functor_map_eq_iff (localRel 0) _ _).1 h1)
  have h3 := congrFun (congrFun h2 ∅) ∅
  rw [map_zsmul, map_zero, Matrix.smul_apply, Cob3.khovanovMatrix_freeMk,
    Cobordism.khovanovEntry_id, if_pos rfl, Matrix.zero_apply, smul_eq_mul, mul_one] at h3
  exact h3

/-! ### The grading -/

/-- The degree of a state of a smoothing without boundary points, the state being the set `S` of
the loops that carry `v₋`: the number of loops that carry `v₊` minus the number of loops that
carry `v₋`. -/
def Smoothing.stateDegree (O : Smoothing 0) (S : Finset O.Loop) : ℤ :=
  (Fintype.card O.Loop : ℤ) - 2 * S.card

/-- The part of degree `j` of the free abelian group on the states of a smoothing without
boundary points: the combinations of the states of degree `j`. -/
def Smoothing.statePart (O : Smoothing 0) (j : ℤ) : Submodule ℤ (Finset O.Loop → ℤ) where
  carrier := {v | ∀ S, v S ≠ 0 → O.stateDegree S = j}
  add_mem' := by
    intro v w hv hw S hS
    by_cases h : v S = 0
    · exact hw S (by simpa [h] using hS)
    · exact hv S h
  zero_mem' := fun S hS => absurd rfl hS
  smul_mem' := by
    intro n v hv S hS
    exact hv S fun h => hS (by simp [h])

/-- The free abelian group on the states of a smoothing is the direct sum of its parts. -/
theorem Smoothing.isInternal_statePart (O : Smoothing 0) : DirectSum.IsInternal O.statePart := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    have hle : ⨆ (k : ℤ) (_ : k ≠ j), O.statePart k ≤
        { carrier := {w | ∀ S, w S ≠ 0 → O.stateDegree S ≠ j}
          add_mem' := by
            intro v w hv hw S hS
            by_cases h : v S = 0
            · exact hw S (by simpa [h] using hS)
            · exact hv S h
          zero_mem' := fun S hS => absurd rfl hS
          smul_mem' := by
            intro n v hv S hS
            exact hv S fun h => hS (by simp [h]) } :=
      iSup₂_le fun k hk w hw S hS => (hw S hS).trans_ne hk
    funext S
    by_contra hS
    exact hle hv' S hS (hv S hS)
  · rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun S _ => Submodule.mem_iSup_of_mem (O.stateDegree S) ?_
    intro S' hS'
    by_cases h : S' = S
    · rw [h]
    · exact absurd (Pi.single_eq_of_ne h _) hS'

namespace Cobordism

open Finset

variable {O O' : Smoothing 0}

/-- The number of elements of a set of ports is the sum of the numbers of its elements on the
components of a cobordism. -/
theorem sum_card_filter_mem (C : Cobordism O O') (A : Finset (Port O O')) :
    ∑ r ∈ univ.image C.cls, #{p ∈ A | p ∈ r} = A.card := by
  rw [card_eq_sum_card_fiberwise (f := C.cls) (t := univ.image C.cls)
    fun p _ => mem_image_of_mem _ (mem_univ p)]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  congr 1
  ext p
  simp only [mem_filter, C.cls_eq_iff_mem]

/-- The marked loops among some ports, counted as ports. -/
theorem markCount_eq (S : Finset O.Loop) (S' : Finset O'.Loop) (r : Finset (Port O O')) :
    markCount S S' r =
      #{p ∈ (S.image fun l => (Sum.inr (Sum.inl l) : Port O O')) | p ∈ r} +
      #{p ∈ (S'ᶜ.image fun l => (Sum.inr (Sum.inr l) : Port O O')) | p ∈ r} := by
  unfold markCount
  congr 1
  · rw [filter_image,
      card_image_of_injective _ fun a b h => Sum.inl_injective (Sum.inr_injective h)]
  · rw [filter_image,
      card_image_of_injective _ fun a b h => Sum.inr_injective (Sum.inr_injective h)]

/-- Without boundary points, the circles made of some ports are these ports. -/
theorem circleCount_eq (r : Finset (Port O O')) :
    circleCount O O' r = #{p ∈ (univ : Finset (Port O O')) | p ∈ r} := by
  unfold circleCount
  have h0 : (univ.filter fun i : Fin 0 => (Sum.inl i : Port O O') ∈ r) = ∅ :=
    filter_eq_empty_iff.2 fun i => i.elim0
  rw [h0, image_empty, card_empty, zero_add]
  refine card_bij (fun l _ => Sum.inr l) (fun l hl => ?_) (fun _ _ _ _ h => Sum.inr_injective h)
    fun p hp => ?_
  · simpa using hl
  · rcases p with i | l
    · exact i.elim0
    · exact ⟨l, by simpa using hp, rfl⟩

/-- **Khovanov's topological field theory respects the degrees**: a cobordism has a nonzero
matrix entry only between states whose degrees differ by the degree of the cobordism. -/
theorem stateDegree_eq_of_khovanovEntry_ne_zero (C : Cobordism O O') {S : Finset O.Loop}
    {S' : Finset O'.Loop} (h : C.khovanovEntry S S' ≠ 0) :
    O'.stateDegree S' = O.stateDegree S + C.degree := by
  unfold khovanovEntry at h
  have h1 : ∀ r ∈ univ.image C.cls, r.sup C.genus + markCount S S' r = 1 := by
    intro r hr
    by_contra hne
    exact h (mul_eq_zero_of_left (prod_eq_zero hr (if_neg hne)) _)
  have h2 : ∀ g ∈ C.closed, g = 1 := by
    intro g hg
    by_contra hne
    refine h (mul_eq_zero_of_right _ (Multiset.prod_eq_zero ?_))
    exact Multiset.mem_map.2 ⟨g, hg, if_neg (by omega)⟩
  have hclosed : (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
    rw [h2 g hg]
    rfl
  have hsum : ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r =
      ∑ r ∈ univ.image C.cls, (2 * (markCount S S' r : ℤ) - (circleCount O O' r : ℤ)) := by
    refine sum_congr rfl fun r hr => ?_
    have := h1 r hr
    unfold partWeight pointCount
    have h0 : (univ.filter fun i : Fin 0 => (Sum.inl i : Port O O') ∈ r) = ∅ :=
      filter_eq_empty_iff.2 fun i => i.elim0
    rw [h0, card_empty]
    push_cast
    omega
  have hm : ∑ r ∈ univ.image C.cls, (markCount S S' r : ℤ) = (S.card : ℤ) + S'ᶜ.card := by
    simp only [markCount_eq, Nat.cast_add, sum_add_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, C.sum_card_filter_mem, C.sum_card_filter_mem,
      card_image_of_injective _ fun a b h => Sum.inl_injective (Sum.inr_injective h),
      card_image_of_injective _ fun a b h => Sum.inr_injective (Sum.inr_injective h)]
  have hc : ∑ r ∈ univ.image C.cls, (circleCount O O' r : ℤ) =
      (Fintype.card O.Loop : ℤ) + Fintype.card O'.Loop := by
    simp only [circleCount_eq]
    rw [← Nat.cast_sum, C.sum_card_filter_mem, card_univ]
    have : Fintype.card (Port O O') = Fintype.card O.Loop + Fintype.card O'.Loop := by
      simp [Port]
    rw [this]
    push_cast
    ring
  have hcompl : (S'ᶜ.card : ℤ) = Fintype.card O'.Loop - S'.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ S')]
  unfold degree Smoothing.stateDegree
  rw [hclosed, hsum, sum_sub_distrib, ← mul_sum, hm, hc, hcompl]
  ring

end Cobordism

end BarNatan
