/-
The morphisms from the empty smoothing in the category of dotted cobordisms, evaluated by
Khovanov's topological field theory.
-/
import Canon.Lemmas.BarNatan.DottedFunctor
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Evaluating the morphisms out of the empty smoothing

Let `O₀` be a smoothing without boundary points and without loops.  Khovanov's topological
field theory on dotted cobordisms sends a morphism from `O₀` to `O'` in `BarNatan.Cob3Dotl R 0`
to a vector of the free module on the states of `O'`: `BarNatan.dottedEval`.  This map is
linear and natural in `O'`.  It sends a family of disks, one bounded by each loop of `O'`, those
bounded by the loops of a set `T` carrying one dot each, to the basis vector of the state `T`
(`BarNatan.dottedEval_homMk_of_disks`).  Hence, as soon as these families of disks span the
morphisms from `O₀` to `O'`, the evaluation is an isomorphism
(`BarNatan.dottedEval_bijective`), and the tautological functor of the morphisms out of `O₀` is
isomorphic to Khovanov's topological field theory (`BarNatan.dottedEvalIso`).
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The evaluation of the morphisms from `O₀` to `O'` in `Cob3Dotl R 0`: a morphism is sent to
the image under Khovanov's topological field theory of the basis vector of the state of `O₀` in
which every loop carries `v₊`.  When `O₀` has no loop, this is its only state. -/
noncomputable def dottedEval (O₀ O' : Smoothing 0) :
    (Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O') →ₗ[R] (Finset O'.Loop → R) where
  toFun f := ((dottedFunctor R).map f).hom (Pi.single (∅ : Finset O₀.Loop) (1 : R))
  map_add' f g := by
    rw [Functor.map_add]
    rfl
  map_smul' r f := by
    rw [Functor.map_smul]
    rfl

variable {R}

/-- The evaluation is natural: composing with a morphism applies its linear map. -/
theorem dottedEval_comp {O₀ O' O'' : Smoothing 0} (f : Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O')
    (g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O'') :
    dottedEval R O₀ O'' (f ≫ g) = ((dottedFunctor R).map g).hom (dottedEval R O₀ O' f) := by
  change ((dottedFunctor R).map (f ≫ g)).hom _ = _
  rw [Functor.map_comp]
  rfl

/-- The evaluation of a dotted cobordism is the row of its matrix at the state in which every
loop of the bottom carries `v₊`. -/
theorem dottedEval_homMk {O₀ O' : Smoothing 0} (C : DottedCobordism O₀ O')
    (S' : Finset O'.Loop) :
    dottedEval R O₀ O' (Cob3Dotl.homMk R C) S' = ((C.dottedEntry ∅ S' : ℤ) : R) := by
  refine (dottedFunctor_map_homMk R C (Pi.single ∅ 1) S').trans ?_
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by
    rw [Pi.single_eq_of_ne hS, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same, one_mul]

/-- The ports of a cobordism from a smoothing without loops to a smoothing without boundary
points are the loops of the top. -/
def DottedCobordism.topPortEquiv (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] :
    O'.Loop ≃ Port O₀ O' where
  toFun := fun l => Sum.inr (Sum.inr l)
  invFun := fun x => match x with
    | Sum.inl i => i.elim0
    | Sum.inr (Sum.inl l) => isEmptyElim l
    | Sum.inr (Sum.inr l) => l
  left_inv := fun _ => rfl
  right_inv := fun x => by
    rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    · rfl

/-- The matrix entries of a family of dotted disks: for a dotted cobordism from a smoothing
without loops all of whose components are disks, each bounded by one loop of the top, the entry
at a state `S'` is the product over the loops `l` of the factor of a disk with the dots of `l`,
marked when `l` carries `v₊`. -/
theorem DottedCobordism.dottedEntry_of_disks {O₀ O' : Smoothing 0} [IsEmpty O₀.Loop]
    (C : DottedCobordism O₀ O') (hrel : ∀ x y, C.rel.r x y ↔ x = y) (hgenus : ∀ x, C.genus x = 0)
    (hclosed : C.closed = 0) (S' : Finset O'.Loop) :
    C.dottedEntry ∅ S' =
      ∏ l : O'.Loop, DottedCobordism.dotFactor 0 (C.dots (Sum.inr (Sum.inr l)))
        (if l ∈ S' then 0 else 1) := by
  classical
  rw [DottedCobordism.dottedEntry_eq_prod_label C id (fun _ => 0) C.dots hrel hgenus
    (fun _ => rfl), hclosed, Multiset.map_zero, Multiset.prod_zero, mul_one, Finset.image_id]
  rw [← Equiv.prod_comp (DottedCobordism.topPortEquiv O₀ O')]
  refine Finset.prod_congr rfl fun l _ => ?_
  change DottedCobordism.dotFactor 0 (C.dots (Sum.inr (Sum.inr l)))
    (((∅ : Finset O₀.Loop).filter fun l' =>
      (Sum.inr (Sum.inl l') : Port O₀ O') = Sum.inr (Sum.inr l)).card +
      (S'ᶜ.filter fun l' => (Sum.inr (Sum.inr l') : Port O₀ O') = Sum.inr (Sum.inr l)).card) = _
  have h2 : S'ᶜ.filter (fun l' => (Sum.inr (Sum.inr l') : Port O₀ O') = Sum.inr (Sum.inr l)) =
      if l ∈ S' then ∅ else {l} := by
    ext m
    have he : (Sum.inr (Sum.inr m) : Port O₀ O') = Sum.inr (Sum.inr l) ↔ m = l :=
      ⟨fun h => Sum.inr_injective (Sum.inr_injective h), fun h => by rw [h]⟩
    rw [Finset.mem_filter, Finset.mem_compl, he]
    split_ifs with hl
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro hm rfl
      exact hm hl
    · rw [Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hl, h⟩⟩
  rw [Finset.filter_empty, h2, Finset.card_empty, zero_add]
  congr 1
  split_ifs <;> simp

/-- A family of disks, those bounded by the loops of a set `T` carrying one dot each and the
others none, has a single nonzero matrix entry, which is `1`, at the state `T`: the dotted
disks carry `v₋` and the disks without dot carry `v₊`. -/
theorem DottedCobordism.dottedEntry_of_disks_eq {O₀ O' : Smoothing 0} [IsEmpty O₀.Loop]
    (C : DottedCobordism O₀ O') (hrel : ∀ x y, C.rel.r x y ↔ x = y) (hgenus : ∀ x, C.genus x = 0)
    (hclosed : C.closed = 0) (T : Finset O'.Loop) [DecidablePred (· ∈ T)]
    (hdots : ∀ l, C.dots (Sum.inr (Sum.inr l)) = if l ∈ T then 1 else 0) (S' : Finset O'.Loop) :
    C.dottedEntry ∅ S' = if S' = T then 1 else 0 := by
  classical
  rw [DottedCobordism.dottedEntry_of_disks C hrel hgenus hclosed]
  have key : ∀ l : O'.Loop, DottedCobordism.dotFactor 0 (C.dots (Sum.inr (Sum.inr l)))
      (if l ∈ S' then 0 else 1) = if (l ∈ S' ↔ l ∈ T) then 1 else 0 := by
    intro l
    rw [hdots, DottedCobordism.dotFactor]
    by_cases h1 : l ∈ S' <;> by_cases h2 : l ∈ T <;> simp [h1, h2]
  rw [Finset.prod_congr rfl fun l _ => key l]
  by_cases hS : S' = T
  · rw [if_pos hS, hS]
    exact Finset.prod_eq_one fun l _ => if_pos Iff.rfl
  · rw [if_neg hS]
    obtain ⟨l, hl⟩ : ∃ l, ¬ (l ∈ S' ↔ l ∈ T) := by
      by_contra hcon
      exact hS (Finset.ext fun l => not_not.1 fun hl => hcon ⟨l, hl⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

/-- The evaluation sends a family of disks with dots on the loops of `T` to the basis vector of
the state `T`. -/
theorem dottedEval_homMk_of_disks {O₀ O' : Smoothing 0} [IsEmpty O₀.Loop]
    (C : DottedCobordism O₀ O') (hrel : ∀ x y, C.rel.r x y ↔ x = y) (hgenus : ∀ x, C.genus x = 0)
    (hclosed : C.closed = 0) (T : Finset O'.Loop) [DecidablePred (· ∈ T)]
    (hdots : ∀ l, C.dots (Sum.inr (Sum.inr l)) = if l ∈ T then 1 else 0) :
    dottedEval R O₀ O' (Cob3Dotl.homMk R C) = Pi.single T 1 := by
  funext S'
  rw [dottedEval_homMk, DottedCobordism.dottedEntry_of_disks_eq C hrel hgenus hclosed T hdots,
    Pi.single_apply]
  split_ifs <;> simp

/-- **The evaluation is an isomorphism as soon as the disks span.**  If a family `b` of
morphisms from `O₀` to `O'`, indexed by the states of `O'`, spans all the morphisms and the
evaluation sends `b T` to the basis vector of the state `T`, then the evaluation is bijective:
the morphisms `b T` form a basis of the module of the morphisms from `O₀` to `O'`. -/
theorem dottedEval_bijective {O₀ O' : Smoothing 0}
    (b : Finset O'.Loop → (Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O'))
    (hb : ∀ T, dottedEval R O₀ O' (b T) = Pi.single T 1)
    (hspan : Submodule.span R (Set.range b) = ⊤) :
    Function.Bijective (dottedEval R O₀ O') := by
  classical
  have hrep : ∀ f : Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O',
      f = ∑ T, dottedEval R O₀ O' f T • b T := by
    intro f
    have hf : f ∈ Submodule.span R (Set.range b) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single T (fun T' _ hT' => by
      rw [map_smul, hb, Pi.smul_apply, Pi.single_eq_of_ne hT'.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), map_smul, hb, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [hrep f, hf]
    exact Finset.sum_eq_zero fun T _ => zero_smul R (b T)
  · intro v
    refine ⟨∑ T, v T • b T, ?_⟩
    rw [map_sum]
    funext S
    rw [Finset.sum_apply, Finset.sum_eq_single S (fun T _ hT => by
      rw [map_smul, hb, Pi.smul_apply, Pi.single_eq_of_ne hT.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), map_smul, hb, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]

variable (R)

/-- If the evaluation is bijective at every smoothing, the tautological functor of the
morphisms out of `O₀` is isomorphic to Khovanov's topological field theory on dotted
cobordisms, by the evaluation. -/
noncomputable def dottedEvalIso (O₀ : Smoothing 0)
    (h : ∀ O' : Smoothing 0, Function.Bijective (dottedEval R O₀ O')) :
    (linearCoyoneda R (Cob3Dotl R 0)).obj (Opposite.op (Cob3Dotl.of R O₀)) ≅ dottedFunctor R :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.ofBijective (dottedEval R O₀ (Cob3Dotl.smoothing R X))
      (h (Cob3Dotl.smoothing R X))).toModuleIso)
    fun {X Y} g => ModuleCat.hom_ext (LinearMap.ext fun f =>
      dottedEval_comp (O' := Cob3Dotl.smoothing R X) (O'' := Cob3Dotl.smoothing R Y) f g)

end BarNatan
