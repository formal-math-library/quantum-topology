import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Tensor products with bimodules free from the right

Let `T` be an `(S, R)`-bimodule on a space and `e` a family of sections over `W` such that over
every open `U ⊆ W` each section of `T` is a unique combination `∑ e a · c a`. Then
`(T ⊗_R M)(U)` is the sum of copies of `M(U)` indexed by the family: there is no relation left
between the neighbourhoods of `U`.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.bijective_scatter`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}} {S R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule (𝟙 Y) S R)

/-- An open as a neighbourhood of itself. -/
abbrev selfNhds (U : Opens Y) : Nhds (𝟙 Y) U :=
  ⟨U, fun _ hx => hx⟩

variable {W : Opens Y} {ι : Type u} (e : ι → T.carrier.obj (op W))

/-- The combination `c ↦ ∑ e a · c a` over an open inside `W`. -/
def combination {U : Opens Y} (i : U ⟶ W) :
    (ι →₀ R.obj (op U)) →+ T.carrier.obj (op U) :=
  Finsupp.liftAddHom fun a => AddMonoidHom.mk'
    (fun r => T.act (selfNhds U).2 (MulOpposite.op r) (T.res i (e a)))
    fun r r' => by rw [MulOpposite.op_add, map_add, LinearMap.add_apply]

/-- Each section over an open inside `W` is a unique combination of `e`. -/
def IsFreeBelow : Prop :=
  ∀ (U : Opens Y) (i : U ⟶ W), Function.Bijective (T.combination e i)

variable (M : PresheafOfModules.{u} R)

/-- The map `m ↦ t ⊗ m` over one open. -/
def selfTmul {U : Opens Y} (t : T.carrier.obj (op U)) : M.obj (op U) →+ T.TensorObj M U :=
  AddMonoidHom.mk' (fun m => T.tmul (selfNhds U) t m) fun m n => T.tmul_add (selfNhds U) t m n

/-- The map `m ↦ ∑ e a ⊗ m a` into the tensor product over an open inside `W`. -/
def scatter {U : Opens Y} (i : U ⟶ W) :
    (ι →₀ M.obj (op U)) →+ T.TensorObj M U :=
  Finsupp.liftAddHom fun a => T.selfTmul M (T.res i (e a))

/-- Restriction of a section from a neighbourhood. -/
def resSection {U : Opens Y} (V : Nhds (𝟙 Y) U) : M.obj (op V.1) →+ M.obj (op U) :=
  AddMonoidHom.mk' (fun m => M.map (homOfLE fun _ hx => V.2 hx).op m) fun _ _ => map_add _ _ _

lemma resSection_smul {U : Opens Y} (V : Nhds (𝟙 Y) U) (r : R.obj (op V.1))
    (m : M.obj (op V.1)) :
    resSection M V (r • m) =
      (R.map (homOfLE fun _ hx => V.2 hx).op).hom r • resSection M V m :=
  M.map_smul (homOfLE fun _ hx => V.2 hx).op r m

lemma resSection_map {U : Opens Y} {V V' : Nhds (𝟙 Y) U} (j : V'.1 ⟶ V.1)
    (m : M.obj (op V.1)) : resSection M V' (M.map j.op m) = resSection M V m :=
  (M.map_comp_apply j.op (homOfLE fun _ hx => V'.2 hx).op m).symm

lemma scatter_single {U : Opens Y} (i : U ⟶ W) (a : ι) (m : M.obj (op U)) :
    T.scatter e M i (Finsupp.single a m) = T.tmul (selfNhds U) (T.res i (e a)) m :=
  Finsupp.liftAddHom_apply_single _ a m

lemma combination_single {U : Opens Y} (i : U ⟶ W) (a : ι) (r : R.obj (op U)) :
    T.combination e i (Finsupp.single a r) =
      T.act (selfNhds U).2 (MulOpposite.op r) (T.res i (e a)) :=
  Finsupp.liftAddHom_apply_single _ a r

lemma combination_mul_right {U : Opens Y} (i : U ⟶ W) (V : Nhds (𝟙 Y) U) (r : R.obj (op V.1))
    (c : ι →₀ R.obj (op U)) :
    T.act V.2 (MulOpposite.op r) (T.combination e i c) =
      T.combination e i (c.mapRange
        (fun x => x * (R.map (homOfLE fun _ hx => V.2 hx).op).hom r) (zero_mul _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapRange_zero, map_zero]
  | add c d hc hd =>
    rw [map_add, map_add, hc, hd, ← map_add, ← Finsupp.mapRange_add fun x y => add_mul x y _]
  | single a x =>
    rw [Finsupp.mapRange_single, combination_single, combination_single, MulOpposite.op_mul,
      map_mul, Module.End.mul_apply]
    exact (T.act_map_right (homOfLE fun _ hx => V.2 hx) (selfNhds U).2 r _).symm

lemma scatter_tmul_combination {U : Opens Y} (i : U ⟶ W) (c : ι →₀ R.obj (op U))
    (m : M.obj (op U)) :
    T.tmul (selfNhds U) (T.combination e i c) m =
      T.scatter e M i (c.mapRange (fun x => x • m) (zero_smul _ m)) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapRange_zero, map_zero, map_zero]
    exact (AddMonoidHom.mk' (fun t : T.carrier.obj (op U) => T.tmul (selfNhds U) t m)
      fun t t' => T.add_tmul (selfNhds U) t t' m).map_zero
  | add c d hc hd =>
    rw [map_add, T.add_tmul, hc, hd, ← map_add, ← Finsupp.mapRange_add fun x y => add_smul x y m]
  | single a x => rw [Finsupp.mapRange_single, combination_single, scatter_single, T.act_tmul]

variable {T e} (he : T.IsFreeBelow e) {U : Opens Y} (i : U ⟶ W)

/-- The coordinates of a section over an open inside `W`. -/
def IsFreeBelow.coord : T.carrier.obj (op U) ≃+ (ι →₀ R.obj (op U)) :=
  (AddEquiv.ofBijective (T.combination e i) (he U i)).symm

lemma IsFreeBelow.combination_coord (t : T.carrier.obj (op U)) :
    T.combination e i (he.coord i t) = t :=
  (AddEquiv.ofBijective (T.combination e i) (he U i)).apply_symm_apply t

lemma IsFreeBelow.coord_combination (c : ι →₀ R.obj (op U)) :
    he.coord i (T.combination e i c) = c :=
  (AddEquiv.ofBijective (T.combination e i) (he U i)).symm_apply_apply c

/-- The bilinear map behind the coordinates of a tensor. -/
def IsFreeBelow.coordPairing (V : Nhds (𝟙 Y) U) :
    T.carrier.obj (op U) →+ M.obj (op V.1) →+ (ι →₀ M.obj (op U)) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
    (fun m => (he.coord i t).mapRange
      (fun x => x • resSection M V m) (zero_smul _ _))
    fun m n => Finsupp.ext fun a => by
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, map_add, smul_add])
    fun t t' => AddMonoidHom.ext fun m => Finsupp.ext fun a => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Finsupp.mapRange_apply,
        map_add, Finsupp.add_apply, add_smul]

attribute [local instance] Classical.decEq

/-- The coordinates of a tensor, on the generators. -/
def IsFreeBelow.coordGen : T.TensorGen M U →+ (ι →₀ M.obj (op U)) :=
  DirectSum.toAddMonoid fun V => TensorProduct.liftAddHom (he.coordPairing M i V) fun z t m => by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]

lemma IsFreeBelow.coordGen_gen (V : Nhds (𝟙 Y) U) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) :
    he.coordGen M i (T.gen M V t m) = he.coordPairing M i V t m := by
  change DirectSum.toAddMonoid _ (DirectSum.of _ V _) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

lemma IsFreeBelow.coordPairing_act (V : Nhds (𝟙 Y) U) (r : R.obj (op V.1))
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    he.coordPairing M i V (T.act V.2 (MulOpposite.op r) t) m =
      he.coordPairing M i V t (r • m) := by
  obtain ⟨c, rfl⟩ := (he U i).2 t
  refine Finsupp.ext fun a => ?_
  simp only [IsFreeBelow.coordPairing, AddMonoidHom.mk'_apply]
  rw [T.combination_mul_right, he.coord_combination, he.coord_combination, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, Finsupp.mapRange_apply, resSection_smul, mul_smul]

lemma IsFreeBelow.coordGen_tensorRel (x : T.TensorGen M U) (hx : x ∈ T.tensorRel M U) :
    he.coordGen M i x = 0 := by
  suffices h : ∀ s : S.obj (op U), he.coordGen M i (s • x) = 0 by simpa using h 1
  have hgen : ∀ (s : S.obj (op U)) (V : Nhds (𝟙 Y) U) (t : T.carrier.obj (op U))
      (m : M.obj (op V.1)), s • T.gen M V t m = T.gen M V (s • t) m := fun s V t m => by
    rw [gen, gen, ← map_smul, TensorProduct.smul_tmul']
  refine Submodule.span_induction (p := fun x _ => ∀ s : S.obj (op U),
    he.coordGen M i (s • x) = 0) ?_ (fun s => by rw [smul_zero, map_zero])
    (fun a b _ _ ha hb s => by rw [smul_add, map_add, ha, hb, add_zero])
    (fun a x _ h s => by rw [smul_smul, h]) hx
  rintro _ (⟨V, r, t, m, rfl⟩ | ⟨V, V', j, t, m, rfl⟩) s
  · rw [smul_sub, hgen, hgen, map_sub, he.coordGen_gen, he.coordGen_gen,
      ← he.coordPairing_act M i V r (s • t) m, ← (T.act V.2 (MulOpposite.op r)).map_smul s t,
      sub_self]
  · rw [smul_sub, hgen]
    erw [hgen s V' t (M.map j.op m)]
    rw [map_sub, he.coordGen_gen]
    erw [he.coordGen_gen M i V' (s • t) (M.map j.op m)]
    rw [sub_eq_zero]
    simp only [IsFreeBelow.coordPairing, AddMonoidHom.mk'_apply]
    exact Finsupp.ext fun a => by
      simp only [Finsupp.mapRange_apply, resSection_map]

include he in
/-- Over opens inside `W` the tensor product is the sum of copies of `M` indexed by the family. -/
theorem IsFreeBelow.bijective_scatter : Function.Bijective (T.scatter e M i) := by
  refine ⟨?_, fun x => ?_⟩
  · let ψ : T.TensorObj M U →+ (ι →₀ M.obj (op U)) :=
      QuotientAddGroup.lift (T.tensorRel M U).toAddSubgroup (he.coordGen M i)
        fun x hx => he.coordGen_tensorRel M i x hx
    refine Function.LeftInverse.injective (g := ψ) fun c => ?_
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add c d hc hd => rw [map_add, map_add, hc, hd]
    | single a m =>
      rw [T.scatter_single]
      refine (he.coordGen_gen M i (selfNhds U) _ m).trans ?_
      have hres : T.combination e i (Finsupp.single a 1) = T.res i (e a) := by
        rw [T.combination_single, MulOpposite.op_one, map_one]
        rfl
      simp only [IsFreeBelow.coordPairing, AddMonoidHom.mk'_apply]
      rw [← hres, he.coord_combination, Finsupp.mapRange_single, one_smul]
      refine congrArg _ ?_
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_id (op U))) m
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of V z =>
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl⟩
      | tmul t m =>
        refine ⟨(he.coord i t).mapRange
          (fun r => r • resSection M V m) (zero_smul _ _), ?_⟩
        rw [← T.scatter_tmul_combination e M i, he.combination_coord]
        exact T.tmul_map V (V' := selfNhds U) (homOfLE fun _ hx => V.2 hx) t m
      | add a b ha hb =>
        obtain ⟨c, hc⟩ := ha
        obtain ⟨d, hd⟩ := hb
        exact ⟨c + d, by rw [map_add, map_add, hc, hd]; rfl⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd]; rfl⟩

end ClassicalLanglands.RelativeBimodule
