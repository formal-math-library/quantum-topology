import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Radical
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusProduct

/-!
# The retraction of a Borel subgroup onto its torus

If multiplication `T × N → B` is injective on functions and the grading of `k[N]` by the
characters of `T` is positive, the functions of degree zero on `B` are those of `T`. This gives
the homomorphism `B → T` that is the identity on `T` and trivial on `N`, and every point of `B`
is a point of `T` times one of `N`.

## Main results

* `HopfAlgebra.BorelTorus.exists_productHom_eq`: functions of `T` are functions on `B`.
* `HopfAlgebra.BorelTorus.exists_torusRetraction`: the retraction, a map of bialgebras.
* `HopfAlgebra.BorelTorus.exists_subgroupPoints_mul_eq`: `B = T N` on points.
-/

noncomputable section

universe u

open Coalgebra TensorProduct WithConv PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.borel.IsHopfIdeal k] [P.radical.IsHopfIdeal k]

omit [P.radical.IsHopfIdeal k] in
/-- The torus normalises the Borel subgroup. -/
theorem isNormalised_borel : CharacterAction.IsNormalised P.torus P.borel := by
  intro R _ _ t g hg a ha
  have ht : ∀ b ∈ P.borel, (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      t).val.ofConv b = 0 := fun b hb => P.torusPoint_apply_eq_zero t hb
  obtain ⟨t', ht'⟩ := exists_subgroupPoints_eq P.borel ht
  obtain ⟨g', rfl⟩ := exists_subgroupPoints_eq P.borel hg
  rw [← ht', ← map_inv, ← map_mul, ← map_mul]
  exact subgroupPoints_vanish _ _ ha

/-- Restriction to `T × N` along multiplication. -/
def productHom : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical) :=
  (Algebra.TensorProduct.map (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)
    (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)).comp
    (Bialgebra.comulAlgHom k (H ⧸ P.borel))

/-- The restriction is injective when the linear map is. -/
theorem productHom_injective
    (h : Function.Injective (TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap
      P.radicalRestriction.toCoalgHom.toLinearMap ∘ₗ comul (R := k) (A := H ⧸ P.borel))) :
    Function.Injective P.productHom := h

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The point `t n` of the Borel subgroup on a function. -/
theorem pointHom_productHom {b : Points k (H ⧸ P.borel) R} {t : Multiplicative X →* R}
    {n : Points k (H ⧸ P.radical) R}
    (hb : subgroupPoints P.borel b =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        subgroupPoints P.radical n) (a : H ⧸ P.borel) :
    pointHom b a = Algebra.TensorProduct.lift (AddMonoidAlgebra.lift k R X t) (pointHom n)
      (fun _ _ => Commute.all _ _) (P.productHom a) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have e := congrArg (fun p : Points k H R => pointHom p a) hb
  simp only [pointHom, subgroupPoints_apply] at e
  refine e.trans ((pointHom_mul _ _ a).trans ?_)
  change _ = Algebra.TensorProduct.lift _ _ _ (Algebra.TensorProduct.map _ _
    (comul (R := k) (Ideal.Quotient.mk P.borel a)))
  rw [show comul (R := k) (Ideal.Quotient.mk P.borel a) = TensorProduct.map
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap (comul a) from
      (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) a).symm]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

omit [P.borel.IsHopfIdeal k] in
/-- A function on the torus, seen on `T × N`, is constant along `N`. -/
theorem lift_includeLeft (t : Multiplicative X →* R) (n : Points k (H ⧸ P.radical) R)
    (f : AddMonoidAlgebra k X) :
    Algebra.TensorProduct.lift (AddMonoidAlgebra.lift k R X t) (pointHom n)
      (fun _ _ => Commute.all _ _) (f ⊗ₜ[k] 1) = AddMonoidAlgebra.lift k R X t f := by
  simp

variable (R) in
/-- The universal point of `T` on `T × N`. -/
def torusFactor : Multiplicative X →* AddMonoidAlgebra k X ⊗[k] R :=
  (Algebra.TensorProduct.includeLeft :
    AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X ⊗[k] R).toMonoidHom.comp
      (AddMonoidAlgebra.of k X)

/-- The universal point of `N` on `T × N`. -/
def radicalFactor :
    Points k (H ⧸ P.radical) (AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)) :=
  Points.ofAlgHom k _ Algebra.TensorProduct.includeRight

/-- On `T × N` the universal point of `B` is the product of those of the factors. -/
theorem subgroupPoints_productHom :
    subgroupPoints P.borel (Points.ofAlgHom k _ P.productHom) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (torusFactor (H ⧸ P.radical)) *
        subgroupPoints P.radical P.radicalFactor := by
  have hB : ∀ a ∈ P.borel, (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      (torusFactor (k := k) (X := X) (H ⧸ P.radical)) *
        subgroupPoints P.radical P.radicalFactor).val.ofConv a = 0 := by
    intro a ha
    obtain ⟨t', ht'⟩ := exists_subgroupPoints_eq P.borel fun b hb =>
      P.torusPoint_apply_eq_zero (torusFactor (k := k) (X := X) (H ⧸ P.radical)) hb
    obtain ⟨n', hn'⟩ := exists_subgroupPoints_eq P.borel fun b hb =>
      subgroupPoints_vanish P.radical P.radicalFactor (P.isUnipotentRadical.1.1 hb)
    rw [← ht', ← hn', ← map_mul]
    exact subgroupPoints_vanish _ _ ha
  obtain ⟨b, hb⟩ := exists_subgroupPoints_eq P.borel hB
  rw [← hb]
  congr 1
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  refine Eq.trans ?_ (P.pointHom_productHom hb a).symm
  have e : Algebra.TensorProduct.lift
      (AddMonoidAlgebra.lift k _ X (torusFactor (k := k) (X := X) (H ⧸ P.radical)))
      (pointHom P.radicalFactor) (fun _ _ => Commute.all _ _) = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (algHom_ext_single fun x => ?_) (AlgHom.ext fun y => ?_)
    · simp [torusFactor]
    · simp [radicalFactor, pointHom, Points.ofAlgHom, pointsMap, universalPoint]
  rw [e]
  rfl

variable [DecidableEq X] {deg : X →+ ℤ}

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- In a positive grading the component of degree zero of a function is its value at the unit. -/
theorem coeff_zero_coaction {A : Type u} [CommRing A] [HopfAlgebra k A]
    (T : CharacterAction k A X) (hA : IsPositiveGrading deg T.grading) (a : A) :
    (T.coaction a).coeff 0 = algebraMap k A (Coalgebra.counit a) := by
  classical
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le (T.coeff_coaction_mem a 0))
  rw [← hc]
  congr 1
  have h0 : Coalgebra.counit (R := k) ((T.coaction a).coeff 0) = c := by
    rw [← hc, Bialgebra.counit_algebraMap]
  conv_rhs => rw [← T.sum_coaction a]
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single 0 (fun x _ hx =>
    hA.counit_eq_zero hx (T.coeff_coaction_mem a x)) (fun h => by
      rw [Finsupp.notMem_support_iff.mp h, map_zero]), h0]

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] in
/-- The coefficient at zero of a point moved by the universal character. -/
theorem coeff_zero_act_of {A C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing C] [Algebra k C]
    (T : CharacterAction k A X) (g : Points k A C) (a : A) :
    (pointHom (T.act (R := AddMonoidAlgebra C X) (AddMonoidAlgebra.of C X)
      (pointsMap k A (S := AddMonoidAlgebra C X) AddMonoidAlgebra.singleZeroAlgHom g)) a).coeff 0 =
      pointHom g ((T.coaction a).coeff 0) := by
  rw [T.pointHom_act_apply, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 0]
  · simp [pointHom, pointsMap, AddMonoidAlgebra.single_mul_single]
  · intro x _ hx
    simp [pointHom, pointsMap, AddMonoidAlgebra.single_mul_single, hx.symm]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h]
    simp

omit [DecidableEq X] in
/-- The point `t n` moved by the universal character is `t` times the moved `n`. -/
theorem subgroupPoints_act_of {C : Type u} [CommRing C] [Algebra k C]
    {b : Points k (H ⧸ P.borel) C} {t : Multiplicative X →* C} {n : Points k (H ⧸ P.radical) C}
    (hb : subgroupPoints P.borel b =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        subgroupPoints P.radical n) :
    subgroupPoints P.borel ((CharacterAction.conjugation P.isNormalised_borel).act
        (R := AddMonoidAlgebra C X) (AddMonoidAlgebra.of C X)
        (pointsMap k _ (S := AddMonoidAlgebra C X) AddMonoidAlgebra.singleZeroAlgHom b)) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (((AddMonoidAlgebra.singleZeroAlgHom : C →ₐ[k] AddMonoidAlgebra C X) :
            C →* AddMonoidAlgebra C X).comp t) *
        subgroupPoints P.radical ((CharacterAction.conjugation P.isNormalised_radical).act
          (R := AddMonoidAlgebra C X) (AddMonoidAlgebra.of C X)
          (pointsMap k _ (S := AddMonoidAlgebra C X) AddMonoidAlgebra.singleZeroAlgHom n)) := by
  rw [CharacterAction.subgroupPoints_act, CharacterAction.subgroupPoints_act,
    ← pointsMap_subgroupPoints, ← pointsMap_subgroupPoints, hb, map_mul, pointsMap_torusPoint]
  simp only [← mul_assoc]
  rw [← torusPoint_mul, mul_comm, torusPoint_mul]

omit [P.borel.IsHopfIdeal k] in
/-- The coefficient at zero of `t` times a moved point of `N`: its value at the unit. -/
theorem coeff_zero_lift_act {C : Type u} [CommRing C] [Algebra k C]
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    (t : Multiplicative X →* C) (n : Points k (H ⧸ P.radical) C)
    (z : AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)) :
    (Algebra.TensorProduct.lift (AddMonoidAlgebra.lift k (AddMonoidAlgebra C X) X
        (((AddMonoidAlgebra.singleZeroAlgHom : C →ₐ[k] AddMonoidAlgebra C X) :
          C →* AddMonoidAlgebra C X).comp t))
      (pointHom ((CharacterAction.conjugation P.isNormalised_radical).act
        (R := AddMonoidAlgebra C X) (AddMonoidAlgebra.of C X)
        (pointsMap k _ (S := AddMonoidAlgebra C X) AddMonoidAlgebra.singleZeroAlgHom n)))
      (fun _ _ => Commute.all _ _) z).coeff 0 =
    Algebra.TensorProduct.lift (AddMonoidAlgebra.lift k C X t)
      ((Algebra.ofId k C).comp (Bialgebra.counitAlgHom k (H ⧸ P.radical)))
      (fun _ _ => Commute.all _ _) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | tmul f q =>
    have ht : AddMonoidAlgebra.lift k (AddMonoidAlgebra C X) X
        (((AddMonoidAlgebra.singleZeroAlgHom : C →ₐ[k] AddMonoidAlgebra C X) :
          C →* AddMonoidAlgebra C X).comp t) =
        AddMonoidAlgebra.singleZeroAlgHom.comp (AddMonoidAlgebra.lift k C X t) :=
      algHom_ext_single fun x => by simp
    rw [Algebra.TensorProduct.lift_tmul, ht, AlgHom.comp_apply,
      AddMonoidAlgebra.singleZeroAlgHom_apply, AddMonoidAlgebra.coeff_single_zero_mul,
      coeff_zero_act_of, coeff_zero_coaction _ hA]
    simp [pointHom]

/-- **The functions on the torus are functions on the Borel subgroup.** -/
theorem exists_productHom_eq
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    (f : AddMonoidAlgebra k X) : ∃ a : H ⧸ P.borel, P.productHom a = f ⊗ₜ[k] 1 := by
  let TN := CharacterAction.conjugation P.isNormalised_radical
  let TB := CharacterAction.conjugation P.isNormalised_borel
  suffices key : ∀ a : H, P.productHom ((TB.coaction (Ideal.Quotient.mk P.borel a)).coeff 0) =
      (P.torus : H →ₐ[k] AddMonoidAlgebra k X) a ⊗ₜ[k] (1 : H ⧸ P.radical) by
    obtain ⟨a, rfl⟩ := P.torus_surjective f
    exact ⟨_, key a⟩
  intro a
  have hB := coeff_zero_act_of (C := AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)) TB
    (Points.ofAlgHom k _ P.productHom) (Ideal.Quotient.mk P.borel a)
  rw [P.pointHom_productHom (P.subgroupPoints_act_of P.subgroupPoints_productHom),
    P.coeff_zero_lift_act hA] at hB
  have hN : Algebra.TensorProduct.lift (AddMonoidAlgebra.lift k _ X
      (torusFactor (k := k) (X := X) (H ⧸ P.radical)))
      ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (H ⧸ P.radical)))
      (fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.map (AlgHom.id k _) ((Algebra.ofId k (H ⧸ P.radical)).comp
          (Bialgebra.counitAlgHom k (H ⧸ P.radical))) :=
    Algebra.TensorProduct.ext (algHom_ext_single fun x => by simp [torusFactor])
      (AlgHom.ext fun y => by
        simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          ← TensorProduct.tmul_smul])
  rw [hN] at hB
  refine Eq.trans hB.symm ?_
  refine (DFunLike.congr_fun (show
    ((Algebra.TensorProduct.map (AlgHom.id k _) ((Algebra.ofId k (H ⧸ P.radical)).comp
      (Bialgebra.counitAlgHom k (H ⧸ P.radical)))).comp P.productHom).comp
        (Ideal.Quotient.mkₐ k P.borel) =
      (Algebra.TensorProduct.includeLeft : AddMonoidAlgebra k X →ₐ[k] (AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical))).comp
        (P.torus : H →ₐ[k] AddMonoidAlgebra k X) from AlgHom.ext fun b => ?_) a).symm.symm
  change Algebra.TensorProduct.map (AlgHom.id k _) _ (Algebra.TensorProduct.map _ _
    (comul (R := k) (Ideal.Quotient.mk P.borel b))) = _
  rw [show comul (R := k) (Ideal.Quotient.mk P.borel b) = TensorProduct.map
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
    (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap (comul b) from
      (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) b).symm]
  have hF : ∀ z : H ⊗[k] H, Algebra.TensorProduct.map (AlgHom.id k _)
      ((Algebra.ofId k (H ⧸ P.radical)).comp (Bialgebra.counitAlgHom k (H ⧸ P.radical)))
      (Algebra.TensorProduct.map (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)
        (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical) (TensorProduct.map
          (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
          (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap z)) =
      TensorProduct.map (P.torus : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap
        (Algebra.linearMap k (H ⧸ P.radical)) (Coalgebra.counit.lTensor H z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp
      rfl
  rw [hF, Coalgebra.lTensor_counit_comul]
  simp

omit [DecidableEq X] in
/-- The value of a lift of a function of the torus on `t n`. -/
theorem pointHom_eq_lift {r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {b : Points k (H ⧸ P.borel) R}
    {t : Multiplicative X →* R} {n : Points k (H ⧸ P.radical) R}
    (hb : subgroupPoints P.borel b =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        subgroupPoints P.radical n) (f : AddMonoidAlgebra k X) :
    pointHom b (r f) = AddMonoidAlgebra.lift k R X t f := by
  rw [P.pointHom_productHom hb, hr, P.lift_includeLeft]

omit [DecidableEq X] in
/-- A point of `B` is the point of `T` that the lifted functions give, times a point of `N`. -/
theorem exists_subgroupPoints_mul_eq (hinj : Function.Injective P.productHom)
    {r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (g : Points k (H ⧸ P.borel) R) :
    ∃ n : Points k (H ⧸ P.radical) R, subgroupPoints P.borel g =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (((pointHom g).comp r : AddMonoidAlgebra k X →* R).comp (AddMonoidAlgebra.of k X)) *
        subgroupPoints P.radical n := by
  -- the part in `N` of the universal point
  let u : Points k (H ⧸ P.borel) (H ⧸ P.borel) := universalPoint k _
  let t : Multiplicative X →* H ⧸ P.borel :=
    (r : AddMonoidAlgebra k X →* H ⧸ P.borel).comp (AddMonoidAlgebra.of k X)
  suffices huniv : ∀ a ∈ P.radical,
      ((HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ *
        subgroupPoints P.borel u).val.ofConv a = 0 by
    obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical huniv
    refine ⟨pointsMap k _ (pointHom g) n, ?_⟩
    have e := congrArg (pointsMap k H (pointHom g))
      ((mul_inv_cancel_left (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t)
        (subgroupPoints P.borel u)).symm.trans (congrArg (_ * ·) hn.symm))
    rw [map_mul, pointsMap_torusPoint, pointsMap_subgroupPoints, pointsMap_subgroupPoints] at e
    have hu : pointsMap k (H ⧸ P.borel) (pointHom g) u = g :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))
    rw [hu] at e
    exact e
  intro a ha
  obtain ⟨t', ht'⟩ := exists_subgroupPoints_eq P.borel fun b hb => P.torusPoint_apply_eq_zero t hb
  rw [← ht', ← map_inv, ← map_mul, subgroupPoints_apply]
  refine hinj ?_
  rw [map_zero]
  have hu : pointsMap k (H ⧸ P.borel) P.productHom u = Points.ofAlgHom k _ P.productHom := rfl
  have ht : (P.productHom : H ⧸ P.borel →* AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)).comp t = torusFactor (H ⧸ P.radical) := by
    ext x
    exact hr _
  change P.productHom ((t'⁻¹ * u).val.ofConv (Ideal.Quotient.mk P.borel a)) = 0
  rw [show P.productHom ((t'⁻¹ * u).val.ofConv (Ideal.Quotient.mk P.borel a)) =
      (pointsMap k H P.productHom (subgroupPoints P.borel (t'⁻¹ * u))).val.ofConv a from rfl,
    map_mul, map_inv, map_mul, map_inv, ht', pointsMap_torusPoint, pointsMap_subgroupPoints, hu,
    ht, P.subgroupPoints_productHom, inv_mul_cancel_left]
  exact subgroupPoints_vanish _ _ ha

/-- **The retraction of a Borel subgroup onto its torus.** -/
theorem exists_torusRetraction (hinj : Function.Injective P.productHom)
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading) :
    ∃ r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel,
      ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1 := by
  choose a ha using P.exists_productHom_eq hA
  let r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel :=
    { toFun := a
      map_one' := hinj (by rw [ha, map_one, Algebra.TensorProduct.one_def])
      map_mul' := fun f g => hinj (by
        rw [ha, map_mul, ha, ha, Algebra.TensorProduct.tmul_mul_tmul, one_mul])
      map_zero' := hinj (by rw [ha, map_zero, TensorProduct.zero_tmul])
      map_add' := fun f g => hinj (by rw [ha, map_add, ha, ha, TensorProduct.add_tmul])
      commutes' := fun c => hinj (by
        rw [ha, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]) }
  have hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1 := ha
  refine ⟨BialgHom.ofAlgHom r (algHom_ext_single fun x => ?_) (algHom_ext_single fun x => ?_), hr⟩
  · obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj hr (1 : Points k (H ⧸ P.borel) k)
    have h1 : subgroupPoints P.borel (1 : Points k (H ⧸ P.borel) k) =
        HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) 1 *
          subgroupPoints P.radical (1 : Points k (H ⧸ P.radical) k) := by
      rw [map_one, map_one, torusPoint_one, one_mul]
    have := P.pointHom_eq_lift hr h1 (AddMonoidAlgebra.single x 1)
    rw [pointHom_one] at this
    simpa using this
  · let g₁ : Points k (H ⧸ P.borel) ((H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)) :=
      Points.ofAlgHom k _ Algebra.TensorProduct.includeLeft
    let g₂ : Points k (H ⧸ P.borel) ((H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)) :=
      Points.ofAlgHom k _ Algebra.TensorProduct.includeRight
    obtain ⟨n₁, h₁⟩ := P.exists_subgroupPoints_mul_eq hinj hr g₁
    obtain ⟨n₂, h₂⟩ := P.exists_subgroupPoints_mul_eq hinj hr g₂
    set t₁ := (((pointHom g₁).comp r :
      AddMonoidAlgebra k X →* (H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)).comp (AddMonoidAlgebra.of k X))
    set t₂ := (((pointHom g₂).comp r :
      AddMonoidAlgebra k X →* (H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)).comp (AddMonoidAlgebra.of k X))
    let t₃ := t₂.comp invMonoidHom
    obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical (P.isNormalised_radical _ t₃
      (subgroupPoints P.radical n₁) fun _ hb => subgroupPoints_vanish _ _ hb)
    have hinv : HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t₃ =
        (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t₂)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← torusPoint_mul, show t₃ * t₂ = 1 from MonoidHom.ext fun y => by
          rw [MonoidHom.mul_apply, MonoidHom.comp_apply, ← map_mul, invMonoidHom_apply,
            inv_mul_cancel, map_one, MonoidHom.one_apply], torusPoint_one])
    have h12 : subgroupPoints P.borel (g₁ * g₂) =
        HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (t₁ * t₂) *
          subgroupPoints P.radical (n * n₂) := by
      rw [map_mul, h₁, h₂, map_mul, hn, hinv, torusPoint_mul]
      group
    have e := P.pointHom_eq_lift hr h12 (AddMonoidAlgebra.single x 1)
    rw [pointHom_mul] at e
    have hid : Algebra.TensorProduct.lift (pointHom g₁) (pointHom g₂)
        (fun _ _ => Commute.all _ _) = AlgHom.id k _ :=
      Algebra.TensorProduct.ext (AlgHom.ext fun y => by
          simp [g₁, pointHom, Points.ofAlgHom, pointsMap, universalPoint])
        (AlgHom.ext fun y => by simp [g₂, pointHom, Points.ofAlgHom, pointsMap, universalPoint])
    rw [hid] at e
    simpa [t₁, t₂, g₁, g₂, pointHom, Points.ofAlgHom, pointsMap, universalPoint] using e.symm

end HopfAlgebra.BorelTorus
