/-
Tests for Blanchet's skein category with coupons.
-/
import Canon.Homfly.CouponSkein
import Canon.Homfly.SkeinCategory.Sanity
import Canon.Homfly.YoungIdempotent.Sanity
import Canon.Lemmas.Homfly.CouponCubeGraphs
import Canon.Lemmas.Homfly.LevelOneWitness
import Canon.Lemmas.Homfly.SUNSkein.CouponLift
import Canon.Lemmas.Homfly.SUNSkein.CouponUnit
import Canon.Lemmas.Homfly.SUNSkein.EndUnit
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects
import Canon.Lemmas.TensorCat.PointedWeightIdeal
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# Tests: the skein category with coupons

* The crossing, framing and circle relations hold, and a pair of coupons is `g_N`, on upward and on
  downward strands.
* The relation on downward strands follows from the others.  At the parameters of the sources the
  relations are those of the page.
* Coupon reduction: if the signed number of points is not a non-zero multiple of `N`, the tangles
  without coupons span the morphisms; for `n` upward points at either end the braids do.
* At the parameters of the sources the endomorphisms of the empty object are the complex numbers.
* An instance of the sources' kind in which nothing collapses: for `N = 3`, `s ^ 4 = -1` and
  `x = -s` (so `x ^ 3 = s⁻¹`, the level one) every tangle with coupons may be given the value
  `1`; so no class is zero and the crossing is not another multiple of the identity.
* At the parameters of the sources the coupons make the image of `g_N` the empty object.
* The braiding of two points is the positive crossing, and closing a point up with its dual gives
  the circle of value `[N]`.
* The coevaluation and the evaluation of two points are those of the first point with those of the
  second inside them, and at the parameters of the sources the dual of `μ` becomes `μ†`.
* The coevaluations and evaluations of points are the classes of the cups and caps; at the level one
  for `N = 3` over the integers modulo `73` a positive turn is not a negative one and the double
  braiding of two points is not the identity.
* The morphisms are combinations of framed oriented ribbon graphs in the cube, with coupons at which
  `N` ribbons end, up to deformation and the relations; stacks are composites and juxtapositions
  tensor products.
-/

noncomputable section

namespace Homfly.CouponSkeinCategory.Test

open CategoryTheory MonoidalCategory

open TangleB

universe w

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The class of a combination of tangles. -/
abbrev cls {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    (couponSkeinIdeal k N x s).quotientFunctor.obj (withCouponObj X) ⟶
      (couponSkeinIdeal k N x s).quotientFunctor.obj (withCouponObj Y) :=
  (couponSkeinIdeal k N x s).quotientFunctor.map (ofTangles f)

theorem ofTangles_single {X Y : FreeLinear k FT} (f : X.obj ⟶ Y.obj) :
    ofTangles (N := N) (FreeLinear.single f : X ⟶ Y) =
      FreeLinear.single (TensorCat.WithCoupons.of f) :=
  Finsupp.mapDomain_single

/-- Every relation of the skein category without coupons holds with `v = s⁻ᴺ`. -/
theorem cls_relator {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (h : SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f) :
    cls (N := N) x s f = 0 :=
  ((couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _).2
    (TensorIdeal.subset_generate _ _ _ (CouponSkeinRelator.tangle h))

/-- A coupon into which `N` strands run followed by one from which they come is the quantum
antisymmetriser. -/
theorem couponPair_eq :
    (couponSkeinIdeal k N x s).quotientFunctor.map (Homfly.couponPair k N) =
      cls (N := N) x s (antisymmetriser x s (wordObj k [false]) N) := by
  have h := ((couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _).2
    (TensorIdeal.subset_generate _ _ _ (CouponSkeinRelator.couponPair (x := x) (s := s)))
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- A positive kink is `x sᴺ` times the strand. -/
theorem twist_strand :
    (twist x s).hom.app (obj (k := k) (N := N) x s [false]) =
      ((x : k) * (s : k) ^ N) • 𝟙 (obj x s [false]) := by
  have h := cls_relator (N := N) x s (SkeinRelator.kink (x := x) (v := (s ^ N)⁻¹)
    (z := (s : k) - (↑s⁻¹ : k)) (δ := QuantumGroup.qInt s N))
  rw [cls, ofTangles, Finsupp.mapDomain_sub] at h
  erw [Finsupp.mapDomain_smul, Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  rw [inv_inv, Units.val_pow_eq_pow_val] at h
  refine Eq.trans ?_ (h.trans (congrArg (((x : k) * (s : k) ^ N) • ·) ?_))
  · exact congrArg (couponSkeinIdeal k N x s).quotientFunctor.map (ofTangles_single _).symm
  · exact (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map (ofTangles_single _)).trans
      ((couponSkeinIdeal k N x s).quotientFunctor.map_id _)

/-- The braiding of two words is the class of their braiding as tangles, and the dual of one
point is the point of the opposite sign. -/
theorem structure_eq (u w : List Bool) :
    (β_ (obj (k := k) (N := N) x s u) (obj x s w)).hom =
        (couponSkeinIdeal k N x s).quotientFunctor.map
          (β_ (withCouponObj (wordObj k u)) (withCouponObj (wordObj k w))).hom ∧
      ((obj (k := k) (N := N) x s [false])ᘁ : CouponSkeinCategory k N x s) = obj x s [true] :=
  ⟨rfl, rfl⟩

/-- Concatenated words stand for tensor products, the first word on the left. -/
theorem obj_append (u w : List Bool) :
    obj (k := k) (N := N) x s (u ++ w) = obj x s u ⊗ obj x s w :=
  rfl

/-- The sum of the coefficients of a combination of tangles with coupons. -/
def total (X Y : FreeLinear k (CouponTangle k N)) : (X ⟶ Y) →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => (1 : k)

theorem total_single {X Y : FreeLinear k (CouponTangle k N)} (f : X.obj ⟶ Y.obj) :
    total X Y (FreeLinear.single f) = 1 :=
  (Finsupp.linearCombination_single k 1 f).trans (mul_one 1)

theorem total_comp {X Y Z : FreeLinear k (CouponTangle k N)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    total X Z (f ≫ g) = total X Y f * total Y Z g := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g => simp [total_single]
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

theorem total_whiskerRight {X Y : FreeLinear k (CouponTangle k N)} (f : X ⟶ Y)
    (Z : FreeLinear k (CouponTangle k N)) : total (X ⊗ Z) (Y ⊗ Z) (f ▷ Z) = total X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f => rw [FreeLinear.single_whiskerRight, total_single, total_single]
  | _ => simp_all

theorem total_whiskerLeft (Z : FreeLinear k (CouponTangle k N))
    {X Y : FreeLinear k (CouponTangle k N)} (f : X ⟶ Y) :
    total (Z ⊗ X) (Z ⊗ Y) (Z ◁ f) = total X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f => rw [FreeLinear.whiskerLeft_single, total_single, total_single]
  | _ => simp_all

theorem total_ofTangles {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    total (withCouponObj (N := N) X) (withCouponObj Y) (ofTangles f) =
      SkeinCategory.Test.total X Y f :=
  Finsupp.linearCombination_mapDomain (R := k) _ f

/-- The combinations of total zero form a tensor ideal. -/
def totalIdeal : TensorIdeal k (FreeLinear k (CouponTangle k N)) where
  hom X Y := LinearMap.ker (total X Y)
  comp_mem {X Y Z α} hα β γ := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [total_comp, hα]
  tensor_mem {X Y Z T α} hα β := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [MonoidalCategory.tensorHom_def, total_comp, total_whiskerLeft, total_whiskerRight, hα]

/-- Every braid has the value `1` on the points. -/
theorem total_rep (n : ℕ) (b : Braid.BraidGroup n) :
    SkeinCategory.Test.total _ _ (BraidRep.rep (wordObj k [false]) n b).hom = 1 := by
  have hgen : ∀ (m : ℕ) (i : Fin m),
      SkeinCategory.Test.total _ _ (BraidRep.gen (wordObj k [false]) m i).hom = 1 := by
    intro m
    induction m with
    | zero => exact fun i => i.elim0
    | succ m ih =>
      intro i
      induction i using Fin.cases with
      | zero =>
        change SkeinCategory.Test.total _ _ (BraidRep.braidFirst _ _).hom = 1
        rw [BraidRep.braidFirst_hom, SkeinCategory.Test.total_comp,
          SkeinCategory.Test.total_comp, SkeinCategory.Test.total_whiskerRight,
          FreeLinear.associator_hom, FreeLinear.associator_inv]
        erw [SkeinCategory.Test.total_single, SkeinCategory.Test.total_single]
        norm_num
      | succ j =>
        change SkeinCategory.Test.total _ _ (_ ◁ (BraidRep.gen (wordObj k [false]) m j).hom) = 1
        rw [SkeinCategory.Test.total_whiskerLeft, ih]
  let τ : Aut (BraidRep.tensorPow (wordObj k [false]) n) →* kˣ :=
    MonoidHom.toHomUnits
      { toFun := fun e => SkeinCategory.Test.total _ _ e.hom
        map_one' := SkeinCategory.Test.total_single _
        map_mul' := fun a c => (SkeinCategory.Test.total_comp c.hom a.hom).trans (mul_comm _ _) }
  have h : τ.comp (BraidRep.rep (wordObj k [false]) n) = 1 := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    cases n with
    | zero => exact i.elim0
    | succ m =>
      change SkeinCategory.Test.total _ _
        (BraidRep.rep (wordObj k [false]) (m + 1) (Braid.BraidGroup.σ i)).hom = 1
      rw [BraidRep.rep]
      erw [Braid.BraidGroup.lift_σ]
      exact hgen m i
  exact congrArg Units.val (DFunLike.congr_fun h b)

theorem perm_three : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map Garside.Perm.invCount =
    {0, 1, 1, 2, 2, 3} := by
  decide

/-- At `N = 3`, `s ^ 4 = -1`, `x = -s` the antisymmetriser has the value `1`. -/
theorem total_antisymmetriser (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1) :
    SkeinCategory.Test.total _ _ (antisymmetriser (-s) s (wordObj k [false]) 3) = 1 := by
  have hs := s.ne_zero
  have h2 : (s : k) ^ 2 + 1 ≠ 0 := by
    intro e
    have : (2 : k) = 0 := by linear_combination h - ((s : k) ^ 2 - 1) * e
    exact htwo this
  have e : ∀ c : k, ∑ π : Equiv.Perm (Fin 3), c ^ Garside.Perm.invCount π =
      1 + c + c + c ^ 2 + c ^ 2 + c ^ 3 := by
    intro c
    change (Multiset.map _ _).sum = _
    rw [show (fun π : Equiv.Perm (Fin 3) => c ^ Garside.Perm.invCount π) =
      (fun i => c ^ i) ∘ Garside.Perm.invCount from rfl, ← Multiset.map_map, perm_three]
    simp [add_assoc]
  have hq : QuantumGroup.qFactorial s 3 = (s : k) + (↑s⁻¹ : k) := by
    simp [QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt,
      Finset.sum_range_succ]
    field_simp
    linear_combination h
  rw [antisymmetriser, map_sum]
  simp only [Homfly.YoungIdempotentTest.braidSumEnd_single, Finset.smul_sum, smul_smul]
  erw [map_sum]
  simp only [map_smul, total_rep, smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, e, hq, Units.val_inv_eq_inv_val]
  push_cast
  field_simp
  simp [Nat.choose]
  linear_combination ((s : k) ^ 3 + (s : k) ^ 5) * h

/-- At `N = 3`, `s ^ 4 = -1`, `x = -s` all consequences of the relations have total zero. -/
theorem total_eq_zero (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1)
    {X Y : FreeLinear k (CouponTangle k 3)} {f : X ⟶ Y}
    (hf : f ∈ (couponSkeinIdeal k 3 (-s) s).hom X Y) : total X Y f = 0 := by
  have hs := s.ne_zero
  refine couponSkeinIdeal_le (I := totalIdeal) (fun {X Y f} h' => ?_) ?_ X Y hf
  · change total _ _ _ = 0
    rw [total_ofTangles]
    cases h' <;>
      simp [SkeinCategory.Test.total_single, ← FreeLinear.single_id, QuantumGroup.qInt,
        Finset.sum_range_succ, show Int.sign 3 = 1 from rfl] <;>
      field_simp
    · ring
    · linear_combination h
    · linear_combination -h
  · change total _ _ _ = 0
    rw [map_sub, couponPair, total_single, total_ofTangles, total_antisymmetriser s htwo h,
      sub_self]

/-- So all relations have total zero there. -/
theorem relator_total (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1)
    {X Y : FreeLinear k (CouponTangle k 3)} {f : X ⟶ Y}
    (hf : CouponSkeinRelator (-s) s f) : total X Y f = 0 :=
  total_eq_zero s htwo h (TensorIdeal.subset_generate _ _ _ hf)

/-- At `N = 3`, `s ^ 4 = -1`, `x = -s` the class of a combination of non-zero total is not
zero. -/
theorem map_ne_zero (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1)
    {X Y : FreeLinear k (CouponTangle k 3)} (f : X ⟶ Y) (hf : total X Y f ≠ 0) :
    (couponSkeinIdeal k 3 (-s) s).quotientFunctor.map f ≠ 0 := fun e =>
  hf (total_eq_zero s htwo h
    (((couponSkeinIdeal k 3 (-s) s).quotientFunctor_map_eq_zero_iff f).1 e))

/-- At those parameters no tangle with coupons is zero, the coupons included. -/
theorem single_ne_zero (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1)
    {X Y : FreeLinear k (CouponTangle k 3)} (T : X.obj ⟶ Y.obj) :
    (couponSkeinIdeal k 3 (-s) s).quotientFunctor.map (FreeLinear.single T) ≠ 0 :=
  map_ne_zero s htwo h _ (by rw [total_single]; exact one_ne_zero)

/-- At those parameters a crossing is not twice the identity. -/
theorem crossing_ne_two_smul (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1) :
    (couponSkeinIdeal k 3 (-s) s).quotientFunctor.map
        (FreeLinear.single (X := withCouponObj (wordObj k [false, false]))
          (Y := withCouponObj (wordObj k [false, false]))
          (TensorCat.WithCoupons.of (β_ (FT.of [false]) (FT.of [false])).hom)) ≠
      (couponSkeinIdeal k 3 (-s) s).quotientFunctor.map
        ((2 : k) • FreeLinear.single (X := withCouponObj (wordObj k [false, false]))
          (Y := withCouponObj (wordObj k [false, false])) (𝟙 _)) := by
  intro e
  refine map_ne_zero s htwo h _ ?_ ((Functor.map_sub _).trans (sub_eq_zero.2 e))
  rw [map_sub, map_smul, total_single, total_single, smul_eq_mul, mul_one]
  intro e1
  exact one_ne_zero (show (1 : k) = 0 by linear_combination -e1)

/-- The parameters: `x ^ 3 = s⁻¹`. -/
theorem parameters (h : (s : k) ^ 4 = -1) : ((-s) ^ 3 : kˣ) = s⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  simp
  linear_combination -h

/-- The second coupon relation of the sources, on `N` downward strands: a pair of coupons turned
round is the quantum antisymmetriser turned round. -/
theorem couponPair_eq_reversed :
    ((couponSkeinIdeal k N x s).quotientFunctor.map (Homfly.couponPair k N) :
        ((couponSkeinIdeal k N x s).quotientFunctor.obj
            (withCouponObj (BraidRep.tensorPow (wordObj k [false]) N)) :
            CouponSkeinCategory k N x s) ⟶
          ((couponSkeinIdeal k N x s).quotientFunctor.obj
            (withCouponObj (BraidRep.tensorPow (wordObj k [false]) N)) :
            CouponSkeinCategory k N x s))ᘁ =
      (cls (N := N) x s (antisymmetriser x s (wordObj k [false]) N) :
        ((couponSkeinIdeal k N x s).quotientFunctor.obj
            (withCouponObj (BraidRep.tensorPow (wordObj k [false]) N)) :
            CouponSkeinCategory k N x s) ⟶
          ((couponSkeinIdeal k N x s).quotientFunctor.obj
            (withCouponObj (BraidRep.tensorPow (wordObj k [false]) N)) :
            CouponSkeinCategory k N x s))ᘁ := by
  have h := ((couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _).2
    (TensorIdeal.subset_generate _ _ _ (CouponSkeinRelator.couponPairTurned (x := x) (s := s)))
  rw [Functor.map_sub, sub_eq_zero] at h
  exact (TensorIdeal.quotientFunctor_map_rightAdjointMate _ _).symm.trans
    (h.trans (TensorIdeal.quotientFunctor_map_rightAdjointMate _ _))

/-- It follows from the others: the ideal of all relations is the least one that has the others as
members. -/
theorem second_coupon_relation_follows
    (I : TensorIdeal k (FreeLinear k (CouponTangle k N))) :
    (∀ X Y, (couponSkeinIdeal k N x s).hom X Y ≤ I.hom X Y) ↔
      (∀ {X Y : FreeLinear k FT} {f : X ⟶ Y},
        SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f →
          ofTangles f ∈ I.hom (withCouponObj X) (withCouponObj Y)) ∧
      Homfly.couponPair k N - ofTangles (antisymmetriser x s (wordObj k [false]) N) ∈ I.hom _ _ :=
  ⟨fun h => ⟨fun h' => h _ _ (TensorIdeal.subset_generate _ _ _ (.tangle h')),
      h _ _ (TensorIdeal.subset_generate _ _ _ .couponPair)⟩,
    fun h => couponSkeinIdeal_le h.1 h.2⟩

/-- The dual of three upward strands is three downward strands, so the turned relation is indeed
between downward strands. -/
theorem dual_points_three :
    HasRightDual.rightDual (((couponSkeinIdeal k 3 x s).quotientFunctor.obj
        (withCouponObj (BraidRep.tensorPow (wordObj k [false]) 3))) :
          CouponSkeinCategory k 3 x s) =
      obj x s [true, true, true] :=
  rfl

/-- The parameters of Andersen and Ueno: with `a = q^(1/2N)`, that is `x = a⁻¹` and `s = a^N`,
so that `x^N = s⁻¹`, the crossing relation is `a L₊ - a⁻¹ L₋ = (a^N - a^(-N)) L₀` and a positive
kink is `q^((N² - 1)/2N) = a^(N² - 1)` times the strand. -/
theorem source_parameters (a : kˣ) (hN : 1 ≤ N) :
    a⁻¹ ^ N = (a ^ N)⁻¹ ∧
      (a : k) • cls (N := N) a⁻¹ (a ^ N)
            (FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).hom :
              wordObj k [false, false] ⟶ wordObj k [false, false]) -
          (↑a⁻¹ : k) • cls (N := N) a⁻¹ (a ^ N)
            (FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).inv :
              wordObj k [false, false] ⟶ wordObj k [false, false]) =
        ((a : k) ^ N - (↑(a ^ N)⁻¹ : k)) • cls (N := N) a⁻¹ (a ^ N) (𝟙 (wordObj k [false, false])) ∧
      (twist (k := k) (N := N) a⁻¹ (a ^ N)).hom.app (obj a⁻¹ (a ^ N) [false]) =
        ((a : k) ^ (N ^ 2 - 1)) •
          𝟙 (obj a⁻¹ (a ^ N) [false] : CouponSkeinCategory k N a⁻¹ (a ^ N)) := by
  refine ⟨inv_pow a N, ?_, ?_⟩
  · have h := cls_relator (N := N) a⁻¹ (a ^ N) (SkeinRelator.crossing (x := a⁻¹)
      (v := ((a ^ N) ^ N)⁻¹) (z := ((a ^ N : kˣ) : k) - (↑(a ^ N)⁻¹ : k))
      (δ := QuantumGroup.qInt (a ^ N) N))
    rw [cls, ofTangles, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub] at h
    erw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Functor.map_sub,
      Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul, sub_eq_zero] at h
    rw [inv_inv, Units.val_pow_eq_pow_val] at h
    exact h
  · rw [twist_strand]
    congr 1
    have hN2 : N * N = 1 + (N ^ 2 - 1) := by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
      rw [← sq]; omega
    rw [Units.val_pow_eq_pow_val, ← pow_mul, hN2, pow_add, pow_one, ← mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- An ideal in which an isomorphism of tangles has a value gives the inverse value to its
inverse. -/
theorem inv_mem {I : TensorIdeal k (FreeLinear k (CouponTangle k N))} {X : FreeLinear k FT}
    (e : X.obj ≅ X.obj) {c : k} (hc : c ≠ 0)
    (h : ofTangles (X := X) (Y := X) (FreeLinear.single e.hom - c • 𝟙 X) ∈ I.hom _ _) :
    ofTangles (X := X) (Y := X) (FreeLinear.single e.inv - c⁻¹ • 𝟙 X) ∈ I.hom _ _ := by
  have hsub (f : X.obj ⟶ X.obj) (c : k) :
      ofTangles (N := N) (X := X) (Y := X) (FreeLinear.single f - c • 𝟙 X) =
        (FreeLinear.single (TensorCat.WithCoupons.of f) : withCouponObj X ⟶ withCouponObj X) -
          c • 𝟙 (withCouponObj X) := by
    rw [ofTangles, Finsupp.mapDomain_sub]
    erw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ← FreeLinear.single_id,
      Finsupp.mapDomain_single]
    rfl
  rw [hsub] at h ⊢
  have h1 := (I.hom _ _).smul_mem (-c⁻¹)
    (I.comp_mem h (FreeLinear.single (X := withCouponObj X) (Y := withCouponObj X)
      (TensorCat.WithCoupons.of e.inv)) (𝟙 _)).2
  convert h1 using 1
  rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, smul_sub, smul_smul, neg_mul,
    inv_mul_cancel₀ hc, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rw [FreeLinear.single_comp_single]
  exact congrArg (fun g : (withCouponObj X).obj ⟶ (withCouponObj X).obj =>
    (FreeLinear.single (TensorCat.WithCoupons.of e.inv) : withCouponObj X ⟶ withCouponObj X) -
      c⁻¹ • FreeLinear.single g) (TensorCat.WithCoupons.inclusion.mapIso e).hom_inv_id.symm

/-- **The relations of the source.**  Let `a = q^(1/2N)`, so that `x = a⁻¹` and `s = a^N`.  A tensor
ideal has all relations as members exactly if it has those of the page: the crossing relation, the
values of the two kinks and of the circle, and the two coupon relations. -/
theorem relations_of_source (a : kˣ) (hN : 1 ≤ N)
    (I : TensorIdeal k (FreeLinear k (CouponTangle k N))) :
    (∀ {X Y} {f : X ⟶ Y}, CouponSkeinRelator a⁻¹ (a ^ N) f → f ∈ I.hom X Y) ↔
      ofTangles (X := wordObj k [false, false]) (Y := wordObj k [false, false])
          ((a : k) • FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).hom -
            (a : k)⁻¹ • FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).inv -
            ((a : k) ^ N - ((a : k) ^ N)⁻¹) • 𝟙 _) ∈ I.hom _ _ ∧
      ofTangles (X := wordObj k [false]) (Y := wordObj k [false])
          (FreeLinear.single (FT.twist.hom.app (FT.of [false])) - (a : k) ^ (N ^ 2 - 1) • 𝟙 _) ∈
        I.hom _ _ ∧
      ofTangles (X := wordObj k [false]) (Y := wordObj k [false])
          (FreeLinear.single (FT.twist.inv.app (FT.of [false])) -
            ((a : k) ^ (N ^ 2 - 1))⁻¹ • 𝟙 _) ∈ I.hom _ _ ∧
      ofTangles (X := wordObj k []) (Y := wordObj k [])
          (FreeLinear.single Homfly.circle - QuantumGroup.qInt (a ^ N) N • 𝟙 _) ∈ I.hom _ _ ∧
      couponPair k N - ofTangles (antisymmetriser a⁻¹ (a ^ N) (wordObj k [false]) N) ∈
        I.hom _ _ ∧
      (couponPair k N)ᘁ - (ofTangles (antisymmetriser a⁻¹ (a ^ N) (wordObj k [false]) N))ᘁ ∈
        I.hom _ _ := by
  have ha := a.ne_zero
  have hpow : ((a⁻¹ : kˣ) : k) * (((((a ^ N) ^ N)⁻¹)⁻¹ : kˣ) : k) = (a : k) ^ (N ^ 2 - 1) := by
    have h1 : N * N = N ^ 2 - 1 + 1 := by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
      rw [← sq]; omega
    rw [inv_inv, ← pow_mul, h1, pow_succ', Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul,
      Units.val_pow_eq_pow_val]
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ X Y f hf => ?_⟩
  · have h2 := h (.tangle .kink)
    rw [hpow] at h2
    exact ⟨by simpa using h (.tangle .crossing), h2,
      inv_mem (X := wordObj k [false]) (FT.twist.app (FT.of [false])) (pow_ne_zero _ ha) h2,
      h (.tangle .circle), h .couponPair, h .couponPairTurned⟩
  · cases hf with
    | tangle h =>
      cases h with
      | crossing => simpa using h1
      | kink => rwa [hpow]
      | circle => exact h4
    | couponPair => exact h5
    | couponPairTurned => exact h6

/-- The twist of two upward strands: two kinks and a full turn of the pair, that is the double
braiding. -/
theorem twist_two_strands :
    (twist x s).hom.app (obj (k := k) (N := N) x s [false] ⊗ obj x s [false]) =
      ((x : k) * (s : k) ^ N) ^ 2 •
        ((β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).hom ≫
          (β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).hom) := by
  rw [isTwist_twist x s, twist_strand]
  simp [MonoidalCategory.tensorHom_def, smul_smul, sq]

/-- The twist fits the duals: the mate of the twist of a word is the twist of the dual word. -/
theorem twist_dual (X : CouponSkeinCategory k N x s) :
    rightAdjointMate ((twist x s).hom.app X : X ⟶ X) =
      (twist x s).hom.app (HasRightDual.rightDual X) :=
  (isRibbon_twist x s).2 X

/-- So the twist of a downward strand is the same multiple of the identity. -/
theorem twist_down_strand :
    (twist x s).hom.app (obj (k := k) (N := N) x s [true]) =
      ((x : k) * (s : k) ^ N) • 𝟙 (obj (k := k) (N := N) x s [true]) := by
  refine ((twist_dual x s (obj x s [false])).symm.trans
    (congrArg rightAdjointMate (twist_strand (k := k) (N := N) x s))).trans ?_
  refine Eq.trans ?_ (congrArg (((x : k) * (s : k) ^ N) • ·)
    (rightAdjointMate_id (X := obj (k := k) (N := N) x s [false])))
  simp only [rightAdjointMate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]
  rfl


/-- The coevaluation and the evaluation of a point are the classes of the cup and of the cap, and
the dual of a word reverses it and changes its signs. -/
theorem dual_maps :
    η_ (obj (k := k) (N := N) x s [false]) ((obj (k := k) (N := N) x s [false])ᘁ) =
        (couponSkeinIdeal k N x s).quotientFunctor.map
          (FreeLinear.single (X := withCouponObj (wordObj k []))
            (Y := withCouponObj (wordObj k [false, true]))
            (TensorCat.WithCoupons.of (FT.strandPairing false).coevaluation')) ∧
      ε_ (obj (k := k) (N := N) x s [false]) ((obj (k := k) (N := N) x s [false])ᘁ) =
        (couponSkeinIdeal k N x s).quotientFunctor.map
          (FreeLinear.single (X := withCouponObj (wordObj k [true, false]))
            (Y := withCouponObj (wordObj k []))
            (TensorCat.WithCoupons.of (FT.strandPairing false).evaluation')) ∧
      ((obj (k := k) (N := N) x s [false, false, true])ᘁ : CouponSkeinCategory k N x s) =
        obj x s [false, true, true] :=
  ⟨congrArg (fun e : FT.of [] ⟶ FT.of [false, true] =>
      (couponSkeinIdeal k N x s).quotientFunctor.map
        (FreeLinear.single (X := withCouponObj (wordObj k []))
          (Y := withCouponObj (wordObj k [false, true])) (TensorCat.WithCoupons.of e)))
      (TangleB.FramedRibbonSanity.coevaluation_singleton false),
    congrArg (fun e : FT.of [true, false] ⟶ FT.of [] =>
      (couponSkeinIdeal k N x s).quotientFunctor.map
        (FreeLinear.single (X := withCouponObj (wordObj k [true, false]))
          (Y := withCouponObj (wordObj k [])) (TensorCat.WithCoupons.of e)))
      (TangleB.FramedRibbonSanity.evaluation_singleton false),
    rfl⟩

/-- For framed tangles the cups of two letters are nested. -/
theorem coevaluation_two_tangles (b c : Bool) :
    (show 𝟙_ FT ⟶ FT.of [b, c, !c, !b] from η_ (FT.of [b, c]) ((FT.of [b, c])ᘁ)) =
      (show 𝟙_ FT ⟶ FT.of [b, !b] from η_ (FT.of [b]) ((FT.of [b])ᘁ)) ≫
        (show FT.of [b, !b] ⟶ FT.of [b, c, !c, !b] from FT.of [b] ◁
          ((show 𝟙_ FT ⟶ FT.of [c, !c] from η_ (FT.of [c]) ((FT.of [c])ᘁ)) ▷ FT.of [!b])) := by
  rw [TangleB.FramedRibbonSanity.coevaluation_singleton b]
  refine (@ExactPairing.tensor_coevaluation FT _ _ (FT.of [b]) (FT.of [c]) (FT.of [!b])
    ((FT.of [c])ᘁ) (FT.strandPairing b) _).trans ?_
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  rw [associator_naturality_middle_assoc]
  refine congrArg₂ (· ≫ ·) rfl ?_
  rw [show (ρ_ (FT.of [b])).inv = 𝟙 (FT.of [b]) from rfl, id_whiskerRight,
    show (α_ (FT.of [b]) (𝟙_ FT) (FT.of [!b])).hom = 𝟙 (FT.of [b, !b]) from rfl]
  erw [Category.id_comp, Category.id_comp]
  rw [show (α_ (FT.of [c]) ((FT.of [c])ᘁ) (FT.of [!b])).hom = 𝟙 (FT.of [c, !c, !b]) from rfl]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact Category.comp_id _

/-- For framed tangles the caps of two letters are nested. -/
theorem evaluation_two_tangles (b c : Bool) :
    (show FT.of [!c, !b, b, c] ⟶ 𝟙_ FT from ε_ (FT.of [b, c]) ((FT.of [b, c])ᘁ)) =
      (show FT.of [!c, !b, b, c] ⟶ FT.of [!c, c] from FT.of [!c] ◁
          ((show FT.of [!b, b] ⟶ 𝟙_ FT from ε_ (FT.of [b]) ((FT.of [b])ᘁ)) ▷ FT.of [c])) ≫
        (show FT.of [!c, c] ⟶ 𝟙_ FT from ε_ (FT.of [c]) ((FT.of [c])ᘁ)) := by
  rw [TangleB.FramedRibbonSanity.evaluation_singleton b]
  refine (@ExactPairing.tensor_evaluation FT _ _ (FT.of [b]) (FT.of [c]) (FT.of [!b])
    ((FT.of [c])ᘁ) (FT.strandPairing b) _).trans ?_
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  rw [show (α_ ((FT.of [c])ᘁ) (FT.of [!b]) (FT.of [b] ⊗ FT.of [c])).hom =
      𝟙 (FT.of [!c, !b, b, c]) from rfl,
    show (α_ (FT.of [!b]) (FT.of [b]) (FT.of [c])).inv = 𝟙 (FT.of [!b, b, c]) from rfl]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
  refine congrArg₂ (· ≫ ·) rfl ?_
  rw [show (λ_ (FT.of [c])).hom = 𝟙 (FT.of [c]) from rfl]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The coevaluation of two points is that of the first with that of the second inside it, so it
is of degree two in the coevaluations of single points. -/
theorem coevaluation_two (b c : Bool) :
    (show 𝟙_ (CouponSkeinCategory k N x s) ⟶ obj x s [b, c, !c, !b] from
        η_ (obj (k := k) (N := N) x s [b, c]) ((obj (k := k) (N := N) x s [b, c])ᘁ)) =
      (show 𝟙_ (CouponSkeinCategory k N x s) ⟶ obj x s [b, !b] from
        η_ (obj (k := k) (N := N) x s [b]) ((obj (k := k) (N := N) x s [b])ᘁ)) ≫
        (show obj (k := k) (N := N) x s [b, !b] ⟶ obj x s [b, c, !c, !b] from obj x s [b] ◁
          ((show 𝟙_ (CouponSkeinCategory k N x s) ⟶ obj x s [c, !c] from
            η_ (obj (k := k) (N := N) x s [c]) ((obj (k := k) (N := N) x s [c])ᘁ)) ▷
              obj x s [!b])) := by
  refine ((congrArg (inclusion (k := k) (N := N) x s).map (coevaluation_two_tangles b c)).trans
    ((inclusion x s).map_comp _ _)).trans ?_
  refine congrArg₂ (· ≫ ·) rfl ?_
  refine (Functor.Monoidal.map_whiskerLeft (inclusion (k := k) (N := N) x s) (FT.of [b])
    ((show 𝟙_ FT ⟶ FT.of [c, !c] from η_ (FT.of [c]) ((FT.of [c])ᘁ)) ▷ FT.of [!b])).trans ?_
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  refine congrArg (obj (k := k) (N := N) x s [b] ◁ ·) ?_
  refine (Functor.Monoidal.map_whiskerRight (inclusion (k := k) (N := N) x s)
    (show 𝟙_ FT ⟶ FT.of [c, !c] from η_ (FT.of [c]) ((FT.of [c])ᘁ)) (FT.of [!b])).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans rfl

/-- The evaluation of two points is that of the first inside that of the second. -/
theorem evaluation_two (b c : Bool) :
    (show obj x s [!c, !b, b, c] ⟶ 𝟙_ (CouponSkeinCategory k N x s) from
        ε_ (obj (k := k) (N := N) x s [b, c]) ((obj (k := k) (N := N) x s [b, c])ᘁ)) =
      (show obj (k := k) (N := N) x s [!c, !b, b, c] ⟶ obj x s [!c, c] from obj x s [!c] ◁
          ((show obj x s [!b, b] ⟶ 𝟙_ (CouponSkeinCategory k N x s) from
            ε_ (obj (k := k) (N := N) x s [b]) ((obj (k := k) (N := N) x s [b])ᘁ)) ▷
              obj x s [c])) ≫
        (show obj (k := k) (N := N) x s [!c, c] ⟶ 𝟙_ (CouponSkeinCategory k N x s) from
          ε_ (obj (k := k) (N := N) x s [c]) ((obj (k := k) (N := N) x s [c])ᘁ)) := by
  refine ((congrArg (inclusion (k := k) (N := N) x s).map (evaluation_two_tangles b c)).trans
    ((inclusion x s).map_comp _ _)).trans ?_
  refine congrArg₂ (· ≫ ·) ?_ rfl
  refine (Functor.Monoidal.map_whiskerLeft (inclusion (k := k) (N := N) x s) (FT.of [!c])
    ((show FT.of [!b, b] ⟶ 𝟙_ FT from ε_ (FT.of [b]) ((FT.of [b])ᘁ)) ▷ FT.of [c])).trans ?_
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  refine congrArg (obj (k := k) (N := N) x s [!c] ◁ ·) ?_
  refine (Functor.Monoidal.map_whiskerRight (inclusion (k := k) (N := N) x s)
    (show FT.of [!b, b] ⟶ 𝟙_ FT from ε_ (FT.of [b]) ((FT.of [b])ᘁ)) (FT.of [c])).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans rfl

/-- At the parameters of the sources these duals, once the idempotents are adjoined and the
negligible morphisms divided out, carry the object of `μ` to that of `μ†`. -/
theorem dual_young {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram}
    (hμ : μ ∈ YoungDiagram.admissible N K) :
    Nonempty (((SUNSkeinCategory.young (k := ℂ) (N := N) x s μ)ᘁ :
        SUNSkeinCategory ℂ N x s) ≅
      SUNSkeinCategory.young (k := ℂ) (N := N) x s (YoungDiagram.sunDual N μ)) :=
  SUNSkeinCategory.nonempty_dual_young_iso hN hK hxs hx hμ

/-- The braiding of two upward points is the positive crossing: it satisfies the crossing relation
with its coefficients in this order. -/
theorem braiding_crossing :
    (↑x⁻¹ : k) • (β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).hom -
        (x : k) • (β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).inv =
      ((s : k) - (↑s⁻¹ : k)) •
        𝟙 (obj (k := k) (N := N) x s [false] ⊗ obj x s [false]) :=
  map_crossing x s

/-- The coevaluation of an upward point followed by the evaluation of a downward point closes up
to a circle, whose value is `[N]`: the quantum dimension of a point, with a plus sign. -/
theorem circle_value :
    (show 𝟙_ (CouponSkeinCategory k N x s) ⟶ obj x s [false, true] from
        η_ (obj (k := k) (N := N) x s [false]) ((obj (k := k) (N := N) x s [false])ᘁ)) ≫
      (show obj x s [false, true] ⟶ 𝟙_ (CouponSkeinCategory k N x s) from
        ε_ (obj (k := k) (N := N) x s [true]) ((obj (k := k) (N := N) x s [true])ᘁ)) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  refine Eq.trans ?_ (map_circle x s)
  have h := ((inclusion (k := k) (N := N) x s).map_comp (FT.strandPairing false).coevaluation'
    (FT.strandPairing true).evaluation').symm
  refine Eq.trans ?_ (h.trans (congrArg _ rfl))
  exact congrArg₂ (fun (e : FT.of [] ⟶ FT.of [false, true]) (e' : FT.of [false, true] ⟶ FT.of []) =>
    (inclusion (k := k) (N := N) x s).map e ≫ (inclusion (k := k) (N := N) x s).map e')
    (TangleB.FramedRibbonSanity.coevaluation_singleton false)
    (TangleB.FramedRibbonSanity.evaluation_singleton true)

/-- At the parameters of the sources the coupons identify the image of `g_N` on `N` upward points
with the empty object: out of a coupon and into the other is the empty tangle. -/
theorem coupons_unit {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    couponOut (k := ℂ) (N := N) x s ≫ couponIn x s = 𝟙 (𝟙_ (CouponSkeinCategory ℂ N x s)) ∧
      ∃ h : combValue (N := N) x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N) ≫
            combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N) =
          combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N),
        Nonempty (TensorCat.idempotentCompletion.mk
            ((inclusion (k := ℂ) (N := N) x s).obj (couponPoints ℂ N))
            (combValue x s _ _ (antisymmetriser x s (wordObj ℂ [false]) N)) h ≅
          𝟙_ (TensorCat.idempotentCompletion (CouponSkeinCategory ℂ N x s))) :=
  ⟨couponOut_comp_couponIn hN hK hxs hx, nonempty_couponIdem_iso_unit hN hK hxs hx⟩

section Reduction

open BraidRep TensorCat

/-- A cup and a cap on one strand of a morphism are the closure of that strand with the cap and the
cup on it. -/
theorem cup_cap_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {X Y Q : C} (T : X ⊗ Q ⟶ Y ⊗ Q) (u : 𝟙_ C ⟶ Q) (h : Q ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ u ≫ T ≫ Y ◁ h ≫ (ρ_ Y).hom =
      (ρ_ X).inv ≫ X ◁ η_ Q Qᘁ ≫ (α_ X Q Qᘁ).inv ≫ T ▷ Qᘁ ≫ (α_ Y Q Qᘁ).hom ≫
        Y ◁ (((h ≫ u) ▷ Qᘁ) ≫ (β_ Q Qᘁ).hom ≫ ε_ Q Qᘁ) ≫ (ρ_ Y).hom := by
  have hu : ((h ≫ u) ▷ Qᘁ) ≫ (β_ Q Qᘁ).hom ≫ ε_ Q Qᘁ =
      Q ◁ ((ρ_ Qᘁ).inv ≫ Qᘁ ◁ u ≫ ε_ Q Qᘁ) ≫ (ρ_ Q).hom ≫ h := by
    rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
      braiding_tensorUnit_left, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]
    monoidal
  have hη : η_ Q Qᘁ ≫ Q ◁ ((ρ_ Qᘁ).inv ≫ Qᘁ ◁ u ≫ ε_ Q Qᘁ) = u ≫ (ρ_ Q).inv := by
    calc _ = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C) ◁ u ≫ η_ Q Qᘁ ▷ Q) ≫ (α_ Q Qᘁ Q).hom ≫ Q ◁ ε_ Q Qᘁ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [Category.assoc, ExactPairing.evaluation_coevaluation]; monoidal
  rw [hu]
  calc _ = (ρ_ X).inv ≫ X ◁ (u ≫ (ρ_ Q).inv) ≫ (α_ X Q (𝟙_ C)).inv ≫ T ▷ 𝟙_ C ≫
        (α_ Y Q (𝟙_ C)).hom ≫ Y ◁ ((ρ_ Q).hom ≫ h) ≫ (ρ_ Y).hom := by monoidal
    _ = (ρ_ X).inv ≫ X ◁ η_ Q Qᘁ ≫ (α_ X Q Qᘁ).inv ≫
          ((X ⊗ Q) ◁ ((ρ_ Qᘁ).inv ≫ Qᘁ ◁ u ≫ ε_ Q Qᘁ) ≫ T ▷ 𝟙_ C) ≫
        (α_ Y Q (𝟙_ C)).hom ≫ Y ◁ ((ρ_ Q).hom ≫ h) ≫ (ρ_ Y).hom := by
          rw [← hη]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The combinations of classes of tangles without coupons. -/
def plain (X Y : CouponSkeinCategory k N x s) : Submodule k (X ⟶ Y) :=
  tangleSpan x s (WithCoupons.ends X.as.obj) (WithCoupons.ends Y.as.obj)

variable {x s}

/-- The class of a tangle without coupons. -/
theorem map_mem_plain {a b : FT} (t : a ⟶ b) :
    (inclusion x s).map t ∈
      plain x s ((inclusion (k := k) (N := N) x s).obj a) ((inclusion x s).obj b) :=
  show _ ∈ tangleSpan x s a b from Submodule.subset_span ⟨t, rfl⟩

/-- Composites. -/
theorem plain_comp {X Y Z : CouponSkeinCategory k N x s} {f : X ⟶ Y} (hf : f ∈ plain x s X Y)
    {g : Y ⟶ Z} (hg : g ∈ plain x s Y Z) : f ≫ g ∈ plain x s X Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, rfl⟩ := hg
      have h := map_mem_plain (k := k) (N := N) (x := x) (s := s) (t ≫ u)
      rw [Functor.map_comp] at h
      exact h
    | zero => erw [Limits.comp_zero]; exact zero_mem _
    | add _ _ _ _ h h' => erw [Preadditive.comp_add]; exact add_mem h h'
    | smul r _ _ h => erw [Linear.comp_smul]; exact Submodule.smul_mem _ r h
  | zero => erw [Limits.zero_comp]; exact zero_mem _
  | add _ _ _ _ h h' => erw [Preadditive.add_comp]; exact add_mem h h'
  | smul r _ _ h => erw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

/-- Juxtapositions. -/
theorem plain_tensor {X Y X' Y' : CouponSkeinCategory k N x s} {f : X ⟶ Y}
    (hf : f ∈ plain x s X Y) {g : X' ⟶ Y'} (hg : g ∈ plain x s X' Y') :
    f ⊗ₘ g ∈ plain x s (X ⊗ X') (Y ⊗ Y') :=
  tensorHom_mem x s hf hg

theorem plain_id (X : CouponSkeinCategory k N x s) : 𝟙 X ∈ plain x s X X := by
  rw [show 𝟙 X = (inclusion x s).map (𝟙 (WithCoupons.ends X.as.obj)) from
    ((inclusion x s).map_id _).symm]
  exact map_mem_plain _

theorem plain_whiskerLeft (Z : CouponSkeinCategory k N x s) {X Y : CouponSkeinCategory k N x s}
    {f : X ⟶ Y} (hf : f ∈ plain x s X Y) : Z ◁ f ∈ plain x s (Z ⊗ X) (Z ⊗ Y) := by
  rw [← id_tensorHom]
  exact plain_tensor (plain_id Z) hf

theorem plain_whiskerRight {X Y : CouponSkeinCategory k N x s}
    {f : X ⟶ Y} (hf : f ∈ plain x s X Y) (Z : CouponSkeinCategory k N x s) :
    f ▷ Z ∈ plain x s (X ⊗ Z) (Y ⊗ Z) := by
  rw [← tensorHom_id]
  exact plain_tensor hf (plain_id Z)

/-- The structure morphisms are classes of tangles. -/
theorem plain_structure (X Y Z : CouponSkeinCategory k N x s) :
    (ρ_ X).inv ∈ plain x s _ _ ∧ (ρ_ X).hom ∈ plain x s _ _ ∧
      (α_ X Y Z).hom ∈ plain x s _ _ ∧ (α_ X Y Z).inv ∈ plain x s _ _ ∧
      (β_ X Y).hom ∈ plain x s _ _ ∧ η_ X Xᘁ ∈ plain x s _ _ ∧ ε_ X Xᘁ ∈ plain x s _ _ :=
  let r (X : CouponSkeinCategory k N x s) : FT := WithCoupons.ends X.as.obj
  ⟨map_mem_plain (ρ_ (r X)).inv, map_mem_plain (ρ_ (r X)).hom,
    map_mem_plain (α_ (r X) (r Y) (r Z)).hom, map_mem_plain (α_ (r X) (r Y) (r Z)).inv,
    map_mem_plain (β_ (r X) (r Y)).hom, map_mem_plain (η_ (r X) (r X)ᘁ),
    map_mem_plain (ε_ (r X) (r X)ᘁ)⟩

/-- A tangle with as many coupons of either kind is a combination of tangles without coupons. -/
theorem couponClass_mem_plain (a b : CouponTangle k N) (n : ℕ)
    (t : WithCoupons.ends (a ⊗ tensorPow (endsObj (k := k) (N := N)) n) ⟶
      WithCoupons.ends (b ⊗ tensorPow (endsObj (k := k) (N := N)) n)) :
    (couponClass x s).map ((ρ_ a).inv ≫ a ◁ cupPow cupCoupon n ≫ WithCoupons.of t ≫
        b ◁ capPow capCoupon n ≫ (ρ_ b).hom) ∈
      plain x s ((couponClass x s).obj a) ((couponClass x s).obj b) := by
  have hw : ∀ (c : CouponTangle k N) {Y Z : CouponTangle k N} (f : Y ⟶ Z),
      (couponClass x s).map (c ◁ f) =
        (couponClass x s).obj c ◁ (couponClass x s).map f := fun c Y Z f => by
    rw [← id_tensorHom, ← id_tensorHom]
    exact (couponClass_tensorHom x s _ f).trans
      (congrArg (· ⊗ₘ (couponClass x s).map f) ((couponClass x s).map_id _))
  let X : CouponSkeinCategory k N x s := (couponClass x s).obj a
  let Y : CouponSkeinCategory k N x s := (couponClass x s).obj b
  let Q : CouponSkeinCategory k N x s :=
    (couponClass x s).obj (tensorPow (endsObj (k := k) (N := N)) n)
  let u : 𝟙_ (CouponSkeinCategory k N x s) ⟶ Q := (couponClass x s).map (cupPow cupCoupon n)
  let h : Q ⟶ 𝟙_ (CouponSkeinCategory k N x s) := (couponClass x s).map (capPow capCoupon n)
  let T : X ⊗ Q ⟶ Y ⊗ Q := (couponClass x s).map (WithCoupons.of t)
  have e : (couponClass x s).map ((ρ_ a).inv ≫ a ◁ cupPow cupCoupon n ≫ WithCoupons.of t ≫
        b ◁ capPow capCoupon n ≫ (ρ_ b).hom) =
      (ρ_ X).inv ≫ X ◁ u ≫ T ≫ Y ◁ h ≫ (ρ_ Y).hom := by
    simp only [Functor.map_comp, hw]
    rfl
  have hM : h ≫ u ∈ plain x s Q Q := by
    have h0 := capPow_comp_cupPow_mem (k := k) (N := N) x s n
    rw [Functor.map_comp] at h0
    exact h0
  have hT : T ∈ plain x s (X ⊗ Q) (Y ⊗ Q) :=
    map_mem_plain (x := x) (s := s) t
  have hX := plain_structure X Q Qᘁ
  have hY := plain_structure Y Q Qᘁ
  have hQ := plain_structure Q Qᘁ Q
  rw [e, cup_cap_eq]
  exact plain_comp hX.1 (plain_comp (plain_whiskerLeft X hQ.2.2.2.2.2.1)
    (plain_comp hX.2.2.2.1 (plain_comp (plain_whiskerRight hT _) (plain_comp hY.2.2.1
      (plain_comp (plain_whiskerLeft Y (plain_comp (plain_whiskerRight hM _)
        (plain_comp hQ.2.2.2.2.1 hQ.2.2.2.2.2.2))) hY.2.1)))))

/-- **Coupon reduction.**  If the signed number of points at one end less that at the other is not
a non-zero multiple of `N`, every morphism is a combination of tangles without coupons. -/
theorem coupon_reduction (a b : List Bool)
    (h : ∀ m : ℤ, signedCount b - signedCount a = m * N → m = 0)
    (f : obj (k := k) (N := N) x s a ⟶ obj x s b) :
    f ∈ Submodule.span k (Set.range fun t : FT.of a ⟶ FT.of b => (inclusion x s).map t) := by
  change f ∈ plain x s ((inclusion x s).obj (FT.of a)) ((inclusion x s).obj (FT.of b))
  obtain ⟨g, rfl⟩ := (couponSkeinIdeal k N x s).quotientFunctor_map_surjective
    (withCouponObj ⟨FT.of a⟩ : FreeLinear k (CouponTangle k N)) (withCouponObj ⟨FT.of b⟩) f
  induction g using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle g =>
    change (couponClass x s).map g ∈ _
    have hW := isOpenClass_plainTangles (k := k) (N := N)
    obtain ⟨Q, R, o, i, t, ho, hi, ht, rfl⟩ := hasBoundaryForm g
    obtain ⟨m, e, he, rfl⟩ := ho.exists_eq_cupPow hW cupCoupon (fun h => by
      cases h; exact ⟨𝟙 _, hW.id _, (Category.comp_id _).symm⟩)
    obtain ⟨n, e', he', rfl⟩ := hi.exists_eq_capPow hW capCoupon (fun h => by
      cases h; exact ⟨𝟙 _, hW.id _, (Category.id_comp _).symm⟩)
    obtain ⟨u, hu⟩ := hW.comp (hW.whiskerLeft (WithCoupons.inclusion.obj (FT.of a)) he)
      (hW.comp ht (hW.whiskerLeft (WithCoupons.inclusion.obj (FT.of b)) he'))
    obtain rfl : m = n := by
      have hc : signedCount a + (m : ℤ) * N = signedCount b + (n : ℤ) * N := by
        have hc := FramedHom.signedCount_eq u
        erw [signedCount_tensor, signedCount_tensor, signedCount_tensorPow,
          signedCount_tensorPow] at hc
        push_cast at hc
        exact hc
      have h0 := h (m - n) (by linear_combination -hc)
      omega
    have hmem := couponClass_mem_plain (x := x) (s := s) (WithCoupons.inclusion.obj (FT.of a))
      (WithCoupons.inclusion.obj (FT.of b)) m u
    rw [← hu] at hmem
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hmem ⊢
    exact hmem

/-- Between `n` upward points and `n` upward points the braids span the morphisms. -/
theorem braids_span (hN : 0 < N) (n : ℕ)
    (f : (inclusion (k := k) (N := N) x s).obj (tensorPow (FT.of [false]) n) ⟶
      (inclusion x s).obj (tensorPow (FT.of [false]) n)) :
    f ∈ Submodule.span k
      (Set.range fun b => (inclusion x s).map (rep (FT.of [false]) n b).hom) := by
  refine Submodule.span_le.2 ?_ (coupon_reduction (x := x) (s := s)
    (show FT from tensorPow (FT.of [false]) n) (show FT from tensorPow (FT.of [false]) n)
    (fun m hm => ?_) f)
  · rintro _ ⟨t, rfl⟩
    exact map_mem_span_braid (inclusion x s) (v := (s ^ N)⁻¹) (map_crossing x s) (map_kink x s)
      (map_circle x s) n t
  · rw [sub_self] at hm
    exact (mul_eq_zero.1 hm.symm).resolve_right (by exact_mod_cast hN.ne')

end Reduction

/-- **The skein of the sphere.**  At the parameters of the sources the endomorphisms of the empty
object are the multiples of the empty link, all different: they are the complex numbers. -/
theorem bijective_algebraMap_end_unit {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hxs : x ^ N = s⁻¹) (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    Function.Bijective (algebraMap ℂ (End (𝟙_ (CouponSkeinCategory ℂ N x s)))) :=
  bijective_algebraMap_end_of_forall_exists_smul (id_unit_ne_zero hN hK hxs hx)
    fun f => (exists_smul_id_unit x s (zero_lt_two.trans_le hN) f).imp fun _ h => h.symm

section LevelOne

open LevelOneWitness TensorCat

/-- The parameter `s = 10` modulo `73`, with `s ^ 4 = -1`. -/
def sOne : (ZMod 73)ˣ :=
  ⟨10, 22, by decide, by decide⟩

/-- The parameter `x = -8 s` modulo `73`, with `x ^ 3 = s⁻¹`. -/
def xOne : (ZMod 73)ˣ :=
  -(eight * sOne)

/-- For `N = 3`, `s = 10` and `x ^ 3 = s⁻¹` modulo `73` a positive turn is not a negative one, and
going twice round is not the identity. -/
theorem levelOne_handed :
    xOne ^ 3 = sOne⁻¹ ∧
      (twist xOne sOne).hom.app (obj (N := 3) xOne sOne [false]) ≠
        (twist xOne sOne).inv.app (obj xOne sOne [false]) ∧
      (β_ (obj (N := 3) xOne sOne [false]) (obj xOne sOne [false])).hom ≫
          (β_ (obj (N := 3) xOne sOne [false]) (obj xOne sOne [false])).hom ≠
        𝟙 _ := by
  obtain ⟨F, iF, hθ, htw, hbr, hcirc, hdeg⟩ := exists_scalarFunctor
  let gval : ZMod 73 := Pointed.weight F
    (BraidRep.tensorPow (wordObj (ZMod 73) [false]) 3)
    (BraidRep.tensorPow (wordObj (ZMod 73) [false]) 3)
    (antisymmetriser xOne sOne (wordObj (ZMod 73) [false]) 3)
  let t : ∀ b, F.obj (couponSource (ZMod 73) 3 b) ⟶ F.obj (couponTarget (ZMod 73) 3 b)
    | true => Pointed.ofScalar gval hdeg
    | false => Pointed.ofScalar 1 hdeg.symm
  let L : CouponTangle (ZMod 73) 3 ⥤ Pointed pairing := WithCoupons.lift F t hθ
  let _ : L.Monoidal := WithCoupons.liftMonoidal F t hθ
  have hinv : ∀ {a b : FT} (e : a ≅ b), Pointed.scalar (F.map e.hom) = 8 →
      Pointed.scalar (F.map e.inv) = 64 := by
    intro a b e he
    have h := congrArg (fun f => Pointed.scalar (F.map f)) e.hom_inv_id
    simp only [F.map_comp, F.map_id, Pointed.scalar_comp, Pointed.scalar_id, he] at h
    have h64 : (64 : ZMod 73) * 8 = 1 := by decide
    linear_combination (64 : ZMod 73) * h - Pointed.scalar (F.map e.inv) * h64
  have hT : ∀ {X Y : FreeLinear (ZMod 73) FT} (f : X ⟶ Y),
      Pointed.weight L (withCouponObj X) (withCouponObj Y) (ofTangles f) =
        Pointed.weight F X Y f := fun f =>
    Finsupp.linearCombination_mapDomain (R := ZMod 73) _ f
  have hrel : ∀ (A B : FreeLinear (ZMod 73) (CouponTangle (ZMod 73) 3)),
      (couponSkeinIdeal (ZMod 73) 3 xOne sOne).hom A B ≤ (Pointed.weightIdeal L).hom A B := by
    refine couponSkeinIdeal_le (fun {X Y f} h => ?_) ?_
    · rw [Pointed.mem_weightIdeal, hT]
      cases h <;>
        simp only [map_sub, map_smul, smul_eq_mul, Pointed.weight_single, hbr, htw, hcirc,
          hinv _ hbr] <;>
        erw [Pointed.weight_id] <;>
        decide
    · rw [Pointed.mem_weightIdeal, map_sub, hT, Homfly.couponPair, Pointed.weight_single]
      change gval * 1 - gval = 0
      rw [mul_one, sub_self]
  have hne : ∀ {A B : FreeLinear (ZMod 73) (CouponTangle (ZMod 73) 3)} (f g : A ⟶ B),
      Pointed.weight L A B f ≠ Pointed.weight L A B g →
        (couponSkeinIdeal (ZMod 73) 3 xOne sOne).quotientFunctor.map f ≠
          (couponSkeinIdeal (ZMod 73) 3 xOne sOne).quotientFunctor.map g := by
    intro A B f g h e
    have e' := ((couponSkeinIdeal (ZMod 73) 3 xOne sOne).quotientFunctor_map_eq_zero_iff
      (f - g)).1 (by rw [Functor.map_sub, e, sub_self])
    have h0 := hrel A B e'
    rw [Pointed.mem_weightIdeal, map_sub, sub_eq_zero] at h0
    exact h h0
  refine ⟨by decide, hne (FreeLinear.single
      (X := withCouponObj (wordObj (ZMod 73) [false]))
      (Y := withCouponObj (wordObj (ZMod 73) [false]))
      (WithCoupons.of (FT.twist.hom.app (FT.of [false]))))
    (FreeLinear.single (WithCoupons.of (FT.twist.inv.app (FT.of [false])))) ?_, ?_⟩
  · rw [Pointed.weight_single, Pointed.weight_single]
    change Pointed.scalar (F.map (FT.twist.hom.app (FT.of [false]))) ≠
      Pointed.scalar (F.map (FT.twist.app (FT.of [false])).inv)
    rw [htw, hinv (FT.twist.app (FT.of [false])) htw]
    decide
  · intro e
    refine hne (FreeLinear.single
      (X := withCouponObj (wordObj (ZMod 73) [false, false]))
      (Y := withCouponObj (wordObj (ZMod 73) [false, false]))
      (WithCoupons.of (β_ (FT.of [false]) (FT.of [false])).hom) ≫
        FreeLinear.single (X := withCouponObj (wordObj (ZMod 73) [false, false]))
          (Y := withCouponObj (wordObj (ZMod 73) [false, false]))
          (WithCoupons.of (β_ (FT.of [false]) (FT.of [false])).hom)) (𝟙 _) ?_ ?_
    · rw [Pointed.weight_comp, Pointed.weight_single, Pointed.weight_id]
      change Pointed.scalar (F.map (β_ (FT.of [false]) (FT.of [false])).hom) *
        Pointed.scalar (F.map (β_ (FT.of [false]) (FT.of [false])).hom) ≠ 1
      rw [hbr]
      decide
    · rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact e

end LevelOne

section CubeGraphs

open FurtherNotions.CouponGraphs RibbonDiagramB RibbonGraphB

variable {X Y Z X' Y' : FreeMonoidalCategory (Plain Bool × Bool)}

/-- **The morphisms are ribbon graphs in the cube.**  The framed oriented ribbon graphs with coupons
at which `N` ribbons end, all directed into the coupon or all directed out of it, span the morphisms
of the skein category.  Graphs that can be deformed into each other have the same class, and a linear
combination of graphs is zero exactly when it lies in the tensor ideal of the relations, where
deformable graphs are the same tangle with coupons. -/
theorem cubeGraphs :
    Function.Surjective (cubeGraphClass x s : (CubeGraph k N X Y →₀ k) →ₗ[k]
        ((rowObj x s X : CouponSkeinCategory k N x s) ⟶ rowObj x s Y)) ∧
      (∀ F G : CubeGraph k N X Y, F.1.IsDeformableTo G.1 →
        cubeGraphClass x s (.single F 1) = cubeGraphClass x s (.single G 1)) ∧
      (∀ c : CubeGraph k N X Y →₀ k, cubeGraphClass x s c = 0 ↔
        c.mapDomain cubeGraphMorphism ∈ (couponSkeinIdeal k N x s).hom ⟨_⟩ ⟨_⟩) ∧
      ∀ F G : CubeGraph k N X Y, cubeGraphMorphism F = cubeGraphMorphism G ↔
        F.1.IsDeformableTo G.1 :=
  ⟨cubeGraphClass_surjective x s, fun _ _ => cubeGraphClass_single_eq x s,
    cubeGraphClass_eq_zero_iff x s, cubeGraphMorphism_eq_iff⟩

/-- The object of a row of ribbon ends is its word of signs.  Graphs on top of each other are
composites, the lower graph first, and graphs side by side are tensor products. -/
theorem cubeGraphs_comp_tensor :
    (∀ u : List Bool, rowObj x s (rowOf Plain.ribbon u) = obj (k := k) (N := N) x s u) ∧
      (∀ (F : CubeGraph k N X Y) (G : CubeGraph k N Y Z) (S : CubeGraph k N X Z),
        F.1.IsStack G.1 S.1 → (cubeGraphClass x s (.single S 1) :
            (rowObj x s X : CouponSkeinCategory k N x s) ⟶ rowObj x s Z) =
          cubeGraphClass x s (.single F 1) ≫ cubeGraphClass x s (.single G 1)) ∧
      ∀ (F : CubeGraph k N X Y) (G : CubeGraph k N X' Y')
        (S : CubeGraph k N (X.tensor X') (Y.tensor Y')),
        F.1.IsTensor G.1 S.1 → cubeGraphClass x s (.single S 1) =
          cubeGraphClass x s (.single F 1) ⊗ₘ cubeGraphClass x s (.single G 1) :=
  ⟨rowObj_rowOf x s, fun _ _ _ => cubeGraphClass_single_stack x s,
    fun _ _ _ => cubeGraphClass_single_tensor x s⟩

end CubeGraphs

end Homfly.CouponSkeinCategory.Test

end
