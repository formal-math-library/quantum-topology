import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CommutativeGroup
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualTori
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Torus

/-!
# The multiplicative group as a finite reductive group

The multiplicative group over an algebraically closed field of characteristic `p`, with the Frobenius
endomorphism `x ↦ x^q`, is its only stable maximal torus, and it is dual to itself.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.GmFrobenius

variable (k : Type) [Field k] (p f : ℕ)

theorem frobenius_apply (a : AddMonoidAlgebra k ℤ) :
    frobenius k p f a = AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft ((p ^ f : ℕ) : ℤ)) a := rfl

/-- The multiplicative group is dual to itself. -/
def dualTori : DualTori (frobenius k p f) (frobenius k p f) Empty ℤ ℤ where
  splitting := split k
  splitting' := split k
  rootDatum_eq := RootPairing.ext (by exact LinearMap.flip_mul.symm) (Subsingleton.elim _ _)
    ((Set.range_eq_empty _).trans (Set.range_eq_empty _).symm)
  frobenius := AddMonoidHom.mulLeft ((p ^ f : ℕ) : ℤ)
  frobenius' := AddMonoidHom.mulLeft ((p ^ f : ℕ) : ℤ)
  torus_apply _ := rfl
  torus_apply' _ := rfl
  adjoint x y := by
    change ((p ^ f : ℕ) : ℤ) * x * y = x * ((p ^ f : ℕ) * y)
    ring

/-- The coordinate of a point of the multiplicative group. -/
def coord : Points k (AddMonoidAlgebra k ℤ) k →* kˣ :=
  Units.map
    { toFun := fun g => g.ofConv (AddMonoidAlgebra.single 1 1)
      map_one' := by
        rw [show (1 : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k)).ofConv (AddMonoidAlgebra.single 1 1) =
          algebraMap k k (Coalgebra.counit (AddMonoidAlgebra.single (1 : ℤ) (1 : k))) from rfl]
        simp
      map_mul' := fun g h => by
        change (g * h) (AddMonoidAlgebra.single 1 1) = _
        rw [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single]
        simp }

variable {k} {p f}

theorem coord_point (t : Multiplicative ℤ →* k) :
    (coord k ((dualTori k p f).point t) : k) = t (.ofAdd 1) := by
  change AddMonoidAlgebra.lift k k ℤ t (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]

theorem coord_injective : Function.Injective (coord k) := by
  intro g h e
  have h1 : (g.val.ofConv : AddMonoidAlgebra k ℤ →* k).comp (AddMonoidAlgebra.of k ℤ) =
      (h.val.ofConv : AddMonoidAlgebra k ℤ →* k).comp (AddMonoidAlgebra.of k ℤ) :=
    MonoidHom.ext_mint (congrArg Units.val e)
  exact Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext
    (fun n => DFunLike.congr_fun h1 (.ofAdd n)) (Subsingleton.elim _ _)))

theorem exists_point_eq (p f : ℕ) (g : Points k (AddMonoidAlgebra k ℤ) k) :
    ∃ t, (dualTori k p f).point t = g :=
  ⟨(Units.coeHom k).comp (zpowersHom kˣ (coord k g)),
    coord_injective (Units.ext ((coord_point _).trans (by simp)))⟩

theorem coord_surjective : Function.Surjective (coord k) := fun b =>
  ⟨(dualTori k 1 1).point ((Units.coeHom k).comp (zpowersHom kˣ b)),
    Units.ext ((coord_point _).trans (by simp))⟩

theorem coord_pointsEnd (g : Points k (AddMonoidAlgebra k ℤ) k) :
    coord k (pointsEnd (frobenius k p f) k g) = coord k g ^ p ^ f := by
  refine Units.ext ?_
  change g.val.ofConv (frobenius k p f (AddMonoidAlgebra.single 1 1)) =
    g.val.ofConv (AddMonoidAlgebra.single 1 1) ^ p ^ f
  rw [frobenius_apply, AddMonoidAlgebra.mapDomain_single, ← map_pow, AddMonoidAlgebra.single_pow,
    one_pow]
  congr 2

/-- For dual tori of the multiplicative group the Frobenius endomorphism acts on the characters by the
multiplication with `q`. -/
theorem frobenius_eq_nsmul [Infinite k] {H' ι X Y : Type} [CommRing H'] [HopfAlgebra k H']
    {φ' : H' →ₐc[k] H'} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : DualTori (frobenius k p f) φ' ι X Y) (x : X) :
    P.frobenius x = p ^ f • x := by
  by_contra hx
  obtain ⟨t, ht⟩ := P.exists_apply_ne_one (sub_ne_zero.2 hx)
  have h (n : ℕ) : P.point (t ^ n) = P.point t ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact torusPoint_one P.splitting.torus
    | succ n hn =>
      rw [pow_succ, pow_succ, ← hn]
      exact torusPoint_mul P.splitting.torus _ _
  have h1 : t.comp P.frobenius.toMultiplicative = t ^ p ^ f := P.point_injective (by
    rw [← P.pointsEnd_point, h]
    exact coord_injective (by rw [coord_pointsEnd, map_pow]))
  have h2 : t (.ofAdd (P.frobenius x)) = t (.ofAdd (p ^ f • x)) := by
    rw [ofAdd_nsmul, map_pow]
    exact DFunLike.congr_fun h1 (.ofAdd x)
  refine ht ?_
  rw [sub_eq_add_neg, ofAdd_add, map_mul, h2, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    map_one]

variable [hp : Fact p.Prime]

theorem coord_pow_eq_one {s : Points k (AddMonoidAlgebra k ℤ) k}
    (hs : pointsEnd (frobenius k p f) k s = s) : coord k s ^ (p ^ f - 1) = 1 := by
  apply mul_right_cancel (b := coord k s)
  rw [one_mul, pow_sub_one_mul (pow_ne_zero f hp.out.ne_zero), ← coord_pointsEnd, hs]

theorem finite_fixed (hf : 1 ≤ f) :
    Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)) := by
  have hq : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.out.one_lt
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  exact Finite.of_injective (β := rootsOfUnity (p ^ f - 1) k)
    (fun g => ⟨coord k g.1, (mem_rootsOfUnity _ _).2 (coord_pow_eq_one g.2)⟩)
    fun g h e => Subtype.ext (coord_injective (congrArg Subtype.val e))

variable (k) in
/-- The multiplicative group of the field with three elements has an element of order two. -/
theorem exists_orderOf_eq_two [CharP k 3] :
    ∃ s : (pointsEnd (frobenius k 3 1) k).eqLocus (MonoidHom.id _), orderOf s = 2 := by
  obtain ⟨g, hg⟩ := coord_surjective (-1 : kˣ)
  refine ⟨⟨g, coord_injective ?_⟩, orderOf_eq_prime (Subtype.ext (coord_injective ?_)) fun h => ?_⟩
  · change coord k (pointsEnd (frobenius k 3 1) k g) = coord k g
    rw [coord_pointsEnd, hg]
    exact Units.ext (by norm_num)
  · change coord k (g ^ 2) = coord k 1
    rw [map_pow, hg, neg_one_sq, map_one]
  · have h1 : (-1 : kˣ) = 1 := hg.symm.trans ((congrArg (fun x => coord k x.1) h).trans (map_one _))
    have h2 : (2 : k) = 0 := by
      have h3 := congrArg Units.val h1
      rw [Units.val_neg, Units.val_one] at h3
      linear_combination -h3
    exact (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff k 3 2).1 (by exact_mod_cast h2))

variable [IsAlgClosed k]

theorem pointsEnd_surjective : Function.Surjective (pointsEnd (frobenius k p f) k) := by
  intro g
  have hq : p ^ f ≠ 0 := pow_ne_zero f hp.out.ne_zero
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (coord k g : k) (Nat.pos_of_ne_zero hq)
  have hb0 : b ≠ 0 := fun h => (coord k g).ne_zero (by rw [← hb, h, zero_pow hq])
  obtain ⟨h, hh⟩ := coord_surjective (Units.mk0 b hb0)
  exact ⟨h, coord_injective (by rw [coord_pointsEnd, hh]; exact Units.ext hb)⟩

variable (k p f) in
/-- The multiplicative group as a stable maximal torus in itself. -/
def torus : FrobeniusTorus (frobenius k p f) where
  cocharacter := BialgHom.id k _
  comm a _ b _ := points_mul_comm a b
  map_torus := by
    rw [dynamicLevi_eq_top]
    exact Subgroup.map_top_of_surjective _ pointsEnd_surjective

end ComplementaryLemmas.GmFrobenius

end
