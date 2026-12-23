import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

/-!
# Dual maximal tori

For dual tori `T` and `T*` of a `DualTori`, a point of `T` is determined by the values of the
characters, and `F` acts on it through the action on the characters.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas.DualTori

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'} {ι X Y : Type u} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (P : DualTori φ φ' ι X Y)

theorem torusPoint_injective {A : Type u} [CommRing A] [HopfAlgebra k A] {M : Type u}
    [AddCommGroup M] {f : A →ₐ[k] AddMonoidAlgebra k M} (hf : Function.Surjective f) :
    Function.Injective (torusPoint (R := k) f) := by
  intro s t h
  have h' : (AddMonoidAlgebra.lift k k M s).comp f = (AddMonoidAlgebra.lift k k M t).comp f :=
    congrArg (fun p : Points k A k => p.val.ofConv) h
  refine (AddMonoidAlgebra.lift k k M).injective (AlgHom.ext fun a => ?_)
  obtain ⟨b, rfl⟩ := hf a
  exact DFunLike.congr_fun h' b

theorem point_injective : Function.Injective P.point :=
  torusPoint_injective P.splitting.torus_surjective

theorem point'_injective : Function.Injective P.point' :=
  torusPoint_injective P.splitting'.torus_surjective

/-- The Frobenius endomorphism acts on the torus `T` through the characters. -/
theorem pointsEnd_point (t : Multiplicative X →* k) : pointsEnd φ k (P.point t) =
    P.point (t.comp P.frobenius.toMultiplicative) := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  change AddMonoidAlgebra.lift k k X t (P.splitting.torus (φ h)) =
    AddMonoidAlgebra.lift k k X (t.comp P.frobenius.toMultiplicative) (P.splitting.torus h)
  rw [P.torus_apply]
  generalize P.splitting.torus h = a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single x r => simp

/-- The dual tori with the two groups exchanged. -/
def symm (P : DualTori φ φ' ι X Y) : DualTori φ' φ ι Y X where
  splitting := P.splitting'
  splitting' := P.splitting
  rootDatum_eq := by rw [P.rootDatum_eq, RootPairing.flip_flip]
  frobenius := P.frobenius'
  frobenius' := P.frobenius
  torus_apply := P.torus_apply'
  torus_apply' := P.torus_apply
  adjoint y x := by
    rw [P.rootDatum_eq]
    exact (P.adjoint x y).symm

theorem exists_pow_ne_one [Infinite k] {n : ℤ} (hn : n ≠ 0) : ∃ b : kˣ, b ^ n ≠ 1 := by
  by_contra! h
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have h1 : rootsOfUnity n.natAbs k = ⊤ := top_unique fun b _ => by
    rw [mem_rootsOfUnity]
    exact pow_natAbs_eq_one.2 (h b)
  have h2 : Finite (⊤ : Subgroup kˣ) := h1 ▸ inferInstance
  have h3 : Finite kˣ := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  have h4 : Finite k := Finite.of_surjective (fun o : Option kˣ => o.elim 0 Units.val) fun a => by
    by_cases ha : a = 0
    · exact ⟨none, ha.symm⟩
    · exact ⟨some (Units.mk0 a ha), rfl⟩
  exact not_finite k

/-- The homomorphisms to the multiplicative group of an infinite field separate the characters. -/
theorem exists_apply_ne_one [Infinite k] (P : DualTori φ φ' ι X Y) {x : X} (hx : x ≠ 0) :
    ∃ t : Multiplicative X →* k, t (.ofAdd x) ≠ 1 := by
  have hy : ∃ y, P.splitting.rootDatum.toLinearMap x y ≠ 0 := by
    by_contra! h
    refine hx (P.splitting.rootDatum.toLinearMap.toPerfPair.injective ?_)
    ext y
    simpa using h y
  obtain ⟨y, hy⟩ := hy
  obtain ⟨b, hb⟩ := exists_pow_ne_one (k := k) hy
  exact ⟨(Units.coeHom k).comp ((zpowersHom kˣ b).comp
    (P.splitting.rootDatum.toLinearMap.flip y).toAddMonoidHom.toMultiplicative),
      fun h => hb (Units.ext h)⟩

/-- The action of the Frobenius endomorphism on the characters is determined by the points. -/
theorem frobenius_eq [Infinite k] {P Q : DualTori φ φ' ι X Y} (h : ∀ t, Q.point t = P.point t) :
    Q.frobenius = P.frobenius := by
  ext x
  by_contra hx
  obtain ⟨t, ht⟩ := P.exists_apply_ne_one (sub_ne_zero.2 hx)
  have h1 : t.comp Q.frobenius.toMultiplicative = t.comp P.frobenius.toMultiplicative :=
    Q.point_injective (by rw [← Q.pointsEnd_point, h, h, P.pointsEnd_point])
  have h2 : t (.ofAdd (Q.frobenius x)) = t (.ofAdd (P.frobenius x)) := DFunLike.congr_fun h1 (.ofAdd x)
  refine ht ?_
  rw [sub_eq_add_neg, ofAdd_add, map_mul, h2, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    map_one]

/-- A homomorphism from a finitely generated group to the rational numbers whose denominators are powers
of `p` has a common denominator. -/
theorem exists_pow_mul {Y : Type*} [AddCommGroup Y] [Module.Finite ℤ Y] (p : ℕ) (v : Y →+ ℚ)
    (hv : ∀ y, ∃ (n : ℕ) (m : ℤ), (p : ℚ) ^ n * v y = m) :
    ∃ (n : ℕ) (w : Y →+ ℤ), ∀ y, (p : ℚ) ^ n * v y = w y := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Y)
  choose n m hnm using hv
  have key (y : Y) : ∃ m : ℤ, (p : ℚ) ^ (∑ a ∈ s, n a) * v y = m := by
    have hy : y ∈ Submodule.span ℤ (s : Set Y) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      refine ⟨p ^ (∑ a ∈ s.erase y, n a) * m y, ?_⟩
      rw [← Finset.add_sum_erase s n hy, add_comm, pow_add, mul_assoc, hnm]
      push_cast
      rfl
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact ⟨i + j, by rw [map_add, mul_add, hi, hj, Int.cast_add]⟩
    | smul c a _ ha =>
      obtain ⟨i, hi⟩ := ha
      exact ⟨c * i, by rw [map_zsmul, zsmul_eq_mul, mul_left_comm, hi, Int.cast_mul]⟩
  choose w hw using key
  refine ⟨∑ a ∈ s, n a, AddMonoidHom.mk' w fun a b => ?_, fun y => hw y⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, ← hw, ← hw, ← hw, map_add, mul_add]

end ComplementaryLemmas.DualTori

end
