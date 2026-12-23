import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoJordan
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoLevi

/-!
# Linear characters and the Jordan decomposition for `GL₂` over the field with two elements

The data by which an element `s` of the dual group gives a Levi subgroup and a linear character of
it.

* `nonempty_jordanDecompositionData_one`: for `s = 1` there are such data for every group, with the
  whole group as Levi subgroup.
* `GLTwoFrobenius.linearCharacter_eq_one`: for `GL₂` and `s = 1` the linear character is trivial.
* `GLTwoFrobenius.nonempty_jordanDecompositionData_of_orderOf_eq_three`: for `GL₂` and an element of
  order three the Levi subgroup is the nonsplit torus.
* `GLTwoFrobenius.isEmpty_jordanDecompositionData_of_orderOf_eq_two`: for `GL₂` there are no such
  data for an element of order two, which is unipotent.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {𝒢 : ReductiveGroupWithFrobenius k H ι X Y}
  {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X} {K : Type u} [Field K] [IsAlgClosed K]
  [CharZero K] (D : DeligneLusztigDatum 𝒢 𝒢' K)

/-- For `s = 1` the Levi subgroup is the whole group and the linear character is trivial. -/
theorem nonempty_jordanDecompositionData_one (ℓ : ℕ) :
    Nonempty (JordanDecompositionData D ℓ 1) := by
  have : Infinite k := IsAlgClosed.instInfinite
  exact ⟨{
    isPRegular := by simp [IsPRegular]
    levi := ⊤
    linearCharacter := 1
    apply_unipotent := fun _ _ => rfl
    isDual := ⟨D.dualTori, 0, 0,
      ⟨rfl, ⟨1, trivial, fun t => by simp⟩, ⟨1, trivial, fun t => by simp⟩⟩,
      D.dualTori.levi_zero.symm,
      GLTwoFrobenius.centralizer_one.trans D.dualTori.symm.levi_zero.symm, fun i => by simp,
      fun Q _ => isDualAt_one D Q _⟩ }⟩

end General

/-- A torus in characteristic `p` has no element of order `p`. -/
theorem DualTori.eq_one_of_pow_eq_one {k : Type u} [Field k] {H H' : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'}
    {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : DualTori φ φ' ι X Y) (p : ℕ) [Fact p.Prime] [CharP k p]
    {g : Points k H k} (hg : g ∈ Set.range P.point) (h : g ^ p = 1) : g = 1 := by
  obtain ⟨t, rfl⟩ := hg
  have h1 (n : ℕ) : P.point (t ^ n) = P.point t ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, TorusDuality.point_one]
    | succ n ih => rw [pow_succ, pow_succ, TorusDuality.point_mul, ih]
  have h2 : t ^ p = 1 := P.point_injective (by rw [h1, h, TorusDuality.point_one])
  have h3 : t = 1 := MonoidHom.ext fun x => by
    have h4 : t x ^ p = 1 := DFunLike.congr_fun h2 x
    exact frobenius_inj k p (h4.trans (one_pow p).symm)
  rw [h3, TorusDuality.point_one]

namespace GLTwoFrobenius

variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {K : Type} [Field K] [IsAlgClosed K]
  [CharZero K]
  {D : DeligneLusztigDatum (withFrobenius k 2 1 le_rfl) (dualWithFrobenius k 2 1 le_rfl) K}
  (hD : D.dualTori = dualTori k 2 1)

include hD

/-- For an element of order three the Levi subgroup is the nonsplit torus. -/
theorem nonempty_jordanDecompositionData_of_orderOf_eq_three
    {s : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)} (hs : orderOf s = 3) {ℓ : ℕ}
    (hℓ : Nat.Coprime 3 ℓ) : Nonempty (JordanDecompositionData D ℓ s) := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨P, hP, hT, hT'⟩ := exists_isConj le_rfl (nonsplitTorus k)
  have hc := centralizer_eq_torus hs
  have hs' : (s : Points k (HopfPoint.GLTwo k) k) ∈ Set.range P.point' := by
    rw [hT', ← hc]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  obtain ⟨θ, hθ⟩ := TorusDuality.exists_isDualAt_of_pointsEnd_eq D hT hs' s.2
  have hreg : IsPRegular ℓ s := by rwa [IsPRegular, hs]
  refine ⟨⟨hreg, (nonsplitTorus k).torus, θ, ?_, P, (1, 0), ReductivePinningSanity.GL2.e₁, hD ▸ hP,
    SetLike.coe_injective (hT.symm.trans (levi_of_ne hP (by simp)).symm),
    hc.trans (SetLike.coe_injective (hT'.symm.trans (levi'_of_ne hP (by simp)).symm)), ?_, ?_⟩⟩
  · rintro g ⟨n, hn⟩
    have h3 : g ^ 3 = 1 := card_nonsplitTorus k ▸ pow_card_eq_one'
    rw [ringChar.eq k 2] at hn
    have h1 := pow_gcd_eq_one.2 ⟨hn, h3⟩
    rw [(Nat.Coprime.pow_left n (by decide) : Nat.gcd (2 ^ n) 3 = 1), pow_one] at h1
    rw [h1, map_one]
  · intro i
    rw [apply_root_eq_zero_iff hP, apply_coroot_eq_zero_iff hP]
    simp
  · rintro Q ⟨hQ, ⟨g, hg, hQg⟩, ⟨g', hg', hQg'⟩⟩
    refine hθ.congr hQ (fun t => ?_) fun t => ?_
    · rw [hQg, (nonsplitTorus k).comm g hg _ (hT.subset ⟨t, rfl⟩), mul_inv_cancel_right]
    · rw [hc] at hg'
      rw [hQg', (nonsplitTorus k).comm g' hg' _ (hT'.subset ⟨t, rfl⟩), mul_inv_cancel_right]

omit hD

open ReductivePinningSanity.GL2 in
/-- A Levi subgroup of `GL₂` with an element of order two is the whole group. -/
theorem apply_eq_of_pow_two_eq_one
    {P : DualTori (frobenius k 2 1) (frobenius k 2 1) Bool XG (ℤ × ℤ)}
    (hP : (dualTori k 2 1).IsConj P ⊤ ⊤) {x : XG} {u : Points k (HopfPoint.GLTwo k) k}
    (hu : u ∈ P.levi' x) (h : u ^ 2 = 1) (h1 : u ≠ 1) : x (1, 0) = x (0, 1) := by
  have : Infinite k := IsAlgClosed.instInfinite
  by_contra hx
  exact h1 (P.symm.eq_one_of_pow_eq_one 2 ((levi'_of_ne hP hx).subset hu) h)

include hD

/-- For `s = 1` the linear character of every such datum is trivial. -/
theorem linearCharacter_eq_one {ℓ : ℕ} (J : JordanDecompositionData D ℓ 1) :
    J.linearCharacter = 1 := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨P, y, x, hP, hy, hx, hr, -⟩ := J.isDual
  rw [hD] at hP
  let e := GLTwoBlock.fixedEquiv k
  have he (a : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) (ha : a ^ 2 = 1) : e a ^ 2 = 1 := by
    rw [← map_pow, ha, map_one]
  have hx1 : x (1, 0) = x (0, 1) := by
    obtain ⟨u, hu, hu1⟩ : ∃ u : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), u ^ 2 = 1 ∧ u ≠ 1 := by
      decide
    refine apply_eq_of_pow_two_eq_one hP (u := e u) (hx.le (centralizer_one.ge trivial))
      (congrArg Subtype.val (he u hu)) fun h => hu1 (e.injective ?_)
    exact (Subtype.ext h).trans (map_one e).symm
  have hy1 : J.levi = ⊤ := hy.trans (levi_of_eq hP ((apply_root_eq_zero_iff hP true y).1
    ((hr true).2 ((apply_coroot_eq_zero_iff hP true x).2 hx1))))
  have h (a : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) (ha : a ^ 2 = 1) :
      J.linearCharacter ⟨e a, hy1.ge trivial⟩ = 1 :=
    J.apply_unipotent _ ⟨1, Subtype.ext (by rw [ringChar.eq k 2]; exact he a ha)⟩
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
      ∃ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = g := by
    decide
  refine MonoidHom.ext fun g => ?_
  obtain ⟨a, b, ha, hb, hab⟩ := hg (e.symm g)
  have h1 : g = ⟨e a, hy1.ge trivial⟩ * ⟨e b, hy1.ge trivial⟩ :=
    Subtype.ext (((e.apply_symm_apply g).symm.trans (congrArg e hab.symm)).trans (map_mul e a b))
  rw [h1, map_mul, h a ha, h b hb, mul_one, MonoidHom.one_apply]

/-- There are no such data for an element of order two: its centraliser is not a Levi subgroup. -/
theorem isEmpty_jordanDecompositionData_of_orderOf_eq_two
    {s : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)} (hs : orderOf s = 2) {ℓ : ℕ} :
    IsEmpty (JordanDecompositionData D ℓ s) := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine ⟨fun J => ?_⟩
  obtain ⟨P, y, x, hP, -, hx, -, -⟩ := J.isDual
  rw [hD] at hP
  obtain ⟨hs2, hs1⟩ := orderOf_eq_prime_iff.1 hs
  have hx1 : x (1, 0) = x (0, 1) := apply_eq_of_pow_two_eq_one hP
    (hx.le (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (congrArg Subtype.val hs2)
    fun h => hs1 (Subtype.ext h)
  have hc (g : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) : g * s = s * g :=
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1
      ((hx.trans (levi'_of_eq hP hx1)).ge (Subgroup.mem_top _)))
  let e := GLTwoBlock.fixedEquiv k
  have key : ∀ a : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), a ≠ 1 → ∃ b, b * a ≠ a * b := by
    decide
  obtain ⟨b, hb⟩ := key (e.symm s) fun h => hs1 (by rw [← e.apply_symm_apply s, h, map_one])
  exact hb (e.injective (by rw [map_mul, map_mul, e.apply_symm_apply, hc]))

end GLTwoFrobenius

end ComplementaryLemmas
