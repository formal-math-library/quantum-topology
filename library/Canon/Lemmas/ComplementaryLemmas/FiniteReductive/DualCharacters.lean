import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualTori
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig

/-!
# The characters of a finite torus and the elements of the dual torus

The correspondence of the characters of the finite torus `T^F` with the elements of the dual torus is
multiplicative, and an element determines its character.
-/

noncomputable section

universe u

open HopfAlgebra

namespace DeligneLusztigDatum

open ComplementaryLemmas

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {𝒢 : ReductiveGroupWithFrobenius k H ι X Y}
  {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X} {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  {D : DeligneLusztigDatum 𝒢 𝒢' K}

/-- A character that corresponds to the element `1` of the dual torus is trivial on the torus. -/
theorem IsDualAt.apply_eq_one {P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y}
    {M : Subgroup (Points k H k)}
    {θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    (h : D.IsDualAt P θ 1) {g : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))}
    {t : Multiplicative X →* k} (hg : P.point t = g) : θ g = 1 := by
  obtain ⟨x, v, hv, hθ, h1⟩ := h
  have hroot : D.root.comp v.toMultiplicative = 1 := P.point'_injective
    (h1.symm.trans (torusPoint_one P.splitting'.torus).symm)
  obtain ⟨n, w, hw⟩ := DualTori.exists_pow_mul (ringChar k) v fun y =>
    (D.root_eq_one_iff (v y)).1 (DFunLike.congr_fun hroot (.ofAdd y))
  let z := P.splitting.rootDatum.toLinearMap.toPerfPair.symm w.toIntLinearMap
  have hz (y : Y) : P.splitting.rootDatum.toLinearMap z y = w y :=
    DFunLike.congr_fun (LinearMap.apply_symm_toPerfPair_self (p := P.splitting.rootDatum.toLinearMap)
      w.toIntLinearMap) y
  have hx : P.frobenius z - z = ringChar k ^ n • x := by
    apply P.splitting.rootDatum.toLinearMap.toPerfPair.injective
    ext y
    apply Int.cast_injective (α := ℚ)
    simp only [LinearMap.toPerfPair_apply, map_sub, LinearMap.sub_apply, P.adjoint, hz, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul, Int.cast_sub, ← hw, ← mul_sub]
    rw [hv]
    push_cast
    rfl
  have ht : t.comp P.frobenius.toMultiplicative = t := P.point_injective <| by
    rw [← P.pointsEnd_point, hg]
    exact g.1.2
  have hz' : t (.ofAdd (P.frobenius z)) = t (.ofAdd z) := DFunLike.congr_fun ht (.ofAdd z)
  have hu : t (.ofAdd (P.frobenius z - z)) = 1 := by
    rw [sub_eq_add_neg, ofAdd_add, map_mul, hz', ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
      map_one]
  have : Fact (ringChar k).Prime := ⟨𝒢.isFrobenius.1⟩
  have hp : t (.ofAdd x) ^ (ringChar k ^ n * 1) = 1 := by
    rw [mul_one, ← map_pow, ← ofAdd_nsmul, ← hx, hu]
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, pow_one] at hp
  exact Units.ext ((hθ g t hg).trans (by rw [hp, map_one, Units.val_one]))

/-- The correspondence of characters and elements is multiplicative. -/
theorem IsDualAt.mul {P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y} {M : Subgroup (Points k H k)}
    {θ η : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s t : Points k H' k} (hθ : D.IsDualAt P θ s) (hη : D.IsDualAt P η t) :
    D.IsDualAt P (θ * η) (s * t) := by
  obtain ⟨x, v, hv, hθ, rfl⟩ := hθ
  obtain ⟨y, w, hw, hη, rfl⟩ := hη
  refine ⟨x + y, v + w, fun z => ?_, fun g r hg => ?_, ?_⟩
  · rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply, Int.cast_add,
      ← hv, ← hw]
    ring
  · rw [MonoidHom.mul_apply, Units.val_mul, hθ g r hg, hη g r hg, ← map_mul, ← map_mul, ofAdd_add]
  · have h : D.root.comp (v + w).toMultiplicative =
        D.root.comp v.toMultiplicative * D.root.comp w.toMultiplicative :=
      MonoidHom.ext fun z => map_mul D.root _ _
    rw [h]
    exact (torusPoint_mul P.splitting'.torus _ _).symm

theorem IsDualAt.inv {P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y} {M : Subgroup (Points k H k)}
    {θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s : Points k H' k} (hθ : D.IsDualAt P θ s) : D.IsDualAt P θ⁻¹ s⁻¹ := by
  obtain ⟨x, v, hv, hθ, rfl⟩ := hθ
  refine ⟨-x, -v, fun z => ?_, fun g r hg => ?_, ?_⟩
  · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_neg, LinearMap.neg_apply, Int.cast_neg,
      ← hv]
    ring
  · rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, hθ g r hg, inv_eq_iff_eq_inv, eq_comm]
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, map_one]
  · apply inv_eq_of_mul_eq_one_left
    refine (torusPoint_mul P.splitting'.torus _ _).symm.trans
      (Eq.trans ?_ (torusPoint_one P.splitting'.torus))
    congr 1
    ext z
    change D.root _ * D.root _ = 1
    rw [← map_mul]
    exact (congrArg D.root (neg_add_cancel (v z))).trans (map_one _)

/-- For given dual tori an element determines its character on the torus. -/
theorem IsDualAt.apply_eq {P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y}
    {M : Subgroup (Points k H k)}
    {θ η : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s : Points k H' k} (hθ : D.IsDualAt P θ s) (hη : D.IsDualAt P η s)
    {g : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))}
    {t : Multiplicative X →* k} (hg : P.point t = g) : θ g = η g := by
  have h := hθ.mul hη.inv
  rw [mul_inv_cancel] at h
  exact mul_inv_eq_one.1 (h.apply_eq_one hg)

/-- The correspondence depends on the dual tori only through the root datum and the points. -/
theorem IsDualAt.congr {P Q : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y} {M : Subgroup (Points k H k)}
    {θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s : Points k H' k} (h : D.IsDualAt P θ s) (h0 : Q.splitting.rootDatum = P.splitting.rootDatum)
    (h1 : ∀ t, Q.point t = P.point t) (h2 : ∀ t, Q.point' t = P.point' t) : D.IsDualAt Q θ s := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨x, v, hv, hθ, rfl⟩ := h
  have h3 : Q.frobenius' = P.frobenius' := DualTori.frobenius_eq (P := P.symm) (Q := Q.symm) h2
  exact ⟨x, v, fun y => by rw [h3, h0, hv], fun g t hg => hθ g t ((h1 t).symm.trans hg), (h2 _).symm⟩

end DeligneLusztigDatum

end
