import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoCocharacter
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoDual

/-!
# The stable maximal tori of `GL₂` and their duals

Every maximal torus of `GL₂` that is stable under the Frobenius endomorphism is in duality with itself, and
this duality is conjugate to that of the diagonal torus.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfPoint ReductivePinningSanity.GL2 Matrix

namespace ComplementaryLemmas.GLTwoFrobenius

variable {k : Type} [Field k] {p f : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- The matrix of a point of the diagonal torus. -/
theorem symm_point (t : Multiplicative XG →* k) :
    ((pointsEquiv k k).symm ((dualTori k p f).point t)).val =
      !![t (.ofAdd e₁), 0; 0, t (.ofAdd e₂)] := by
  refine Matrix.ext fun i j => ?_
  change AddMonoidAlgebra.lift k k XG t ((split k).torus (GLTwo.x i j)) = _
  rw [torus_x]
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of a point of the dual torus. -/
theorem symm_point' (t : Multiplicative (ℤ × ℤ) →* k) :
    ((pointsEquiv k k).symm ((dualTori k p f).point' t)).val =
      !![t (.ofAdd (1, 0)), 0; 0, t (.ofAdd (0, 1))] := by
  refine Matrix.ext fun i j => ?_
  change AddMonoidAlgebra.lift k k (ℤ × ℤ) t (AddMonoidAlgebra.mapDomain (coordinates : XG →+ ℤ × ℤ)
    ((split k).torus (GLTwo.x i j))) = _
  rw [torus_x]
  fin_cases i <;> fin_cases j <;> simp [coordinates]

variable (k p f) in
/-- A torus of `GL₂` in duality with itself, with another action of Frobenius on the characters. -/
theorem pointsEnd_conj {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : DualTori (frobenius k p f) (frobenius k p f) Bool X Y) {h n : SL(2, k)}
    (hh : SpecialLinearGroup.map (iterateFrobenius k p f) h = h * n) {g : X →+ X}
    {t : Multiplicative X →* k}
    (hn : pointsEquiv k k n * P.point (t.comp P.frobenius.toMultiplicative) =
      P.point (t.comp g.toMultiplicative) * pointsEquiv k k n) :
    pointsEnd (frobenius k p f) k (pointsEquiv k k h * P.point t * (pointsEquiv k k h)⁻¹) =
      pointsEquiv k k h * P.point (t.comp g.toMultiplicative) * (pointsEquiv k k h)⁻¹ := by
  have h1 : pointsEnd (frobenius k p f) k (pointsEquiv k k h) = pointsEquiv k k h * pointsEquiv k k n := by
    rw [pointsEnd_pointsEquiv, ← map_mul, ← map_mul, ← hh]
    exact congrArg (pointsEquiv k k) (Units.ext rfl)
  rw [map_mul, map_mul, map_inv, h1, DualTori.pointsEnd_point, mul_assoc (pointsEquiv k k h), hn]
  group

theorem weyl_mul (a b : k) :
    (SLTwoFrobenius.weyl : SL(2, k)).1 * !![a, 0; 0, b] = !![b, 0; 0, a] * SLTwoFrobenius.weyl.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SLTwoFrobenius.weyl, Matrix.mul_apply, Fin.sum_univ_two]

/-- The exchange of the two coordinates of the characters. -/
def swap : XG →+ XG := ((LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.dualMap : XG →ₗ[ℤ] XG).toAddMonoidHom

/-- The exchange of the two coordinates of the cocharacters. -/
def swap' : ℤ × ℤ →+ ℤ × ℤ := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.toAddMonoidHom

theorem weyl_mul_point (t : Multiplicative XG →* k) :
    pointsEquiv k k (SLTwoFrobenius.weyl : SL(2, k)) * (dualTori k p f).point
      (t.comp (dualTori k p f).frobenius.toMultiplicative) = (dualTori k p f).point
        (t.comp ((dualTori k p f).frobenius.comp swap).toMultiplicative) *
          pointsEquiv k k (SLTwoFrobenius.weyl : SL(2, k)) := by
  apply (pointsEquiv k k).symm.injective
  rw [map_mul, map_mul, MulEquiv.symm_apply_apply]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, symm_point, symm_point]
  exact weyl_mul _ _

theorem weyl_mul_point' (t : Multiplicative (ℤ × ℤ) →* k) :
    pointsEquiv k k (SLTwoFrobenius.weyl : SL(2, k)) * (dualTori k p f).point'
      (t.comp (dualTori k p f).frobenius'.toMultiplicative) = (dualTori k p f).point'
        (t.comp ((dualTori k p f).frobenius'.comp swap').toMultiplicative) *
          pointsEquiv k k (SLTwoFrobenius.weyl : SL(2, k)) := by
  apply (pointsEquiv k k).symm.injective
  rw [map_mul, map_mul, MulEquiv.symm_apply_apply]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, symm_point', symm_point']
  exact weyl_mul _ _

theorem mem_torus_iff {g : Points k (GLTwo k) k} :
    g ∈ (diagonalTorus k).map (pointsEquiv k k).toMonoidHom ↔
      ∃ a b : kˣ, ((pointsEquiv k k).symm g).val = !![(a : k), 0; 0, (b : k)] := by
  rw [Subgroup.mem_map_equiv, mem_diagonalTorus]
  constructor
  · rintro ⟨h01, h10⟩
    have hd := ((pointsEquiv k k).symm g).isUnit.map Matrix.detMonoidHom
    have h1 : ((pointsEquiv k k).symm g).val.det = ((pointsEquiv k k).symm g).val 0 0 *
        ((pointsEquiv k k).symm g).val 1 1 := by
      rw [det_fin_two]
      exact (congrArg (fun x => _ - x * _) h01).trans (by rw [zero_mul, sub_zero])
    have h2 : ((pointsEquiv k k).symm g).val.det ≠ 0 := hd.ne_zero
    rw [h1] at h2
    refine ⟨Units.mk0 _ (left_ne_zero_of_mul h2), Units.mk0 _ (right_ne_zero_of_mul h2), ?_⟩
    refine (eta_fin_two _).trans ?_
    exact congrArg₂ (fun x y => !![_, x; y, _]) h01 h10
  · rintro ⟨a, b, h⟩
    exact ⟨congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0⟩

theorem range_point : Set.range (dualTori k p f).point =
    (diagonalTorus k).map (pointsEquiv k k).toMonoidHom := by
  ext g
  rw [SetLike.mem_coe, mem_torus_iff]
  constructor
  · rintro ⟨t, rfl⟩
    have h (x : XG) : t (.ofAdd x) ≠ 0 := fun h => one_ne_zero (α := k) (by
      rw [← map_one t, ← ofAdd_zero, ← add_neg_cancel x, ofAdd_add, map_mul, h, zero_mul])
    exact ⟨Units.mk0 _ (h e₁), Units.mk0 _ (h e₂), symm_point t⟩
  · rintro ⟨a, b, h⟩
    refine ⟨(Units.coeHom k).comp ((zpowersHom kˣ a).comp
      (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) ((1 : ℤ), (0 : ℤ))).toAddMonoidHom.toMultiplicative *
        (zpowersHom kˣ b).comp
          (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) ((0 : ℤ), (1 : ℤ))).toAddMonoidHom.toMultiplicative), ?_⟩
    apply (pointsEquiv k k).symm.injective
    refine Units.ext ((symm_point _).trans (Eq.trans ?_ h.symm))
    simp

theorem range_point' : Set.range (dualTori k p f).point' =
    (diagonalTorus k).map (pointsEquiv k k).toMonoidHom := by
  ext g
  rw [SetLike.mem_coe, mem_torus_iff]
  constructor
  · rintro ⟨t, rfl⟩
    have h (x : ℤ × ℤ) : t (.ofAdd x) ≠ 0 := fun h => one_ne_zero (α := k) (by
      rw [← map_one t, ← ofAdd_zero, ← add_neg_cancel x, ofAdd_add, map_mul, h, zero_mul])
    exact ⟨Units.mk0 _ (h (1, 0)), Units.mk0 _ (h (0, 1)), symm_point' t⟩
  · rintro ⟨a, b, h⟩
    refine ⟨(Units.coeHom k).comp ((zpowersHom kˣ a).comp (AddMonoidHom.fst ℤ ℤ).toMultiplicative *
        (zpowersHom kˣ b).comp (AddMonoidHom.snd ℤ ℤ).toMultiplicative), ?_⟩
    apply (pointsEquiv k k).symm.injective
    refine Units.ext ((symm_point' _).trans (Eq.trans ?_ h.symm))
    simp

/-- The image of the diagonal torus under a conjugation. -/
theorem range_conj {T : Type*} {u : T → Points k (GLTwo k) k} (h : GL (Fin 2) k)
    (hu : Set.range u = (diagonalTorus k).map (pointsEquiv k k).toMonoidHom) :
    (Set.range fun t => pointsEquiv k k h * u t * (pointsEquiv k k h)⁻¹) =
      ((diagonalTorus k).map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨d, hd, hdt⟩ := hu.subset ⟨t, rfl⟩
    exact ⟨_, ⟨d, hd, rfl⟩, by simp [← hdt]⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := hu.superset ⟨d, hd, rfl⟩
    exact ⟨t, by simp [ht]⟩

/-- Every stable maximal torus of `GL₂` is in duality with itself. The duality is a conjugate of that of the
diagonal torus, and the Frobenius endomorphism acts on the characters by the multiplication with `q`, or by
this multiplication with an exchange of the coordinates. -/
theorem exists_isConj [IsAlgClosed k] (hf : 1 ≤ f) (T : FrobeniusTorus (frobenius k p f)) :
    ∃ P : DualTori (frobenius k p f) (frobenius k p f) Bool XG (ℤ × ℤ),
      (dualTori k p f).IsConj P ⊤ ⊤ ∧ Set.range P.point = T.torus ∧ Set.range P.point' = T.torus := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨h, hh, hT, -⟩ := exists_conj_of_frobeniusTorus hf T
  rcases hh with hh | hh
  · have hh1 : SpecialLinearGroup.map (iterateFrobenius k p f) h = h * 1 := hh.trans (mul_one h).symm
    let P := (dualTori k p f).conj
      (fun t => pointsEnd_conj k p f (dualTori k p f) hh1 (g := (dualTori k p f).frobenius) (t := t)
        (by rw [map_one, map_one, one_mul, mul_one]))
      (fun t => pointsEnd_conj k p f (dualTori k p f).symm hh1 (g := (dualTori k p f).frobenius') (t := t)
        (by rw [map_one, map_one, one_mul, mul_one]; rfl))
      (dualTori k p f).adjoint
    refine ⟨P, DualTori.isConj_conj _ _ _ _, ?_, ?_⟩
    · rw [hT]
      exact (congrArg Set.range (funext (DualTori.point_conj _ _ _ _))).trans
        (range_conj (SpecialLinearGroup.toGL h) range_point)
    · rw [hT]
      exact (congrArg Set.range (funext (DualTori.point'_conj _ _ _ _))).trans
        (range_conj (SpecialLinearGroup.toGL h) range_point')
  · let P := (dualTori k p f).conj
      (fun t => pointsEnd_conj k p f (dualTori k p f) hh (g := (dualTori k p f).frobenius.comp swap)
        (weyl_mul_point t))
      (fun t => pointsEnd_conj k p f (dualTori k p f).symm hh
        (g := (dualTori k p f).frobenius'.comp swap') (weyl_mul_point' t))
      (fun x y => by
        change ((p ^ f : ℕ) • (x ∘ₗ (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap)) y =
          x ((p ^ f : ℕ) • y.swap)
        rw [map_nsmul]
        rfl)
    refine ⟨P, DualTori.isConj_conj _ _ _ _, ?_, ?_⟩
    · rw [hT]
      exact (congrArg Set.range (funext (DualTori.point_conj _ _ _ _))).trans
        (range_conj (SpecialLinearGroup.toGL h) range_point)
    · rw [hT]
      exact (congrArg Set.range (funext (DualTori.point'_conj _ _ _ _))).trans
        (range_conj (SpecialLinearGroup.toGL h) range_point')

end ComplementaryLemmas.GLTwoFrobenius

end
