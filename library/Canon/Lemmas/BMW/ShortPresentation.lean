import Canon.BMW.ShortPresentation
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.Legacy

/-!
# The short and the long presentation of the Birman–Murakami–Wenzl algebra

Birman and Wenzl's short list of relations gives the same algebra as the long list of relations of
`BMWAlgebraB`, as `m` is a unit.

## Main results

* `BMWShortAlgebra.algHom_ext`: maps out of the algebra agree once they agree on the `g i`.
* `BMWShortAlgebra.equivBMWAlgebraB`: the isomorphism, which preserves the generators.
-/

namespace BMWShortAlgebra

variable {R : Type*} [CommRing R] (l m : Rˣ) {n : ℕ}

/-- The image of a relation holds in the algebra. -/
theorem mk_rel {x y : FreeAlgebra R (Letter n)} (h : Rel R l m n x y) : mk l m x = mk l m y :=
  RingQuot.mkAlgHom_rel R h

/-- The inverse of a crossing is the class of the letter of the inverse. -/
theorem val_g_inv (i : Fin (n - 1)) :
    (((g l m i)⁻¹ : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n) =
      mk l m (FreeAlgebra.ι R (1, i)) := rfl

/-- The cup over a cap is the element `m⁻¹ (g + g⁻¹) - 1` of its crossing. -/
theorem cupCap_g (i : Fin (n - 1)) : BMWAlgebraB.cupCap m (g l m i) = e l m i := by
  have h := mk_rel l m (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  simp only [map_add, map_smul, map_one] at h
  rw [BMWAlgebraB.cupCap, val_g_inv]
  erw [h]
  rw [smul_smul, Units.inv_mul, one_smul, add_sub_cancel_left]
  rfl

/-- The braid relation of neighbouring crossings. -/
theorem g_braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    (g l m i : BMWShortAlgebra R l m n) * g l m j * g l m i = g l m j * g l m i * g l m j := by
  have h' := mk_rel l m (n := n) (Or.inr (Or.inr (Or.inl
    ⟨i, j, BMWAlgebraB.dist_eq_one_iff.2 (Or.inl h), rfl, rfl⟩)))
  simp only [map_mul] at h'
  exact h'

/-- Distant crossings commute. -/
theorem g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (g l m i : BMWShortAlgebra R l m n) * g l m j = g l m j * g l m i := by
  have h' := mk_rel l m (n := n) (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, j, BMWAlgebraB.two_le_dist_iff.2 (Or.inl h), rfl, rfl⟩))))
  simp only [map_mul] at h'
  exact h'

/-- A crossing acts on its cup over a cap by `l⁻¹`. -/
theorem g_mul_e (i : Fin (n - 1)) :
    (g l m i : BMWShortAlgebra R l m n) * e l m i = ((l⁻¹ : Rˣ) : R) • e l m i := by
  have h := mk_rel l m (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))
  simp only [map_mul, map_smul] at h
  exact h

/-- A neighbouring crossing between two cups over caps gives `l`. -/
theorem e_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e l m i * (g l m j : BMWShortAlgebra R l m n) * e l m i = (l : R) • e l m i := by
  have h' := mk_rel l m (n := n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, j, BMWAlgebraB.dist_eq_one_iff.2 h, rfl, rfl⟩))))))))
  simp only [map_mul, map_smul] at h'
  exact h'

/-- The inverse of a neighbouring crossing between two cups over caps gives `l⁻¹`. -/
theorem e_g_inv_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e l m i * (((g l m j)⁻¹ : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n) *
      e l m i = ((l⁻¹ : Rˣ) : R) • e l m i := by
  have h' := mk_rel l m (n := n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨i, j, BMWAlgebraB.dist_eq_one_iff.2 h, rfl, rfl⟩))))))))
  simp only [map_mul, map_smul] at h'
  exact h'

/-- Two algebra maps out of the algebra agree as soon as they agree on the crossings. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {f f' : BMWShortAlgebra R l m n →ₐ[R] A}
    (hg : ∀ i, f ((g l m i : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n) =
      f' ((g l m i : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n)) :
    f = f' := by
  have hinv : ∀ i, f (mk l m (FreeAlgebra.ι R (1, i))) = f' (mk l m (FreeAlgebra.ι R (1, i))) := by
    intro i
    have h1 : f (((g l m i)⁻¹ : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n) *
        f (g l m i : BMWShortAlgebra R l m n) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : f' (g l m i : BMWShortAlgebra R l m n) *
        f' (((g l m i)⁻¹ : (BMWShortAlgebra R l m n)ˣ) : BMWShortAlgebra R l m n) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hg i] at h1
    exact left_inv_eq_right_inv h1 h2
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨k, i⟩
  fin_cases k
  · exact hg i
  · exact hinv i
  · show f (e l m i) = f' (e l m i)
    rw [← cupCap_g, BMWAlgebraB.cupCap]
    simp only [map_sub, map_smul, map_add, map_one, hg, val_g_inv, hinv]

/-- The values of the letters in the algebra of the long list of relations. -/
noncomputable def letterValue : Letter n → BMWAlgebraB R l m n :=
  fun p => ![(BMWAlgebraB.g l m p.2 : BMWAlgebraB R l m n),
    (((BMWAlgebraB.g l m p.2)⁻¹ : (BMWAlgebraB R l m n)ˣ) : BMWAlgebraB R l m n),
    BMWAlgebraB.e l m p.2] p.1

/-- The short relations hold in the algebra of the long list of relations. -/
theorem lift_letterValue_rel ⦃x y : FreeAlgebra R (Letter n)⦄ (h : Rel R l m n x y) :
    FreeAlgebra.lift R (letterValue l m) x = FreeAlgebra.lift R (letterValue l m) y := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ <;>
    simp only [map_mul, map_one, map_add, map_smul, FreeAlgebra.lift_ι_apply, letterValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact Units.mul_inv _
  · exact Units.inv_mul _
  · rcases BMWAlgebraB.dist_eq_one_iff.1 h with h | h
    · exact BMWAlgebraB.g_braid l m i j h
    · exact (BMWAlgebraB.g_braid l m j i h).symm
  · rcases BMWAlgebraB.two_le_dist_iff.1 h with h | h
    · exact BMWAlgebraB.g_comm l m i j h
    · exact (BMWAlgebraB.g_comm l m j i h).symm
  · exact BMWAlgebraB.skein l m i
  · exact BMWAlgebraB.g_mul_e l m i
  · exact BMWAlgebraB.e_mul_g l m i
  · exact BMWAlgebraB.e_g_e l m i j (BMWAlgebraB.dist_eq_one_iff.1 h)
  · exact BMWAlgebraB.e_g_inv_e l m i j (BMWAlgebraB.dist_eq_one_iff.1 h)

/-- The map to the algebra of the long list of relations. -/
noncomputable def toBMWAlgebraB : BMWShortAlgebra R l m n →ₐ[R] BMWAlgebraB R l m n :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (letterValue l m), lift_letterValue_rel l m⟩

/-- The map to the algebra of the long list sends crossings to crossings. -/
theorem toBMWAlgebraB_g (i : Fin (n - 1)) :
    toBMWAlgebraB l m (g l m i : BMWShortAlgebra R l m n) =
      (BMWAlgebraB.g l m i : BMWAlgebraB R l m n) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The map from the algebra of the long list of relations. -/
noncomputable def ofBMWAlgebraB : BMWAlgebraB R l m n →ₐ[R] BMWShortAlgebra R l m n :=
  BMWAlgebraB.liftCrossings l m (g l m) (fun i j h => g_braid l m i j h)
    (fun i => by rw [cupCap_g]; exact g_mul_e l m i)
    (fun i j h => by rw [cupCap_g]; exact e_g_e l m i j h)
    (fun i j h => by rw [cupCap_g]; exact e_g_inv_e l m i j h)
    (fun i j h => g_comm l m i j h)

/-- The map from the algebra of the long list sends crossings to crossings. -/
theorem ofBMWAlgebraB_g (i : Fin (n - 1)) :
    ofBMWAlgebraB l m (BMWAlgebraB.g l m i : BMWAlgebraB R l m n) =
      (g l m i : BMWShortAlgebra R l m n) :=
  BMWAlgebraB.liftCrossings_g ..

/-- **The two presentations agree.** -/
noncomputable def equivBMWAlgebraB : BMWShortAlgebra R l m n ≃ₐ[R] BMWAlgebraB R l m n :=
  AlgEquiv.ofAlgHom (toBMWAlgebraB l m) (ofBMWAlgebraB l m)
    (BMWAlgebraB.algHom_ext_g l m fun i => by simp [ofBMWAlgebraB_g, toBMWAlgebraB_g])
    (algHom_ext l m fun i => by simp [ofBMWAlgebraB_g, toBMWAlgebraB_g])

end BMWShortAlgebra
