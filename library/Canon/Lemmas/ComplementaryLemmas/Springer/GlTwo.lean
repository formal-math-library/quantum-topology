import Canon.Lemmas.ComplementaryLemmas.Springer.ProjectiveLine

/-!
# The adjoint action of `GL₂(ℂ)`, its Borel subgroup and its torus

The upper triangular and the diagonal matrices, and the action of `GL₂(ℂ)` on the matrices by
conjugation. An element of the normaliser of the torus is diagonal or has zero diagonal entries,
so the Weyl group has a sign.
-/

open Matrix ComplexConjugate Topology

noncomputable section

namespace ComplementaryLemmas.Springer

/-- The Lie algebra of `GL₂(ℂ)`: the matrices, on which `GL₂(ℂ)` acts by conjugation. -/
@[ext]
structure GlTwo where
  /-- The matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

namespace GlTwo

instance : Zero GlTwo := ⟨⟨0⟩⟩

instance : TopologicalSpace GlTwo := .induced mat inferInstance

theorem continuous_mat : Continuous mat := continuous_induced_dom

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : Continuous f) : Continuous fun x => GlTwo.mk (f x) := continuous_induced_rng.2 hf

instance : MulAction (GL (Fin 2) ℂ) GlTwo where
  smul g x := ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * x.mat * (g⁻¹ : GL (Fin 2) ℂ)⟩
  one_smul x := GlTwo.ext (by
    change ((1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * x.mat * (1⁻¹ : GL (Fin 2) ℂ) = x.mat
    simp)
  mul_smul g h x := GlTwo.ext (by
    change ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * x.mat *
      ((g * h)⁻¹ : GL (Fin 2) ℂ) = g * (h * x.mat * (h⁻¹ : GL (Fin 2) ℂ)) * (g⁻¹ : GL (Fin 2) ℂ)
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc])

theorem mat_smul (g : GL (Fin 2) ℂ) (x : GlTwo) :
    (g • x).mat = (g : Matrix (Fin 2) (Fin 2) ℂ) * x.mat * (g⁻¹ : GL (Fin 2) ℂ) := rfl

theorem smul_eq_zero_iff (g : GL (Fin 2) ℂ) (x : GlTwo) : g • x = 0 ↔ x = 0 := by
  have h : ∀ g : GL (Fin 2) ℂ, g • (0 : GlTwo) = 0 := fun g => GlTwo.ext (by
    rw [mat_smul]
    change _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * _ = 0
    rw [Matrix.mul_zero, Matrix.zero_mul])
  exact ⟨fun hx => by rw [← inv_smul_smul g x, hx, h], fun hx => by rw [hx, h]⟩

end GlTwo

/-- The upper triangular matrices, a Borel subgroup of `GL₂(ℂ)`. -/
def borel : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | g 1 0 = 0}
  mul_mem' {g h} hg hh := by
    change (g * h : GL (Fin 2) ℂ) 1 0 = 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, show g 1 0 = 0 from hg,
      show h 1 0 = 0 from hh, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  inv_mem' {g} hg := by
    change (g⁻¹ : GL (Fin 2) ℂ) 1 0 = 0
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two]
    simp [show g 1 0 = 0 from hg]

theorem mem_borel (g : GL (Fin 2) ℂ) : g ∈ borel ↔ g 1 0 = 0 := Iff.rfl

/-- The diagonal matrices, a maximal torus of `GL₂(ℂ)`. -/
def torus : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0}
  mul_mem' {g h} hg hh := by
    obtain ⟨g1, g2⟩ : g 0 1 = 0 ∧ g 1 0 = 0 := hg
    obtain ⟨h1, h2⟩ : h 0 1 = 0 ∧ h 1 0 = 0 := hh
    change (g * h : GL (Fin 2) ℂ) 0 1 = 0 ∧ (g * h : GL (Fin 2) ℂ) 1 0 = 0
    rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [g1, g2, h1, h2]
  one_mem' := by simp
  inv_mem' {g} hg := by
    obtain ⟨g1, g2⟩ : g 0 1 = 0 ∧ g 1 0 = 0 := hg
    change (g⁻¹ : GL (Fin 2) ℂ) 0 1 = 0 ∧ (g⁻¹ : GL (Fin 2) ℂ) 1 0 = 0
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.adjugate_fin_two]
    simp [g1, g2]

theorem mem_torus (g : GL (Fin 2) ℂ) : g ∈ torus ↔ g 0 1 = 0 ∧ g 1 0 = 0 := Iff.rfl

theorem torus_le_borel : torus ≤ borel := fun _ hg => hg.2

/-- The upper triangular matrices, the Lie algebra of the Borel subgroup. -/
def borelAlgebra : Set GlTwo := {x | x.mat 1 0 = 0}

/-- The diagonal matrices with distinct entries, the regular elements of the Lie algebra of the
torus. -/
def regularTorus : Set GlTwo := {x | x.mat 0 1 = 0 ∧ x.mat 1 0 = 0 ∧ x.mat 0 0 ≠ x.mat 1 1}

theorem regularTorus_subset : regularTorus ⊆ borelAlgebra := fun _ hx => hx.2.1

/-- The nilpotent matrices. -/
def nilpotentCone : Set GlTwo := {x | IsNilpotent x.mat}

/-- The diagonal matrix with entries `1` and `2`. -/
def delta : GL (Fin 2) ℂ where
  val := diagonal ![1, 2]
  inv := diagonal ![1, 1 / 2]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num

theorem delta_mem : delta ∈ torus := ⟨by simp [delta], by simp [delta]⟩

/-- An element of the normaliser of the torus is diagonal or has zero diagonal entries. -/
theorem mem_torus_or {n : GL (Fin 2) ℂ}
    (hn : n ∈ Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) :
    n ∈ torus ∨ n 0 0 = 0 ∧ n 1 1 = 0 := by
  obtain ⟨h0, h1⟩ := (mem_torus _).1 ((Subgroup.mem_normalizer_iff.1 hn delta).1 delta_mem)
  have h : (n * delta * n⁻¹) * n = n * delta := by group
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 n.isUnit |>.ne_zero
  rw [Matrix.det_fin_two] at hd
  have e : ∀ i j, ((n * delta * n⁻¹ : GL (Fin 2) ℂ) * n : GL (Fin 2) ℂ) i j =
      (n * delta : GL (Fin 2) ℂ) i j := fun i j => by rw [h]
  simp only [Units.val_mul (n * delta * n⁻¹) n, Units.val_mul n delta, Matrix.mul_apply,
    Fin.sum_univ_two] at e
  have d0 : delta 0 0 = 1 := by simp [delta]
  have d1 : delta 0 1 = 0 := by simp [delta]
  have d2 : delta 1 0 = 0 := by simp [delta]
  have d3 : delta 1 1 = 2 := by simp [delta]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  rw [h0, d0, d2] at e00
  rw [h0, d1, d3] at e01
  rw [h1, d0, d2] at e10
  rw [h1, d1, d3] at e11
  generalize (n * delta * n⁻¹ : GL (Fin 2) ℂ) 0 0 = α at e00 e01
  generalize (n * delta * n⁻¹ : GL (Fin 2) ℂ) 1 1 = β at e10 e11
  by_cases hn0 : n 0 0 = 0
  · refine Or.inr ⟨hn0, ?_⟩
    have hn1 : n 1 0 ≠ 0 := fun h => hd (by rw [hn0, h]; ring)
    have hβ : β = 1 := mul_right_cancel₀ hn1 (by linear_combination e10)
    rw [hβ] at e11
    linear_combination -e11
  · have hα : α = 1 := mul_right_cancel₀ hn0 (by linear_combination e00)
    rw [hα] at e01
    have h01 : n 0 1 = 0 := by linear_combination -e01
    have hn1 : n 1 1 ≠ 0 := fun h => hd (by rw [h01, h]; ring)
    have hβ : β = 2 := mul_right_cancel₀ hn1 (by linear_combination e11)
    rw [hβ] at e10
    exact Or.inl ⟨h01, by linear_combination e10⟩

/-- An upper triangular element of the normaliser of the torus is diagonal. -/
theorem mem_torus_of_mem_borel {n : GL (Fin 2) ℂ}
    (hn : n ∈ Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) (hB : n ∈ borel) : n ∈ torus :=
  (mem_torus_or hn).resolve_right fun h => by
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 n.isUnit |>.ne_zero
    rw [Matrix.det_fin_two, h.1, (mem_borel n).1 hB] at hd
    exact hd (by ring)

/-- The normaliser of the torus preserves the regular elements of its Lie algebra. -/
theorem smul_mem_regularTorus {n : GL (Fin 2) ℂ}
    (hn : n ∈ Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) {x : GlTwo}
    (hx : x ∈ regularTorus) : n • x ∈ regularTorus := by
  obtain ⟨h01, h10, hne⟩ := hx
  have h : (n • x).mat * n = n * x.mat := by
    rw [GlTwo.mat_smul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have e : ∀ i j, ((n • x).mat * (n : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      ((n : Matrix (Fin 2) (Fin 2) ℂ) * x.mat) i j := fun i j => by rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 n.isUnit |>.ne_zero
  rw [Matrix.det_fin_two] at hd
  change (n • x).mat 0 1 = 0 ∧ (n • x).mat 1 0 = 0 ∧ (n • x).mat 0 0 ≠ (n • x).mat 1 1
  generalize (n • x).mat = y at e00 e01 e10 e11
  rcases mem_torus_or hn with ⟨n1, n2⟩ | ⟨n1, n2⟩
  · simp only [h01, h10, n1, n2, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      at e00 e01 e10 e11 hd
    have h0 := left_ne_zero_of_mul hd
    have h1 := right_ne_zero_of_mul hd
    refine ⟨(mul_eq_zero.1 e01).resolve_right h1, (mul_eq_zero.1 e10).resolve_right h0, ?_⟩
    rwa [mul_right_cancel₀ h0 (e00.trans (mul_comm _ _)),
      mul_right_cancel₀ h1 (e11.trans (mul_comm _ _))]
  · simp only [h01, h10, n1, n2, mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_ne_zero]
      at e00 e01 e10 e11 hd
    have h0 := left_ne_zero_of_mul hd
    have h1 := right_ne_zero_of_mul hd
    refine ⟨(mul_eq_zero.1 e00).resolve_right h1, (mul_eq_zero.1 e11).resolve_right h0, ?_⟩
    rw [mul_right_cancel₀ h0 (e01.trans (mul_comm _ _)),
      mul_right_cancel₀ h1 (e10.trans (mul_comm _ _))]
    exact hne.symm

open Classical in
/-- The sign of an element of the normaliser of the torus. -/
def signNormalizer : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) →* ℤˣ :=
  MonoidHom.mk' (fun n => if (n : GL (Fin 2) ℂ) ∈ torus then 1 else -1) fun n m => by
    by_cases hn : (n : GL (Fin 2) ℂ) ∈ torus
    · rw [if_pos hn, one_mul]
      exact if_congr (torus.mul_mem_cancel_left hn) rfl rfl
    · by_cases hm : (m : GL (Fin 2) ℂ) ∈ torus
      · rw [if_pos hm, mul_one]
        exact if_congr (torus.mul_mem_cancel_right hm) rfl rfl
      · obtain ⟨n0, n1⟩ := (mem_torus_or n.2).resolve_left hn
        obtain ⟨m0, m1⟩ := (mem_torus_or m.2).resolve_left hm
        rw [if_neg hn, if_neg hm, neg_mul_neg, one_mul, if_pos]
        change ((n : GL (Fin 2) ℂ) * m : GL (Fin 2) ℂ) 0 1 = 0 ∧
          ((n : GL (Fin 2) ℂ) * m : GL (Fin 2) ℂ) 1 0 = 0
        rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
          n0, n1, m0, m1]
        simp

/-- The sign of the Weyl group of `GL₂(ℂ)`. -/
def sign : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) ⧸
    torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) →* ℤˣ :=
  QuotientGroup.lift _ signNormalizer fun n hn => by
    classical
    exact if_pos (Subgroup.mem_subgroupOf.1 hn)

/-- The matrix whose first column is that of `g` and whose second column is orthogonal to it. -/
def frame (g : GL (Fin 2) ℂ) : GL (Fin 2) ℂ :=
  frameOf (g 0 0) (g 1 0) (normSq_column_ne_zero g)

theorem continuous_frame : Continuous frame := by
  have hc : ∀ i j, Continuous fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    fun i j => Units.continuous_val.matrix_elem i j
  exact continuous_frameOf (hc 0 0) (hc 1 0) normSq_column_ne_zero

theorem frame_mk (g : GL (Fin 2) ℂ) : (frame g : GL (Fin 2) ℂ ⧸ borel) = g :=
  QuotientGroup.eq.2 ((inv_mul_mem_iff mem_borel _ g).2 rfl)

theorem frame_inv_mul_mem {g h : GL (Fin 2) ℂ} (hgh : g⁻¹ * h ∈ borel) :
    (frame g)⁻¹ * frame h ∈ torus := by
  obtain ⟨b, rfl⟩ : ∃ b, h = g * b := ⟨g⁻¹ * h, by group⟩
  rw [inv_mul_cancel_left] at hgh
  obtain ⟨h0, h1⟩ := column_mul mem_borel g hgh
  have key : ∀ i j, ((frame g)⁻¹ * frame (g * b) : GL (Fin 2) ℂ) i j =
      ((g 0 0 * conj (g 0 0) + g 1 0 * conj (g 1 0))⁻¹ •
        !![conj (g 0 0), conj (g 1 0); -g 1 0, g 0 0] *
        !![g 0 0 * b 0 0, -conj (g 1 0 * b 0 0); g 1 0 * b 0 0, conj (g 0 0 * b 0 0)] :
          Matrix (Fin 2) (Fin 2) ℂ) i j := by
    intro i j
    rw [Units.val_mul, ← h0, ← h1]
    rfl
  rw [mem_torus, key, key]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The line spanned by the first column, together with the orthogonal line. -/
def orthogonalLine : C(GL (Fin 2) ℂ ⧸ borel, GL (Fin 2) ℂ ⧸ torus) where
  toFun := Quotient.lift (fun g => (frame g : GL (Fin 2) ℂ ⧸ torus)) fun _ _ h =>
    QuotientGroup.eq.2 (frame_inv_mul_mem (QuotientGroup.leftRel_apply.1 h))
  continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_frame).quotient_lift _

theorem smul_diagonal {t : GL (Fin 2) ℂ} (ht : t ∈ torus) (d : Fin 2 → ℂ) :
    t • (⟨diagonal d⟩ : GlTwo) = ⟨diagonal d⟩ := by
  have h : (t : Matrix (Fin 2) (Fin 2) ℂ) * diagonal d = diagonal d * t := by
    obtain ⟨h0, h1⟩ := (mem_torus t).1 ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, mul_comm]
  refine GlTwo.ext ?_
  rw [GlTwo.mat_smul, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The orthogonal projection to the line spanned by the first column. -/
def projection : C(GL (Fin 2) ℂ ⧸ borel, GlTwo) where
  toFun := Quotient.lift (fun g => frame g • (⟨diagonal ![1, 0]⟩ : GlTwo)) fun g h hgh => by
    have h := smul_diagonal (frame_inv_mul_mem (QuotientGroup.leftRel_apply.1 hgh)) ![1, 0]
    rw [← h, smul_smul, mul_inv_cancel_left, h]
  continuous_toFun := by
    have h := Units.continuous_val.comp continuous_frame
    have h' := Units.continuous_val.comp continuous_frame.inv
    exact (GlTwo.continuous_mk ((h.mul continuous_const).mul h')).quotient_lift _

end ComplementaryLemmas.Springer
