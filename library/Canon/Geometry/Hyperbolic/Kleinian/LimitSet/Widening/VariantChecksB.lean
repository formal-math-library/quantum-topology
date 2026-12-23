import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Geometry.Hyperbolic.Kleinian.GeometricFinite
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Canon.Geometry.Hyperbolic.Kleinian.LimitSet
import Canon.Skein.Cluster.FockGoncharov.Pinning.Sanity

noncomputable section

namespace UpperHalfSpace.LimitSetVariantChecks

open MeasureTheory Matrix
open scoped MatrixGroups ENNReal
open UpperHalfSpace CharacterVariety CharacterVariety.HomQuotient

/-- As it stood:
A conjugate of a discrete faithful representation is discrete faithful. -/
theorem isDiscreteFaithful_conj {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ρ : Γ →* G} (hρ : ρ.IsDiscreteFaithful)
    (g : G) : ((MulAut.conj g).toMonoidHom.comp ρ).IsDiscreteFaithful := by
  refine ⟨(MulAut.conj g).injective.comp hρ.1, ?_⟩
  have := hρ.2
  refine DiscreteTopology.of_continuous_injective (β := ρ.range)
    (f := fun y => ⟨g⁻¹ * y * g, by
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 y.2
      exact ⟨a, by rw [← ha]; simp [mul_assoc]⟩⟩) ?_ ?_
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · intro y y' hyy
    exact Subtype.ext (by simpa using congrArg Subtype.val hyy)

/-- As it stood:
A class of a discrete faithful representation of `D` has only discrete faithful members. -/
theorem isDiscreteFaithful_of_repClass_mem {Γ G : Type*} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {D : Set (Γ →* G)}
    {ρ₀ : Γ →* G} (h : repClass ρ₀ ∈ repClass '' (D ∩ {ρ | ρ.IsDiscreteFaithful})) :
    ρ₀.IsDiscreteFaithful := by
  obtain ⟨ρ, ⟨-, hρ⟩, he⟩ := h
  obtain ⟨g, hg⟩ := Quotient.exact he
  have hρ₀ : ρ₀ = (MulAut.conj g).toMonoidHom.comp ρ := MonoidHom.ext fun γ => by simp [hg γ]
  rw [hρ₀]
  exact isDiscreteFaithful_conj hρ g

/-- As it stood:
A nonempty deformation space of `ρ₀` forces `ρ₀` to be discrete faithful. -/
theorem isDiscreteFaithful_of_mem_deformationSpace {Γ G : Type*} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {D : Set (Γ →* G)}
    {ρ₀ : Γ →* G} {x : HomQuotient Γ G} (hx : x ∈ deformationSpace D ρ₀) :
    ρ₀.IsDiscreteFaithful := by
  obtain ⟨y, hy, he⟩ := connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
  have h1 := interior_subset hy
  rw [Set.mem_preimage, he] at h1
  exact isDiscreteFaithful_of_repClass_mem h1

/-- As it stood:
The unipotent `(1 1; 0 1) ∈ SL(2, ℂ)`. -/
def upperT : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- As it stood:
A conjugation `H (1 1; 0 1) = l g H` with `l² = 1` gives conjugate classes in `PSL(2, ℂ)`. -/
theorem isConj_upperT_of_mul_eq {g H : SL(2, ℂ)} {l : ℂ} (hl2 : l ^ 2 = 1)
    (hH : (H : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 1; 0, 1] =
      l • ((g : Matrix (Fin 2) (Fin 2) ℂ) * (H : Matrix (Fin 2) (Fin 2) ℂ))) :
    IsConj (QuotientGroup.mk upperT : PSL(2, ℂ)) (QuotientGroup.mk g) := by
  let z : SL(2, ℂ) := ⟨scalar (Fin 2) l, by
    rw [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hl2]⟩
  have hz : z ∈ Subgroup.center SL(2, ℂ) :=
    Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨l, by rwa [Fintype.card_fin], rfl⟩
  have heq : H * upperT = z * (g * H) := Subtype.val_injective (by
    change (H : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 1; 0, 1] =
      scalar (Fin 2) l * ((g : Matrix (Fin 2) (Fin 2) ℂ) * (H : Matrix (Fin 2) (Fin 2) ℂ))
    rw [hH, scalar_apply, smul_eq_diagonal_mul])
  refine isConj_iff.2 ⟨QuotientGroup.mk H, ?_⟩
  rw [← QuotientGroup.mk_mul, heq, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).2 hz,
    one_mul, QuotientGroup.mk_mul, mul_inv_cancel_right]

/-- As it stood:
Every parabolic of `SL(2, ℂ)` is conjugate in `PSL(2, ℂ)` to the class of `(1 1; 0 1)`. -/
theorem isConj_upperT_of_isParabolic {g : SL(2, ℂ)}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    IsConj (QuotientGroup.mk upperT : PSL(2, ℂ)) (QuotientGroup.mk g) := by
  obtain ⟨hns, hd⟩ := hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at hd
  have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0,
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1; (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0,
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1] := Matrix.eta_fin_two _
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 with ha
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 with hb
  set c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hc
  set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 with hdd
  obtain ⟨l, hl⟩ : ∃ l : ℂ, 2 * l = a + d := ⟨(a + d) / 2, by ring⟩
  have hl2 : l ^ 2 = 1 := by linear_combination (2 * l + a + d) / 4 * hl + hd / 4 + hdet
  have hx : (l * a - 1) ^ 2 + (l * b) * (l * c) = 0 := by
    linear_combination (a ^ 2 + b * c) * hl2 - hdet - a * hl
  by_cases hb0 : b = 0
  · have hla : l * a = 1 := by
      rw [hb0, mul_zero, zero_mul, add_zero] at hx
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
    have hc0 : c ≠ 0 := by
      intro hc0
      refine hns ⟨a, ?_⟩
      have had : a = d := by
        have : (a - d) ^ 2 = 0 := by
          rw [hb0, hc0] at hd
          linear_combination hd
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      rw [hg', hb0, hc0, ← had, scalar_apply]
      exact (Matrix.eta_fin_two _).trans (by rw [diagonal_apply_eq, diagonal_apply_eq,
        diagonal_apply_ne _ (by decide), diagonal_apply_ne _ (by decide)])
    obtain ⟨w, hw⟩ : ∃ w : ℂ, -(l * c) = w * w := ⟨Complex.exp (Complex.log (-(l * c)) / 2), by
      rw [← Complex.exp_add, add_halves, Complex.exp_log]
      exact neg_ne_zero.2 (mul_ne_zero (by rintro rfl; norm_num at hl2) hc0)⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hc0 (by
        have : l * c = 0 := by linear_combination -hw
        exact (mul_eq_zero.1 this).resolve_left (by rintro rfl; norm_num at hl2))
    let H : SL(2, ℂ) := ⟨!![0, w⁻¹; l * c * w⁻¹, 0], by
      rw [det_fin_two_of]
      field_simp
      linear_combination hw⟩
    refine isConj_upperT_of_mul_eq hl2 (H := H) ?_
    change !![0, w⁻¹; l * c * w⁻¹, 0] * !![1, 1; 0, 1] = l • (_ * !![0, w⁻¹; l * c * w⁻¹, 0])
    rw [hg', mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination -(l ^ 2 * c * w⁻¹) * hb0
    · linear_combination -w⁻¹ * hla
    · linear_combination c * w⁻¹ * l * (-2 * hl2 + hla + l * hl)
    · ring
  · have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl2
    obtain ⟨w, hw⟩ : ∃ w : ℂ, l * b = w * w := ⟨Complex.exp (Complex.log (l * b) / 2), by
      rw [← Complex.exp_add, add_halves, Complex.exp_log (mul_ne_zero hl0 hb0)]⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hl0 hb0 (by linear_combination hw)
    let H : SL(2, ℂ) := ⟨!![l * b * w⁻¹, 0; -(l * a - 1) * w⁻¹, w⁻¹], by
      rw [det_fin_two_of]
      field_simp
      linear_combination hw⟩
    refine isConj_upperT_of_mul_eq hl2 (H := H) ?_
    change !![l * b * w⁻¹, 0; -(l * a - 1) * w⁻¹, w⁻¹] * !![1, 1; 0, 1] =
      l • (_ * !![l * b * w⁻¹, 0; -(l * a - 1) * w⁻¹, w⁻¹])
    rw [hg', mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · ring
    · ring
    · linear_combination w⁻¹ * l * hl + w⁻¹ * l ^ 2 * hdet - w⁻¹ * hl2
    · linear_combination w⁻¹ * l * hl - 2 * w⁻¹ * hl2

end UpperHalfSpace.LimitSetVariantChecks
