/-
The sheets of the standard surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Standard
import Canon.HomologyTheories.Proofs.Surface.HoledDisc
import Canon.HomologyTheories.Proofs.Surface.Planar

/-!
# The sheets of the standard surface

The standard surface of genus `g` is the double of a closed disc with `g` round holes, and each
of its two open sheets projects homeomorphically onto the open disc with these holes.  A finite
set of punctures on a sheet becomes a finite set of punctures of the holed disc.

## Main results

* `HomologyTheories.nonempty_homeomorph_halfSheet`
* `HomologyTheories.exists_finite_homeomorph_lowerSheet`
* `HomologyTheories.exists_finite_homeomorph_upperSheet`
* `HomologyTheories.hasDiskGluing_lower`
* `HomologyTheories.hasDiskGluing_upper`
-/

open Set Topology Metric Surface Surface.StandardModel
open FactorizationHomology.StandardCollar

noncomputable section

namespace HomologyTheories

variable {g : ℕ}

/-- The part of a set `A` on the standard surface that lies in one of the two open sheets is
homeomorphic to its projection to the holed disc. -/
theorem nonempty_homeomorph_halfSheet {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ carrier g)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Nonempty ({x : A // 0 < σ * x.1 2} ≃ₜ
      {w : ℂ | 0 < profile g w.re w.im ∧ sheet g σ w ∈ A}) := by
  have hto : ∀ x : {x : A // 0 < σ * x.1 2},
      base x.1.1 ∈ {w : ℂ | 0 < profile g w.re w.im ∧ sheet g σ w ∈ A} := fun x => by
    have hne : x.1.1 2 ≠ 0 := fun h => by simpa [h] using x.2
    refine ⟨profile_base_pos (hA x.1.2) hne, ?_⟩
    rw [sheet_base (hA x.1.2) hσ x.2.le]
    exact x.1.2
  have hinv : ∀ w : {w : ℂ | 0 < profile g w.re w.im ∧ sheet g σ w ∈ A},
      0 < σ * sheet g σ w.1 2 := fun w => by
    rw [sheet_two, ← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.2 w.2.1
  exact ⟨
    { toFun := fun x => ⟨base x.1.1, hto x⟩
      invFun := fun w => ⟨⟨sheet g σ w.1, w.2.2⟩, hinv w⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (sheet_base (hA x.1.2) hσ x.2.le))
      right_inv := fun w => Subtype.ext (base_sheet σ w.1)
      continuous_toFun :=
        (continuous_base.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (((continuous_sheet g σ).comp continuous_subtype_val).subtype_mk _).subtype_mk _ }⟩

/-- The profile is positive exactly on the open unit disc less the closed round holes. -/
theorem profile_pos_iff_norm {w : ℂ} :
    0 < profile g w.re w.im ↔
      ‖w‖ < 1 ∧ ∀ k : Fin g, standardRadius g < ‖w - (standardCentre g k : ℂ)‖ := by
  simp only [profile_pos_iff_bd, Option.forall, bd, side, centre, radius, sub_zero, one_mul,
    neg_one_mul, neg_sub, sub_pos]

/-- The lower sheet of the punctured standard surface is the holed disc. -/
theorem nonempty_homeomorph_lowerSheet (g p : ℕ) :
    Nonempty ({x : punctured g p // x.1 2 < 0} ≃ₜ {w : ℂ | 0 < profile g w.re w.im}) := by
  obtain ⟨e⟩ := nonempty_homeomorph_halfSheet (A := punctured g p) (fun _ h => h.1)
    (σ := -1) (by norm_num)
  have h1 : ∀ x : punctured g p, x.1 2 < 0 ↔ 0 < -1 * x.1 2 := fun x => by
    constructor <;> intro <;> linarith
  refine ⟨((Homeomorph.refl _).subtype h1).trans (e.trans (Homeomorph.setCongr ?_))⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, sheet_mem_carrier (by norm_num) (le_of_lt h), fun j hj => ?_⟩⟩
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hj
  simp only [sheet_two] at h2
  linarith [Real.sqrt_pos.2 (show 0 < profile g w.re w.im from h),
    Real.sqrt_nonneg (profile g (puncture g j : ℂ).re (puncture g j : ℂ).im)]

/-- The upper sheet of the punctured standard surface is the holed disc less the punctures. -/
theorem nonempty_homeomorph_upperSheet (g p : ℕ) :
    Nonempty ({x : punctured g p // 0 < x.1 2} ≃ₜ
      ↥({w : ℂ | 0 < profile g w.re w.im} \ range fun j : Fin p => (puncture g j : ℂ))) := by
  obtain ⟨e⟩ := nonempty_homeomorph_halfSheet (A := punctured g p) (fun _ h => h.1)
    (σ := 1) (one_pow 2)
  refine ⟨((Homeomorph.refl _).subtype fun x => by simp).trans
    (e.trans (Homeomorph.setCongr ?_))⟩
  ext w
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, sheet_mem_carrier (one_pow 2) (le_of_lt h.1),
    fun j hj => h.2 ⟨j, ?_⟩⟩⟩
  · rintro ⟨j, rfl⟩
    exact h.2.2 j rfl
  · simpa using (congrArg base hj).symm

/-- The lower sheet of the standard surface is a punctured plane. -/
theorem exists_finite_homeomorph_lowerSheet (g p : ℕ) :
    ∃ P : Set ℂ, P.Finite ∧ Nonempty ({x : punctured g p // x.1 2 < 0} ≃ₜ ↥Pᶜ) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_finite_homeomorph_holedDisc
    (fun k : Fin g => (standardCentre g k : ℂ)) (fun _ => standardRadius g)
    (fun k => (standardRadius_pos k).le)
    (fun k => by simpa using abs_standardCentre_add_standardRadius_lt k)
    (fun i j hij => by simpa [← Complex.ofReal_sub] using two_standardRadius_lt hij)
  obtain ⟨e'⟩ := nonempty_homeomorph_lowerSheet g p
  exact ⟨P, hP, ⟨e'.trans ((Homeomorph.setCongr
    (Set.ext fun w => profile_pos_iff_norm)).trans e)⟩⟩

/-- The upper sheet of the standard surface less its punctures is a punctured plane. -/
theorem exists_finite_homeomorph_upperSheet (g p : ℕ) :
    ∃ P : Set ℂ, P.Finite ∧ Nonempty ({x : punctured g p // 0 < x.1 2} ≃ₜ ↥Pᶜ) := by
  have hkj : ∀ (k : Fin g) (j : Fin p),
      standardRadius g < ‖(puncture g j : ℂ) - (standardCentre g k : ℂ)‖ := fun k j => by
    have h := (margin_le_bd_puncture (g := g) j).2 k
    simp only [bd, side, centre, radius, one_mul] at h
    linarith [margin_pos g]
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_finite_homeomorph_holedDisc
    (Sum.elim (fun k : Fin g => (standardCentre g k : ℂ)) fun j : Fin p => (puncture g j : ℂ))
    (Sum.elim (fun _ => standardRadius g) fun _ => 0)
    (Sum.forall.2 ⟨fun k => (standardRadius_pos k).le, fun _ => le_rfl⟩)
    (Sum.forall.2 ⟨fun k => by simpa using abs_standardCentre_add_standardRadius_lt k,
      fun j => by simpa using (profile_pos_iff_norm.1 (profile_puncture_pos (g := g) j)).1⟩)
    (by
      rintro (k | j) (k' | j') hne
      · simpa [← Complex.ofReal_sub] using two_standardRadius_lt fun h => hne (congrArg _ h)
      · simpa [norm_sub_rev] using hkj k j'
      · simpa using hkj k' j
      · simpa [sub_eq_zero] using fun h => hne (congrArg _ (Fin.ext (puncture_injective g h))))
  obtain ⟨e'⟩ := nonempty_homeomorph_upperSheet g p
  refine ⟨P, hP, ⟨e'.trans ((Homeomorph.setCongr ?_).trans e)⟩⟩
  ext w
  simp only [mem_sdiff, mem_ofPred_eq, profile_pos_iff_norm, mem_range, not_exists, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, norm_pos_iff, sub_ne_zero, eq_comm (b := w), and_assoc]

/-- The lower sheet of the standard surface has a disk gluing. -/
theorem hasDiskGluing_lower (g p : ℕ) :
    HasDiskGluing {x : punctured g p // x.1 2 < 0} := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_finite_homeomorph_lowerSheet g p
  exact (hasDiskGluing_compl_finite hP).congr e.symm

/-- The upper sheet of the standard surface less its punctures has a disk gluing. -/
theorem hasDiskGluing_upper (g p : ℕ) :
    HasDiskGluing {x : punctured g p // 0 < x.1 2} := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_finite_homeomorph_upperSheet g p
  exact (hasDiskGluing_compl_finite hP).congr e.symm

end HomologyTheories

end
