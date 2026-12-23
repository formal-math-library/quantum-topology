/-
The meridians of one hole over different abscissae.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabZero

/-!
# Meridians over the abscissae of a hole

The meridian over an abscissa lies in the slice of that abscissa above the axis, and it moves
continuously with the abscissa.  So a map contracts one meridian of a hole if and only if it
contracts every other, and the holonomy of a colour round the upper circle at one end of the slab
of a hole is other than one as soon as it is so at the other end.

## Main results

* `FusionFieldTheory.Handles.meridian_apply_zero`, `meridian_apply_one_pos`: the slice of a
  meridian.
* `FusionFieldTheory.Handles.homotopic_map_meridian_iff`: **meridians of one hole.**
* `FusionFieldTheory.Handles.holonomy_meridian_ne_one`: **the holonomy at the other end.**
-/

open Function FiniteGauge Manifold3
open Surface.StandardModel
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.Handles

/-- Loops which bound a square with equal sides are contracted together. -/
theorem homotopic_refl_of_square {B : Type*} [TopologicalSpace B] {b₀ b₁ : B} (F : C(I × I, B))
    (hF : ∀ u, F (u, 0) = F (u, 1)) (p₀ : Path b₀ b₀) (p₁ : Path b₁ b₁)
    (h₀ : ∀ t, F (0, t) = p₀ t) (h₁ : ∀ t, F (1, t) = p₁ t)
    (hp₁ : p₁.Homotopic (Path.refl b₁)) : p₀.Homotopic (Path.refl b₀) := by
  let F' : C(ℝ × ℝ, B) := F.comp
    ⟨fun x => (Set.projIcc 0 1 zero_le_one x.1, Set.projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  let bot : Path ((0, 0) : ℝ × ℝ) (0, 1) :=
    ⟨⟨fun t => (0, (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  let top : Path ((1, 0) : ℝ × ℝ) (1, 1) :=
    ⟨⟨fun t => (1, (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  let left : Path ((0, 0) : ℝ × ℝ) (1, 0) :=
    ⟨⟨fun t => ((t : ℝ), 0), by fun_prop⟩, by simp, by simp⟩
  let right : Path ((0, 1) : ℝ × ℝ) (1, 1) :=
    ⟨⟨fun t => ((t : ℝ), 1), by fun_prop⟩, by simp, by simp⟩
  have hF' : ∀ u t : I, F' ((u : ℝ), (t : ℝ)) = F (u, t) := fun u t => by
    simp [F', Set.projIcc_val]
  have hb₀ : b₀ = F (0, 0) := p₀.source.symm.trans (h₀ 0).symm
  have hb₁ : b₁ = F (1, 0) := p₁.source.symm.trans (h₁ 0).symm
  let γ : Path b₀ b₁ :=
    { toFun := fun u => F (u, 0)
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := hb₀.symm
      target' := hb₁.symm }
  have hsq : bot.Homotopic ((left.trans top).trans right.symm) :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H⟩ := hsq.map F'
  have e₀ : F' ((0 : ℝ), (0 : ℝ)) = b₀ := (hF' 0 0).trans hb₀.symm
  have e₁ : F' ((0 : ℝ), (1 : ℝ)) = b₀ := (hF' 0 1).trans ((h₀ 1).trans p₀.target)
  have key : p₀.Homotopic ((γ.trans p₁).trans γ.symm) := by
    refine ⟨(H.pathCast e₀.symm e₁.symm).cast ?_ ?_⟩
    · refine Path.ext (funext fun t => ?_)
      exact (hF' 0 t).trans (h₀ t)
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.map_coe, Function.comp_apply, Path.cast_coe, Path.trans_apply,
        Path.symm_apply]
      split_ifs
      · exact (hF' _ 0).trans rfl
      · exact (hF' 1 _).trans (h₁ _)
      · exact (hF' _ 1).trans (hF _).symm
  refine key.trans ((Path.Homotopic.hcomp ((Path.Homotopic.hcomp (Path.Homotopic.refl γ) hp₁).trans
    ⟨Path.Homotopy.transRefl γ⟩) (Path.Homotopic.refl γ.symm)).trans ?_)
  exact ⟨(Path.Homotopy.reflTransSymm γ).symm⟩

variable {g : ℕ} {s s' : ℝ}

/-- A point of the segment above a hole lies over its abscissa, not below the axis, and above it
unless the abscissa is at an end of the hole. -/
theorem topSegment_apply (i : Fin g) (hs : |s| ≤ radius g) (t : I) :
    (topSegment i hs t : ℂ).re = centre g i + s ∧
      (|s| < radius g → 0 < (topSegment i hs t : ℂ).im) := by
  obtain ⟨hre, him⟩ := segment_apply_re_im (outerTop i hs : ℂ) (holeTop i hs : ℂ) t
  refine ⟨?_, fun hs' => ?_⟩
  · refine hre.trans ?_
    change (1 - (t : ℝ)) * (centre g i + s) + (t : ℝ) * (centre g i + s) = _
    ring
  · refine lt_of_lt_of_eq ?_ him.symm
    have hH : 0 < √(radius g ^ 2 - s ^ 2) := Real.sqrt_pos.2 (by
      nlinarith [sq_abs s, abs_nonneg s])
    have hx : |centre g i + s| < 1 := by
      have h₁ : -1 < centre g i - radius g := neg_one_lt_centre_sub_radius i
      have h₂ : centre g i + radius g < 1 := centre_add_radius_lt_one i
      rw [abs_lt] at hs' ⊢
      constructor <;> linarith
    have hA : 0 < √(1 ^ 2 - (centre g i + s - 0) ^ 2) := Real.sqrt_pos.2 (by
      nlinarith [sq_abs (centre g i + s), abs_nonneg (centre g i + s)])
    simp only [outerTop, holeTop, arcPoint, arcHeight, add_sub_cancel_left, one_mul]
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht]
      simpa using hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hA.le) (mul_pos ht hH)

/-- A point of a meridian is the point of a sheet over a point of its segment. -/
theorem exists_meridian_apply (i : Fin g) (hs : |s| ≤ radius g) (t : I) :
    ∃ u, meridian i hs t = carrierUp g (topSegment i hs u) ∨
      meridian i hs t = carrierDown g (topSegment i hs u) := by
  rw [meridian, Path.trans_apply]
  split_ifs
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl⟩

/-- **A meridian lies in the slice of its abscissa.** -/
theorem meridian_apply_zero (i : Fin g) (hs : |s| ≤ radius g) (t : I) :
    (meridian i hs t : EuclideanSpace ℝ (Fin 3)) 0 = centre g i + s := by
  obtain ⟨u, h | h⟩ := exists_meridian_apply i hs t <;> rw [h] <;>
    exact (topSegment_apply i hs u).1

/-- Over an abscissa inside the hole a meridian is above the axis. -/
theorem meridian_apply_one_pos (i : Fin g) (hs : |s| ≤ radius g) (hlt : |s| < radius g) (t : I) :
    0 < (meridian i hs t : EuclideanSpace ℝ (Fin 3)) 1 := by
  obtain ⟨u, h | h⟩ := exists_meridian_apply i hs t <;> rw [h] <;>
    exact (topSegment_apply i hs u).2 hlt

/-- The meridians of a hole move continuously with the abscissa. -/
theorem continuous_meridian_family {ι : Type} [TopologicalSpace ι] (i : Fin g) {a : ι → ℝ}
    (hσ : Continuous a) (h : ∀ u, |a u| ≤ radius g) :
    Continuous fun z : ι × I => meridian i (h z.1) z.2 := by
  have hout : Continuous fun u => outerTop i (h u) := by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.continuous_ofReal.comp ((continuous_const (y := centre g i)).add hσ)).add
      ((Complex.continuous_ofReal.comp ((continuous_arcHeight 0 1 1).comp
        ((continuous_const (y := centre g i)).add hσ))).mul
        (continuous_const (y := Complex.I)))).congr fun u => Complex.ext (by simp) (by simp)
  have hhole : Continuous fun u => holeTop i (h u) := by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.continuous_ofReal.comp ((continuous_const (y := centre g i)).add hσ)).add
      ((Complex.continuous_ofReal.comp ((continuous_arcHeight (centre g i) (radius g) 1).comp
        ((continuous_const (y := centre g i)).add hσ))).mul
        (continuous_const (y := Complex.I)))).congr fun u => Complex.ext (by simp) (by simp)
  have hseg : Continuous fun z : ι × I => topSegment i (h z.1) z.2 := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun z : ι × I => AffineMap.lineMap (k := ℝ) (outerTop i (h z.1) : ℂ)
      (holeTop i (h z.1) : ℂ) (z.2 : ℝ)
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_subtype_val.comp hout).comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).smul
        ((continuous_subtype_val.comp hhole).comp continuous_fst))
  exact Path.trans_continuous_family
    (fun u => (topSegment i (h u)).map (carrierUp g).continuous)
    ((carrierUp g).continuous.comp hseg)
    (fun u => ((topSegment i (h u)).symm.map (carrierDown g).continuous).cast
      (carrierUp_eq_carrierDown_iff.2 (profile_arcHeight (isZeroCircle_hole i) (one_pow 2)
        (x := centre g i + a u) (by rw [add_sub_cancel_left]; exact h u)))
      (carrierUp_eq_carrierDown_iff.2 (profile_arcHeight (isZeroCircle_outer g) (one_pow 2)
        (abs_centre_add_le_one i (h u)))))
    ((carrierDown g).continuous.comp (hseg.comp (continuous_fst.prodMk
      (unitInterval.continuous_symm.comp continuous_snd))))

variable {B : Type} [TopologicalSpace B]

/-- **Meridians of one hole.** A map contracts one of them if and only if it contracts another. -/
theorem homotopic_map_meridian_iff (f : C(carrier g, B)) (i : Fin g) (hs : |s| ≤ radius g)
    (hs' : |s'| ≤ radius g) :
    ((meridian i hs).map f.continuous).Homotopic (Path.refl _) ↔
      ((meridian i hs').map f.continuous).Homotopic (Path.refl _) := by
  suffices key : ∀ {s s' : ℝ} (hs : |s| ≤ radius g) (hs' : |s'| ≤ radius g),
      ((meridian i hs').map f.continuous).Homotopic (Path.refl _) →
      ((meridian i hs).map f.continuous).Homotopic (Path.refl _) from ⟨key hs' hs, key hs hs'⟩
  intro s s' hs hs' h'
  have hb : ∀ u : I, |(1 - (u : ℝ)) * s + u * s'| ≤ radius g := abs_combination_le hs hs'
  have hc : Continuous fun z : I × I => f (meridian i (hb z.1) z.2) :=
    f.continuous.comp (continuous_meridian_family i (by fun_prop) hb)
  have hend : ∀ {a a' : ℝ} (ha : |a| ≤ radius g) (ha' : |a'| ≤ radius g) (t : I), a = a' →
      (meridian i ha t : carrier g) = meridian i ha' t := by
    rintro a _ _ _ t rfl
    rfl
  refine homotopic_refl_of_square ⟨_, hc⟩ (fun u => ?_) _ _ (fun t => ?_) (fun t => ?_) h'
  · exact congrArg f ((meridian i (hb u)).source.trans (meridian i (hb u)).target.symm)
  · exact congrArg f (hend _ _ t (by simp))
  · exact congrArg f (hend _ _ t (by simp))

variable {G : Type} [Group G] (E : PrincipalBundleB G B) [Nonempty E.TotalSpace]
  (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))

include hE in
/-- **The holonomy at the other end.** A colour with a holonomy other than one round one meridian
of a hole has one other than one round every other. -/
theorem holonomy_meridian_ne_one (f : C(carrier g, B)) (i : Fin g) (hs : |s| ≤ radius g)
    (hs' : |s'| ≤ radius g)
    (h : ∀ e, E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((meridian i hs).map f.continuous))) ≠ 1) (e : E.proj ⁻¹' _) :
    E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((meridian i hs').map f.continuous))) ≠ 1 := by
  refine holonomy_ne_one_of_not_homotopic E hE e fun h' => ?_
  obtain ⟨e₀⟩ := E.nonempty_fiber (f (carrierUp g (outerTop i hs)))
  refine h e₀ ?_
  exact (congrArg (fun p => E.holonomy e₀ (FundamentalGroup.fromPath p))
    (Quotient.sound ((homotopic_map_meridian_iff f i hs hs').2 h'))).trans
      (map_one (E.holonomy e₀))

end FusionFieldTheory.Handles
