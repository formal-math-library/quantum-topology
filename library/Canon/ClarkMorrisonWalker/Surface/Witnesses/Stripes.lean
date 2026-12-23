/-
The disorientation of an oriented manifold by the level sets of a function at the integers.
-/
import Canon.Models.TangentOrientationChart
import Canon.Topology.Knot.Khovanov.Disoriented.Manifold

/-!
# Stripes

Let `F` be a smooth function on an oriented manifold whose differential is not zero at the points
where `F` is an integer.  The level sets of `F` at the integers cut the manifold into stripes.
Reversing the orientation on every second stripe gives a disorientation, with the level sets as
seams and the fringe on the side where `F` is larger.

## Main definition

* `ClarkMorrisonWalker.SmoothSurface.stripes`: this disorientation.
-/

open Set Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

/-- Of two opposite orientations a basis has the one exactly when it does not have the other. -/
theorem orientation_eq_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Basis (Fin k) ℝ V) (w : Orientation ℝ V (Fin k)) :
    b.orientation = -w ↔ ¬ b.orientation = w := by
  refine ⟨fun h h' => Module.Ray.ne_neg_self w (h'.symm.trans h), fun h => ?_⟩
  rcases b.orientation_eq_or_eq_neg w with hw | hw
  · exact absurd hw.symm h
  · exact (neg_neg b.orientation).symm.trans (congrArg Neg.neg hw).symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P]

/-- The orientation of the stripes of `F`: the orientation `o` where the integral part of `F` is
even, the opposite one where it is odd. -/
def stripesOrientation (o : Manifold.Orientation I P) (F : P → ℝ) (x : P) :
    Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
  if Even ⌊F x⌋ then o.toFun x else -o.toFun x

/-- The fringe of the stripes of `F`: the tangent vectors along which `F` grows. -/
def stripesFringe (I : ModelWithCorners ℝ E H) (F : P → ℝ) (x : P) : Set (TangentSpace I x) :=
  {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) F x v)}

/-- **Stripes**: an oriented manifold is disoriented by the level sets at the integers of a smooth
function `F` whose differential is not zero there and which takes larger and smaller values close
to each of their points.  The orientation is reversed on every second stripe, and the fringe is on
the side where `F` is larger. -/
def stripes (o : Manifold.Orientation I P) (F : P → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    (hreg : ∀ x (n : ℤ), F x = n → mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0 ∧
      x ∈ closure {y | F x < F y} ∧ x ∈ closure {y | F y < F x}) :
    Khovanov.DisorientedManifold I P where
  seam := {x | ∃ n : ℤ, F x = n}
  orient x _ := stripesOrientation o F x
  fringe x _ := stripesFringe I F x
  exists_frame x₀ hx₀ := by
    obtain ⟨U, hU, v, hv, s, hs⟩ := (TangentOrientation.ofChartOrientation o).exists_frame x₀
    have h0 : (⌊F x₀⌋ : ℝ) < F x₀ :=
      lt_of_le_of_ne (Int.floor_le _) fun h => hx₀ ⟨_, h.symm⟩
    have hW : F ⁻¹' Ioo (⌊F x₀⌋ : ℝ) (⌊F x₀⌋ + 1) ∈ 𝓝 x₀ :=
      hF.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨h0, Int.lt_floor_add_one _⟩)
    have hfl : ∀ x ∈ F ⁻¹' Ioo (⌊F x₀⌋ : ℝ) (⌊F x₀⌋ + 1), ⌊F x⌋ = ⌊F x₀⌋ := fun x hx =>
      Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
    refine ⟨U ∩ F ⁻¹' Ioo (⌊F x₀⌋ : ℝ) (⌊F x₀⌋ + 1), inter_mem hU hW, ?_, v,
      fun i => (hv i).mono inter_subset_left, if Even ⌊F x₀⌋ then s else !s, fun x hx => ?_⟩
    · rintro x ⟨-, hx⟩ ⟨n, hn⟩
      have h1 : ⌊F x⌋ = n := by rw [hn, Int.floor_intCast]
      rw [hfl x hx] at h1
      exact hx.1.ne (by rw [hn, h1])
    · obtain ⟨b, hb, hbs⟩ := hs x hx.1
      replace hbs : b.orientation = o.toFun x ↔ s = true := hbs
      refine ⟨b, hb, ?_⟩
      rw [stripesOrientation, hfl x hx.2]
      split_ifs
      · exact hbs
      · rw [orientation_eq_neg_iff, hbs]
        cases s <;> simp
  exists_defining_function x₀ hx₀ := by
    obtain ⟨n, hn⟩ := hx₀
    obtain ⟨U, hU, v, hv, s, hs⟩ := (TangentOrientation.ofChartOrientation o).exists_frame x₀
    have hW : F ⁻¹' Ioo (n - 1 : ℝ) (n + 1) ∈ 𝓝 x₀ :=
      hF.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩)
    have hint : ∀ x ∈ F ⁻¹' Ioo (n - 1 : ℝ) (n + 1), ∀ m : ℤ, F x = m → m = n := by
      intro x hx m hm
      have h1 := hx.1
      have h2 := hx.2
      rw [hm] at h1 h2
      have h3 : n - 1 < m := by exact_mod_cast h1
      have h4 : m < n + 1 := by exact_mod_cast h2
      omega
    have hd : ∀ x, mfderiv I 𝓘(ℝ, ℝ) (fun y => F y - n) x = mfderiv I 𝓘(ℝ, ℝ) F x := fun x => by
      have h := (((hF.mdifferentiable (by simp) x).hasMFDerivAt).sub
        (hasMFDerivAt_const (n : ℝ) x)).mfderiv
      exact h.trans (sub_zero _)
    refine ⟨interior U ∩ F ⁻¹' Ioo (n - 1 : ℝ) (n + 1), inter_mem (interior_mem_nhds.2 hU) hW,
      fun x => F x - n, ((contDiff_id.sub contDiff_const).contMDiff.comp hF).contMDiffOn,
      fun x hx => ?_, fun x hx hxs => ?_, fun x hx hxs => ?_,
      ⟨v, fun i => (hv i).mono fun x hx => interior_subset hx.1,
        if Even n then s else !s, fun x hx => ?_⟩, fun x hx hxs => ?_⟩
    · constructor
      · intro h
        exact ⟨n, by linarith⟩
      · rintro ⟨m, hm⟩
        exact sub_eq_zero.2 (hm.trans (congrArg _ (hint x hx.2 m hm)))
    · obtain ⟨m, hm⟩ := hxs
      rw [hd]
      exact (hreg x m hm).1
    · rw [hd]
      rfl
    · obtain ⟨b, hb, hbs⟩ := hs x (interior_subset hx.1)
      replace hbs : b.orientation = o.toFun x ↔ s = true := hbs
      refine ⟨b, hb, fun hxs => ?_⟩
      rw [stripesOrientation]
      by_cases hpos : (n : ℝ) < F x
      · rw [Int.floor_eq_iff.2 ⟨hpos.le, hx.2.2⟩, iff_true_left (sub_pos.2 hpos)]
        split_ifs
        · exact hbs
        · rw [orientation_eq_neg_iff, hbs]
          cases s <;> simp
      · have hlt : F x < n := lt_of_le_of_ne (not_lt.1 hpos) fun h => hxs ⟨n, h⟩
        have hfl : ⌊F x⌋ = n - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; exact hx.2.1.le, by push_cast; linarith⟩
        have hev : Even (n - 1) ↔ ¬ Even n := by
          rw [Int.even_sub]
          simp
        rw [hfl, iff_false_left (fun h => hpos (sub_pos.1 h))]
        simp only [hev]
        split_ifs
        · rw [orientation_eq_neg_iff, hbs]
        · rw [hbs]
          cases s <;> simp
    · obtain ⟨m, hm⟩ := hxs
      obtain rfl := hint x hx.2 m hm
      have hnhds := (isOpen_interior.inter (isOpen_Ioo.preimage hF.continuous)).mem_nhds hx
      have hside : ∀ A : Set P, x ∈ closure A →
          x ∈ closure {y | y ∈ interior U ∩ F ⁻¹' Ioo (m - 1 : ℝ) (m + 1) ∧ y ∈ A} := fun A hA =>
        mem_closure_iff_nhds.2 fun t ht =>
          (mem_closure_iff_nhds.1 hA _ (inter_mem ht hnhds)).imp fun _ hy =>
            ⟨hy.1.1, hy.1.2, hy.2⟩
      refine ⟨closure_mono ?_ (hside _ (hreg x m hm).2.1),
        closure_mono ?_ (hside _ (hreg x m hm).2.2)⟩
      · exact fun y hy => ⟨hy.1, sub_pos.2 (hm ▸ hy.2)⟩
      · exact fun y hy => ⟨hy.1, sub_neg.2 (hm ▸ hy.2)⟩

end ClarkMorrisonWalker.SmoothSurface
