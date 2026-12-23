/-
A family of injective maps of `ℝ × ℂ` that is not an immersion at one time.
-/
import Canon.Lemmas.Clasper.PlanarCrossing

/-!
# Flattening the imaginary direction

The map `flattening t` sends the imaginary part `y` to `cos (π t) ^ 2 y + sin (π t) ^ 2 y ^ 3` and
keeps the height and the real part.  The maps are injective, start and end at the identity and map
only points of the periodic lines to the lines.  At the time `1/2` the imaginary part `y` goes to
`y ^ 3`, so that the map is not an immersion of the plane of height `0` at the points in which the
lines cross it, although the image of this plane is the plane itself.

## Main definitions and results

* `ComplementaryLemmas.Clasper.flattening`: the family.
* `ComplementaryLemmas.Clasper.exists_crossing_flattening`: at every time the image of a disk-leaf of the
  edge between two disk-leaves crosses the periodic lines transversely in one point.
* `ComplementaryLemmas.Clasper.not_exists_leftInverse_flattening`: at the time `1/2` no differentiable map
  undoes the map of the plane of height `0` near the origin.
-/

open _root_.Clasper _root_.Clasper.TreeClasper Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Clasper

/-- The family of maps that flattens the imaginary direction. -/
def flattening (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ⟨p.2.re, Real.cos (Real.pi * t) ^ 2 * p.2.im + Real.sin (Real.pi * t) ^ 2 * p.2.im ^ 3⟩)

/-- The family starts at the identity. -/
theorem flattening_zero : flattening 0 = id := by
  funext p
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [flattening]

/-- The family ends at the identity. -/
theorem flattening_one : flattening 1 = id := by
  funext p
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [flattening]

/-- At the time `1/2` the imaginary part goes to its cube. -/
theorem flattening_half (p : ℝ × ℂ) : flattening (1 / 2) p = (p.1, ⟨p.2.re, p.2.im ^ 3⟩) := by
  have h : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp only [flattening, h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The family is smooth in the time and the point together. -/
theorem contMDiff_flattening :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => flattening q.1 q.2) := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hπ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => Real.pi * q.1 := contDiff_const.mul contDiff_fst
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => flattening q.1 q.2 :=
    hh.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      (hre.prodMk (((hπ.cos.pow 2).mul him).add ((hπ.sin.pow 2).mul (him.pow 3)))))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => flattening q.1 q.2) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The maps of the family are injective. -/
theorem flattening_injective (t : ℝ) : Function.Injective (flattening t) := by
  intro p q h
  have h1 : p.1 = q.1 := (Prod.ext_iff.1 h).1
  have h2 := (Prod.ext_iff.1 h).2
  have h3 : p.2.re = q.2.re := (Complex.ext_iff.1 h2).1
  have h4 : Real.cos (Real.pi * t) ^ 2 * p.2.im + Real.sin (Real.pi * t) ^ 2 * p.2.im ^ 3 =
      Real.cos (Real.pi * t) ^ 2 * q.2.im + Real.sin (Real.pi * t) ^ 2 * q.2.im ^ 3 :=
    (Complex.ext_iff.1 h2).2
  refine Prod.ext h1 (Complex.ext h3 ?_)
  have hm : StrictMono fun b : ℝ =>
      Real.cos (Real.pi * t) ^ 2 * b + Real.sin (Real.pi * t) ^ 2 * b ^ 3 := by
    intro a b hab
    have h5 : a ^ 3 < b ^ 3 := Odd.strictMono_pow ⟨1, rfl⟩ hab
    have h6 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h7 := sq_nonneg (Real.sin (Real.pi * t))
    have h8 := sq_nonneg (Real.cos (Real.pi * t))
    rcases h8.eq_or_lt with h9 | h9
    · have h10 : Real.sin (Real.pi * t) ^ 2 = 1 := by linarith
      simp only [← h9, h10]
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab h9)
        (mul_le_mul_of_nonneg_left h5.le h7)
  exact hm.injective h4

/-- At every time the image of each disk-leaf of the edge meets the periodic lines in one point,
the image of a point around which the disk-leaf is homeomorphic to an open subset of the plane,
and around this point there are coordinates in which the image of the disk-leaf is the plane of
height `0` and the lines are the vertical axis. -/
theorem exists_crossing_flattening (t : ℝ) (d : Fin 2) :
    ∃ x, (∃ hx : x ∈ periodicEdge.diskLeaf d,
        ∃ e : OpenPartialHomeomorph (periodicEdge.diskLeaf d) ℂ,
          (⟨x, hx⟩ : periodicEdge.diskLeaf d) ∈ e.source) ∧
      flattening t '' periodicEdge.diskLeaf d ∩ periodicLines = {flattening t x} ∧
      ∃ κ : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ κ (Metric.ball 0 1) ∧
        InjOn κ (Metric.ball 0 1) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) κ q)) ∧
        κ 0 = flattening t x ∧
        ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          (κ q ∈ flattening t '' periodicEdge.diskLeaf d ↔ q.1 = 0) ∧
            (κ q ∈ periodicLines ↔ q.2 = 0) := by
  obtain ⟨ε, hε, hε1, hεb⟩ := exists_cubic_eq (α := Real.cos (Real.pi * t) ^ 2)
    (β := Real.sin (Real.pi * t) ^ 2) (by
      by_contra! h
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [h.1, h.2] at h1
      norm_num at h1)
  exact exists_crossing_of_forall_eq
    (fun p hp => Prod.ext (fst_of_mem_diskLeaf (p := p) hp) rfl) (by simp) hε hε1 hεb

/-- At the time `1/2` no differentiable map undoes the map of the plane of height `0` near the
origin, because the imaginary direction is flattened there. -/
theorem not_exists_leftInverse_flattening {S : Set (ℝ × ℂ)}
    (hS : ∀ᶠ s : ℝ in 𝓝 0, ((0 : ℝ), (s : ℂ) * Complex.I) ∈ S) :
    ¬ ∃ g : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ g (flattening (1 / 2) '' S) ∧
      ∀ y ∈ S, g (flattening (1 / 2) y) = y := by
  rintro ⟨g, hg, hgf⟩
  have hf : ∀ s : ℝ, flattening (1 / 2) ((0 : ℝ), (s : ℂ) * Complex.I) =
      ((0 : ℝ), ((s ^ 3 : ℝ) : ℂ) * Complex.I) := fun s => by
    rw [flattening_half]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [-Complex.ofReal_pow]
  have h0S : ((0 : ℝ), ((0 : ℝ) : ℂ) * Complex.I) ∈ S := hS.self_of_nhds
  have hcurve : HasDerivAt (fun s : ℝ => ((0 : ℝ), ((s ^ 3 : ℝ) : ℂ) * Complex.I)) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    have h2 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (h1.ofReal_comp.mul_const Complex.I)
    rwa [Complex.ofReal_zero, zero_mul, Prod.mk_zero_zero] at h2
  have hmem : ∀ s : ℝ, ((0 : ℝ), (s : ℂ) * Complex.I) ∈ S →
      ((0 : ℝ), ((s ^ 3 : ℝ) : ℂ) * Complex.I) ∈ flattening (1 / 2) '' S :=
    fun s hs => ⟨_, hs, hf s⟩
  have hd := ((hg _ (hmem 0 h0S)).mdifferentiableWithinAt
    (by simp)).differentiableWithinAt.hasFDerivWithinAt
  -- the map `g` would send the curve `s ↦ i s ^ 3` to the line `s ↦ i s`
  have h1 := (hd.comp_hasDerivWithinAt (s := {s : ℝ | ((0 : ℝ), (s : ℂ) * Complex.I) ∈ S}) (0 : ℝ)
    hcurve.hasDerivWithinAt hmem).hasDerivAt hS
  rw [map_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => ((0 : ℝ), (s : ℂ) * Complex.I)) 0 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hS] with s hs
    rw [Function.comp_apply, ← hf s, hgf _ hs]
  have h3 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I)
  have h4 := congrArg (fun p : ℝ × ℂ => p.2.im) (h2.unique h3)
  simp at h4

end ComplementaryLemmas.Clasper

end
