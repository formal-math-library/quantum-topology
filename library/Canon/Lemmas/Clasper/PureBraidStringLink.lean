/-
The insertion of a pure braid into the trivial string link in the thickened plane.
-/
import Canon.Clasper.PureBraid
import Canon.Lemmas.Clasper.BraidCircles
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.PureBraidMirror
import Canon.Lemmas.Braid.Representative
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pure braids inserted into the trivial string link

For a word `w` of a pure braid on `n` strands, `Clasper.braidStringLink w` is the string link of
`n` arcs in `ℝ² × [0, 1]` that rests over the points `(k, 0)` except at the heights between
`1 / 2` and `3 / 4`, where it follows the geometric braid of `w`.

## Main results

* `Clasper.isBraidInsertion_braidStringLink`: it is obtained from the trivial string link by the
  insertion of the braid of `w`, for an orientation for which the map `Clasper.slabMap` preserves
  orientation.
* `Clasper.exists_preserves_slabMap`: there is such an orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Braid Braid.ClosedBraid

variable {n : ℕ}

/-- The place in the plane of the strand `k` of the word `w` at the height `t` of the slab: the
heights between `1 / 2` and `3 / 4` correspond to those of the box of braids by
`t = 1 / 2 + arctan z / π`. -/
def slabStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(strand w k (w.length * (1 - Real.tan (Real.pi * (t - 1 / 2))))).re,
    (strand w k (w.length * (1 - Real.tan (Real.pi * (t - 1 / 2))))).im]

/-- Below the height `1 / 2` and above the height `3 / 4` the strands of a pure braid word rest at
their slots. -/
theorem slabStrand_of_outside {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1) (k : Fin n)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : t ≤ 1 / 2 ∨ 3 / 4 ≤ t) :
    slabStrand w k t = !₂[(k.val : ℝ), 0] := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hk : strand w k (w.length * (1 - Real.tan (Real.pi * (t - 1 / 2)))) = (k.val : ℂ) := by
    have hend : ∀ z : ℝ, z ≤ 0 → strand w k (w.length * (1 - z)) = (k.val : ℂ) := by
      intro z hz
      rw [strand_of_length_le w k (by nlinarith), hw, Equiv.Perm.one_apply]
    rcases h with h | h
    · rcases h0.eq_or_lt with rfl | h0'
      · apply hend
        rw [show Real.pi * (0 - 1 / 2) = -(Real.pi / 2) by ring, Real.tan_neg, Real.tan_pi_div_two]
        simp
      · apply hend
        have h2 : 0 ≤ Real.tan (-(Real.pi * (t - 1 / 2))) :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith) (by nlinarith)
        rw [Real.tan_neg] at h2
        linarith
    · rcases h1.eq_or_lt with rfl | h1'
      · apply hend
        rw [show Real.pi * (1 - 1 / 2) = Real.pi / 2 by ring, Real.tan_pi_div_two]
      · apply strand_of_nonpos
        have h2 : Real.tan (Real.pi / 4) ≤ Real.tan (Real.pi * (t - 1 / 2)) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
            ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
        rw [Real.tan_pi_div_four] at h2
        nlinarith
  rw [slabStrand, hk]
  simp

/-- The strand is a smooth curve over the interval. -/
theorem contDiffOn_slabStrand {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1)
    (k : Fin n) : ContDiffOn ℝ ∞ (slabStrand w k) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  by_cases h : t < 1 / 4 ∨ 3 / 4 < t
  · have hev : slabStrand w k =ᶠ[nhdsWithin t (Set.Icc (0 : ℝ) 1)] fun _ => !₂[(k.val : ℝ), 0] := by
      rcases h with h | h
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with
          u hu hu'
        exact slabStrand_of_outside hw k hu.1 hu.2
          (Or.inl (by linarith [Set.mem_Iio.1 hu']))
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with
          u hu hu'
        exact slabStrand_of_outside hw k hu.1 hu.2 (Or.inr (Set.mem_Ioi.1 hu').le)
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin ht)
  · push Not at h
    have hpi := Real.pi_pos
    have hcos : Real.cos (Real.pi * (t - 1 / 2)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩).ne'
    have harg : ContDiffAt ℝ ∞ (fun u : ℝ => Real.pi * (u - 1 / 2)) t :=
      contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
    have htan : ContDiffAt ℝ ∞ (fun u : ℝ => Real.tan (Real.pi * (u - 1 / 2))) t :=
      ContDiffAt.comp (f := fun u : ℝ => Real.pi * (u - 1 / 2)) (g := Real.tan) t
        (Real.contDiffAt_tan.2 hcos) harg
    have hg : ContDiffAt ℝ ∞
        (fun u => strand w k (w.length * (1 - Real.tan (Real.pi * (u - 1 / 2))))) t :=
      ((isBraidPath_strand w le_rfl).contDiff k).contDiffAt.comp t
        (contDiffAt_const.mul (contDiffAt_const.sub htan))
    refine ContDiffAt.contDiffWithinAt ?_
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt.comp t hg
    · exact Complex.imCLM.contDiff.contDiffAt.comp t hg

/-- The end points of the string links: the `k`-th arc runs from `((k, 0), 0)` to
`((k, 0), 1)`. -/
def slabPattern (n : ℕ) (e : Fin n × Bool) :
    EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 :=
  (!₂[(e.1.val : ℝ), 0], if e.2 then (1 : unitInterval) else 0)

/-- The string link of `n` arcs in `ℝ² × [0, 1]` that follows the geometric braid of the pure
braid word `w` at the heights between `1 / 2` and `3 / 4` and is vertical elsewhere. -/
def braidStringLink (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) (slabPattern n) 0 :=
  let g := Link.ofGraph (J := 𝓡 2) (fun k (t : Set.Icc (0 : ℝ) 1) => slabStrand w k t)
    (fun k => (contDiffOn_slabStrand hw k).contMDiffOn.comp_contMDiff
      contMDiff_subtypeVal_Icc fun t => t.2)
    (fun k k' t h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      exact strand_injective w _ (Complex.ext h0 h1))
  { toLink := g.toLink
    arc := g.arc
    arc_zero' := fun k => by
      show (slabStrand w k _, _) = slabPattern n (k, false)
      rw [Set.Icc.coe_zero, slabStrand_of_outside hw k le_rfl zero_le_one (Or.inl (by norm_num))]
      rfl
    arc_one' := fun k => by
      show (slabStrand w k _, _) = slabPattern n (k, true)
      rw [Set.Icc.coe_one, slabStrand_of_outside hw k zero_le_one le_rfl (Or.inr (by norm_num))]
      rfl
    arc_contMDiff' := g.arc_contMDiff'
    arc_mfderiv_ne_zero' := g.arc_mfderiv_ne_zero'
    arc_injective' := g.arc_injective'
    arc_ne_circle' := g.arc_ne_circle'
    arc_mem_boundary_iff' := g.arc_mem_boundary_iff'
    arc_transverse' := g.arc_transverse'
    circle_mem_interior' := g.circle_mem_interior' }

/-- The points of the string link of a word. -/
theorem braidStringLink_arc (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) (k : Fin n)
    (t : Set.Icc (0 : ℝ) 1) : (braidStringLink w hw).arc k t = (slabStrand w k t, t) := rfl

/-- The string link of the empty word is vertical. -/
theorem braidStringLink_nil_arc (k : Fin n) (t : Set.Icc (0 : ℝ) 1) :
    (braidStringLink ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).arc k t =
      (!₂[(k.val : ℝ), 0], t) := by
  rw [braidStringLink_arc]
  simp [slabStrand]

/-- The map that puts the box of braids into the middle of the slab `ℝ² × [0, 1]`, the heights
`z` going to `1 / 2 + arctan z / π`. -/
def slabMap (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 :=
  (!₂[x 0, x 1], Set.projIcc 0 1 zero_le_one (1 / 2 + Real.arctan (x 2) / Real.pi))

/-- The new height of a point lies strictly between `0` and `1`. -/
theorem slabHeight_mem_Ioo (z : ℝ) : 1 / 2 + Real.arctan z / Real.pi ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo z
  have h3 : Real.arctan z / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
  have h4 : -(1 / 2) < Real.arctan z / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
  exact ⟨by linarith, by linarith⟩

/-- The height of the image of a point. -/
theorem coe_slabMap_snd (x : EuclideanSpace ℝ (Fin 3)) :
    ((slabMap x).2 : ℝ) = 1 / 2 + Real.arctan (x 2) / Real.pi := by
  rw [slabMap, Set.projIcc_of_mem _ ⟨(slabHeight_mem_Ioo _).1.le, (slabHeight_mem_Ioo _).2.le⟩]

/-- The height of a point is read off from the height of its image. -/
theorem tan_slabMap_snd (x : EuclideanSpace ℝ (Fin 3)) :
    Real.tan (Real.pi * (((slabMap x).2 : ℝ) - 1 / 2)) = x 2 := by
  have hpi := Real.pi_pos
  rw [coe_slabMap_snd, show Real.pi * (1 / 2 + Real.arctan (x 2) / Real.pi - 1 / 2) =
    Real.arctan (x 2) by field_simp; ring, Real.tan_arctan]

/-- The map into the slab is injective. -/
theorem slabMap_injective : Function.Injective slabMap := by
  intro x y h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 => p.1 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 => p.1 1) h
  have h2 : x 2 = y 2 := by rw [← tan_slabMap_snd x, ← tan_slabMap_snd y, h]
  ext i
  fin_cases i
  · simpa [slabMap] using h0
  · simpa [slabMap] using h1
  · exact h2

/-- The map into the slab is smooth. -/
theorem contMDiff_slabMap : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ slabMap := by
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hf : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => !₂[x 0, x 1] := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hproj 0
    · exact hproj 1
  have hh : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      1 / 2 + Real.arctan (x 2) / Real.pi :=
    contDiff_const.add ((Real.contDiff_arctan.comp (hproj 2)).div_const _)
  exact hf.contMDiff.prodMk (contMDiffOn_projIcc.comp_contMDiff hh.contMDiff fun x =>
    ⟨(slabHeight_mem_Ioo _).1.le, (slabHeight_mem_Ioo _).2.le⟩)

/-- The differential of the map into the slab is bijective at every point. -/
theorem bijective_mfderiv_slabMap (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) slabMap x) := by
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p.1 0, p.1 1, Real.tan (Real.pi * (p.2 - 1 / 2))]
  let G : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun p =>
    g (p.1, (p.2 : ℝ))
  have hcos : Real.cos (Real.pi * (((slabMap x).2 : ℝ) - 1 / 2)) ≠ 0 := by
    have hpi := Real.pi_pos
    rw [coe_slabMap_snd, show Real.pi * (1 / 2 + Real.arctan (x 2) / Real.pi - 1 / 2) =
      Real.arctan (x 2) by field_simp; ring]
    exact (Real.cos_arctan_pos _).ne'
  have hg : DifferentiableAt ℝ g ((slabMap x).1, ((slabMap x).2 : ℝ)) := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _ differentiableAt_fst)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ differentiableAt_fst)
    · exact DifferentiableAt.comp (g := Real.tan)
        (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ => Real.pi * (p.2 - 1 / 2))
        ((slabMap x).1, ((slabMap x).2 : ℝ)) (Real.differentiableAt_tan.2 hcos)
        ((differentiableAt_const Real.pi).mul (differentiableAt_snd.sub (differentiableAt_const _)))
  have hpair : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) (slabMap x) :=
    mdifferentiableAt_fst.prodMk_space
      ((contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)).comp _ mdifferentiableAt_snd)
  have hG : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) G (slabMap x) :=
    MDifferentiableAt.comp (g := g) (slabMap x) hg.mdifferentiableAt hpair
  have hid : G ∘ slabMap = id := by
    funext y
    ext i
    fin_cases i
    · simp [G, g, slabMap]
    · simp [G, g, slabMap]
    · simpa [G, g] using tan_slabMap_snd y
  have hd : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) slabMap x :=
    contMDiff_slabMap.mdifferentiableAt (by simp)
  have hinj : Function.Injective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) slabMap x) := by
    intro u v huv
    have h := mfderiv_comp x hG hd
    rw [hid, mfderiv_id] at h
    have hu := DFunLike.congr_fun h u
    have hv := DFunLike.congr_fun h v
    exact hu.trans ((congrArg _ huv).trans hv.symm)
  have key : ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
      Function.Injective A → Function.Bijective A := fun A hA =>
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp)).1 hA⟩
  exact key (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) slabMap x) hinj

/-- Some orientation of the slab makes the map into it orientation preserving. -/
theorem exists_preserves_slabMap :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 1))
        (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1),
      (Manifold.Orientation.euclidean 3).Preserves o slabMap := by
  rcases Link.preserves_or_preserves_neg_of_bijective
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1))
      contMDiff_slabMap bijective_mfderiv_slabMap with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- The string link of a word meets the box in the geometric braid of the word. -/
theorem braidStringLink_carrier_inter (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    (braidStringLink w hw).carrier ∩ slabMap '' braidBox n = slabMap '' geometricBraid w := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    obtain ⟨k, t, ht⟩ | ⟨j, -⟩ := Link.mem_carrier.1 hp
    · rw [braidStringLink_arc] at ht
      have h2 : Real.tan (Real.pi * ((t : ℝ) - 1 / 2)) = q 2 := by
        rw [← tan_slabMap_snd q, ← ht]
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 => p.1 0) ht
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 => p.1 1) ht
      simp [slabStrand, slabMap] at h0 h1
      refine ⟨q, ⟨k, 1 - q 2, by linarith [hq.2.2.2.2.2], by linarith [hq.2.2.2.2.1], ?_⟩, rfl⟩
      ext i
      fin_cases i
      · simp [← h2, ← h0]
      · simp [← h2, ← h1]
      · simp
    · exact j.elim0
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, Set.mem_image_of_mem _ (geometricBraid_subset_braidBox w hq)⟩
    obtain ⟨k, s, h0, h1, rfl⟩ := hq
    refine Link.mem_carrier.2 (Or.inl ⟨k, (slabMap !₂[(strand w k (w.length * s)).re,
      (strand w k (w.length * s)).im, 1 - s]).2, ?_⟩)
    rw [braidStringLink_arc]
    refine Prod.ext ?_ rfl
    rw [slabStrand, tan_slabMap_snd]
    simp [slabMap]

/-- **Insertion of a pure braid into a string link.** The string link of a word for the pure
braid `b` is obtained from the vertical one by the insertion of `b`, for every orientation that
the map into the slab preserves. -/
theorem isBraidInsertion_braidStringLink
    {o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1)}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o slabMap)
    {w : List (Fin (n - 1) × Bool)} {b : PureBraidGroup n}
    (hb : BraidGroup.mk n (FreeGroup.mk w) = b) (hw : strandPerm w = 1) :
    (braidStringLink ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).IsBraidInsertion o
      (braidStringLink w hw) b := by
  refine ⟨geometricBraid w, slabMap, Braid.isGeometricBraidOf_of_mk_eq hb, contMDiff_slabMap, ho,
    slabMap_injective.injOn, braidStringLink_carrier_inter [] strandPerm_nil,
    braidStringLink_carrier_inter w hw,
    fun k => ⟨Diffeomorph.refl _ _ _, rfl, fun t h => ?_⟩, fun j => j.elim0⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (t : ℝ)
  · show _ = (braidStringLink [] strandPerm_nil).arc k t
    rw [braidStringLink_arc, braidStringLink_arc, slabStrand_of_outside hw k t.2.1 t.2.2 ht,
      slabStrand_of_outside strandPerm_nil k t.2.1 t.2.2 ht]
  · exfalso
    push Not at ht
    have hpi := Real.pi_pos
    have hz0 : 0 ≤ Real.tan (Real.pi * ((t : ℝ) - 1 / 2)) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith) (by nlinarith)
    have hz1 : Real.tan (Real.pi * ((t : ℝ) - 1 / 2)) ≤ 1 := by
      refine le_of_le_of_eq ?_ Real.tan_pi_div_four
      exact Real.strictMonoOn_tan.monotoneOn ⟨by nlinarith, by nlinarith⟩
        ⟨by linarith, by linarith⟩ (by nlinarith)
    have hmem : ∀ (v : List (Fin (n - 1) × Bool)) (hv : strandPerm v = 1),
        (braidStringLink v hv).arc k t ∈ slabMap '' braidBox n := by
      intro v hv
      refine ⟨!₂[(slabStrand v k t) 0, (slabStrand v k t) 1,
        Real.tan (Real.pi * ((t : ℝ) - 1 / 2))], geometricBraid_subset_braidBox v ?_, ?_⟩
      · refine ⟨k, 1 - Real.tan (Real.pi * ((t : ℝ) - 1 / 2)), by linarith, by linarith, ?_⟩
        ext i
        fin_cases i <;> simp [slabStrand]
      · rw [braidStringLink_arc]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · ext i
          fin_cases i <;> simp [slabMap]
        · have h4 : Real.arctan (Real.tan (Real.pi * ((t : ℝ) - 1 / 2))) =
              Real.pi * ((t : ℝ) - 1 / 2) := Real.arctan_tan (by nlinarith) (by nlinarith)
          rw [coe_slabMap_snd]
          show 1 / 2 + Real.arctan (Real.tan (Real.pi * ((t : ℝ) - 1 / 2))) / Real.pi = t
          rw [h4]
          field_simp
          ring
    rcases h with h | h
    · exact h (hmem [] strandPerm_nil)
    · exact h (hmem w hw)

end Clasper

end
