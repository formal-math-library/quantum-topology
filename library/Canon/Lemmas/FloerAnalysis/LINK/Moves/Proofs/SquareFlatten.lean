/-
The first state in the square and its flat lower axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareInsert
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareStair
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification

/-!
# Flat lower axes

A diagram placed at the frame of the torus with axes off the first two grid circles gives a state
in the square.  There one lower axis after the other is pushed to the ends of a short horizontal
segment in general position and rerouted to it.

## Main definitions

* `FloerAnalysis.Link.IsFlat π α T`: horizontal lower axes at distinct heights, the abscissae of
  the marks distinct save over the pairs of `T`.

## Main results

* `FloerAnalysis.Link.exists_reachesDrawing`: the first state.
* `FloerAnalysis.Link.ReachesDrawing.exists_flat`: flat lower axes.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)
open FloerAnalysis.Grid (horizontal vertical)

/-- The straight axis between two points of the plane. -/
theorem exists_segmentAxis {p q : ℂ} (h : p ≠ q) :
    ∃ ζ : ℂ → ℂ, BP.IsDisc ζ univ ∧ ζ (-1) = p ∧ ζ 1 = q ∧ ζ '' axisSeg = segment ℝ p q := by
  refine ⟨fun z => (p + q) / 2 + z * ((q - p) / 2),
    isDisc_affine (div_ne_zero (sub_ne_zero.2 h.symm) two_ne_zero), by ring, by ring, ?_⟩
  rw [segment_eq_image']
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    simp only [Complex.real_smul]; push_cast; ring
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨_, ⟨2 * θ - 1, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩, ?_⟩
    simp only [Complex.real_smul]; push_cast; ring

/-- Horizontal lower axes at distinct heights, whose marks have distinct abscissae save the two
ends of the upper axes of the pairs in `T`. -/
structure IsFlat {k : ℕ} (π : Equiv.Perm (Fin k)) (α : Fin k → ℂ → ℂ) (T : Finset (Fin k)) :
    Prop where
  im_eq : ∀ i, (α i (-1)).im = (α i 1).im
  image_eq : ∀ i, α i '' axisSeg = segment ℝ (α i (-1)) (α i 1)
  row : Injective fun i => (α i 1).im
  col : Injective fun i => (α i 1).re
  col_left : Injective fun i => (α i (-1)).re
  cross : ∀ i m, (α i 1).re = (α m (-1)).re → π i = m ∧ i ∈ T

/-- The points of a flat axis have its height. -/
theorem IsFlat.im_eq_of_mem {k : ℕ} {π : Equiv.Perm (Fin k)} {α : Fin k → ℂ → ℂ}
    {T : Finset (Fin k)} (h : IsFlat π α T) {i : Fin k} {p : ℂ} (hp : p ∈ α i '' axisSeg) :
    p.im = (α i 1).im := by
  rw [h.image_eq] at hp
  obtain ⟨s, t, -, -, hst, rfl⟩ := hp
  simp [h.im_eq i, ← add_mul, hst]

/-- The two ends of the segment of axes. -/
theorem mem_axisSeg_ends : (-1 : ℂ) ∈ axisSeg ∧ (1 : ℂ) ∈ axisSeg :=
  ⟨⟨-1, by norm_num, by simp⟩, ⟨1, by norm_num, by simp⟩⟩

/-- The ends of an axis differ. -/
theorem IsAxes.left_ne_right {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ}
    {x y : Fin k → S} {A : Set S} {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ) (i : Fin k) :
    ξ i (-1) ≠ ξ i 1 := fun e => by
  obtain ⟨O, hO, hs⟩ := h.isDisc i
  have h1 := congrArg Complex.re
    (hO.injOn (hs mem_axisSeg_ends.1) (hs mem_axisSeg_ends.2) e)
  norm_num at h1

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {N : SplittingNode M}
  {ι : AngleTorus → M.carrier} {s : OnComponents r} {L : Knot.Link (𝓡 3) M.carrier r}
  {comp : Fin k → Fin r} {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ}

/-- **The first state.**  A diagram placed at the frame with axes off the first horizontal and
the first vertical circle is drawn in the square. -/
theorem exists_reachesDrawing (hι : IsTorusFrame N ι) {P : LinkPointed k}
    {e : P.D.Surface → M.carrier} (h : P.IsPlacedFor L comp N.middle.lowSide e)
    {ξ η : Fin k → ℂ → P.D.Surface} (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    (hoff : Disjoint (e '' (axisSet ξ ∪ axisSet η))
      (ι '' (range (horizontal 1 0) ∪ range (vertical 1 0)))) :
    ∃ α β, ReachesDrawing ⟨k, P, comp⟩ L N ι comp π α β := by
  obtain ⟨φ, hφ, hc, hd, -⟩ := hι.exists_identification h.toIsPlaced
  have hin : ∀ q ∈ axisSet ξ ∪ axisSet η, q ∈ drawingChart e ι '' unitSquare := fun q hq => by
    obtain ⟨z, hz, hzq⟩ := squareChart_surjOn (show φ q ∈ _ from fun hm =>
      disjoint_left.1 hoff (mem_image_of_mem e hq) ⟨φ q, hm, hφ q⟩)
    exact ⟨z, hz, by rw [hc, comp_apply, hzq, φ.symm_apply_apply]⟩
  have himg : ∀ T : Set P.D.Surface, T ⊆ axisSet ξ ∪ axisSet η →
      T = drawingChart e ι '' (unitSquare ∩ drawingChart e ι ⁻¹' T) := fun T hT => by
    rw [image_inter_preimage]
    exact (inter_eq_right.2 fun q hq => hin q (hT hq)).symm
  obtain ⟨α, hα, hiA, hendA, hξc⟩ := exists_planeAxes hd hξ (fun i => inter_subset_left)
    fun i => himg _ fun q hq => Or.inl (mem_iUnion.2 ⟨i, hq⟩)
  obtain ⟨β, hβ, hiB, hendB, hηc⟩ := exists_planeAxes hd hη (fun i => inter_subset_left)
    fun i => himg _ fun q hq => Or.inr (mem_iUnion.2 ⟨i, hq⟩)
  have hA : ∀ i, α i '' axisSeg ⊆ unitSquare := fun i => (hiA i).le.trans inter_subset_left
  have hB : ∀ i, β i '' axisSeg ⊆ unitSquare := fun i => (hiB i).le.trans inter_subset_left
  have hup : IsAxes (fun i => α i 1) (fun i => α (π i) (-1)) ∅ β :=
    ⟨hβ.isDisc, fun i => hd.injOn (hB i (mem_image_of_mem _ mem_axisSeg_ends.1))
        (hA i (mem_image_of_mem _ mem_axisSeg_ends.2)) ((hendB i).1.trans (hendA i).2.symm),
      fun i => hd.injOn (hB i (mem_image_of_mem _ mem_axisSeg_ends.2))
        (hA (π i) (mem_image_of_mem _ mem_axisSeg_ends.1))
        ((hendB i).2.trans (hendA (π i)).1.symm), hβ.disjoint, hβ.avoids⟩
  exact ⟨α, β, ⟨hα, hup, hA, hB⟩, P, L, e, Relation.ReflTransGen.refl,
    Knot.Link.IsotopicB.refl L, h, hξc, hηc⟩

/-- **Flat lower axes.**  One lower axis after the other is pushed to the ends of a short
horizontal segment in general position and rerouted to it. -/
theorem ReachesDrawing.exists_flat (hι : IsTorusFrame N ι)
    (h : ReachesDrawing s L N ι comp π α β) :
    ∃ α' β', ReachesDrawing s L N ι comp π α' β' ∧ IsFlat π α' ∅ := by
  suffices H : ∀ S : Finset (Fin k), ∃ α' β', ReachesDrawing s L N ι comp π α' β' ∧
      (∀ i ∈ S, (α' i (-1)).im = (α' i 1).im ∧
        α' i '' axisSeg = segment ℝ (α' i (-1)) (α' i 1)) ∧
      ∀ i ∈ S, ∀ m ∈ S, ((α' i 1).im = (α' m 1).im → i = m) ∧
        ((α' i 1).re = (α' m 1).re → i = m) ∧ ((α' i (-1)).re = (α' m (-1)).re → i = m) ∧
        (α' i 1).re ≠ (α' m (-1)).re by
    obtain ⟨α', β', h', h1, h2⟩ := H Finset.univ
    have hu := fun i : Fin k => Finset.mem_univ i
    exact ⟨α', β', h', fun i => (h1 i (hu i)).1, fun i => (h1 i (hu i)).2,
      fun i m e => (h2 i (hu i) m (hu m)).1 e, fun i m e => (h2 i (hu i) m (hu m)).2.1 e,
      fun i m e => (h2 i (hu i) m (hu m)).2.2.1 e,
      fun i m e => absurd e (h2 i (hu i) m (hu m)).2.2.2⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨α, β, h, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨α, β, h, h1, h2⟩ := ih
    obtain ⟨hWo, hWc⟩ := isPreconnected_diff_axisSet ({i}ᶜ : Set (Fin k))
      (fun m _ => h.1.lower.isDisc m) (h.1.lower.disjoint.set_pairwise _) isOpen_unitSquare
      convex_unitSquare.isPreconnected fun m _ => h.1.lower_subset m
    set W := unitSquare \ ⋃ m ∈ ({i}ᶜ : Set (Fin k)), α m '' axisSeg with hW
    have hiW : α i '' axisSeg ⊆ W := fun p hp => by
      refine ⟨h.1.lower_subset i hp, fun hm => ?_⟩
      simp only [mem_iUnion] at hm
      obtain ⟨m, hm, hpm⟩ := hm
      exact disjoint_left.1 (h.1.lower.disjoint hm) hpm hp
    set Fx : Finset ℝ := S.image (fun m => (α m 1).re) ∪ S.image fun m => (α m (-1)).re
    -- the new ends
    obtain ⟨c, hc, hcx, hcy⟩ := exists_generic hWo (hiW (mem_image_of_mem _ mem_axisSeg_ends.2))
      Fx (S.image fun m => (α m 1).im)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo c hc
    obtain ⟨x, hx, hxF⟩ :=
      (Ioo_infinite (show c.re < c.re + ρ by linarith)).exists_notMem_finset Fx
    have hc' : (⟨x, c.im⟩ : ℂ) ∈ ball c ρ := by
      rw [mem_ball, Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp [abs_of_pos (sub_pos.2 hx.1)]
      linarith [hx.2]
    have hne : (⟨x, c.im⟩ : ℂ) ≠ c := fun e => hx.1.ne' (congrArg Complex.re e)
    obtain ⟨A, hA, hA1⟩ := Manifold.exists_isSupportedFamily_apply_eq hWo hWc
      (hiW (mem_image_of_mem _ mem_axisSeg_ends.2)) hc
    have hz1 : A 1 (α i (-1)) ∈ W \ {c} :=
      ⟨hA.mapsTo 1 (hiW (mem_image_of_mem _ mem_axisSeg_ends.1)), fun e =>
        h.1.lower.left_ne_right i ((hA.bijective 1).1 ((mem_singleton_iff.1 e).trans hA1.symm))⟩
    obtain ⟨B, hB, hB1⟩ := Manifold.exists_isSupportedFamily_apply_eq
      (hWo.sdiff isClosed_singleton) (isPreconnected_sdiff_singleton hWo hWc c) hz1
      (y := ⟨x, c.im⟩) ⟨hρW hc', hne⟩
    have hΘ := (hB.mono sdiff_subset).comp hA
    set Θ : ℝ → ℂ → ℂ := fun t z => B t (A t z)
    have hP := h.push hι (hΘ.mono sdiff_subset)
    have hfix : ∀ m ≠ i, ∀ p ∈ α m '' axisSeg, Θ 1 p = p := fun m hm p hp => hΘ.eq_of_notMem 1
      fun hpW => hpW.2 (mem_iUnion₂.2 ⟨m, hm, hp⟩)
    have hend : Θ 1 (α i (-1)) = ⟨x, c.im⟩ ∧ Θ 1 (α i 1) = c :=
      ⟨hB1, by simp only [Θ, hA1, hB.eq_of_notMem 1 fun hm => hm.2 rfl]⟩
    obtain ⟨ζ, hζd, hζl, hζr, hζi⟩ := exists_segmentAxis hne
    have hζW : ζ '' axisSeg ⊆ W :=
      hζi ▸ ((convex_ball c ρ).segment_subset hc' (mem_ball_self hρ)).trans hρW
    have hR := hP.reroute_lower hι (i := i) ⟨_, hζd, subset_univ _⟩
      (hζl.trans hend.1.symm) (hζr.trans hend.2.symm) (hζW.trans sdiff_subset) fun m hm => by
        refine disjoint_left.2 fun p hp hpm => (hζW hp).2 ?_
        obtain ⟨z, hz, rfl⟩ := hpm
        exact mem_iUnion₂.2 ⟨m, hm, z, hz, (hfix m hm _ (mem_image_of_mem _ hz)).symm⟩
    refine ⟨_, _, hR, ?_⟩
    have hnew : ∀ m ≠ i, (update (fun m => Θ 1 ∘ α m) i ζ m) '' axisSeg = α m '' axisSeg ∧
        update (fun m => Θ 1 ∘ α m) i ζ m (-1) = α m (-1) ∧
        update (fun m => Θ 1 ∘ α m) i ζ m 1 = α m 1 := fun m hm => by
      simp only [update_of_ne hm, comp_apply]
      exact ⟨(image_congr fun z hz => hfix m hm _ (mem_image_of_mem _ hz)),
        hfix m hm _ (mem_image_of_mem _ mem_axisSeg_ends.1),
        hfix m hm _ (mem_image_of_mem _ mem_axisSeg_ends.2)⟩
    have hFx : ∀ m ∈ S, (α m 1).re ∈ Fx ∧ (α m (-1)).re ∈ Fx := fun m hm =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (fun m => (α m 1).re) hm),
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun m => (α m (-1)).re) hm)⟩
    have hy : ∀ m ∈ S, (α m 1).im ≠ c.im := fun m hm e =>
      hcy (e ▸ Finset.mem_image_of_mem (fun m => (α m 1).im) hm)
    refine ⟨fun m hm => ?_, fun m hm m' hm' => ?_⟩
    · rcases Finset.mem_insert.1 hm with rfl | hmS
      · simp only [update_self, hζl, hζr, hζi, and_self]
      · have hmi : m ≠ i := fun e => hi (e ▸ hmS)
        obtain ⟨e1, e2, e3⟩ := hnew m hmi
        rw [e1, e2, e3]
        exact h1 m hmS
    · rcases Finset.mem_insert.1 hm with rfl | hmS <;>
        rcases Finset.mem_insert.1 hm' with rfl | hmS'
      · simp only [update_self, hζl, hζr, implies_true, true_and]
        exact hx.1.ne
      · obtain ⟨-, e2, e3⟩ := hnew m' fun e => hi (e ▸ hmS')
        rw [e2, e3]
        simp only [update_self, hζl, hζr]
        exact ⟨fun e => absurd e.symm (hy m' hmS'), fun e => absurd (e ▸ (hFx m' hmS').1) hcx,
          fun e => absurd (e ▸ (hFx m' hmS').2) hxF, fun e => hcx (e ▸ (hFx m' hmS').2)⟩
      · obtain ⟨-, e2, e3⟩ := hnew m fun e => hi (e ▸ hmS)
        rw [e2, e3]
        simp only [update_self, hζl, hζr]
        exact ⟨fun e => absurd e (hy m hmS), fun e => absurd (e ▸ (hFx m hmS).1) hcx,
          fun e => absurd (e ▸ (hFx m hmS).2) hxF, fun e => hxF (e ▸ (hFx m hmS).1)⟩
      · obtain ⟨-, e2, e3⟩ := hnew m fun e => hi (e ▸ hmS)
        obtain ⟨-, e2', e3'⟩ := hnew m' fun e => hi (e ▸ hmS')
        rw [e2, e3, e2', e3']
        exact h2 m hmS m' hmS'

end FloerAnalysis.Link

end
