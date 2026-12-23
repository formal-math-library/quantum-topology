/-
The circles obtained by surgery along a shifted returning arc.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.CappedDisc
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ShiftedArc
import Canon.Lemmas.Sutured.Slides.CapLevel

/-!
# Surgery candidates

The surgery of a parallel of a circle and of a killed curve along a returning arc gives, with
either half of the parallel, a circle off the capped system that bounds a disc in the capped
surface.  Away from two small corners its rim is the arc and the half.  Next to the arc and next
to the parallel the rims are straight lines of plane charts.

## Main definitions

* `Sutured.Slides.Capping.bandPoint`: the coordinate of a side of a band in the model.
* `Sutured.Slides.Capping.corners`, `Sutured.Slides.Capping.cornerDiscs`: the corners.

## Main results

* `Sutured.Slides.Capping.ShiftedArc.exists_candidate`: the circle and its disc.
* `Sutured.Slides.Capping.ShiftedArc.exists_arcChart`,
  `Sutured.Slides.Capping.ShiftedArc.exists_parallelChart`: the charts.
-/

open Set Filter Topology Function Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)

/-- The point of the model at turn `z.re` and height `z.im` on the side `p`. -/
def bandPoint (p : Fin n × Bool) (z : ℂ) : F :=
  d (C.band p.1 (z.re, bif p.2 then z.im else -z.im))

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Above height zero the point is off the circles and becomes the level coordinate. -/
theorem incl_symm_bandPoint (p : Fin n × Bool) {z : ℂ} (hz : 0 < z.im) :
    d.symm (C.bandPoint d p z) ∉ ⋃ i, range (γ i) ∧
      C.incl (d.symm (C.bandPoint d p z)) = C.level p z := by
  obtain ⟨i, b⟩ := p
  rw [show d.symm (C.bandPoint d (i, b) z) = C.band i (z.re, bif b then z.im else -z.im) from
    d.symm_apply_apply _]
  exact ⟨C.band_notMem i (by cases b <;> simp [hz.ne']), (C.level_eq_incl i b hz).symm⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The coordinate is continuous. -/
theorem continuous_bandPoint (p : Fin n × Bool) : Continuous (C.bandPoint d p) := by
  refine d.contMDiff.continuous.comp ((C.contMDiff_band p.1).continuous.comp ?_)
  obtain ⟨i, b⟩ := p
  cases b <;> simp only [cond_false, cond_true] <;> fun_prop

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The coordinate is open. -/
theorem isOpenMap_bandPoint (p : Fin n × Bool) : IsOpenMap (C.bandPoint d p) := by
  obtain ⟨i, b⟩ := p
  have hT : IsOpenMap fun z : ℂ => (z.re, bif b then z.im else -z.im) := by
    cases b
    · exact (Complex.equivRealProdCLM.toHomeomorph.trans
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))).isOpenMap
    · exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  exact d.toHomeomorph.isOpenMap.comp ((C.isOpenMap_band i).comp hT)

namespace ShiftedArc

variable {C d} {ι : Type*} {g : ι → SimpleClosedCurve (𝓡 2) F} {b : SimpleClosedCurve (𝓡 2) F}
  {G : Type} [Group G] {ψ : C.Surface → C.Surface → G} (A : C.ShiftedArc d g b ψ)

/-- The point at turn `t` of the parallel in the coordinates of the band. -/
def parallelPoint (t : ℝ) : ℂ := ⟨t, A.height⟩

/-- The parallel of the arc. -/
def parallel : SimpleClosedCurve (𝓡 2) F :=
  C.shifted d A.index A.side A.height

/-- The corners of radius `r` about the points of turn `u₀`, `u₁` of the parallel. -/
def corners (u₀ u₁ r : ℝ) : Set F :=
  C.bandPoint d (A.index, A.side) ''
    (Metric.ball (A.parallelPoint u₀) r ∪ Metric.ball (A.parallelPoint u₁) r)

/-- The corners in the capped surface. -/
def cornerDiscs (u₀ u₁ r : ℝ) : Set C.Surface :=
  C.level (A.index, A.side) ''
    (Metric.ball (A.parallelPoint u₀) r ∪ Metric.ball (A.parallelPoint u₁) r)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Points near the parallel have positive height below twice that of the parallel. -/
theorem im_mem {r u : ℝ} (hr : r ≤ A.height) {z : ℂ} (hz : z ∈ Metric.ball (A.parallelPoint u) r) :
    0 < z.im ∧ z.im < 2 * A.height := by
  have h := (Complex.abs_im_le_norm (z - A.parallelPoint u)).trans_lt (mem_ball_iff_norm.1 hz)
  simp only [parallelPoint, Complex.sub_im, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point off the circles is in the corners iff its image is in the corner discs. -/
theorem incl_mem_cornerDiscs_iff {u₀ u₁ r : ℝ} (hr : r ≤ A.height) {x : X}
    (hx : x ∉ ⋃ i, range (γ i)) : C.incl x ∈ A.cornerDiscs u₀ u₁ r ↔ d x ∈ A.corners u₀ u₁ r := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hz0 : 0 < z.im := hz.elim (fun h => (A.im_mem hr h).1) fun h => (A.im_mem hr h).1
    obtain ⟨h₁, h₂⟩ := C.incl_symm_bandPoint d (A.index, A.side) hz0
    exact ⟨z, hz, (d.apply_symm_apply _).symm.trans
      (congrArg d (C.injOn_incl h₁ hx (h₂.trans he)))⟩
  · rintro ⟨z, hz, he⟩
    have hz0 : 0 < z.im := hz.elim (fun h => (A.im_mem hr h).1) fun h => (A.im_mem hr h).1
    obtain ⟨-, h₂⟩ := C.incl_symm_bandPoint d (A.index, A.side) hz0
    refine ⟨z, hz, h₂.symm.trans ?_⟩
    rw [he, d.symm_apply_apply]

/-- The arc in the capped surface. -/
def arcImage : Set C.Surface :=
  (fun t => C.incl (d.symm (b t))) '' Ioo A.left A.right

/-- The piece between the turns `x₀` and `x₁` of the parallel in the capped surface. -/
def levelImage (x₀ x₁ : ℝ) : Set C.Surface :=
  (fun t => C.level (A.index, A.side) (A.parallelPoint t)) '' Ioo x₀ x₁

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Points of the arc are off the circles. -/
theorem symm_notMem {t : ℝ} (ht : t ∈ Icc A.left A.right) :
    d.symm (b t) ∉ ⋃ i, range (γ i) := fun h => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  refine A.notMem t ht l ?_
  rw [core, C.range_parallel_zero d l]
  exact ⟨_, hl, d.apply_symm_apply _⟩

/-- **Candidates.** A surgery of the parallel and the curve along the arc, read in the surface,
is a circle off the system that bounds a disc of the capped surface, whose rim is the arc and the
piece of the parallel away from the corners. -/
theorem exists_candidate (hdetect : ∀ H : C(Circle, C.Surface),
      (∃ ν : ℝ → G, IsLocalCocycle.Follows ψ (fun t => H (Circle.exp (2 * Real.pi * t))) ν ∧
        Periodic ν 1) → H.Nullhomotopic)
    {u₀ u₁ r x₀ x₁ : ℝ} (hr : r ≤ A.height) {z : SimpleClosedCurve (𝓡 2) F}
    (hz : z.range \ A.corners u₀ u₁ r =
      (A.parallel.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo A.left A.right) \ A.corners u₀ u₁ r) :
    ∃ (c : Circle → X) (D : ℂ → C.Surface),
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ d '' range c = z.range ∧
      range c ⊆ (⋃ i, range (γ i))ᶜ ∧ IsDiscMap D ∧
      D '' Metric.sphere 0 1 = range (C.incl ∘ c) ∧
      (D '' Metric.sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
        (A.arcImage ∪ A.levelImage x₀ x₁) \ A.cornerDiscs u₀ u₁ r := by
  obtain ⟨c, hc, hcr⟩ := exists_circle_of_curve d z
  have hlev : ∀ t, d.symm (A.parallel t) ∉ ⋃ i, range (γ i) ∧
      C.incl (d.symm (A.parallel t)) = C.level (A.index, A.side) (A.parallelPoint t) := fun t =>
    C.incl_symm_bandPoint d (A.index, A.side) (z := A.parallelPoint t) A.height_pos
  -- where the points of the circle are
  have hcases : ∀ x ∈ range c, x ∉ ⋃ i, range (γ i) ∧
      C.incl x ∈ (fun t => C.incl (d.symm (b t))) '' Icc A.left A.right ∪
        C.cap (A.index, A.side) '' Metric.closedBall 0 (2 * A.height) := by
    intro x hx
    have hcap : ∀ w : ℂ, 0 < w.im → w.im ≤ 2 * A.height →
        C.level (A.index, A.side) w ∈
          C.cap (A.index, A.side) '' Metric.closedBall 0 (2 * A.height) := fun w h0 h1 =>
      ⟨_, mem_closedBall_zero_iff.2 (by rw [norm_capPolar, abs_of_pos h0]; exact h1), rfl⟩
    by_cases hW : d x ∈ A.corners u₀ u₁ r
    · obtain ⟨w, hw, hwe⟩ := hW
      have hw' : 0 < w.im ∧ w.im < 2 * A.height := hw.elim (A.im_mem hr) (A.im_mem hr)
      obtain ⟨h₁, h₂⟩ := C.incl_symm_bandPoint d (A.index, A.side) hw'.1
      rw [hwe, d.symm_apply_apply] at h₁ h₂
      exact ⟨h₁, Or.inr (h₂ ▸ hcap w hw'.1 hw'.2.le)⟩
    · obtain ⟨⟨t, htI, hte⟩ | ⟨t, htI, hte⟩, -⟩ := hz.subset ⟨hcr ▸ mem_image_of_mem d hx, hW⟩
      · obtain ⟨h₁, h₂⟩ := hlev t
        rw [show A.parallel t = d x from hte, d.symm_apply_apply] at h₁ h₂
        refine ⟨h₁, Or.inr (h₂ ▸ hcap _ A.height_pos ?_)⟩
        show A.height ≤ 2 * A.height
        exact le_mul_of_one_le_left A.height_pos.le one_le_two
      · have h₁ := A.symm_notMem (Ioo_subset_Icc_self htI)
        rw [show b t = d x from hte, d.symm_apply_apply] at h₁
        exact ⟨h₁, Or.inl ⟨t, Ioo_subset_Icc_self htI, by simp only [hte, d.symm_apply_apply]⟩⟩
  have hcd : range c ⊆ (⋃ i, range (γ i))ᶜ := fun x hx => (hcases x hx).1
  let cY : C(Circle, C.Surface) := ⟨C.incl ∘ c, C.contMDiffOn_incl.continuousOn.comp_continuous
    hc.contMDiff.continuous fun w => hcd (mem_range_self w)⟩
  obtain ⟨D, hD, hDr⟩ := C.exists_disc_of_detecting hdetect (c := cY)
    (fun _ _ h => hc.isEmbedding.injective
      (C.injOn_incl (hcd (mem_range_self _)) (hcd (mem_range_self _)) h))
    (A.killed.mono (by
      rintro _ ⟨w, rfl⟩
      exact (hcases _ (mem_range_self w)).2))
  refine ⟨c, D, hc, hcr, hcd, hD, hDr, ?_⟩
  rw [hDr, show range cY = C.incl '' range c from range_comp C.incl c]
  ext y
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hW⟩
    rw [A.incl_mem_cornerDiscs_iff hr (hcd hx)] at hW
    refine ⟨?_, fun h => hW ((A.incl_mem_cornerDiscs_iff hr (hcd hx)).1 h)⟩
    obtain ⟨⟨t, htI, hte⟩ | ⟨t, htI, hte⟩, -⟩ := hz.subset ⟨hcr ▸ mem_image_of_mem d hx, hW⟩
    · refine Or.inr ⟨t, htI, ?_⟩
      show C.level _ _ = _
      rw [← (hlev t).2, show A.parallel t = d x from hte, d.symm_apply_apply]
    · exact Or.inl ⟨t, htI, by simp only [show b t = d x from hte, d.symm_apply_apply]⟩
  · rintro ⟨hy, hW⟩
    have hkey : ∀ x ∉ ⋃ i, range (γ i), C.incl x ∉ A.cornerDiscs u₀ u₁ r →
        d x ∈ A.parallel.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo A.left A.right →
        C.incl x ∈ C.incl '' range c := fun x hx hW hm => by
      rw [A.incl_mem_cornerDiscs_iff hr hx] at hW
      obtain ⟨x', hx', he⟩ := hcr.symm.subset (hz.symm.subset ⟨hm, hW⟩).1
      exact ⟨x', hx', by rw [d.injective he]⟩
    rcases hy with ⟨t, htI, rfl⟩ | ⟨t, htI, rfl⟩
    · exact ⟨hkey _ (A.symm_notMem (Ioo_subset_Icc_self htI)) hW
        (Or.inr ⟨t, htI, (d.apply_symm_apply _).symm⟩), hW⟩
    · dsimp only at hW ⊢
      rw [← (hlev t).2] at hW ⊢
      exact ⟨hkey _ (hlev t).1 hW (Or.inl ⟨t, htI, (d.apply_symm_apply _).symm⟩), hW⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- Next to the arc, off a closed set `S` of the model, a plane chart of the capped surface in
which the arc is the straight line. -/
theorem exists_arcChart {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) (hfb : hf.parallel 0 = b)
    {S : Set F} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Ioo A.left A.right) (htS : b t ∉ S) :
    ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = C.incl (d.symm (b t)) ∧
      (∀ q, ∃ x ∉ ⋃ i, range (γ i), h q = C.incl x ∧ d x ∉ S) ∧
      range h ∩ A.arcImage = h '' {q | q.2 = 0} := by
  have hb0 : ∀ u, f (u, 0) = b u := fun u => by rw [← hfb]; rfl
  have hfo : IsOpenMap f := Manifold.isOpenMap_of_bijective_mfderiv
    (hf.contMDiff.of_le (by simp)) hf.bijective_mfderiv
  set γc : Set F := d '' ⋃ i, range (γ i)
  have hγc : IsClosed γc := (d.toHomeomorph.isClosedMap _ C.isClosed_circles)
  set rest : Set F := b.toFun '' Icc A.right (A.left + 1)
  have hrest : IsClosed rest := (isCompact_Icc.image b.contMDiff_toFun.continuous).isClosed
  set O : Set (ℝ × ℝ) := f ⁻¹' (γc ∪ rest ∪ S)ᶜ ∩ (Ioo (t - 1 / 3) (t + 1 / 3) ×ˢ univ)
  have hO : IsOpen O :=
    (((hγc.union hrest).union hS).isOpen_compl.preimage hf.contMDiff.continuous).inter
      (isOpen_Ioo.prod isOpen_univ)
  have hoff : ∀ q ∈ O, d.symm (f q) ∉ ⋃ i, range (γ i) := fun q hq h =>
    hq.1 (Or.inl (Or.inl ⟨_, h, d.apply_symm_apply _⟩))
  have htb : b t ∉ γc := fun ⟨x, hx, he⟩ =>
    A.symm_notMem (Ioo_subset_Icc_self ht) (by rwa [← he, d.symm_apply_apply])
  have htrest : b t ∉ rest := fun ⟨u, hu, he⟩ => by
    obtain ⟨m, hm⟩ := b.injective_mod t u he.symm
    have h1 : (0 : ℝ) < m := by linarith [ht.2, hu.1]
    have h2 : (m : ℝ) < 1 := by linarith [ht.1, hu.2]
    norm_cast at h1 h2
    omega
  have hq₀ : ((t : ℝ), (0 : ℝ)) ∈ O := ⟨by
    show f (t, 0) ∉ γc ∪ rest ∪ S
    rw [hb0]
    rintro ((h | h) | h)
    exacts [htb h, htrest h, htS h], ⟨by constructor <;> linarith, trivial⟩⟩
  obtain ⟨h, hh, h0, hsub, hline⟩ := exists_boxChart (χ := fun q => C.incl (d.symm (f q))) hO
    (C.contMDiffOn_incl.continuousOn.comp
      (d.symm.contMDiff.continuous.comp hf.contMDiff.continuous).continuousOn hoff)
    (fun p hp q hq e => by
      obtain ⟨h2, m, hm⟩ := hf.injective_mod p q
        (d.symm.injective (C.injOn_incl (hoff p hp) (hoff q hq) e))
      obtain ⟨⟨hp1, hp2⟩, -⟩ := hp.2
      obtain ⟨⟨hq1, hq2⟩, -⟩ := hq.2
      have h1 : (m : ℝ) < 1 := by linarith
      have h1' : (-1 : ℝ) < m := by linarith
      norm_cast at h1 h1'
      obtain rfl : m = 0 := by omega
      exact Prod.ext (by simpa using hm.symm) h2)
    (fun U hU hUo => by
      rw [show (fun q => C.incl (d.symm (f q))) '' U = C.incl '' (d.symm '' (f '' U)) by
        simp only [image_image]]
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      rw [← C.map_incl_nhds (hoff q (hU hq))]
      exact image_mem_map ((d.symm.toHomeomorph.isOpenMap _ (hfo U hUo)).mem_nhds
        ⟨_, ⟨q, hq, rfl⟩, rfl⟩))
    hq₀ isOpen_univ (mem_univ _)
  refine ⟨h, hh, h0.trans (by rw [hb0]), fun q => ?_, ?_⟩
  · obtain ⟨-, q', hq', he⟩ := hsub (mem_range_self q)
    exact ⟨_, hoff q' hq', he.symm, by
      rw [d.apply_symm_apply]
      exact fun hs => hq'.1 (Or.inr hs)⟩
  · rw [hline]
    ext y
    constructor
    · rintro ⟨hy, u, hu, rfl⟩
      obtain ⟨-, q, hq, he⟩ := hsub hy
      refine ⟨hy, q, ⟨hq, ?_⟩, he⟩
      have he' := d.symm.injective (C.injOn_incl (hoff q hq)
        (A.symm_notMem (Ioo_subset_Icc_self hu)) he)
      rw [← hb0] at he'
      exact (hf.injective_mod _ _ he').1
    · rintro ⟨hy, ⟨w, z⟩, ⟨hq, hz⟩, rfl⟩
      obtain rfl : z = 0 := hz
      refine ⟨hy, ?_⟩
      -- the turn is inside the arc up to whole turns
      have hw : A.left + Int.fract (w - A.left) ∈ Ico A.left (A.left + 1) :=
        ⟨le_add_of_nonneg_right (Int.fract_nonneg (w - A.left)), add_lt_add_of_le_of_lt le_rfl
            (Int.fract_lt_one (w - A.left))⟩
      have hbw : b (A.left + Int.fract (w - A.left)) = b w := by
        rw [show A.left + Int.fract (w - A.left) = w - ⌊w - A.left⌋ by rw [Int.fract]; ring]
        simpa using b.periodic.sub_int_mul_eq (x := w) ⌊w - A.left⌋
      have hnr : ∀ u ∈ Icc A.right (A.left + 1), b u ≠ b w := fun u hu e =>
        hq.1 (Or.inl (Or.inr ⟨u, hu, by rw [hb0]; exact e⟩))
      refine ⟨A.left + Int.fract (w - A.left), ⟨lt_of_le_of_ne hw.1 fun e => ?_, ?_⟩, ?_⟩
      · refine hnr (A.left + 1) ⟨A.lt_add_one.le, le_rfl⟩ ?_
        rw [b.periodic, ← hbw, ← e]
      · by_contra hle
        exact hnr _ ⟨not_lt.1 hle, hw.2.le⟩ hbw
      · simp only [hb0, hbw]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Next to a piece of the parallel, off a closed set `S` of the model, a plane chart of the
capped surface in which the piece is the straight line. -/
theorem exists_parallelChart {x₀ x₁ : ℝ} {S : Set F} (hS : IsClosed S) {t : ℝ}
    (hx' : x₁ ≤ x₀ + 1) (htS : A.parallel t ∉ S)
    (hrest : A.parallel.toFun '' Icc x₁ (x₀ + 1) ⊆ S) :
    ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧
      h (0, 0) = C.level (A.index, A.side) (A.parallelPoint t) ∧
      (∀ q, ∃ x ∉ ⋃ i, range (γ i), h q = C.incl x ∧ d x ∉ S) ∧
      range h ∩ A.levelImage x₀ x₁ = h '' {q | q.2 = 0} := by
  set p : Fin n × Bool := (A.index, A.side)
  set T : ℝ × ℝ → ℂ := fun q => ⟨q.1, q.2⟩
  have hT : Continuous T := Complex.equivRealProdCLM.symm.continuous
  set O : Set (ℝ × ℝ) :=
    T ⁻¹' (C.bandPoint d p ⁻¹' Sᶜ) ∩ (Ioo (t - 1 / 3) (t + 1 / 3) ×ˢ Ioi 0)
  have hO : IsOpen O := ((hS.isOpen_compl.preimage (C.continuous_bandPoint d p)).preimage hT).inter
    (isOpen_Ioo.prod isOpen_Ioi)
  obtain ⟨h, hh, h0, hsub, hline⟩ := exists_boxChart (χ := fun q => C.level p (T q)) hO
    ((C.continuous_level p).comp hT).continuousOn
    (fun q hq q' hq' e => by
      obtain ⟨h2, m, hm⟩ := (C.level_eq_level_iff (p := p) (z := T q) (w := T q')
        (show (0 : ℝ) < q.2 from hq.2.2) (show (0 : ℝ) < q'.2 from hq'.2.2)).1 e
      obtain ⟨⟨hp1, hp2⟩, -⟩ := hq.2
      obtain ⟨⟨hq1, hq2⟩, -⟩ := hq'.2
      simp only [T] at hm h2
      have h1 : (m : ℝ) < 1 := by linarith
      have h1' : (-1 : ℝ) < m := by linarith
      norm_cast at h1 h1'
      obtain rfl : m = 0 := by omega
      exact Prod.ext (by simpa using hm.symm) h2)
    (fun U hU hUo => by
      rw [show (fun q => C.level p (T q)) '' U = C.level p '' (T '' U) by simp only [image_image]]
      refine C.isOpen_image_level p
        (Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap U hUo) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (hU hq).2.2)
    (q₀ := (t, A.height)) ⟨htS, ⟨by constructor <;> linarith, A.height_pos⟩⟩ isOpen_univ
    (mem_univ _)
  refine ⟨h, hh, h0, fun q => ?_, ?_⟩
  · obtain ⟨-, q', hq', he⟩ := hsub (mem_range_self q)
    obtain ⟨h₁, h₂⟩ := C.incl_symm_bandPoint d p (z := T q') hq'.2.2
    exact ⟨_, h₁, he.symm.trans h₂.symm, by rw [d.apply_symm_apply]; exact hq'.1⟩
  · rw [hline]
    ext y
    constructor
    · rintro ⟨hy, u, hu, rfl⟩
      obtain ⟨-, q, hq, he⟩ := hsub hy
      refine ⟨hy, q, ⟨hq, ?_⟩, he⟩
      exact ((C.level_eq_level_iff (p := p) (z := T q) (w := A.parallelPoint u)
        (show (0 : ℝ) < q.2 from hq.2.2) A.height_pos).1 he).1
    · rintro ⟨hy, ⟨w, z⟩, ⟨hq, hz⟩, rfl⟩
      obtain rfl : z = A.height := hz
      refine ⟨hy, x₀ + Int.fract (w - x₀), ?_, ?_⟩
      · have hpar : A.parallel w = A.parallel (x₀ + Int.fract (w - x₀)) := by
          rw [show x₀ + Int.fract (w - x₀) = w - ⌊w - x₀⌋ by rw [Int.fract]; ring]
          simpa using (A.parallel.periodic.sub_int_mul_eq (x := w) ⌊w - x₀⌋).symm
        have hnS : A.parallel w ∉ S := hq.1
        rw [hpar] at hnS
        refine ⟨lt_of_le_of_ne (le_add_of_nonneg_right (Int.fract_nonneg (w - x₀))) fun e => ?_, ?_⟩
        · refine hnS (hrest ⟨x₀ + 1, ⟨hx', le_rfl⟩, ?_⟩)
          rw [A.parallel.periodic, ← e]
        · by_contra hle
          exact hnS (hrest ⟨_, ⟨not_lt.1 hle, add_le_add le_rfl (Int.fract_lt_one (w - x₀)).le⟩,
              rfl⟩)
      · show C.level p _ = _
        refine (C.level_eq_level_iff (p := p) A.height_pos A.height_pos).2 ⟨rfl, ⌊w - x₀⌋, ?_⟩
        show w = x₀ + Int.fract (w - x₀) + ⌊w - x₀⌋
        rw [Int.fract]
        ring

end ShiftedArc

end Sutured.Slides.Capping

end
