/-
Framed links of disks that are moved by a smooth family of maps of the ball.
-/
import Canon.Lemmas.ComplementaryLemmas.StringLink.RotatedLink
import Canon.Lemmas.ComplementaryLemmas.StringLink.SmoothFamily

/-!
# Moved links of disks

* `ComplementaryLemmas.StringLink.IsMove`: the maps that move a subset of the unit ball inside the ball.
* `ComplementaryLemmas.StringLink.move`: the framed link of disks that is moved by such a map.
* `ComplementaryLemmas.StringLink.IsImageUnder`: a framed link of disks is the image of another one.
* `ComplementaryLemmas.StringLink.joined_of_family`: a smooth family of such maps gives a path of framed
  links of disks.
-/

open Metric Set ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {d : ℕ}

/-- The derivative of a map that keeps the unit sphere near `y` maps the tangent vectors of the
sphere at `y` to tangent vectors. -/
theorem inner_fderiv_eq_zero {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y u : EuclideanSpace ℝ (Fin d)} (hG : DifferentiableAt ℝ G y) (hy : ‖y‖ = 1)
    (hs : ∀ᶠ z in 𝓝 y, ‖z‖ = 1 → ‖G z‖ = 1) (hu : inner ℝ y u = 0) :
    inner ℝ (G y) (fderiv ℝ G y u) = 0 := by
  set n : ℝ → ℝ := fun s => (√(1 + s ^ 2 * ‖u‖ ^ 2))⁻¹
  have hpos (s : ℝ) : 0 < 1 + s ^ 2 * ‖u‖ ^ 2 := by positivity
  have hn0 : n 0 = 1 := by simp [n]
  have hn : HasDerivAt n 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖u‖ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖u‖ ^ 2)).const_add 1
    refine HasDerivAt.congr_deriv ((h1.sqrt (hpos 0).ne').inv (Real.sqrt_pos.2 (hpos 0)).ne') ?_
    simp
  -- a curve on the sphere with the velocity `u` at `y`
  have hc : HasDerivAt (fun s : ℝ => n s • (y + s • u)) u 0 := by
    refine HasDerivAt.congr_deriv
      (hn.smul (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y)) ?_
    simp [hn0]
  have hc0 : n 0 • (y + (0 : ℝ) • u) = y := by simp [hn0]
  have hc1 (s : ℝ) : ‖n s • (y + s • u)‖ = 1 := by
    have h : ‖y + s • u‖ = √(1 + s ^ 2 * ‖u‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (y + s • u)), norm_add_sq_real, inner_smul_right, hu,
        norm_smul, hy, mul_pow, Real.norm_eq_abs, sq_abs]
      ring_nf
    rw [norm_smul, h, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos s)).ne']
  have hG' : HasFDerivAt G (fderiv ℝ G y) (n 0 • (y + (0 : ℝ) • u)) := by
    rw [hc0]
    exact hG.hasFDerivAt
  have h1 := (hG'.comp_hasDerivAt 0 hc).norm_sq
  have h2 : (fun s : ℝ => ‖(G ∘ fun s : ℝ => n s • (y + s • u)) s‖ ^ 2) =ᶠ[𝓝 0] fun _ => 1 := by
    have h3 := hc.continuousAt.tendsto
    rw [hc0] at h3
    filter_upwards [h3.eventually hs] with s hs'
    rw [Function.comp_apply, hs' (hc1 s), one_pow]
  have h4 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h2)
  rw [Function.comp_apply, hc0] at h4
  linarith

/-- An invertible derivative of a map that keeps the unit sphere near `y` maps the vectors that are
not tangent to the sphere at `y` to vectors that are not tangent. -/
theorem inner_fderiv_ne_zero {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y w : EuclideanSpace ℝ (Fin d)} (hb : Function.Bijective (fderiv ℝ G y))
    (hG : DifferentiableAt ℝ G y) (hy : ‖y‖ = 1) (hs : ∀ᶠ z in 𝓝 y, ‖z‖ = 1 → ‖G z‖ = 1)
    (hw : inner ℝ y w ≠ 0) : inner ℝ (G y) (fderiv ℝ G y w) ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := hb.2 (G y)
  have h1 := inner_fderiv_eq_zero hG hy hs (u := v - (inner ℝ y v / inner ℝ y w) • w) (by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hw, sub_self])
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h, hv, real_inner_self_eq_norm_sq,
    hs.self_of_nhds hy] at h1
  norm_num at h1

/-- The map `G` moves the set `K` inside the unit ball: near `K` it is smooth with invertible
derivatives, on `K` it is injective, and it keeps the open ball and the sphere. -/
structure IsMove (K : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The map is smooth near the set. -/
  contDiffAt : ∀ y ∈ K, ContDiffAt ℝ ∞ G y
  /-- The derivatives are invertible. -/
  bijective : ∀ y ∈ K, Function.Bijective (fderiv ℝ G y)
  /-- The map is injective on the set. -/
  injOn : InjOn G K
  /-- The points of the open ball stay there. -/
  norm_lt : ∀ y ∈ K, ‖y‖ < 1 → ‖G y‖ < 1
  /-- Near the set the points of the sphere stay there. -/
  norm_eq : ∀ y ∈ K, ‖y‖ = 1 → ∀ᶠ z in 𝓝 y, ‖z‖ = 1 → ‖G z‖ = 1

variable {p : ℕ} {s : Set (EuclideanSpace ℝ (Fin p))}
  {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A moved map and its extension by zero. -/
theorem extend_comp (f : s → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ s) : Function.extend Subtype.val (fun x => G (f x)) 0 x =
      G (Function.extend Subtype.val f 0 x) := by
  obtain ⟨x, rfl⟩ : ∃ y : s, (y : EuclideanSpace ℝ (Fin p)) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]

/-- The derivative of a moved map. -/
theorem fderivWithin_extend_comp (hs : UniqueDiffOn ℝ s) {f : s → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffOn ℝ ∞ (Function.extend Subtype.val f 0) s) (x : s)
    (hG : DifferentiableAt ℝ G (f x)) :
    fderivWithin ℝ (Function.extend Subtype.val (fun x => G (f x)) 0) s x =
      (fderiv ℝ G (f x)).comp (fderivWithin ℝ (Function.extend Subtype.val f 0) s x) := by
  have hfx : Function.extend Subtype.val f 0 (x : EuclideanSpace ℝ (Fin p)) = f x :=
    Subtype.val_injective.extend_apply _ _ _
  rw [fderivWithin_congr (fun y hy => extend_comp f hy) (extend_comp f x.2)]
  have h1 : HasFDerivAt G (fderiv ℝ G (f x)) (Function.extend Subtype.val f 0 (x : _)) := by
    rw [hfx]
    exact hG.hasFDerivAt
  exact (h1.comp_hasFDerivWithinAt (x : EuclideanSpace ℝ (Fin p))
    ((hf.differentiableOn (by simp)) x x.2).hasFDerivWithinAt).fderivWithin (hs x x.2)

/-- The extension by zero of a map, at a point of the set. -/
theorem extend_val {F : Type*} [Zero F] (f : s → F) (x : s) :
    Function.extend Subtype.val f 0 (x : EuclideanSpace ℝ (Fin p)) = f x :=
  Subtype.val_injective.extend_apply _ _ _

/-- A smaller set is moved by the same map. -/
theorem IsMove.mono {K K' : Set (EuclideanSpace ℝ (Fin d))} (h : IsMove K G) (hK : K' ⊆ K) :
    IsMove K' G where
  contDiffAt y hy := h.contDiffAt y (hK hy)
  bijective y hy := h.bijective y (hK hy)
  injOn := h.injOn.mono hK
  norm_lt y hy := h.norm_lt y (hK hy)
  norm_eq y hy := h.norm_eq y (hK hy)

/-- A moved framed embedding. -/
def moveEmbedding (hs : UniqueDiffOn ℝ s) (F : FramedEmbedding s d)
    (hG : IsMove (range F.toFun) G) : FramedEmbedding s d where
  toFun x := G (F.toFun x)
  frame x := (fderiv ℝ G (F.toFun x)).comp (F.frame x)
  contDiffOn_toFun x hx := by
    have h := hG.contDiffAt (F.toFun ⟨x, hx⟩) ⟨_, rfl⟩
    rw [← extend_val F.toFun ⟨x, hx⟩] at h
    exact (h.comp_contDiffWithinAt x (F.contDiffOn_toFun x hx)).congr
      (fun y hy => extend_comp F.toFun hy) (extend_comp F.toFun hx)
  contDiffOn_frame x hx := by
    have h := (hG.contDiffAt (F.toFun ⟨x, hx⟩) ⟨_, rfl⟩).fderiv_right (m := ∞) (by simp)
    rw [← extend_val F.toFun ⟨x, hx⟩] at h
    have h1 (y : _) (hy : y ∈ s) : Function.extend Subtype.val
        (fun x => (fderiv ℝ G (F.toFun x)).comp (F.frame x)) 0 y =
          (fderiv ℝ G (Function.extend Subtype.val F.toFun 0 y)).comp
            (Function.extend Subtype.val F.frame 0 y) := by
      rw [extend_val _ ⟨y, hy⟩, extend_val F.toFun ⟨y, hy⟩, extend_val F.frame ⟨y, hy⟩]
    exact ((h.comp_contDiffWithinAt x (F.contDiffOn_toFun x hx)).clm_comp
      (F.contDiffOn_frame x hx)).congr h1 (h1 x hx)
  injective x y h := F.injective (hG.injOn ⟨x, rfl⟩ ⟨y, rfl⟩ h)
  bijective x := by
    rw [fderivWithin_extend_comp hs F.contDiffOn_toFun x
      ((hG.contDiffAt (F.toFun x) ⟨_, rfl⟩).differentiableAt (by simp))]
    have h : ((fderiv ℝ G (F.toFun x)).comp (fderivWithin ℝ
        (Function.extend Subtype.val F.toFun 0) s x)).coprod
          ((fderiv ℝ G (F.toFun x)).comp (F.frame x)) = (fderiv ℝ G (F.toFun x)).comp
            ((fderivWithin ℝ (Function.extend Subtype.val F.toFun 0) s x).coprod (F.frame x)) := by
      ext v <;> simp
    rw [h]
    exact (hG.bijective (F.toFun x) ⟨_, rfl⟩).comp (F.bijective x)

/-- A moved neat map of a disk is neat. -/
theorem isNeat_comp {f : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 → EuclideanSpace ℝ (Fin d)}
    (hs : ContDiffOn ℝ ∞ (Function.extend Subtype.val f 0) (closedBall 0 1)) (hf : IsNeat f)
    (hG : IsMove (range f) G) : IsNeat fun x => G (f x) := by
  intro x
  have h := hf x
  have h1 : ‖f x‖ = 1 → ‖G (f x)‖ = 1 := fun h1 => (hG.norm_eq _ ⟨x, rfl⟩ h1).self_of_nhds h1
  have h2 : ‖G (f x)‖ = 1 ↔ ‖f x‖ = 1 := ⟨fun h2 => by
    by_contra h3
    exact (hG.norm_lt _ ⟨x, rfl⟩ (lt_of_le_of_ne h.1 h3)).ne h2, h1⟩
  have h3 : ‖G (f x)‖ ≤ 1 := by
    rcases h.1.lt_or_eq with h4 | h4
    exacts [(hG.norm_lt _ ⟨x, rfl⟩ h4).le, (h1 h4).le]
  refine ⟨h3, h2.trans h.2.1, fun hx => ?_⟩
  obtain ⟨v, hv⟩ := h.2.2 hx
  have hd := (hG.contDiffAt _ ⟨x, rfl⟩).differentiableAt (by simp)
  refine ⟨v, ?_⟩
  rw [fderivWithin_extend_comp (uniqueDiffOn_disk p) hs x hd]
  exact inner_fderiv_ne_zero (hG.bijective _ ⟨x, rfl⟩) hd (h.2.1.2 hx)
    (hG.norm_eq _ ⟨x, rfl⟩ (h.2.1.2 hx)) hv

variable {ι : Type*} {p : ι → ℕ}

/-- The points of a link. -/
def image (L : FramedDiskLink p d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i, range (L.comp i).toFun

/-- The moved link. -/
def move (L : FramedDiskLink p d) (hG : IsMove (image L) G) : FramedDiskLink p d where
  comp i := moveEmbedding (uniqueDiffOn_disk (p i)) (L.comp i)
    (hG.mono (subset_iUnion (fun i => range (L.comp i).toFun) i))
  isNeat i := isNeat_comp (L.comp i).contDiffOn_toFun (L.isNeat i)
    (hG.mono (subset_iUnion (fun i => range (L.comp i).toFun) i))
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.1 (L.disjoint hij) ⟨x, rfl⟩
      ⟨y, hG.injOn (mem_iUnion.2 ⟨j, y, rfl⟩) (mem_iUnion.2 ⟨i, x, rfl⟩) hy⟩

omit p in
/-- Maps that agree on the set have the same jets. -/
theorem smoothJetsOn_congr {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set V} {g g' : V → F} (h : EqOn g g' s) :
    smoothJetsOn s g = smoothJetsOn s g' :=
  funext fun k => congrArg UniformFun.ofFun (funext fun x =>
    iteratedFDerivWithin_congr h x.2 k)

/-- The link `L'` is the image of the link `L` under the map `G`, with the image of the frame. -/
def IsImageUnder (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L L' : FramedDiskLink p d) : Prop :=
  (∀ i x, (L'.comp i).toFun x = G ((L.comp i).toFun x)) ∧
    ∀ i x, (L'.comp i).frame x = (fderiv ℝ G ((L.comp i).toFun x)).comp ((L.comp i).frame x)

omit p in
/-- The derivatives of the members of a smooth family are smooth in the parameter and the point
together. -/
theorem contDiffAt_fderiv_family
    {G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (h : ContDiffAt ℝ ∞ (Function.uncurry G) (t, y)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (G q.1) q.2) (t, y) := by
  refine ContDiffAt.fderiv (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) => G q.1) (g := Prod.snd)
    (n := ∞) ?_ contDiffAt_snd (by simp)
  exact ContDiffAt.comp ((t, y), y) h (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt

omit p in
/-- Framed embeddings of a compact set that are moved by a smooth family of maps depend continuously
on the parameter. -/
theorem continuous_moveEmbedding {p : ℕ} {s : Set (EuclideanSpace ℝ (Fin p))} (hc : IsCompact s)
    (hu : UniqueDiffOn ℝ s) (F : FramedEmbedding s d)
    {G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry G) (t, F.toFun x))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsMove (range F.toFun) (G t)) :
    Continuous fun t : unitInterval => moveEmbedding hu F (h t t.2) := by
  have hsnd : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ s) s := fun _ hz => hz.2
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin p)) =>
        G t (Function.extend Subtype.val F.toFun 0 x)) (Icc 0 1 ×ˢ s) := fun z hz => by
      have h2 := hs z.1 hz.1 ⟨z.2, hz.2⟩
      rw [← extend_val F.toFun ⟨z.2, hz.2⟩] at h2
      exact h2.comp_contDiffWithinAt z (contDiffWithinAt_fst.prodMk
        ((F.contDiffOn_toFun z.2 hz.2).comp z contDiffWithinAt_snd hsnd))
    refine (continuous_smoothJetsOn_family hc hu h1).congr fun t => ?_
    exact smoothJetsOn_congr fun x hx => (extend_comp F.toFun hx).symm
  · have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin p)) =>
        (fderiv ℝ (G t) (Function.extend Subtype.val F.toFun 0 x)).comp
          (Function.extend Subtype.val F.frame 0 x)) (Icc 0 1 ×ˢ s) := fun z hz => by
      have h2 := contDiffAt_fderiv_family (hs z.1 hz.1 ⟨z.2, hz.2⟩)
      rw [← extend_val F.toFun ⟨z.2, hz.2⟩] at h2
      exact (h2.comp_contDiffWithinAt z (contDiffWithinAt_fst.prodMk
        ((F.contDiffOn_toFun z.2 hz.2).comp z contDiffWithinAt_snd hsnd))).clm_comp
          ((F.contDiffOn_frame z.2 hz.2).comp z contDiffWithinAt_snd hsnd)
    refine (continuous_smoothJetsOn_family hc hu h1).congr fun t => ?_
    refine smoothJetsOn_congr fun x hx => ?_
    change _ = Function.extend Subtype.val
      (fun x => (fderiv ℝ (G t) (F.toFun x)).comp (F.frame x)) 0 x
    rw [extend_val F.toFun ⟨x, hx⟩, extend_val F.frame ⟨x, hx⟩, extend_val _ ⟨x, hx⟩]

/-- **Links moved by a smooth family** are joined by a path. -/
theorem joined_of_family {L L₀ L₁ : FramedDiskLink p d}
    {G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ image L, ContDiffAt ℝ ∞ (Function.uncurry G) (t, y))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsMove (image L) (G t)) (h0 : IsImageUnder (G 0) L L₀)
    (h1 : IsImageUnder (G 1) L L₁) : Joined L₀ L₁ := by
  refine ⟨⟨⟨fun t => move L (h t t.2), ?_⟩, ?_, ?_⟩⟩
  · refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    exact continuous_moveEmbedding (isCompact_closedBall _ _) (uniqueDiffOn_disk (p i)) (L.comp i)
      (fun t ht x => hs t ht _ (mem_iUnion.2 ⟨i, x, rfl⟩))
      fun t ht => (h t ht).mono (subset_iUnion (fun i => range (L.comp i).toFun) i)
  · exact link_ext (fun i x => h0.1 i x) fun i x => h0.2 i x
  · exact link_ext (fun i x => h1.1 i x) fun i x => h1.2 i x

end ComplementaryLemmas.StringLink
