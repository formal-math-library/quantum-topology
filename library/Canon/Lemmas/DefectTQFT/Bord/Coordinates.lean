/-
Piecewise linear maps that keep labelled, oriented pieces, tested near a point.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# Maps that keep oriented strata near a point

An isomorphism of labelled complexes is a global map.  Maps that are built from pieces, such as
those along a collar, are tested here near a point: a continuous, piecewise linear map keeps labels
there, and the orientation of every small simplex that it does not flatten.  Spaces other than the
realisation of a complex, like its product with an interval, take part through coordinates.

## Main definitions

* `DefectTQFT.Coordinates L c X`: coordinates of a space with labelled, oriented pieces.
* `DefectTQFT.Coordinates.KeepsAt`: a map that keeps labels and orientations near a point.

## Main results

* `KeepsAt.comp`, `KeepsAt.of_cover`: composites, and maps given on two closed sets.
* `Coordinates.vol_pos_of_keepsAt`: the orientation of all simplices, not only of small ones.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- Coordinates of a space that is cut into labelled pieces.  A point of a piece of index `i` has
at most `i + 1 - c` coordinates different from zero, and the sets of just so many coordinates carry
a sign, the orientation of the piece. -/
structure Coordinates (L : Fin (n + 1) → Type u) (c : ℕ) (X : Type*) [TopologicalSpace X] where
  /-- The coordinates of a point. -/
  val : X → ℕ → ℝ
  isEmbedding : IsEmbedding val
  nonneg : ∀ x v, 0 ≤ val x v
  /-- The coordinates that do not vanish everywhere. -/
  vertices : Finset ℕ
  val_eq_zero : ∀ x, ∀ v ∉ vertices, val x v = 0
  /-- A linear function with value one on the space. -/
  weight : (ℕ → ℝ) →ₗ[ℝ] ℝ
  weight_val : ∀ x, weight (val x) = 1
  /-- The index and label of the piece of a point. -/
  label : X → Option (Σ i, L i)
  card_le : ∀ ⦃x : X⦄ ⦃s : Finset ℕ⦄ ⦃σ : Σ i, L i⦄, label x = some σ →
    (∀ v ∈ s, val x v ≠ 0) → s.card + c ≤ σ.1 + 1
  /-- The orientation of the pieces. -/
  orient : Finset ℕ → ℤˣ

/-- A relation among points passes to their images under a map that is affine on their hull. -/
theorem sum_smul_eq_zero_of_mean {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {k : ℕ} (hk : 0 < k) (x : Fin k → V) (y : Fin k → W)
    (hxy : ∀ w ∈ stdSimplex ℝ (Fin k), ∀ w' ∈ stdSimplex ℝ (Fin k),
      ∑ i, w i • x i = ∑ i, w' i • x i → ∑ i, w i • y i = ∑ i, w' i • y i)
    {a : Fin k → ℝ} (ha1 : ∑ i, a i = 0) (ha : ∑ i, a i • x i = 0) : ∑ i, a i • y i = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let b : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  let t : ℝ := (k : ℝ)⁻¹ / (∑ i, |a i| + 1)
  have hT : 0 < ∑ i, |a i| + 1 := by positivity
  have ht : 0 < t := by positivity
  have hb : b ∈ stdSimplex ℝ (Fin k) := ⟨fun _ => (inv_pos.2 hk').le, by simp [b, hk'.ne']⟩
  have hmem : b + t • a ∈ stdSimplex ℝ (Fin k) := by
    refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hk'.ne', b]⟩
    have h1 : |a i| ≤ ∑ i, |a i| + 1 :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    have h2 : t * |a i| ≤ (k : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq (div_mul_cancel₀ _ hT.ne')
    have h3 := neg_abs_le (a i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
    nlinarith
  have h := hxy _ hmem _ hb (by
    simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ha])
  simpa [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ht.ne'] using h

namespace Coordinates

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {D : Coordinates L c X} {E : Coordinates L c Y} {F : Coordinates L c Z}

/-- The signed volume of the points `p` of the simplex `s`. -/
def vol (D : Coordinates L c X) {k : ℕ} (s : Finset ℕ) (hs : s.card = k) (p : Fin k → X) : ℝ :=
  ((D.orient s : ℤ) : ℝ) * frameDet s hs fun a => D.val (p a)

theorem vol_ne_zero_iff {k : ℕ} {s : Finset ℕ} {hs : s.card = k} {p : Fin k → X} :
    D.vol s hs p ≠ 0 ↔ frameDet s hs (fun a => D.val (p a)) ≠ 0 := by
  simp [vol]

/-- The volume of weighted means. -/
theorem vol_mean {k : ℕ} {s : Finset ℕ} (hs : s.card = k) {p q : Fin k → X}
    {r : Fin k → Fin k → ℝ} (h : ∀ i, D.val (q i) = ∑ j, r i j • D.val (p j)) :
    D.vol s hs q = (Matrix.of r).det * D.vol s hs p := by
  rw [vol, vol, mul_left_comm, frameDet, frameDet, ← Matrix.det_mul]
  congr 2
  ext i j
  simp [Matrix.mul_apply, h]

/-- The hull of the points `p` lies in `U` and in the open simplex `s` of a piece of full dimension,
and `f` is affine on it, with values in the open simplex `t`. -/
def IsFrame (D : Coordinates L c X) (E : Coordinates L c Y) (f : X → Y) (U : Set X) {k : ℕ}
    (s t : Finset ℕ) (p : Fin k → X) : Prop :=
  ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x ∈ U, D.val x = ∑ a, w a • D.val (p a) ∧
    E.val (f x) = ∑ a, w a • E.val (f (p a)) ∧ (∀ v, D.val x v ≠ 0 ↔ v ∈ s) ∧
    (∀ v, E.val (f x) v ≠ 0 ↔ v ∈ t) ∧ ∃ σ, D.label x = some σ ∧ k + c = σ.1 + 1

/-- The map `f` keeps the strata near `x`: it is piecewise linear and keeps labels and the
orientation of the small simplices that it does not flatten. -/
structure KeepsAt (D : Coordinates L c X) (E : Coordinates L c Y) (f : X → Y) (x : X) : Prop where
  continuousAt : ∀ᶠ y in 𝓝 x, ContinuousAt f y
  isPL : PL.IsAffineSelectionAt D.val (E.val ∘ f) x
  label_eq : ∀ᶠ y in 𝓝 x, E.label (f y) = D.label y
  exists_pos : ∃ U ∈ 𝓝 x, ∀ ⦃k : ℕ⦄ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k)
    (p : Fin k → X), 0 < k → D.IsFrame E f U s t p → D.vol s hs p ≠ 0 →
    E.vol t ht (f ∘ p) ≠ 0 → 0 < D.vol s hs p * E.vol t ht (f ∘ p)

/-- Being an affine selection is an open condition. -/
theorem _root_.PL.IsAffineSelectionAt.eventually {X V W : Type*} [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : X → V} {f : X → W} {x : X}
    (h : PL.IsAffineSelectionAt ι f x) : ∀ᶠ y in 𝓝 x, PL.IsAffineSelectionAt ι f y := by
  obtain ⟨u, hu, A, hA⟩ := h
  exact (eventually_mem_nhds_iff.2 hu).mono fun y hy => ⟨u, hy, A, hA⟩

/-- A family of points with affine coordinates is continuous. -/
theorem continuous_of_val_eq {k : ℕ} {p : Fin k → X} {ψ : stdSimplex ℝ (Fin k) → X}
    (h : ∀ w, D.val (ψ w) = ∑ a, w.1 a • D.val (p a)) : Continuous ψ :=
  D.isEmbedding.isInducing.continuous_iff.2 <| by
    rw [show D.val ∘ ψ = fun w => ∑ a, w.1 a • D.val (p a) from funext h]
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).smul continuous_const

/-- Composites keep the strata. -/
theorem KeepsAt.comp {f : X → Y} {g : Y → Z} {x : X} (hg : KeepsAt E F g (f x))
    (hf : KeepsAt D E f x) : KeepsAt D F (g ∘ f) x := by
  have hc := hf.continuousAt.self_of_nhds
  obtain ⟨U₁, hU₁, h₁⟩ := hf.exists_pos
  obtain ⟨U₂, hU₂, h₂⟩ := hg.exists_pos
  refine ⟨?_, hg.isPL.comp hf.isPL hc, ?_, _, hf.continuousAt.and (hf.isPL.eventually.and
    (hf.label_eq.and (Filter.Eventually.and hU₁ (hc.eventually hU₂)))), ?_⟩
  · filter_upwards [hf.continuousAt, hc.eventually hg.continuousAt] with y hy hy'
    exact hy'.comp hy
  · filter_upwards [hf.label_eq, hc.eventually hg.label_eq] with y hy hy'
    exact hy'.trans hy
  intro k s t hs ht p hk hp h0 h0'
  choose φ hU hφ hφg hφs hφt σ hσ hσc using hp
  let ψ : stdSimplex ℝ (Fin k) → X := fun w => φ w.1 w.2
  let a : (Fin k → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => D.val (p i)
  have hψ : Continuous ψ := continuous_of_val_eq (D := D) fun w => hφ w.1 w.2
  obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece hk (fun w => E.val (f (ψ w))) E.vertices
    (fun w => E.val_eq_zero _) (continuous_iff_continuousAt.2 fun w =>
      E.isEmbedding.continuous.continuousAt.comp ((hU w.1 w.2).1.comp hψ.continuousAt)) fun w =>
    PL.IsAffineSelectionAt.comp (f' := ψ) (g := E.val ∘ f) (hU w.1 w.2).2.1
      (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (.of_forall fun w => hφ w.1 w.2)) hψ.continuousAt
  have hq (i) : D.val (ψ (r i)) = ∑ j, (r i).1 j • D.val (p j) := hφ _ _
  have hgq (i) : F.val (g (f (ψ (r i)))) = ∑ j, (r i).1 j • F.val (g (f (p j))) := hφg _ _
  -- the small simplex on which `f` is affine
  have mean (w) (hw : w ∈ stdSimplex ℝ (Fin k)) : ∃ m : stdSimplex ℝ (Fin k),
      D.val (ψ m) = ∑ i, w i • D.val (ψ (r i)) ∧
      E.val (f (ψ m)) = ∑ i, w i • E.val (f (ψ (r i))) ∧
      F.val (g (f (ψ m))) = ∑ i, w i • F.val (g (f (ψ (r i)))) ∧
      ∀ v, E.val (f (ψ m)) v ≠ 0 ↔ v ∈ u := by
    obtain ⟨m, -, hm, hme, hmu⟩ := hr w hw
    have key {V : Type} [AddCommGroup V] [Module ℝ V] (x : Fin k → V) :
        ∑ j, m.1 j • x j = ∑ i, w i • ∑ j, (r i).1 j • x j := by
      simp only [hm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul,
        Finset.smul_sum]
      exact Finset.sum_comm
    refine ⟨m, ?_, hme, ?_, hmu⟩
    · simp only [hq]
      exact (hφ m.1 m.2).trans (key _)
    · simp only [hgq]
      exact (hφg m.1 m.2).trans (key _)
  have hdq := vol_mean hs hq
  have hdg : F.vol t ht (g ∘ f ∘ ψ ∘ r) = _ := vol_mean ht (p := g ∘ f ∘ p) hgq
  have hq0 : D.vol s hs (ψ ∘ r) ≠ 0 := hdq ▸ mul_ne_zero hdet h0
  have hg0 : F.vol t ht (g ∘ f ∘ ψ ∘ r) ≠ 0 := hdg ▸ mul_ne_zero hdet h0'
  have hli : LinearIndependent ℝ fun i => E.val (f (ψ (r i))) := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    refine Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero
      (vol_ne_zero_iff.1 hg0)) b (sum_smul_eq_zero_of_mean hk (fun i => E.val (f (ψ (r i)))) _
        (fun w hw w' hw' h => ?_) ?_ hb)
    · obtain ⟨m, -, h1, h2, -⟩ := mean w hw
      obtain ⟨m', -, h1', h2', -⟩ := mean w' hw'
      refine h2.symm.trans (Eq.trans ?_ h2')
      rw [E.isEmbedding.injective (h1.trans (h.trans h1'.symm))]
    · simpa [E.weight_val] using congrArg E.weight hb
  obtain ⟨m, -, -, -, hmu⟩ := mean _ (single_mem_stdSimplex ℝ ⟨0, hk⟩)
  have hlab (w : stdSimplex ℝ (Fin k)) : E.label (f (ψ w)) = some (σ w.1 w.2) :=
    (hU w.1 w.2).2.2.1.trans (hσ w.1 w.2)
  have husub (i) : ∀ v ∉ u, E.val (f (ψ (r i))) v = 0 := fun v hv => by
    obtain ⟨m, -, hm, -, hmu⟩ := mean _ (single_mem_stdSimplex ℝ i)
    have : E.val (f (ψ m)) = E.val (f (ψ (r i))) := by
      rw [hm]
      simp [Pi.single_apply, ite_smul]
    rw [← this]
    exact not_not.1 fun h => hv ((hmu v).1 h)
  have hu : u.card = k := le_antisymm (by
    have := E.card_le (hlab m) fun v hv => (hmu v).2 hv
    have := hσc m.1 m.2
    omega) (card_le_of_linearIndependent husub hli)
  have hu0 : E.vol u hu (f ∘ ψ ∘ r) ≠ 0 := vol_ne_zero_iff.2 (frameDet_ne_zero hu husub hli)
  have h3 := h₁ s u hs hu (ψ ∘ r) hk (fun w hw => by
    obtain ⟨m, h1, h2, -, hmu⟩ := mean w hw
    exact ⟨ψ m, (hU m.1 m.2).2.2.2.1, h1, h2, hφs m.1 m.2, hmu, σ m.1 m.2, hσ m.1 m.2,
      hσc m.1 m.2⟩) hq0 hu0
  have h4 := h₂ u t hu ht (f ∘ ψ ∘ r) hk (fun w hw => by
    obtain ⟨m, h1, h2, h3, hmu⟩ := mean w hw
    exact ⟨f (ψ m), (hU m.1 m.2).2.2.2.2, h2, h3, hmu, hφt m.1 m.2, σ m.1 m.2, hlab m,
      hσc m.1 m.2⟩) hu0 hg0
  rw [show D.vol s hs (ψ ∘ r) = _ from hdq] at h3
  rw [show F.vol t ht (g ∘ f ∘ ψ ∘ r) = _ from hdg] at h4
  refine pos_of_mul_pos_right (a := ((Matrix.of fun i j => (r i).1 j).det *
    E.vol u hu (f ∘ ψ ∘ r)) ^ 2) (lt_of_lt_of_eq (mul_pos h3 h4) ?_) (sq_nonneg _)
  simp only [Function.comp_assoc]
  ring

/-- The points of a frame belong to their hull. -/
theorem IsFrame.vertex {f : X → Y} {U : Set X} {k : ℕ} {s t : Finset ℕ} {p : Fin k → X}
    (h : D.IsFrame E f U s t p) (a : Fin k) : p a ∈ U ∧ (∀ v, D.val (p a) v ≠ 0 ↔ v ∈ s) ∧
      (∀ v, E.val (f (p a)) v ≠ 0 ↔ v ∈ t) ∧ ∃ σ, D.label (p a) = some σ ∧ k + c = σ.1 + 1 := by
  obtain ⟨x, hxU, hx, -, hx'⟩ := h _ (single_mem_stdSimplex ℝ a)
  obtain rfl : x = p a :=
    D.isEmbedding.injective (hx.trans (by simp [Pi.single_apply, ite_smul]))
  exact ⟨hxU, hx'⟩

theorem IsFrame.mem {f : X → Y} {U : Set X} {k : ℕ} {s t : Finset ℕ} {p : Fin k → X}
    (h : D.IsFrame E f U s t p) (a : Fin k) : p a ∈ U :=
  (h.vertex a).1

theorem IsFrame.congr {f g : X → Y} {U V : Set X} {k : ℕ} {s t : Finset ℕ} {p : Fin k → X}
    (h : D.IsFrame E g U s t p) (hUV : U ⊆ V) (hfg : EqOn g f U) : D.IsFrame E f V s t p :=
  fun w hw => by
    obtain ⟨x, hxU, h1, h2, h3, h4, h5⟩ := h w hw
    refine ⟨x, hUV hxU, h1, ?_, h3, ?_, h5⟩
    · rw [← hfg hxU, h2]
      exact Finset.sum_congr rfl fun a _ => by rw [hfg (h.mem a)]
    · rwa [← hfg hxU]

/-- The property depends on the germ of the map alone. -/
theorem KeepsAt.congr {f g : X → Y} {x : X} (h : KeepsAt D E f x) (hfg : g =ᶠ[𝓝 x] f) :
    KeepsAt D E g x := by
  obtain ⟨U, hU, hpos⟩ := h.exists_pos
  refine ⟨?_, h.isPL.congr_of_eventuallyEq (hfg.mono fun y hy => congrArg E.val hy), ?_,
    U ∩ {y | g y = f y}, inter_mem hU hfg, fun k s t hs ht p hk hp h0 h0' => ?_⟩
  · filter_upwards [h.continuousAt, hfg.eventually_nhds] with y hy hy'
    exact hy.congr (EventuallyEq.symm hy')
  · filter_upwards [h.label_eq, hfg] with y hy hy'
    rw [hy', hy]
  · have he : g ∘ p = f ∘ p := funext fun a => (hp.mem a).2
    rw [he] at h0' ⊢
    exact hpos s t hs ht p hk (hp.congr inter_subset_left fun y hy => hy.2) h0 h0'

/-- A map that keeps the coordinates keeps the strata. -/
theorem keepsAt_of_val_eq {f : X → Y} {x : X}
    (h : ∀ᶠ y in 𝓝 x, E.val (f y) = D.val y ∧ E.label (f y) = D.label y)
    (ho : ∀ ⦃y s σ⦄, (∀ v, D.val y v ≠ 0 ↔ v ∈ s) → D.label y = some σ → s.card + c = σ.1 + 1 →
      E.orient s = D.orient s) : KeepsAt D E f x := by
  refine ⟨?_, PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
    (h.mono fun y hy => hy.1), h.mono fun y hy => hy.2, _, h, fun k s t hs ht p hk hp h0 h0' => ?_⟩
  · filter_upwards [h.eventually_nhds] with y hy
    exact E.isEmbedding.isInducing.continuousAt_iff.2
      (D.isEmbedding.continuous.continuousAt.congr (hy.mono fun z hz => hz.1.symm))
  · obtain ⟨hy, h1, h2, σ, hσ, hc⟩ := hp.vertex ⟨0, hk⟩
    obtain rfl : s = t := Finset.ext fun v => by rw [← h1, ← h2, hy.1]
    have he : E.vol s ht (f ∘ p) = D.vol s hs p := by
      simp only [vol, ho h1 hσ (by omega), Function.comp_apply, fun a => (hp.mem a).1]
    rw [he]
    exact mul_self_pos.2 h0

/-- The inverse of an open embedding that keeps the strata does so if it is piecewise linear. -/
theorem KeepsAt.symm {f : X → Y} {g : Y → X} {x : X} (h : KeepsAt D E f x) (hf : IsOpenEmbedding f)
    (hg : Function.LeftInverse g f) (hPL : PL.IsAffineSelectionAt (E.val ∘ f) D.val x) :
    KeepsAt E D g (f x) := by
  obtain ⟨U, hU, hpos⟩ := h.exists_pos
  have hfg : ∀ᶠ z in 𝓝 (f x), ContinuousAt g z ∧ f (g z) = z := by
    filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    obtain ⟨y, rfl⟩ := hz
    exact ⟨hf.continuousAt_iff.1 (by simpa only [hg.comp_eq_id] using continuousAt_id), by rw [hg]⟩
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [ContinuousAt, hg x] using hfg.self_of_nhds.1
  have hl : ∀ᶠ z in 𝓝 (f x), D.label (g z) = E.label z := by
    filter_upwards [hfg, ht.eventually h.label_eq] with z hz hz'
    rw [← hz', hz.2]
  obtain ⟨u, hu, A, hA⟩ := hPL
  refine ⟨hfg.mono fun z hz => hz.1, ⟨_, hfg.and (ht.eventually hu), A, fun z hz => ?_⟩, hl, _,
    hfg.and (hl.and (ht.eventually hU)), fun k s t hs ht p hk hp h0 h0' => ?_⟩
  · obtain ⟨a, ha, hay⟩ := hA _ hz.2
    exact ⟨a, ha, hay.trans (by rw [Function.comp_apply, hz.1.2])⟩
  have he : f ∘ g ∘ p = p := funext fun a => (hp.mem a).1.2
  have h1 := hpos t s ht hs (g ∘ p) hk (fun w hw => by
    obtain ⟨z, hz, h1, h2, h3, h4, σ, h5, h6⟩ := hp w hw
    refine ⟨g z, hz.2.2, h2, ?_, h4, ?_, σ, hz.2.1.trans h5, h6⟩
    · rw [hz.1.2, h1]
      exact Finset.sum_congr rfl fun a _ => by rw [Function.comp_apply, (hp.mem a).1.2]
    · rwa [hz.1.2]) h0' (he.symm ▸ h0)
  rw [he] at h1
  rwa [mul_comm]

end Coordinates

/-- Every non-empty open set of a simplex contains a small simplex. -/
theorem exists_small_frame {k : ℕ} {O : Set (stdSimplex ℝ (Fin k))} (hO : IsOpen O)
    {y : stdSimplex ℝ (Fin k)} (hy : y ∈ O) :
    ∃ r : Fin k → stdSimplex ℝ (Fin k), (Matrix.of fun i j => (r i).1 j).det ≠ 0 ∧
      ∀ w ∈ stdSimplex ℝ (Fin k), ∃ m ∈ O, m.1 = ∑ i, w i • (r i).1 := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO y hy
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  let pt (w : stdSimplex ℝ (Fin k)) : stdSimplex ℝ (Fin k) :=
    ⟨(1 - δ) • y.1 + δ • w.1, (convex_stdSimplex ℝ _) y.2 w.2 (by linarith) hδ0.le (by ring)⟩
  refine ⟨fun i => pt ⟨_, single_mem_stdSimplex ℝ i⟩, fun h0 => ?_, fun w hw =>
    ⟨pt ⟨w, hw⟩, hball ?_, ?_⟩⟩
  · obtain ⟨a, ha, ha0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hj (j) : (1 - δ) * y.1 j * (∑ i, a i) + δ * a j = 0 := by
      have := congrFun ha0 j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, pt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at this
      linarith
    have hs : ∑ i, a i = 0 := by
      have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hj j
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, y.2.2, mul_one,
        Finset.sum_const_zero] at this
      linarith
    exact ha (funext fun j => by simpa [hs, hδ0.ne'] using hj j)
  · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
      show (pt ⟨w, hw⟩).1 - y.1 = δ • (w - y.1) by simp only [pt]; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ0]
    have h1 : ‖w - y.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      have h2 := mem_Icc_of_mem_stdSimplex hw i
      have h3 := mem_Icc_of_mem_stdSimplex y.2 i
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.sub_apply]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    nlinarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  · simp only [pt, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2, one_smul]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]

namespace Coordinates

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {D : Coordinates L c X} {E : Coordinates L c Y}

/-- On the hull of points, on which `f` is affine, every non-empty open set contains the hull of
points that span as well. -/
theorem exists_small_hull {f : X → Y} {k : ℕ} {p : Fin k → X}
    (h : ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x, D.val x = ∑ a, w a • D.val (p a) ∧
      E.val (f x) = ∑ a, w a • E.val (f (p a)))
    {O : Set X} (hO : IsOpen O) {w₀ : Fin k → ℝ} (hw₀ : w₀ ∈ stdSimplex ℝ (Fin k)) {x₀ : X}
    (hx₀ : D.val x₀ = ∑ a, w₀ a • D.val (p a)) (hx₀O : x₀ ∈ O) :
    ∃ (q : Fin k → X) (r : Fin k → Fin k → ℝ), (Matrix.of r).det ≠ 0 ∧
      (∀ i, D.val (q i) = ∑ j, r i j • D.val (p j)) ∧
      (∀ i, E.val (f (q i)) = ∑ j, r i j • E.val (f (p j))) ∧
      ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x ∈ O, D.val x = ∑ a, w a • D.val (q a) ∧
        E.val (f x) = ∑ a, w a • E.val (f (q a)) ∧
        ∃ m ∈ stdSimplex ℝ (Fin k), D.val x = ∑ a, m a • D.val (p a) := by
  choose φ hφ hφf using h
  let ψ (w : stdSimplex ℝ (Fin k)) : X := φ w.1 w.2
  have hψ : Continuous ψ := continuous_of_val_eq (D := D) fun w => hφ w.1 w.2
  obtain ⟨r, hr, hrO⟩ := exists_small_frame (hO.preimage hψ) (y := ⟨w₀, hw₀⟩) (by
    rwa [mem_preimage, show ψ ⟨w₀, hw₀⟩ = x₀ from
      D.isEmbedding.injective ((hφ w₀ hw₀).trans hx₀.symm)])
  refine ⟨ψ ∘ r, fun i => (r i).1, hr, fun i => hφ _ _, fun i => hφf _ _, fun w hw => ?_⟩
  obtain ⟨m, hmO, hm⟩ := hrO w hw
  have key (x : Fin k → ℕ → ℝ) : ∑ j, m.1 j • x j = ∑ i, w i • ∑ j, (r i).1 j • x j := by
    simp only [hm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul,
      Finset.smul_sum]
    exact Finset.sum_comm
  refine ⟨ψ m, hmO, ?_, ?_, m.1, m.2, hφ _ _⟩
  · rw [show D.val (ψ m) = _ from hφ m.1 m.2, key]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (hφ _ _).symm
  · rw [show E.val (f (ψ m)) = _ from hφf m.1 m.2, key]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (hφf _ _).symm

/-- Orientations may be compared on the small hulls in an open set. -/
theorem IsFrame.vol_pos {f : X → Y} {U O : Set X} {k : ℕ} {s t : Finset ℕ} {p : Fin k → X}
    (h : D.IsFrame E f U s t p) (hO : IsOpen O) {w₀ : Fin k → ℝ} (hw₀ : w₀ ∈ stdSimplex ℝ (Fin k))
    {x₀ : X} (hx₀ : D.val x₀ = ∑ a, w₀ a • D.val (p a)) (hx₀O : x₀ ∈ O) (hs : s.card = k)
    (ht : t.card = k) (h0 : D.vol s hs p ≠ 0) (h0' : E.vol t ht (f ∘ p) ≠ 0)
    (H : ∀ q : Fin k → X, D.IsFrame E f (U ∩ O) s t q → D.vol s hs q ≠ 0 →
      E.vol t ht (f ∘ q) ≠ 0 → 0 < D.vol s hs q * E.vol t ht (f ∘ q)) :
    0 < D.vol s hs p * E.vol t ht (f ∘ p) := by
  obtain ⟨q, r, hr, hq, hfq, hqO⟩ := exists_small_hull (fun w hw =>
    let ⟨x, _, h1, h2, _⟩ := h w hw; ⟨x, h1, h2⟩) hO hw₀ hx₀ hx₀O
  have h1 := vol_mean hs hq
  have h2 := vol_mean ht (p := f ∘ p) (q := f ∘ q) hfq
  have h3 := H q (fun w hw => by
    obtain ⟨x, hxO, hx, hfx, m, hm, hxm⟩ := hqO w hw
    obtain ⟨y, hyU, hy, -, hys, hyt, hyl⟩ := h m hm
    obtain rfl : x = y := D.isEmbedding.injective (hxm.trans hy.symm)
    exact ⟨x, ⟨hyU, hxO⟩, hx, hfx, hys, hyt, hyl⟩) (h1 ▸ mul_ne_zero hr h0)
      (h2 ▸ mul_ne_zero hr h0')
  rw [h1, h2] at h3
  exact pos_of_mul_pos_right (a := (Matrix.of r).det ^ 2) (lt_of_lt_of_eq h3 (by ring))
    (sq_nonneg _)

/-- A map that is on each of two closed sets one that keeps the strata does so. -/
theorem KeepsAt.of_cover {f g₁ g₂ : X → Y} {C₁ C₂ : Set X} {x : X} (h₁ : KeepsAt D E g₁ x)
    (h₂ : KeepsAt D E g₂ x) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hC : C₁ ∪ C₂ = univ)
    (hf₁ : EqOn f g₁ C₁) (hf₂ : EqOn f g₂ C₂) : KeepsAt D E f x := by
  classical
  have hor (y : X) : y ∈ C₁ ∨ y ∈ C₂ := hC.ge (mem_univ y)
  obtain ⟨U₁, hU₁, hpos₁⟩ := h₁.exists_pos
  obtain ⟨U₂, hU₂, hpos₂⟩ := h₂.exists_pos
  obtain ⟨u₁, hu₁, A₁, hA₁⟩ := h₁.isPL
  obtain ⟨u₂, hu₂, A₂, hA₂⟩ := h₂.isPL
  refine ⟨?_, ⟨u₁ ∩ u₂, inter_mem hu₁ hu₂, A₁ ∪ A₂, fun y hy => ?_⟩, ?_, U₁ ∩ U₂,
    inter_mem hU₁ hU₂, fun k s t hs ht p hk hp h0 h0' => ?_⟩
  · have key {g : X → Y} {C : Set X} {y : X} (hCc : IsClosed C) (hg : ContinuousAt g y)
        (hfg : EqOn f g C) : ContinuousWithinAt f C y := by
      by_cases hy : y ∈ C
      · exact hg.continuousWithinAt.congr hfg (hfg hy)
      · exact continuousWithinAt_of_notMem_closure (by rwa [hCc.closure_eq])
    filter_upwards [h₁.continuousAt, h₂.continuousAt] with y hy₁ hy₂
    rw [← continuousWithinAt_univ, ← hC]
    exact (key hC₁ hy₁ hf₁).union (key hC₂ hy₂ hf₂)
  · rcases hor y with h | h
    · obtain ⟨a, ha, hay⟩ := hA₁ y hy.1
      exact ⟨a, Finset.mem_union_left _ ha, (congrArg E.val (hf₁ h)).trans hay⟩
    · obtain ⟨a, ha, hay⟩ := hA₂ y hy.2
      exact ⟨a, Finset.mem_union_right _ ha, (congrArg E.val (hf₂ h)).trans hay⟩
  · filter_upwards [h₁.label_eq, h₂.label_eq] with y hy₁ hy₂
    rcases hor y with h | h
    · rw [hf₁ h, hy₁]
    · rw [hf₂ h, hy₂]
  · by_cases hall : ∀ w ∈ stdSimplex ℝ (Fin k), ∀ x, D.val x = ∑ a, w a • D.val (p a) → x ∈ C₁
    · have hp₁ : D.IsFrame E f (U₁ ∩ C₁) s t p := fun w hw => by
        obtain ⟨x, hxU, h1, h2⟩ := hp w hw
        exact ⟨x, ⟨hxU.1, hall w hw x h1⟩, h1, h2⟩
      have he : f ∘ p = g₁ ∘ p := funext fun a => hf₁ (hp₁.mem a).2
      rw [he] at h0' ⊢
      exact hpos₁ s t hs ht p hk (hp₁.congr inter_subset_left fun y hy => hf₁ hy.2) h0 h0'
    · push Not at hall
      obtain ⟨w₀, hw₀, x₀, hx₀, hx₀C⟩ := hall
      refine hp.vol_pos hC₁.isOpen_compl hw₀ hx₀ hx₀C hs ht h0 h0' fun q hq hq0 hq0' => ?_
      have hq₂ : D.IsFrame E g₂ U₂ s t q := hq.congr (fun y hy => hy.1.2) fun y hy =>
        hf₂ ((hor y).resolve_left hy.2)
      have he : f ∘ q = g₂ ∘ q := funext fun a => hf₂ ((hor _).resolve_left (hq.mem a).2)
      rw [he] at hq0' ⊢
      exact hpos₂ s t hs ht q hk hq₂ hq0 hq0'

/-- A map that keeps the strata near every point keeps the orientation of all simplices that it does
not flatten. -/
theorem vol_pos_of_keepsAt {f : X → Y} (h : ∀ x, KeepsAt D E f x) {k : ℕ} (hk : 0 < k)
    {s t : Finset ℕ} (hs : s.card = k) (ht : t.card = k) {p : Fin k → X}
    (hp : ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x, D.val x = ∑ a, w a • D.val (p a) ∧
      E.val (f x) = ∑ a, w a • E.val (f (p a)))
    (hps : ∀ a, ∀ v ∉ s, D.val (p a) v = 0) (hpt : ∀ a, ∀ v ∉ t, E.val (f (p a)) v = 0)
    (hl : ∀ x, (∀ v, D.val x v ≠ 0 ↔ v ∈ s) → ∃ σ, D.label x = some σ ∧ k + c = σ.1 + 1)
    (h0 : D.vol s hs p ≠ 0) (h0' : E.vol t ht (f ∘ p) ≠ 0) :
    0 < D.vol s hs p * E.vol t ht (f ∘ p) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (h x).continuousAt.self_of_nhds
  have hw₀ : (fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) :=
    ⟨fun _ => (inv_pos.2 hk').le, by simp [hk'.ne']⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := hp _ hw₀
  obtain ⟨U, hU, hpos⟩ := (h x₀).exists_pos
  have hmid {v : ℕ} {z : Fin k → ℕ → ℝ} (hz : ∀ a, 0 ≤ z a v) (hv : ∃ a, z a v ≠ 0) :
      (∑ a, (k : ℝ)⁻¹ • z a) v ≠ 0 := by
    obtain ⟨a, ha⟩ := hv
    rw [Finset.sum_apply]
    exact (Finset.sum_pos' (fun b _ => mul_nonneg (inv_pos.2 hk').le (hz b)) ⟨a, Finset.mem_univ a,
      mul_pos (inv_pos.2 hk') ((hz a).lt_of_ne' ha)⟩).ne'
  have hopen (u : Finset ℕ) {Z : Type _} [TopologicalSpace Z] {g : Z → ℕ → ℝ} (hg : Continuous g) :
      IsOpen {z | ∀ v ∈ u, g z v ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact (Finset.finite_toSet u).isOpen_biInter fun v _ =>
      isOpen_ne_fun ((continuous_apply v).comp hg) continuous_const
  obtain ⟨q, r, hr, hq, hfq, hqO⟩ := exists_small_hull hp (O := interior U ∩
    ({x | ∀ v ∈ s, D.val x v ≠ 0} ∩ {x | ∀ v ∈ t, E.val (f x) v ≠ 0}))
    (isOpen_interior.inter ((hopen s D.isEmbedding.continuous).inter
      (hopen t (E.isEmbedding.continuous.comp hf)))) hw₀ hx₀ ⟨mem_interior_iff_mem_nhds.2 hU,
      fun v hv => hx₀ ▸ hmid (fun a => D.nonneg _ _)
        (exists_ne_zero_of_frameDet_ne_zero (vol_ne_zero_iff.1 h0) hv),
      fun v hv => hfx₀ ▸ hmid (fun a => E.nonneg _ _)
        (exists_ne_zero_of_frameDet_ne_zero (vol_ne_zero_iff.1 h0') hv)⟩
  have h1 := vol_mean hs hq
  have h2 := vol_mean ht (p := f ∘ p) (q := f ∘ q) hfq
  have h3 := hpos s t hs ht q hk (fun w hw => by
    obtain ⟨x, hxO, hx, hfx, m, hm, hxm⟩ := hqO w hw
    obtain ⟨y, hy, hfy⟩ := hp m hm
    obtain rfl : x = y := D.isEmbedding.injective (hxm.trans hy.symm)
    have key {u : Finset ℕ} {z : Fin k → ℕ → ℝ} (hz : ∀ a, ∀ v ∉ u, z a v = 0) (v : ℕ)
        (hv : v ∉ u) : (∑ a, m a • z a) v = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by simp [hz a v hv]
    have hxs (v : ℕ) : D.val x v ≠ 0 ↔ v ∈ s :=
      ⟨fun hne => by_contra fun hv => hne (hxm ▸ key hps v hv), hxO.2.1 v⟩
    exact ⟨x, interior_subset hxO.1, hx, hfx, hxs,
      fun v => ⟨fun hne => by_contra fun hv => hne (hfy ▸ key hpt v hv), hxO.2.2 v⟩, hl x hxs⟩)
    (h1 ▸ mul_ne_zero hr h0) (h2 ▸ mul_ne_zero hr h0')
  rw [h1, h2] at h3
  exact pos_of_mul_pos_right (a := (Matrix.of r).det ^ 2) (lt_of_lt_of_eq h3 (by ring))
    (sq_nonneg _)

end Coordinates

namespace StratifiedComplex

variable {P Q : StratifiedComplex L c}

/-- The barycentric coordinates of a labelled complex. -/
def coordinates (P : StratifiedComplex L c) : Coordinates L c P.Space where
  val := Subtype.val
  isEmbedding := .subtypeVal
  nonneg x := x.2.1
  vertices := P.vertexFinset
  val_eq_zero x := x.2.2.1
  weight := ∑ v ∈ P.vertexFinset, LinearMap.proj v
  weight_val x := by simpa using x.2.2.2.2
  label := P.labelAt
  card_le x s σ hσ hs := (Nat.add_le_add_right (Finset.card_le_card fun v hv =>
    (ne_zero_iff_mem_support x v).1 (hs v hv)) c).trans (P.card_le hσ)
  orient := P.orient

theorem support_eq_of_iff (x : P.Space) {s : Finset ℕ} (h : ∀ v, x.1 v ≠ 0 ↔ v ∈ s) :
    P.support x.1 = s :=
  Finset.ext fun v => by rw [← ne_zero_iff_mem_support, h]

/-- An isomorphism keeps the strata near every point. -/
theorem Iso.keepsAt (e : Iso P Q) (x : P.Space) :
    P.coordinates.KeepsAt Q.coordinates e.toHomeomorph x := by
  refine ⟨.of_forall fun y => e.toHomeomorph.continuous.continuousAt, e.isPL x,
    .of_forall e.labelAt_eq, univ, univ_mem, fun k s t hs ht p hk hp h0 h0' => ?_⟩
  obtain ⟨-, hx, hfx, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  have hlt : Q.label (Q.support (e.toHomeomorph (p ⟨0, hk⟩)).1) = some σ :=
    (e.labelAt_eq _).trans hσ
  have hls : P.label (P.support (p ⟨0, hk⟩).1) = some σ := hσ
  rw [support_eq_of_iff _ hx] at hls
  rw [support_eq_of_iff _ hfx] at hlt
  exact e.orientation_eq s t k hs ht p ⟨σ, hls, by omega⟩ ⟨σ, hlt, by omega⟩
    (fun a => (support_eq_of_iff _ (hp.vertex a).2.1).le)
    (fun a => (support_eq_of_iff _ (hp.vertex a).2.2.1).le)
    (fun w hw => let ⟨x, _, h1, h2, _⟩ := hp w hw; ⟨x, h1, h2⟩)
    (Coordinates.vol_ne_zero_iff.1 h0) (Coordinates.vol_ne_zero_iff.1 h0')

/-- A homeomorphism that keeps the strata near every point in both directions is an isomorphism. -/
def Iso.ofKeepsAt (f : P.Space ≃ₜ Q.Space) (h : ∀ x, P.coordinates.KeepsAt Q.coordinates f x)
    (h' : ∀ y, Q.coordinates.KeepsAt P.coordinates f.symm y) : Iso P Q where
  toHomeomorph := f
  isPL x := (h x).isPL
  isPL_symm y := (h' y).isPL
  labelAt_eq x := (h x).label_eq.self_of_nhds
  orientation_eq s t k hs ht p hsT htT hps hpt hp h0 h0' := by
    have hk : 0 < k := hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces (by
      obtain ⟨σ, hσ, -⟩ := hsT
      exact mem_faces.2 (Option.isSome_iff_exists.2 ⟨σ, hσ⟩)))
    exact Coordinates.vol_pos_of_keepsAt h hk hs ht (p := p) hp
      (fun a v hv => eq_zero_of_support_subset _ (hps a) hv)
      (fun a v hv => eq_zero_of_support_subset _ (hpt a) hv) (fun x hx => by
        obtain ⟨σ, hσ, hc⟩ := hsT
        exact ⟨σ, (congrArg P.label (support_eq_of_iff x hx)).trans hσ, by omega⟩)
      (Coordinates.vol_ne_zero_iff.2 h0) (Coordinates.vol_ne_zero_iff.2 h0')

end StratifiedComplex

end DefectTQFT

end
