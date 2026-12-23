import Canon.Geometry.Manifold.Bordism.Framed

open Bundle Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

universe u

namespace BordismFramedSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M]
  [ChartedSpace G M] {n : ℕ}

/-- `ℝ⁰` is a point. -/
theorem eq_zero_of_fin_zero (v : 𝔼 0) : v = 0 :=
  WithLp.ofLp_injective 2 (funext fun i => Fin.elim0 i)

/-- A framing by `ℝ⁰` has the image of its zero section. -/
theorem range_framing_rank_zero {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (V : FramedSubmanifold I J N 0) :
    range V.framing = range fun p => V.framing (p, 0) := by
  ext x
  constructor
  · rintro ⟨⟨p, v⟩, rfl⟩
    exact ⟨p, by rw [eq_zero_of_fin_zero v]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), rfl⟩

/-- In a preconnected Hausdorff ambient, a nonempty framed submanifold framed by `ℝ⁰` fills it. -/
theorem range_framing_eq_univ {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [PreconnectedSpace N] [T2Space N] (V : FramedSubmanifold I J N 0) (p : V.carrier) :
    range V.framing = univ := by
  have hc : IsCompact (range V.framing) := by
    rw [range_framing_rank_zero]
    exact isCompact_range
      (V.isSmoothEmbedding.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  exact IsClopen.eq_univ ⟨hc.isClosed, V.isOpen_range⟩ ⟨_, mem_range_self (p, 0)⟩

/-- The framed point `ℝ⁰ ⊂ ℝ⁰ × ℝⁿ`, the framing being the identity. -/
def framedPoint (n : ℕ) : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 n)) (𝔼 0 × 𝔼 n) n where
  carrier := 𝔼 0
  compactSpace := ⟨by
    rw [show (univ : Set (𝔼 0)) = {0} from
      eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun v _ => eq_zero_of_fin_zero v⟩]
    exact isCompact_singleton⟩
  framing := id
  isSmoothEmbedding := IsSmoothEmbedding.id
  isOpen_range := by rw [range_id]; exact isOpen_univ

/-- Characterisation: the zero section `p ↦ φ (p, 0)` of a framing is injective (`V` embeds).
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem framing_zero_injective (V : FramedSubmanifold I J M n) :
    Function.Injective fun p => V.framing (p, 0) :=
  fun _ _ h => (Prod.ext_iff.1 (V.isSmoothEmbedding.isEmbedding.injective h)).1

/-- Non-instance: a compact `V` framed by `ℝ⁰` in `ℝ` (codimension `0` in dimension `1`, so no
open image) is empty.
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem isEmpty_of_framing_real_rank_zero (V : FramedSubmanifold I 𝓘(ℝ, ℝ) ℝ 0) :
    IsEmpty V.carrier := by
  rw [← not_nonempty_iff]
  rintro ⟨p⟩
  have hc : IsCompact (range V.framing) := by
    rw [range_framing_rank_zero]
    exact isCompact_range
      (V.isSmoothEmbedding.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  rw [range_framing_eq_univ V p] at hc
  exact NoncompactSpace.noncompact_univ hc

/-- In a connected ambient, framed bordism of `ℝ⁰`-framed submanifolds preserves nonemptiness.
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem nonempty_iff_of_framedBordant [PreconnectedSpace M] [T2Space M]
    {V₀ V₁ : FramedSubmanifold I J M 0} (h : V₀.FramedBordant V₁) :
    Nonempty V₀.carrier ↔ Nonempty V₁.carrier := by
  rcases h with ⟨W, j₀, j₁, -, hr₀, -, hr₁⟩
  have key : ∀ (t : unitInterval) (w : W.carrier) (x : M), ∃ w', W.framing (w', 0) = (x, t) := by
    intro t w x
    obtain ⟨⟨w', v⟩, hv⟩ : (x, t) ∈ range W.framing := by
      rw [range_framing_eq_univ W w]; exact mem_univ _
    rw [eq_zero_of_fin_zero v] at hv
    exact ⟨w', hv⟩
  constructor
  · rintro ⟨p⟩
    obtain ⟨w', hw'⟩ := key 1 (j₀ p) (V₀.framing (p, 0))
    have : w' ∈ range j₁ := by
      rw [hr₁]
      show (W.framing (w', 0)).2 = 1
      rw [hw']
    obtain ⟨q, -⟩ := this
    exact ⟨q⟩
  · rintro ⟨p⟩
    obtain ⟨w', hw'⟩ := key 0 (j₁ p) (V₁.framing (p, 0))
    have : w' ∈ range j₀ := by
      rw [hr₀]
      show (W.framing (w', 0)).2 = 0
      rw [hw']
    obtain ⟨q, -⟩ := this
    exact ⟨q⟩

/-- Since `Ω^fr_{0,pt} = [pt, S⁰]` has two elements, the framed point and the empty
framed submanifold of a point have different framed bordism classes.
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem framedPoint_class_ne_empty :
    (Quot.mk _ (framedPoint 0) :
      FramedSubmanifold.FramedBordismClass (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0) ≠
      Quot.mk _ FramedSubmanifold.empty := by
  intro h
  have := congrArg (Quot.lift
    (fun V : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0 => Nonempty V.carrier)
    fun _ _ hb => propext (nonempty_iff_of_framedBordant hb)) h
  have hA : Nonempty (framedPoint 0).carrier := ⟨(0 : 𝔼 0)⟩
  obtain ⟨x⟩ := Eq.mp this hA
  exact PEmpty.elim x

/-- Non-instance: the framed point of the point `ℝ⁰ × ℝ⁰` is not framed null-bordant.
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem not_framedBordant_framedPoint_empty :
    ¬ (framedPoint 0).FramedBordant
      (FramedSubmanifold.empty : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0) :=
  fun h => by
    obtain ⟨x⟩ := (nonempty_iff_of_framedBordant h).1 ⟨(0 : 𝔼 0)⟩
    exact PEmpty.elim x

/-- Characterisation: the collapse map sends `φ (p, v)` to `v`.
Catalogue: ht-con-pontrjagin-thom-collapse-map. -/
theorem collapse_framing (V : FramedSubmanifold I J M n) (p : V.carrier) (v : 𝔼 n) :
    V.collapse (V.framing (p, v)) = (v : OnePoint (𝔼 n)) := by
  have h : V.framing (p, v) ∈ range V.framing := mem_range_self _
  unfold FramedSubmanifold.collapse
  rw [dif_pos h, V.isSmoothEmbedding.isEmbedding.injective (Classical.choose_spec h)]

/-- Characterisation: `0` has preimage `V` under the collapse map (everything off the image of
`φ` goes to `∞ ≠ 0`).
Catalogue: ht-con-pontrjagin-thom-collapse-map. -/
theorem collapse_preimage_zero (V : FramedSubmanifold I J M n) :
    V.collapse ⁻¹' {((0 : 𝔼 n) : OnePoint (𝔼 n))} = range fun p => V.framing (p, 0) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  constructor
  · intro hx
    by_cases h : x ∈ range V.framing
    · obtain ⟨⟨p, v⟩, rfl⟩ := h
      rw [collapse_framing] at hx
      exact ⟨p, by rw [OnePoint.coe_eq_coe.1 hx]⟩
    · unfold FramedSubmanifold.collapse at hx
      rw [dif_neg h] at hx
      exact absurd hx (OnePoint.infty_ne_coe _)
  · rintro ⟨p, rfl⟩
    exact collapse_framing V p 0

/-- Degenerate: the collapse map of the empty framed submanifold is constant at `∞`.
Catalogue: ht-con-pontrjagin-thom-collapse-map. -/
theorem collapse_empty :
    (FramedSubmanifold.empty (I := I) (J := J) (M := M) (n := n)).collapse =
      fun _ => OnePoint.infty := by
  funext x
  unfold FramedSubmanifold.collapse
  rw [dif_neg]
  rintro ⟨⟨p, _⟩, _⟩
  exact PEmpty.elim p

/-- Guard: a point of the image of `φ` is `φ (p, v)` for exactly one `(p, v)`, so the choice
made by `collapse` is determined.
Catalogue: ht-con-pontrjagin-thom-collapse-map. -/
theorem collapse_choose_existsUnique (V : FramedSubmanifold I J M n) (x : M)
    (hx : x ∈ range V.framing) : ∃! q : V.carrier × 𝔼 n, V.framing q = x := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, rfl, fun _ h => V.isSmoothEmbedding.isEmbedding.injective h⟩

/-- The collapse map read in `ℝⁿ` on `V × ℝⁿ` is the projection. -/
theorem collapse_elim (V : FramedSubmanifold I J M n) :
    (fun x : V.carrier × 𝔼 n => (V.collapse (V.framing x)).elim 0 id) = Prod.snd := by
  funext ⟨p, v⟩
  exact (congrArg (fun y : OnePoint (𝔼 n) => y.elim 0 id) (collapse_framing V p v)).trans rfl

/-- Characterisation: `(V, φ)` is a Pontryagin–Thom preimage of its own collapse map (the framing
induced by `d(collapse)` is `φ`, not `-φ`).
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem isPontryaginThomPreimage_collapse (V : FramedSubmanifold I J M n) :
    FramedSubmanifold.IsPontryaginThomPreimage V.collapse V where
  preimage_zero := collapse_preimage_zero V
  contMDiffAt _ := by rw [collapse_elim V]; exact contMDiffAt_snd
  hasFDerivAt p := by
    have : (fun v : 𝔼 n => (V.collapse (V.framing (p, v))).elim 0 id) = id :=
      funext fun v => congrFun (collapse_elim V) (p, v)
    rw [this]
    exact hasFDerivAt_id 0

/-- Non-instance: the constant map at `∞` (which misses `0`) has only the empty Pontryagin–Thom
preimage.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem isEmpty_of_isPontryaginThomPreimage_infty (V : FramedSubmanifold I J M n)
    (h : FramedSubmanifold.IsPontryaginThomPreimage (fun _ => OnePoint.infty) V) :
    IsEmpty V.carrier := by
  rw [← not_nonempty_iff]
  rintro ⟨p⟩
  have : V.framing (p, 0) ∈
      (fun _ : M => (OnePoint.infty : OnePoint (𝔼 n))) ⁻¹' {((0 : 𝔼 n) : OnePoint (𝔼 n))} := by
    rw [h.preimage_zero]
    exact ⟨p, rfl⟩
  exact OnePoint.infty_ne_coe _ this

/-- Characterisation: when `[f]` has a representative with a Pontryagin–Thom preimage, `d [f]` is
the class of such a preimage of a representative of `[f]`.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem pontryaginThomInverse_spec (c : ContinuousMap.HomotopyClasses M (OnePoint (𝔼 n)))
    (h : ∃ (f : C(M, OnePoint (𝔼 n))) (V : FramedSubmanifold I J M n), Quotient.mk _ f = c ∧
      FramedSubmanifold.IsPontryaginThomPreimage f V) :
    ∃ (f : C(M, OnePoint (𝔼 n))) (V : FramedSubmanifold I J M n), Quotient.mk _ f = c ∧
      FramedSubmanifold.IsPontryaginThomPreimage f V ∧
      FramedSubmanifold.pontryaginThomInverse (I := I) (J := J) c = Quot.mk _ V := by
  obtain ⟨f, V, hf, hV⟩ := h
  exact Classical.epsilon_spec (p := fun b : FramedSubmanifold.FramedBordismClass I J M n =>
    ∃ (f : C(M, OnePoint (𝔼 n))) (V : FramedSubmanifold I J M n), Quotient.mk _ f = c ∧
      FramedSubmanifold.IsPontryaginThomPreimage f V ∧ b = Quot.mk _ V)
    ⟨Quot.mk _ V, f, V, hf, hV, rfl⟩

/-- The circle `S¹ ⊂ S¹ × ℝⁿ` as the zero section of its trivial tube, framed by the identity
`S¹ × ℝⁿ → S¹ × ℝⁿ` (the local model of a framed circle, e.g. `S¹ ⊂ ℝ³` for `n = 2`).
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
def framedCircle (n : ℕ) : FramedSubmanifold (𝓡 1) ((𝓡 1).prod (𝓡 n)) (𝕊 1 × 𝔼 n) n where
  carrier := 𝕊 1
  framing := id
  isSmoothEmbedding := IsSmoothEmbedding.id
  isOpen_range := by rw [range_id]; exact isOpen_univ

/-- The framed circle `S¹ ⊂ S¹ × ℝ²` (a `1`-dimensional framed submanifold of a `3`-manifold).
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
def framedCircleTwo : FramedSubmanifold (𝓡 1) ((𝓡 1).prod (𝓡 2)) (𝕊 1 × 𝔼 2) 2 :=
  framedCircle 2

/-- The collapse map of the framed circle is the projection `S¹ × ℝⁿ → ℝⁿ ⊂ Sⁿ`. -/
theorem framedCircle_collapse (n : ℕ) :
    (framedCircle n).collapse = fun x => ((x.2 : 𝔼 n) : OnePoint (𝔼 n)) :=
  funext fun x => collapse_framing (framedCircle n) x.1 x.2

/-- The collapse map of the framed point is the inclusion `ℝ⁰ × ℝⁿ = ℝⁿ ⊂ Sⁿ`. -/
theorem framedPoint_collapse (n : ℕ) :
    (framedPoint n).collapse = fun x => ((x.2 : 𝔼 n) : OnePoint (𝔼 n)) :=
  funext fun x => collapse_framing (framedPoint n) x.1 x.2

/-- The projection `S¹ × ℝ² → ℝ² ⊂ S²` has the framed circle as its Pontryagin–Thom preimage
of `0`, with the framing induced by its differential.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem ptPreimageCircle :
    FramedSubmanifold.IsPontryaginThomPreimage
      (fun x : 𝕊 1 × 𝔼 2 => ((x.2 : 𝔼 2) : OnePoint (𝔼 2))) framedCircleTwo := by
  have h := isPontryaginThomPreimage_collapse framedCircleTwo
  rwa [framedCircleTwo, framedCircle_collapse] at h

/-- The degree-one map `ℝ⁰ × ℝ² = ℝ² ⊂ S²` has the framed point as its Pontryagin–Thom preimage
of `0`, with the standard framing.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem ptPreimagePoint :
    FramedSubmanifold.IsPontryaginThomPreimage
      (fun x : 𝔼 0 × 𝔼 2 => ((x.2 : 𝔼 2) : OnePoint (𝔼 2))) (framedPoint 2) := by
  have h := isPontryaginThomPreimage_collapse (framedPoint 2)
  rwa [framedPoint_collapse] at h

/-- Homotopic maps into a discrete space are equal. -/
theorem eq_of_homotopic_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f g : C(X, Y)} (h : f.Homotopic g) : f = g := by
  obtain ⟨K⟩ := h
  ext x
  have hc : Continuous fun t : unitInterval => K (t, x) := K.continuous.comp (.prodMk_left x)
  simpa using PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)

section EquatorPlumbing

open scoped EuclideanSpace

/-- `(w, t) ↦ (w, t) ∈ ℝᵏ⁺² `. -/
def snocE {k : ℕ} (w : 𝔼 (k + 1)) (t : ℝ) : 𝔼 (k + 1 + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w.ofLp t)

/-- The first `k + 1` coordinates of `ℝᵏ⁺²`. -/
def initE {k : ℕ} (w : 𝔼 (k + 1 + 1)) : 𝔼 (k + 1) :=
  WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) w.ofLp)

/-- The last coordinate of `ℝᵏ⁺²`. -/
def lastE {k : ℕ} (w : 𝔼 (k + 1 + 1)) : ℝ := w.ofLp (Fin.last (k + 1))

theorem initE_snocE {k : ℕ} (w : 𝔼 (k + 1)) (t : ℝ) : initE (snocE w t) = w := by
  ext i; simp [initE, snocE]

theorem lastE_snocE {k : ℕ} (w : 𝔼 (k + 1)) (t : ℝ) : lastE (snocE w t) = t := by
  simp [lastE, snocE]

theorem snocE_initE_lastE {k : ℕ} (w : 𝔼 (k + 1 + 1)) : snocE (initE w) (lastE w) = w := by
  ext i
  induction i using Fin.lastCases <;> simp [initE, lastE, snocE]

theorem initE_smul {k : ℕ} (c : ℝ) (w : 𝔼 (k + 1 + 1)) : initE (c • w) = c • initE w := by
  ext i; simp [initE, Fin.init]

theorem lastE_smul {k : ℕ} (c : ℝ) (w : 𝔼 (k + 1 + 1)) : lastE (c • w) = c * lastE w := by
  simp [lastE]

theorem snocE_smul {k : ℕ} (c : ℝ) (w : 𝔼 (k + 1)) (t : ℝ) :
    snocE (c • w) (c * t) = c • snocE w t := by
  ext i
  induction i using Fin.lastCases <;> simp [snocE]

theorem norm_sq_snocE {k : ℕ} (w : 𝔼 (k + 1)) (t : ℝ) : ‖snocE w t‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [snocE]

theorem snocE_ne_zero {k : ℕ} {w : 𝔼 (k + 1)} (hw : w ≠ 0) (t : ℝ) : snocE w t ≠ 0 := by
  intro h
  apply hw
  rw [← initE_snocE w t, h]
  ext i; simp [initE, Fin.init]

theorem contDiff_snocE {k : ℕ} :
    ContDiff ℝ ∞ fun p : 𝔼 (k + 1) × 𝔼 1 => snocE p.1 (p.2.ofLp 0) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst

theorem contDiff_initE {k : ℕ} : ContDiff ℝ ∞ (initE : 𝔼 (k + 1 + 1) → 𝔼 (k + 1)) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    (contDiff_pi.2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff)

theorem contDiff_lastE {k : ℕ} : ContDiff ℝ ∞ (lastE : 𝔼 (k + 1 + 1) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (k + 1))).contDiff

/-- `w ↦ w / ‖w‖` is smooth away from `0`. -/
theorem contDiffAt_normalize {k : ℕ} {w : 𝔼 k} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : 𝔼 k => ‖v‖⁻¹ • v) w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

theorem norm_inv_smul_self {k : ℕ} {w : 𝔼 k} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

end EquatorPlumbing

section Equator

open scoped EuclideanSpace

/-- The equator framing `Sᵏ × ℝ¹ → Sᵏ⁺¹`. -/
def equatorFramingE (k : ℕ) (p : 𝕊 k × 𝔼 1) : 𝕊 (k + 1) := equatorFraming k (p.1, p.2.ofLp 0)

theorem coe_equatorFramingE (k : ℕ) (p : 𝕊 k × 𝔼 1) :
    (equatorFramingE k p : 𝔼 (k + 1 + 1)) =
      ‖snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0)‖⁻¹ • snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0) :=
  rfl

theorem coe_sphere_ne_zero {k : ℕ} (x : 𝕊 k) : (x : 𝔼 (k + 1)) ≠ 0 :=
  ne_zero_of_mem_unit_sphere x

/-- The unit vector `w / ‖w‖` (a fixed point when `w = 0`). -/
def sphereNormalize {k : ℕ} (w : 𝔼 (k + 1)) : 𝕊 k :=
  if h : w = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self h)⟩

theorem coe_sphereNormalize {k : ℕ} {w : 𝔼 (k + 1)} (hw : w ≠ 0) :
    (sphereNormalize w : 𝔼 (k + 1)) = ‖w‖⁻¹ • w := by
  simp [sphereNormalize, hw]

/-- The inverse of the equator framing on `Sᵏ⁺¹` minus the poles. -/
def equatorInv (k : ℕ) (y : 𝕊 (k + 1)) : 𝕊 k × 𝔼 1 :=
  (sphereNormalize (initE (y : 𝔼 (k + 1 + 1))),
    WithLp.toLp 2 fun _ => ‖initE (y : 𝔼 (k + 1 + 1))‖⁻¹ * lastE (y : 𝔼 (k + 1 + 1)))

/-- `Sᵏ⁺¹` minus the poles. -/
def offPoles (k : ℕ) : Set (𝕊 (k + 1)) := {y | initE (y : 𝔼 (k + 1 + 1)) ≠ 0}

theorem isOpen_offPoles (k : ℕ) : IsOpen (offPoles k) :=
  isOpen_ne_fun (contDiff_initE.continuous.comp continuous_subtype_val) continuous_const

theorem initE_equatorFramingE (k : ℕ) (p : 𝕊 k × 𝔼 1) :
    initE (equatorFramingE k p : 𝔼 (k + 1 + 1)) =
      ‖snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0)‖⁻¹ • (p.1 : 𝔼 (k + 1)) := by
  rw [coe_equatorFramingE, initE_smul, initE_snocE]

theorem equatorFramingE_mem_offPoles (k : ℕ) (p : 𝕊 k × 𝔼 1) :
    equatorFramingE k p ∈ offPoles k := by
  show initE _ ≠ 0
  rw [initE_equatorFramingE]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (snocE_ne_zero (coe_sphere_ne_zero _) _)))
    (coe_sphere_ne_zero _)

theorem equatorInv_equatorFramingE (k : ℕ) (p : 𝕊 k × 𝔼 1) :
    equatorInv k (equatorFramingE k p) = p := by
  set c := ‖snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0)‖⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (norm_pos_iff.2 (snocE_ne_zero (coe_sphere_ne_zero _) _))
  have h1 : initE (equatorFramingE k p : 𝔼 (k + 1 + 1)) = c • (p.1 : 𝔼 (k + 1)) :=
    initE_equatorFramingE k p
  have h2 : lastE (equatorFramingE k p : 𝔼 (k + 1 + 1)) = c * p.2.ofLp 0 := by
    rw [coe_equatorFramingE, lastE_smul, lastE_snocE]
  have hn : ‖c • (p.1 : 𝔼 (k + 1))‖ = c := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hc0.le]
  have hne : c • (p.1 : 𝔼 (k + 1)) ≠ 0 := smul_ne_zero hc0.ne' (coe_sphere_ne_zero _)
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [equatorInv, h1]
    rw [coe_sphereNormalize hne, hn, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · simp only [equatorInv, h1, h2, hn]
    ext i
    rw [Subsingleton.elim i 0]
    simp [← mul_assoc, inv_mul_cancel₀ hc0.ne']

theorem equatorFramingE_equatorInv (k : ℕ) {y : 𝕊 (k + 1)} (hy : y ∈ offPoles k) :
    equatorFramingE k (equatorInv k y) = y := by
  have hy' : initE (y : 𝔼 (k + 1 + 1)) ≠ 0 := hy
  set r := ‖initE (y : 𝔼 (k + 1 + 1))‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hy'
  have hv : snocE ((equatorInv k y).1 : 𝔼 (k + 1)) ((equatorInv k y).2.ofLp 0) =
      r⁻¹ • (y : 𝔼 (k + 1 + 1)) := by
    simp only [equatorInv]
    rw [coe_sphereNormalize hy', ← hr]
    show snocE (r⁻¹ • initE _) (r⁻¹ * lastE _) = _
    rw [snocE_smul, snocE_initE_lastE]
  apply Subtype.ext
  rw [coe_equatorFramingE, hv, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
    norm_eq_of_mem_sphere, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

theorem contMDiff_equatorFramingE (k : ℕ) :
    ContMDiff ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞ (equatorFramingE k) := by
  have hS : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, 𝔼 (k + 1 + 1)) ∞
      fun p : 𝕊 k × 𝔼 1 => snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0) := by
    have h := ((contMDiff_coe_sphere (m := ∞) (n := k)).comp
      (contMDiff_fst (I := 𝓡 k) (J := 𝓡 1) (M := 𝕊 k) (N := 𝔼 1))).prodMk_space
      (contMDiff_snd (I := 𝓡 k) (J := 𝓡 1) (M := 𝕊 k) (N := 𝔼 1))
    exact contDiff_snocE.comp_contMDiff (I := (𝓡 k).prod (𝓡 1)) h
  have hF : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, 𝔼 (k + 1 + 1)) ∞ fun p : 𝕊 k × 𝔼 1 =>
      ‖snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0)‖⁻¹ • snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0) :=
    fun p => (contDiffAt_normalize (snocE_ne_zero (coe_sphere_ne_zero p.1) _)).comp_contMDiffAt
      (f := fun p : 𝕊 k × 𝔼 1 => snocE (p.1 : 𝔼 (k + 1)) (p.2.ofLp 0)) (hS p)
  exact hF.codRestrict_sphere (n := k + 1) fun p => (equatorFramingE k p).2

theorem contMDiffOn_equatorInv (k : ℕ) :
    ContMDiffOn (𝓡 (k + 1)) ((𝓡 k).prod (𝓡 1)) ∞ (equatorInv k) (offPoles k) := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  let U : TopologicalSpace.Opens (𝕊 (k + 1)) := ⟨offPoles k, isOpen_offPoles k⟩
  have hc : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, 𝔼 (k + 1 + 1)) ∞ fun z : U => ((z : 𝕊 (k + 1)) :
      𝔼 (k + 1 + 1)) := (contMDiff_coe_sphere (m := ∞) (n := k + 1)).comp contMDiff_subtype_val
  have hN : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, 𝔼 (k + 1)) ∞ fun z : U =>
      ‖initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))‖⁻¹ • initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1)) :=
    fun z => ((contDiffAt_normalize z.2).comp _ contDiff_initE.contDiffAt).comp_contMDiffAt
      (f := fun z : U => ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))) (x := z) (hc z)
  have h1 : ContMDiff (𝓡 (k + 1)) (𝓡 k) ∞ fun z : U =>
      sphereNormalize (initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))) := by
    have := hN.codRestrict_sphere (n := k) fun z =>
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_self z.2)
    have e : (fun z : U => sphereNormalize (initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1)))) =
        codRestrict (fun z : U => ‖initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))‖⁻¹ •
          initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))) _
          (fun z => mem_sphere_zero_iff_norm.2 (norm_inv_smul_self z.2)) :=
      funext fun z => Subtype.ext (coe_sphereNormalize z.2)
    rw [e]
    exact this
  have h2 : ContMDiff (𝓡 (k + 1)) (𝓡 1) ∞ fun z : U => (WithLp.toLp 2 fun _ =>
      ‖initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))‖⁻¹ * lastE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1)) :
        𝔼 1) := by
    intro z
    have hz : initE ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1)) ≠ 0 := z.2
    refine ContDiffAt.comp_contMDiffAt
      (g := fun w : 𝔼 (k + 1 + 1) => (WithLp.toLp 2 fun _ => ‖initE w‖⁻¹ * lastE w : 𝔼 1))
      (f := fun z : U => ((z : 𝕊 (k + 1)) : 𝔼 (k + 1 + 1))) (x := z) ?_ (hc z)
    refine (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp _ (contDiffAt_pi.2 fun _ => ?_)
    exact (((contDiffAt_norm ℝ hz).comp _ contDiff_initE.contDiffAt).inv
      (norm_ne_zero_iff.2 hz)).mul contDiff_lastE.contDiffAt
  exact (contMDiffAt_subtype_iff (f := equatorInv k) (x := ⟨y, hy⟩)).1 ((h1.prodMk h2) ⟨y, hy⟩)

/-- The equator framing as a partial homeomorphism onto `Sᵏ⁺¹` minus the poles. -/
def equatorPartialHomeomorph (k : ℕ) : OpenPartialHomeomorph (𝕊 k × 𝔼 1) (𝕊 (k + 1)) where
  toFun := equatorFramingE k
  invFun := equatorInv k
  source := univ
  target := offPoles k
  map_source' p _ := equatorFramingE_mem_offPoles k p
  map_target' _ _ := mem_univ _
  left_inv' p _ := equatorInv_equatorFramingE k p
  right_inv' _ hy := equatorFramingE_equatorInv k hy
  open_source := isOpen_univ
  open_target := isOpen_offPoles k
  continuousOn_toFun := (contMDiff_equatorFramingE k).continuous.continuousOn
  continuousOn_invFun := (contMDiffOn_equatorInv k).continuousOn

theorem isOpenEmbedding_equatorFramingE (k : ℕ) : IsOpenEmbedding (equatorFramingE k) :=
  (equatorPartialHomeomorph k).isOpenEmbedding rfl

theorem finrank_prod_one (k : ℕ) : Module.finrank ℝ (𝔼 (k + 1)) = Module.finrank ℝ (𝔼 k × 𝔼 1) := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]

theorem isImmersion_equatorFramingE (k : ℕ) :
    IsImmersion ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞ (equatorFramingE k) := by
  refine IsImmersionOfComplement.isImmersion (F := Unit) fun p => ?_
  let Φ := equatorPartialHomeomorph k
  let ψ := chartAt (𝔼 (k + 1)) (equatorFramingE k p)
  let L : 𝔼 (k + 1) ≃L[ℝ] (𝔼 k × 𝔼 1) := ContinuousLinearEquiv.ofFinrankEq (finrank_prod_one k)
  let D : OpenPartialHomeomorph (𝕊 k × 𝔼 1) (ModelProd (𝔼 k) (𝔼 1)) :=
    (Φ.trans ψ).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hL : ContMDiff 𝓘(ℝ, 𝔼 (k + 1)) ((𝓡 k).prod (𝓡 1)) ∞
      (((𝓡 k).prod (𝓡 1)).symm ∘ L) :=
    (((𝓡 k).prod (𝓡 1)).contMDiffOn_symm (n := ∞)).comp_contMDiff L.contDiff.contMDiff
      fun x => ⟨L x, rfl⟩
  have hL' : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, 𝔼 (k + 1)) ∞ (L.symm ∘ ((𝓡 k).prod (𝓡 1))) :=
    L.symm.contDiff.comp_contMDiff (((𝓡 k).prod (𝓡 1)).contMDiff (n := ∞))
  have hsrc : D.source = equatorFramingE k ⁻¹' ψ.source := by
    ext q; simp [D, Φ, equatorPartialHomeomorph]
  have htgt : ∀ z ∈ D.target, L.symm z ∈ ψ.target ∧ ψ.symm (L.symm z) ∈ offPoles k := by
    intro z hz; simpa [D, Φ, equatorPartialHomeomorph] using hz
  have hD : D ∈ IsManifold.maximalAtlas ((𝓡 k).prod (𝓡 1)) ∞ (𝕊 k × 𝔼 1) := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [hsrc]
      exact hL.comp_contMDiffOn ((contMDiffOn_chart (x := equatorFramingE k p)).comp
        (contMDiff_equatorFramingE k).contMDiffOn fun _ hq => hq)
    · exact (contMDiffOn_equatorInv k).comp ((contMDiffOn_chart_symm
        (x := equatorFramingE k p)).comp hL'.contMDiffOn fun z hz => (htgt z hz).1)
        fun z hz => (htgt z hz).2
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ (𝔼 k × 𝔼 1) Unit).trans L.symm) D ψ
    (by rw [hsrc]; exact mem_chart_source (𝔼 (k + 1)) (equatorFramingE k p))
    (mem_chart_source _ _) hD (IsManifold.chart_mem_maximalAtlas _) hsrc.le ?_
  intro z hz
  simp [mfld_simps] at hz
  change z ∈ D.target at hz
  obtain ⟨h1, h2⟩ := htgt z hz
  change ψ (equatorFramingE k (equatorInv k (ψ.symm (L.symm z)))) = L.symm z
  rw [equatorFramingE_equatorInv k h2, ψ.right_inv h1]

/-- MODEL: the equator `S¹ ⊂ S²`, framed by `equatorFraming 1` (`ℝ` re-indexed as `ℝ¹`) (Davis–Kirk, §8.1).
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
def framedEquator : FramedSubmanifold (𝓡 1) (𝓡 2) (𝕊 2) 1 where
  carrier := 𝕊 1
  framing := equatorFramingE 1
  isSmoothEmbedding :=
    ⟨isImmersion_equatorFramingE 1, (isOpenEmbedding_equatorFramingE 1).isEmbedding⟩
  isOpen_range := (isOpenEmbedding_equatorFramingE 1).isOpen_range

/-- The framed equator is the Pontryagin–Thom preimage of its collapse map `S² → S¹`.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem isPontryaginThomPreimage_framedEquator :
    FramedSubmanifold.IsPontryaginThomPreimage framedEquator.collapse framedEquator :=
  isPontryaginThomPreimage_collapse framedEquator

end Equator

/-- Two framed submanifolds with empty carriers are framed bordant, through the empty framed
submanifold of `M × [0, 1]`.
Catalogue: ht-def-framed-submanifold-framed-bordism. -/
theorem framedBordant_of_isEmpty (V₀ V₁ : FramedSubmanifold I J M n) [IsEmpty V₀.carrier]
    [IsEmpty V₁.carrier] : V₀.FramedBordant V₁ := by
  refine ⟨FramedSubmanifold.empty, isEmptyElim, isEmptyElim, fun p => isEmptyElim p, ?_,
    fun p => isEmptyElim p, ?_⟩ <;>
  · ext w; exact isEmptyElim (α := PEmpty) w

/-- `d : [pt, S⁰] → Ω^fr_{0,pt}` separates the two classes: on the point
`ℝ⁰ × ℝ⁰`, `d` sends the constant map at `0` to a class other than the empty class (its
Pontryagin–Thom preimage is the point), and the constant map at `∞` to the empty class (its
preimage of `0` is empty). `S⁰ = OnePoint ℝ⁰` is discrete, so homotopic maps are equal.
Catalogue: ht-con-pontryagin-thom-construction. -/
theorem pontryaginThomInverse_point :
    FramedSubmanifold.pontryaginThomInverse (I := 𝓡 0) (J := (𝓡 0).prod (𝓡 0))
        (Quotient.mk _ (ContinuousMap.const (𝔼 0 × 𝔼 0) ((0 : 𝔼 0) : OnePoint (𝔼 0)))) ≠
      Quot.mk _ FramedSubmanifold.empty ∧
    FramedSubmanifold.pontryaginThomInverse (I := 𝓡 0) (J := (𝓡 0).prod (𝓡 0))
        (Quotient.mk _ (ContinuousMap.const (𝔼 0 × 𝔼 0) (OnePoint.infty : OnePoint (𝔼 0)))) =
      Quot.mk _ FramedSubmanifold.empty := by
  have key : ∀ (y : OnePoint (𝔼 0))
      (V : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0),
      FramedSubmanifold.IsPontryaginThomPreimage (fun _ => y) V →
      ∃ V' : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0,
        FramedSubmanifold.IsPontryaginThomPreimage (fun _ => y) V' ∧
        FramedSubmanifold.pontryaginThomInverse
          (Quotient.mk _ (ContinuousMap.const (𝔼 0 × 𝔼 0) y)) = Quot.mk _ V' := by
    intro y V hV
    obtain ⟨f, V', hf, hV', hd⟩ := Classical.epsilon_spec
      (p := fun b : FramedSubmanifold.FramedBordismClass (𝓡 0) ((𝓡 0).prod (𝓡 0))
          (𝔼 0 × 𝔼 0) 0 =>
        ∃ (f : C(𝔼 0 × 𝔼 0, OnePoint (𝔼 0)))
          (V : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0),
          Quotient.mk (ContinuousMap.homotopicSetoid _ _) f =
            Quotient.mk _ (ContinuousMap.const (𝔼 0 × 𝔼 0) y) ∧
          FramedSubmanifold.IsPontryaginThomPreimage f V ∧ b = Quot.mk _ V)
      ⟨Quot.mk _ V, ContinuousMap.const (𝔼 0 × 𝔼 0) y, V, rfl, hV, rfl⟩
    have hh : f.Homotopic (ContinuousMap.const (𝔼 0 × 𝔼 0) y) := Quotient.exact hf
    rw [eq_of_homotopic_discrete hh] at hV'
    exact ⟨V', hV', hd⟩
  constructor
  · have hP : FramedSubmanifold.IsPontryaginThomPreimage
        (fun _ => ((0 : 𝔼 0) : OnePoint (𝔼 0))) (framedPoint 0) := by
      have h := isPontryaginThomPreimage_collapse (framedPoint 0)
      rwa [framedPoint_collapse, show (fun x : 𝔼 0 × 𝔼 0 => ((x.2 : 𝔼 0) : OnePoint (𝔼 0))) =
          fun _ => ((0 : 𝔼 0) : OnePoint (𝔼 0))
        from funext fun x => by rw [eq_zero_of_fin_zero x.2]] at h
    obtain ⟨V', hV', hd⟩ := key _ _ hP
    rw [hd]
    intro h
    have hne : Nonempty V'.carrier := by
      have : (0 : 𝔼 0 × 𝔼 0) ∈ range fun p => V'.framing (p, 0) := by
        rw [← hV'.preimage_zero]; exact rfl
      obtain ⟨p, -⟩ := this
      exact ⟨p⟩
    have := congrArg (Quot.lift
      (fun V : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0 => Nonempty V.carrier)
      fun _ _ hb => propext (nonempty_iff_of_framedBordant hb)) h
    obtain ⟨x⟩ := Eq.mp this hne
    exact PEmpty.elim x
  · have hP : FramedSubmanifold.IsPontryaginThomPreimage
        (fun _ => (OnePoint.infty : OnePoint (𝔼 0)))
        (FramedSubmanifold.empty : FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0) :=
      { preimage_zero := by
          rw [range_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty))]
          ext x
          exact iff_of_false (OnePoint.infty_ne_coe _) id
        contMDiffAt := fun p => PEmpty.elim p
        hasFDerivAt := fun p => PEmpty.elim p }
    obtain ⟨V', hV', hd⟩ := key _ _ hP
    have := isEmpty_of_isPontryaginThomPreimage_infty V' hV'
    have : IsEmpty (FramedSubmanifold.empty :
        FramedSubmanifold (𝓡 0) ((𝓡 0).prod (𝓡 0)) (𝔼 0 × 𝔼 0) 0).carrier :=
      inferInstanceAs (IsEmpty PEmpty)
    rw [hd]
    exact Quot.sound (framedBordant_of_isEmpty _ _)

/-- Characterisation: `Sφ (p, (v, t))` is a positive multiple of `(φ (p, v), t)`.
Catalogue: ht-con-suspension-of-a-framed-submanifold-of-a-sphere. -/
theorem suspensionFraming_coord {X : Type*} {k : ℕ} (φ : X × 𝔼 n → 𝕊 k) (x : X × 𝔼 (n + 1)) :
    ∃ c : ℝ, 0 < c ∧ (∀ i : Fin (k + 1),
      (suspensionFraming φ x : 𝔼 (k + 1 + 1)).ofLp i.castSucc =
        c * (φ (x.1, WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) x.2.ofLp)) : 𝔼 (k + 1)).ofLp i) ∧
      (suspensionFraming φ x : 𝔼 (k + 1 + 1)).ofLp (Fin.last (k + 1)) =
        c * x.2.ofLp (Fin.last n) := by
  set v : 𝔼 (k + 1 + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (φ (x.1, WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) x.2.ofLp)) : 𝔼 (k + 1)).ofLp
    (x.2.ofLp (Fin.last n))) with hv
  have h1 : (suspensionFraming φ x : 𝔼 (k + 1 + 1)) = ‖v‖⁻¹ • v := rfl
  have h2 : ‖v‖⁻¹ * ‖v‖ = 1 := by
    have := mem_sphere_zero_iff_norm.1 (suspensionFraming φ x).2
    rwa [h1, norm_smul, norm_inv, norm_norm] at this
  refine ⟨‖v‖⁻¹, lt_of_le_of_ne (inv_nonneg.2 (norm_nonneg v)) fun h => ?_, fun i => ?_, ?_⟩
  · rw [← h, zero_mul] at h2
    exact zero_ne_one h2
  · rw [h1]
    simp [v]
  · rw [h1]
    simp [v]

/-- Characterisation: `Sᵏ × ℝ_{>0}` goes to the upper hemisphere of `Sᵏ⁺¹`.
Catalogue: ht-con-suspension-of-a-framed-submanifold-of-a-sphere. -/
theorem suspensionFraming_upper {X : Type*} {k : ℕ} (φ : X × 𝔼 n → 𝕊 k) (x : X × 𝔼 (n + 1))
    (ht : 0 < x.2.ofLp (Fin.last n)) :
    0 < (suspensionFraming φ x : 𝔼 (k + 1 + 1)).ofLp (Fin.last (k + 1)) := by
  obtain ⟨c, hc, -, hl⟩ := suspensionFraming_coord φ x
  rw [hl]
  exact mul_pos hc ht

/-- Degenerate case `t = 0`: `Sᵏ × {0}` is the equator `Sᵏ ⊂ Sᵏ⁺¹`, by the inclusion.
Catalogue: ht-con-suspension-of-a-framed-submanifold-of-a-sphere. -/
theorem equator_zero (k : ℕ) (x : 𝕊 k) (i : Fin (k + 1)) :
    (equatorFraming k (x, 0) : 𝔼 (k + 1 + 1)) (Fin.castSucc i) = x.1 i ∧
    (equatorFraming k (x, 0) : 𝔼 (k + 1 + 1)) (Fin.last (k + 1)) = 0 := by
  have hn : ∀ w : 𝔼 (k + 1),
      ‖(WithLp.toLp 2 (Fin.snoc w.ofLp (0 : ℝ)) : 𝔼 (k + 1 + 1))‖ = ‖w‖ := by
    intro w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp
  simp [equatorFraming, hn]

/-- Degenerate case `t = 0`: the suspended framing keeps `V` on the equator,
`Sφ (p, 0) = e (φ (p, 0), 0)`.
Catalogue: ht-con-suspension-of-a-framed-submanifold-of-a-sphere. -/
theorem suspension_zero {X : Type*} {k : ℕ} (φ : X × 𝔼 n → 𝕊 k) (p : X) :
    suspensionFraming φ (p, 0) = equatorFraming k (φ (p, 0), 0) := by
  have hz : (WithLp.toLp 2 (Fin.init (0 : Fin (n + 1) → ℝ)) : 𝔼 n) = 0 := by
    ext i; simp [Fin.init]
  simp [suspensionFraming, hz]

/-- Degenerate: twisting by the constant map at `1 ∈ O(n)` does nothing.
Catalogue: ht-con-twisting-a-framing-by-a-map-to-o-n. -/
theorem twistFraming_one {X Y : Type*} [TopologicalSpace X] (φ : X × 𝔼 n → Y) :
    twistFraming φ 1 = φ := by
  funext x
  simp [twistFraming]

/-- Characterisation: `(φ.α).β = φ.(αβ)` (pointwise product in `O(n)`).
Catalogue: ht-con-twisting-a-framing-by-a-map-to-o-n. -/
theorem twistFraming_twistFraming {X Y : Type*} [TopologicalSpace X] (φ : X × 𝔼 n → Y)
    (α β : C(X, Matrix.orthogonalGroup (Fin n) ℝ)) :
    twistFraming (twistFraming φ α) β = twistFraming φ (α * β) := by
  funext x
  simp [twistFraming, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end BordismFramedSanity

