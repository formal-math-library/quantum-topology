/-
Disorientations pasted from those of two closed pieces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CoverFrame
import Canon.Lemmas.Bordism.GluingOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Pasting disorientations

A manifold is covered by two closed pieces with disorientations.  If their seams, orientations and
fringes agree at the common points, they are those of one disorientation of the manifold, provided
that near a seam point one function defines the seams of both pieces.

## Main definitions

* `Khovanov.DisorientedManifold.IsPiece`: a disoriented manifold placed as a closed piece.
* `Khovanov.DisorientedManifold.Defines`: a function that defines the seam near a point.
* `Khovanov.DisorientedManifold.IsPiece.paste`: the disorientation pasted from two pieces.
-/

open Set Filter Topology Module Manifold Bundle Function
open scoped Manifold ContDiff

noncomputable section

namespace Khovanov.DisorientedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- A frame along a map, continuous at a point and read in the chart there, has a constant
orientation close to the point. -/
theorem eventually_orientation_map {X : Type*} [TopologicalSpace X] {x₀ : X} {p : X → N}
    {k : ℕ} {u : Fin k → X → TangentBundle I N} (hu : ∀ i, ContinuousAt (u i) x₀)
    (b₀ : Basis (Fin k) ℝ E) (hb₀ : ∀ i, u i x₀ = ⟨p x₀, b₀ i⟩) :
    ∀ᶠ x in 𝓝 x₀, ∀ A : E ≃ₗ[ℝ] E, (∀ w, A w = tangentCoordChange I (p x) (p x₀) (p x) w) →
      ∀ b : Basis (Fin k) ℝ E, (∀ i, u i x = ⟨p x, b i⟩) →
        (b.map A).orientation = b₀.orientation := by
  let f : X → Fin k → E := fun x i => (trivializationAt E (TangentSpace I) (p x₀) (u i x)).2
  have hread : ∀ (y : N) (w : E), (trivializationAt E (TangentSpace I) (p x₀)
      (⟨y, w⟩ : TangentBundle I N)).2 = tangentCoordChange I y (p x₀) y w := fun _ _ => rfl
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun i => by
    have h2 : u i x₀ ∈ (trivializationAt E (TangentSpace I) (p x₀)).source := by
      rw [Trivialization.mem_source, hb₀ i]
      exact mem_baseSet_trivializationAt E (TangentSpace I) (p x₀)
    exact continuousAt_snd.comp (((trivializationAt E (TangentSpace I)
      (p x₀)).toOpenPartialHomeomorph.continuousAt h2).comp (hu i))
  have hone : b₀.det (f x₀) = 1 := by
    have : f x₀ = fun i => b₀ i := funext fun i => by
      simp only [f]
      rw [hb₀ i, hread]
      exact tangentCoordChange_self (mem_extChartAt_source (p x₀))
    rw [this]
    exact b₀.det_self
  filter_upwards [((continuous_basis_det b₀).continuousAt.comp hf).eventually
    (lt_mem_nhds (show 0 < b₀.det (f x₀) by rw [hone]; exact one_pos))] with x hx A hA b hb
  rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  have : ⇑(b.map A) = f x := funext fun i => by
    rw [Basis.map_apply, hA]
    simp only [f]
    rw [hb i, hread]
  rw [this]
  exact hx

/-- **Two continuous frames along a map** have the same orientation at all points close to a given
one, or at none. -/
theorem exists_eventually_orientation_eq_iff {X : Type*} [TopologicalSpace X] {x₀ : X} {p : X → N}
    (hp : ContinuousAt p x₀) {k : ℕ} {u v : Fin k → X → TangentBundle I N}
    (hu : ∀ i, ContinuousAt (u i) x₀) (hv : ∀ i, ContinuousAt (v i) x₀)
    (hub : ∃ b : Basis (Fin k) ℝ E, ∀ i, u i x₀ = ⟨p x₀, b i⟩)
    (hvb : ∃ b : Basis (Fin k) ℝ E, ∀ i, v i x₀ = ⟨p x₀, b i⟩) :
    ∃ s : Bool, ∀ᶠ x in 𝓝 x₀, ∀ b c : Basis (Fin k) ℝ E, (∀ i, u i x = ⟨p x, b i⟩) →
      (∀ i, v i x = ⟨p x, c i⟩) → (b.orientation = c.orientation ↔ s) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hub
  obtain ⟨c₀, hc₀⟩ := hvb
  refine ⟨decide (b₀.orientation = c₀.orientation), ?_⟩
  filter_upwards [eventually_orientation_map hu b₀ hb₀, eventually_orientation_map hv c₀ hc₀,
    hp.eventually ((chartAt H (p x₀)).open_source.mem_nhds (mem_chart_source H (p x₀)))]
    with x h1 h2 hx b c hb hc
  let A : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hx
  rw [decide_eq_true_iff, ← h1 A (fun _ => rfl) b hb, ← h2 A (fun _ => rfl) c hc,
    Basis.orientation_map, Basis.orientation_map]
  exact ((_root_.Orientation.map (Fin k) A).apply_eq_iff_eq).symm

variable (I) in
/-- Near every point a manifold has a continuous frame. -/
theorem exists_frame_near [FiniteDimensional ℝ E] (x₀ : N) :
    ∃ U ∈ 𝓝 x₀, ∃ v : Fin (finrank ℝ E) → N → TangentBundle I N, (∀ i, ContinuousOn (v i) U) ∧
      ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, v i x = ⟨x, b i⟩ := by
  let e := trivializationAt E (TangentSpace I) x₀
  refine ⟨(chartAt H x₀).source, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
    fun i y => ⟨y, e.symm y (finBasis ℝ E i)⟩, fun i => ?_, fun y hy => ?_⟩
  · have h1 : ContinuousOn (fun z : N × E => TotalSpace.mk' E z.1 (e.symm z.1 z.2))
      (e.baseSet ×ˢ univ) := e.continuousOn_symm
    exact h1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, mem_univ _⟩
  · let B : E ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ y hy).toLinearEquiv
    refine ⟨(finBasis ℝ E).map B.symm, fun i => congrArg (TotalSpace.mk y) ?_⟩
    exact ((congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hy) (finBasis ℝ E i)).trans
      (e.symmL_apply (R := ℝ) hy (finBasis ℝ E i))).symm

section Paste

variable [FiniteDimensional ℝ E] {A : Type*} [TopologicalSpace A]
  [ChartedSpace H A] [IsManifold I ∞ A]

/-- The function `φ` tells the sides of the seam of `d` near `a`: the orientation compares with a
continuous frame in one way where `φ` is positive, and in the other way elsewhere. -/
def TellsSides (d : DisorientedManifold I A) (φ : A → ℝ) (a : A) : Prop :=
  ∃ U ∈ 𝓝 a, ∃ v : Fin (finrank ℝ E) → A → TangentBundle I A, (∀ i, ContinuousOn (v i) U) ∧
    ∃ s : Bool, ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧
        ∀ hx : x ∉ d.seam, (b.orientation = d.orient x hx ↔ (0 < φ x ↔ s))

/-- The map `f` places the disoriented manifold `A` as a closed piece in `N`, so that its seam, its
orientations and its fringe are those given in `N`. -/
structure IsPiece (d : DisorientedManifold I A) (f : A → N) (seam : Set N)
    (orient : N → _root_.Orientation ℝ E (Fin (finrank ℝ E))) (fringe : N → Set E) : Prop where
  contMDiff : ContMDiff I I ∞ f
  isClosedEmbedding : IsClosedEmbedding f
  bijective : ∀ a, Bijective (mfderiv I I f a)
  mem_seam_iff : ∀ a, f a ∈ seam ↔ a ∈ d.seam
  orient : ∀ a h, CarriesOrientation (E := E) (E' := E) (d.orient a h) (orient (f a))
    (mfderiv I I f a)
  fringe : ∀ a h (v : E), (mfderiv I I f a : E →L[ℝ] E) v ∈ fringe (f a) ↔ v ∈ d.fringe a h

variable {d : DisorientedManifold I A} {f : A → N} {seam : Set N}
  {orient : N → _root_.Orientation ℝ E (Fin (finrank ℝ E))} {fringe : N → Set E}

omit [IsManifold I 1 N] in
/-- Close to a point of a piece off the seam the piece has no seam points. -/
theorem IsPiece.eventually_notMem_seam (h : d.IsPiece f seam orient fringe) {a : A}
    (ha : f a ∉ seam) : ∀ᶠ x in 𝓝[range f] (f a), x ∉ seam := by
  obtain ⟨U, hU, hUs, -⟩ := d.exists_frame a (mt (h.mem_seam_iff a).2 ha)
  rw [← h.isClosedEmbedding.isEmbedding.map_nhds_eq a, eventually_map]
  exact mem_of_superset hU fun x hx => mt (h.mem_seam_iff x).1 (hUs x hx)

/-- A continuous frame of `N` compares with the orientations of a piece alike on each side of the
seam. -/
theorem IsPiece.exists_eventually_sign (h : d.IsPiece f seam orient fringe) {φ : N → ℝ} {a : A}
    (hφ : d.TellsSides (φ ∘ f) a) {V : Set N} (hV : V ∈ 𝓝 (f a))
    {w : Fin (finrank ℝ E) → N → TangentBundle I N} (hw : ∀ i, ContinuousOn (w i) V)
    (hwb : ∀ x ∈ V, ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, w i x = ⟨x, b i⟩) :
    ∃ s : Bool, ∀ᶠ x in 𝓝[range f] (f a), x ∉ seam → ∀ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i, w i x = ⟨x, b i⟩) → (b.orientation = orient x ↔ (0 < φ x ↔ s)) := by
  obtain ⟨U, hU, v, hv, s, hs⟩ := hφ
  have hpush : ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i, tangentMap I I f (v i x) = ⟨f x, b i⟩) ∧
        (x ∉ d.seam → (b.orientation = orient (f x) ↔ (0 < φ (f x) ↔ s))) := fun x hx => by
    obtain ⟨b, hb, hbs⟩ := hs x hx
    let b₁ : Basis (Fin (finrank ℝ E)) ℝ E := b
    let D : E →L[ℝ] E := mfderiv I I f x
    let L : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) (h.bijective x)
    refine ⟨b₁.map L, fun i => ?_, fun hxs => ?_⟩
    · have h1 : v i x = ⟨x, b₁ i⟩ := by
        obtain ⟨h1, h2⟩ := hb i
        revert h1 h2
        generalize v i x = y
        intro h1 h2
        obtain ⟨q', w⟩ := y
        obtain rfl : q' = x := h1
        exact congrArg (Bundle.TotalSpace.mk q') h2.symm
      rw [h1, Basis.map_apply]
      rfl
    · refine Iff.trans ?_ (hbs hxs)
      obtain ⟨L', hL', hLo⟩ := h.orient x hxs
      obtain rfl : L' = L := LinearEquiv.ext hL'
      rw [← hLo, Basis.orientation_map]
      refine (Eq.congr_right (Orientation.reindex_finCongr_self _ _)).trans ?_
      exact (_root_.Orientation.map (Fin (finrank ℝ E)) L).apply_eq_iff_eq
  have hT : Continuous (tangentMap I I f) := h.contMDiff.continuous_tangentMap (by simp)
  have hfc := h.contMDiff.continuous.continuousAt (x := a)
  obtain ⟨s₁, hs₁⟩ := exists_eventually_orientation_eq_iff (p := f) (x₀ := a)
    (u := fun i x => tangentMap I I f (v i x)) (v := fun i x => w i (f x)) hfc
    (fun i => hT.continuousAt.comp ((hv i).continuousAt hU))
    (fun i => ContinuousAt.comp (g := w i) ((hw i).continuousAt hV) hfc)
    ((hpush a (mem_of_mem_nhds hU)).imp fun _ h => h.1) (hwb _ (mem_of_mem_nhds hV))
  refine ⟨s == s₁, ?_⟩
  rw [← h.isClosedEmbedding.isEmbedding.map_nhds_eq a, eventually_map]
  filter_upwards [hU, hs₁] with x hxU hx hxs c hc
  obtain ⟨b, hb, hbs⟩ := hpush x hxU
  refine (eq_iff_of_basis b (hx b c hb hc) (hbs (mt (h.mem_seam_iff x).2 hxs))).trans ?_
  by_cases h0 : 0 < φ (f x) <;> cases s <;> cases s₁ <;> simp [h0]

/-- The function `φ` defines the seam of `d` near `a`, and the fringe is on its positive side. -/
def Defines (d : DisorientedManifold I A) (φ : A → ℝ) (a : A) : Prop :=
  ∃ U ∈ 𝓝 a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧ (∀ x ∈ U, φ x = 0 ↔ x ∈ d.seam) ∧
    (∀ x ∈ U, x ∈ d.seam → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) ∧
    (∀ x ∈ U, ∀ hx : x ∈ d.seam,
      d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ x v)}) ∧
    (∃ v : Fin (finrank ℝ E) → A → TangentBundle I A, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧
        ∀ hx : x ∉ d.seam, (b.orientation = d.orient x hx ↔ (0 < φ x ↔ s))) ∧
    ∀ x ∈ U, x ∈ d.seam → x ∈ closure {y | y ∈ U ∧ 0 < φ y} ∧ x ∈ closure {y | y ∈ U ∧ φ y < 0}

theorem exists_defines {a : A} (ha : a ∈ d.seam) : ∃ φ, d.Defines φ a := by
  obtain ⟨U, hU, φ, h⟩ := d.exists_defining_function a ha
  exact ⟨φ, U, hU, h⟩

theorem Defines.tellsSides {φ : A → ℝ} {a : A} (h : d.Defines φ a) : d.TellsSides φ a := by
  obtain ⟨U, hU, -, -, -, -, h, -⟩ := h
  exact ⟨U, hU, h⟩

/-- A function defines the seam near a point if it agrees there with one that does. -/
theorem Defines.congr {φ ψ : A → ℝ} {a : A} (h : d.Defines φ a) (hψ : ψ =ᶠ[𝓝 a] φ) :
    d.Defines ψ a := by
  obtain ⟨U, hU, hs, h0, hne, hfr, ⟨v, hv, s, hvs⟩, hcl⟩ := h
  obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 (hψ.and (eventually_mem_set.2 hU))
  have he : ∀ x ∈ W, ψ =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [hWo.mem_nhds hx] with y hy using (hW y hy).1
  refine ⟨W, hWo.mem_nhds haW, (hs.mono fun x hx => (hW x hx).2).congr fun x hx => (hW x hx).1,
    fun x hx => by rw [(hW x hx).1, h0 x (hW x hx).2], fun x hx => by
      rw [(he x hx).mfderiv_eq]
      exact hne x (hW x hx).2, fun x hx hxs => by
      rw [(he x hx).mfderiv_eq]
      exact hfr x (hW x hx).2 hxs,
    ⟨v, fun i => (hv i).mono fun x hx => (hW x hx).2, s, fun x hx => ?_⟩, fun x hx hxs => ?_⟩
  · obtain ⟨b, hb, hbs⟩ := hvs x (hW x hx).2
    rw [(hW x hx).1]
    exact ⟨b, hb, hbs⟩
  · obtain ⟨h1, h2⟩ := hcl x (hW x hx).2 hxs
    constructor
    · refine closure_mono (fun y hy => ?_) (hWo.inter_closure ⟨hx, h1⟩)
      exact ⟨hy.1, (hW y hy.1).1.symm ▸ hy.2.2⟩
    · refine closure_mono (fun y hy => ?_) (hWo.inter_closure ⟨hx, h2⟩)
      exact ⟨hy.1, (hW y hy.1).1.symm ▸ hy.2.2⟩

theorem tellsSides_one {a : A} (ha : a ∉ d.seam) : d.TellsSides (fun _ => 1) a := by
  obtain ⟨U, hU, hUs, v, hv, s, hs⟩ := d.exists_frame a ha
  refine ⟨U, hU, v, hv, s, fun x hx => ?_⟩
  obtain ⟨b, hb, hbs⟩ := hs x hx
  exact ⟨b, hb, fun _ => hbs.trans (by simp)⟩

/-- The function `φ` on `N` defines the seam at `x`, and the fringe is on its positive side. -/
def DefinesAt (seam : Set N) (fringe : N → Set E) (φ : N → ℝ) (x : N) : Prop :=
  (φ x = 0 ↔ x ∈ seam) ∧ (x ∈ seam → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0 ∧
    fringe x = {v : E | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ x v)} ∧
    x ∈ closure {y | 0 < φ y} ∧ x ∈ closure {y | φ y < 0})

omit [IsManifold I 1 N] in
/-- A function which defines the seam of a piece defines the seam of `N` along the piece. -/
theorem IsPiece.eventually_definesAt (h : d.IsPiece f seam orient fringe) {φ : N → ℝ} {a : A}
    (hφ : d.Defines (φ ∘ f) a) (hd : ∀ᶠ x in 𝓝 (f a), MDifferentiableAt I 𝓘(ℝ, ℝ) φ x) :
    ∀ᶠ x in 𝓝[range f] (f a), DefinesAt (I := I) seam fringe φ x := by
  obtain ⟨U, hU, -, h0, hne, hfr, -, hcl⟩ := hφ
  rw [← h.isClosedEmbedding.isEmbedding.map_nhds_eq a, eventually_map]
  filter_upwards [hU, h.contMDiff.continuous.continuousAt.eventually hd] with x hx hdx
  have hfd : MDifferentiableAt I I f x := h.contMDiff.mdifferentiableAt (by simp)
  have hc := mfderiv_comp x hdx hfd
  refine ⟨(h0 x hx).trans (h.mem_seam_iff x).symm, fun hs => ?_⟩
  replace hs := (h.mem_seam_iff x).1 hs
  refine ⟨fun h1 => hne x hx hs ?_, ?_, ?_, ?_⟩
  · rw [hc, h1]
    exact ContinuousLinearMap.zero_comp _
  · ext v
    obtain ⟨u, rfl⟩ := (h.bijective x).2 v
    refine (h.fringe x hs u).trans ?_
    rw [hfr x hx hs, hc]
    rfl
  · exact map_mem_closure h.contMDiff.continuous (hcl x hx hs).1 fun y hy => hy.2
  · exact map_mem_closure h.contMDiff.continuous (hcl x hx hs).2 fun y hy => hy.2

/-- What holds near a point on each of two closed pieces that cover the space holds near it. -/
theorem _root_.Filter.eventually_of_pieces {N A B : Type*} [TopologicalSpace N] {f : A → N}
    {g : B → N} {x₀ : N} (h : IsClosed (range f)) (h' : IsClosed (range g))
    (hcover : range f ∪ range g = univ) {P : N → Prop}
    (hf : ∀ a, f a = x₀ → ∀ᶠ x in 𝓝[range f] x₀, P x)
    (hg : ∀ b, g b = x₀ → ∀ᶠ x in 𝓝[range g] x₀, P x) : ∀ᶠ x in 𝓝 x₀, P x := by
  rw [← nhdsWithin_univ, ← hcover, nhdsWithin_union, eventually_sup]
  constructor
  · by_cases hx : x₀ ∈ range f
    · exact hx.elim hf
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [h.closure_eq])]
      exact eventually_bot
  · by_cases hx : x₀ ∈ range g
    · exact hx.elim hg
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [h'.closure_eq])]
      exact eventually_bot

variable {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {d' : DisorientedManifold I B} {g : B → N}

/-- A continuous frame compares with the orientations of two pieces alike on each side of the seam,
if close to a common point there are common points off the seam. -/
theorem exists_eventually_sign_of_pieces (h : d.IsPiece f seam orient fringe)
    (h' : d'.IsPiece g seam orient fringe) (hcover : range f ∪ range g = univ) {φ : N → ℝ} {x₀ : N}
    (hlink : ∀ a b, f a = x₀ → g b = x₀ → ∃ᶠ y in 𝓝 x₀, y ∉ seam ∧ y ∈ range f ∧ y ∈ range g)
    (hφ : ∀ a, f a = x₀ → d.TellsSides (φ ∘ f) a) (hφ' : ∀ b, g b = x₀ → d'.TellsSides (φ ∘ g) b)
    {V : Set N} (hV : V ∈ 𝓝 x₀) {w : Fin (finrank ℝ E) → N → TangentBundle I N}
    (hw : ∀ i, ContinuousOn (w i) V)
    (hwb : ∀ x ∈ V, ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, w i x = ⟨x, b i⟩) :
    ∃ s : Bool, ∀ᶠ x in 𝓝 x₀, x ∉ seam → ∀ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i, w i x = ⟨x, b i⟩) → (b.orientation = orient x ↔ (0 < φ x ↔ s)) := by
  have h1 : ∀ a, f a = x₀ → _ := fun a ha => h.exists_eventually_sign (hφ a ha) (ha ▸ hV) hw hwb
  have h2 : ∀ b, g b = x₀ → _ := fun b hb => h'.exists_eventually_sign (hφ' b hb) (hb ▸ hV) hw hwb
  by_cases hf : ∃ a, f a = x₀
  · obtain ⟨a, ha⟩ := hf
    obtain ⟨s, hs⟩ := h1 a ha
    rw [ha] at hs
    refine ⟨s, eventually_of_pieces h.isClosedEmbedding.isClosed_range
      h'.isClosedEmbedding.isClosed_range hcover (fun _ _ => hs) fun b hb => ?_⟩
    obtain ⟨t, ht⟩ := h2 b hb
    rw [hb] at ht
    suffices s = t by rwa [this]
    have hV' : ∀ᶠ y in 𝓝 x₀, y ∈ V := hV
    obtain ⟨y, ⟨hys, hyf, hyg⟩, hyV, h3, h4⟩ := ((hlink a b ha hb).and_eventually
      (hV'.and ((eventually_nhdsWithin_iff.1 hs).and (eventually_nhdsWithin_iff.1 ht)))).exists
    obtain ⟨c, hc⟩ := hwb y hyV
    have h5 := (h3 hyf hys c hc).symm.trans (h4 hyg hys c hc)
    exact Bool.eq_iff_iff.2 (by tauto)
  · obtain ⟨b, hb⟩ : x₀ ∈ range g :=
      (hcover.symm ▸ mem_univ x₀ : x₀ ∈ range f ∪ range g).resolve_left hf
    obtain ⟨s, hs⟩ := h2 b hb
    rw [hb] at hs
    exact ⟨s, eventually_of_pieces h.isClosedEmbedding.isClosed_range
      h'.isClosedEmbedding.isClosed_range hcover (fun a ha => absurd ⟨a, ha⟩ hf) fun _ _ => hs⟩

/-- **The disorientation pasted from those of two closed pieces** which cover the manifold, when
close to each common point there are common points off the seam and near each seam point one
function defines the seams of both pieces. -/
def IsPiece.paste [IsManifold I ∞ N] (h : d.IsPiece f seam orient fringe)
    (h' : d'.IsPiece g seam orient fringe) (hcover : range f ∪ range g = univ)
    (hlink : ∀ a b, f a = g b → ∃ᶠ y in 𝓝 (f a), y ∉ seam ∧ y ∈ range f ∧ y ∈ range g)
    (hdef : ∀ x ∈ seam, ∃ φ : N → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ y) ∧
      (∀ a, f a = x → d.Defines (φ ∘ f) a) ∧ ∀ b, g b = x → d'.Defines (φ ∘ g) b) :
    DisorientedManifold I N where
  seam := seam
  orient x _ := orient x
  fringe x _ := fringe x
  exists_frame x₀ hx₀ := by
    have hcl : ∀ᶠ x in 𝓝 x₀, x ∉ seam :=
      eventually_of_pieces h.isClosedEmbedding.isClosed_range h'.isClosedEmbedding.isClosed_range
        hcover (fun a ha => ha ▸ h.eventually_notMem_seam (ha ▸ hx₀))
        fun b hb => hb ▸ h'.eventually_notMem_seam (hb ▸ hx₀)
    obtain ⟨V, hV, w, hw, hwb⟩ := exists_frame_near I x₀
    obtain ⟨s, hs⟩ := exists_eventually_sign_of_pieces h h' hcover (φ := fun _ => 1) (x₀ := x₀)
      (fun a b ha hb => ha ▸ hlink a b (ha.trans hb.symm))
      (fun a ha => tellsSides_one (mt (h.mem_seam_iff a).2 (ha ▸ hx₀)))
      (fun b hb => tellsSides_one (mt (h'.mem_seam_iff b).2 (hb ▸ hx₀))) hV hw hwb
    refine ⟨V ∩ seamᶜ ∩ {x | _}, inter_mem (inter_mem hV hcl) hs,
      fun x hx => hx.1.2, w, fun i => (hw i).mono fun x hx => hx.1.1, s, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := hwb x hx.1.1
    refine ⟨b, fun i => ?_, (hx.2 hx.1.2 b hb).trans (by simp)⟩
    rw [hb i]
    exact ⟨rfl, rfl⟩
  exists_defining_function x₀ hx₀ := by
    obtain ⟨φ, hφ, hf, hg⟩ := hdef x₀ hx₀
    obtain ⟨V, hV, w, hw, hwb⟩ := exists_frame_near I x₀
    obtain ⟨s, hs⟩ := exists_eventually_sign_of_pieces h h' hcover (φ := φ) (x₀ := x₀)
      (fun a b ha hb => ha ▸ hlink a b (ha.trans hb.symm))
      (fun a ha => (hf a ha).tellsSides) (fun b hb => (hg b hb).tellsSides) hV hw hwb
    have hd : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I 𝓘(ℝ, ℝ) φ x :=
      hφ.mono fun x hx => hx.mdifferentiableAt (by simp)
    have hdx : ∀ᶠ x in 𝓝 x₀, DefinesAt (I := I) seam fringe φ x :=
      eventually_of_pieces h.isClosedEmbedding.isClosed_range h'.isClosedEmbedding.isClosed_range
        hcover (fun a ha => ha ▸ h.eventually_definesAt (hf a ha) (ha ▸ hd))
        fun b hb => hb ▸ h'.eventually_definesAt (hg b hb) (hb ▸ hd)
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (hφ.and
      ((eventually_mem_set.2 hV).and (hs.and hdx)))
    refine ⟨W, hWo.mem_nhds hxW, φ, fun x hx => (hW x hx).1.contMDiffWithinAt,
      fun x hx => (hW x hx).2.2.2.1, fun x hx hs => ((hW x hx).2.2.2.2 hs).1,
      fun x hx hs => ((hW x hx).2.2.2.2 hs).2.1,
      ⟨w, fun i => (hw i).mono fun x hx => (hW x hx).2.1, s, fun x hx => ?_⟩, fun x hx hs =>
      ⟨hWo.inter_closure ⟨hx, ((hW x hx).2.2.2.2 hs).2.2.1⟩,
        hWo.inter_closure ⟨hx, ((hW x hx).2.2.2.2 hs).2.2.2⟩⟩⟩
    obtain ⟨b, hb⟩ := hwb x (hW x hx).2.1
    refine ⟨b, fun i => ?_, fun hxs => (hW x hx).2.2.1 hxs b hb⟩
    rw [hb i]
    exact ⟨rfl, rfl⟩

end Paste

end Khovanov.DisorientedManifold
