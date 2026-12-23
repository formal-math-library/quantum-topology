import Canon.Geometry.Manifold.Bordism.NormalSide.Prelude
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

namespace NormalSide

open Set Topology Filter Module
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A section of the tangent bundle, continuous near `x₀` and lying over the identity there, is
continuous at `x₀` once read in the trivialisation at `x₀`. -/
theorem continuousAt_frame_coord [IsManifold I 1 M] {x₀ : M} {U : Set M} (hU : U ∈ 𝓝 x₀)
    {v : M → TangentBundle I M} (hv : ContinuousOn v U) (hproj : ∀ x ∈ U, (v x).proj = x) :
    ContinuousAt (fun x => tangentCoordChange I x x₀ x (v x).2) x₀ := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hsrc : v x₀ ∈ e.source := by
    rw [e.mem_source, hproj x₀ (mem_of_mem_nhds hU)]
    exact FiberBundle.mem_baseSet_trivializationAt' x₀
  have h1 : ContinuousAt (fun x => (e (v x)).2) x₀ :=
    continuousAt_snd.comp ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp
      (hv.continuousAt hU))
  refine h1.congr ?_
  filter_upwards [hU] with x hx
  have hp := hproj x hx
  show tangentCoordChange I (v x).proj x₀ (v x).proj (v x).2 = _
  rw [hp]

/-- The derivative of a smooth map, read from the trivialisation at `y₀` into the trivialisation
at `ι y₀`, is continuous at `y₀`. -/
theorem continuousAt_mfderiv_coord [IsManifold I 1 M] [IsManifold J 1 Y] {ι : Y → M}
    (hι : ContMDiff J I ∞ ι) (y₀ : Y) :
    ContinuousAt (fun y => tangentCoordChange I (ι y) (ι y₀) (ι y) ∘L mfderiv J I ι y ∘L
      tangentCoordChange J y₀ y y) y₀ := by
  have h := (ContMDiffAt.mfderiv_const (m := 0) (x₀ := y₀) hι.contMDiffAt (by simp)).continuousAt
  refine h.congr ?_
  have hs : ι ⁻¹' (chartAt H (ι y₀)).source ∈ 𝓝 y₀ :=
    hι.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H (ι y₀)).open_source.mem_nhds (mem_chart_source H (ι y₀)))
  filter_upwards [hs, (chartAt H' y₀).open_source.mem_nhds (mem_chart_source H' y₀)]
    with y hy hy'
  exact inTangentCoordinates_eq id ι (mfderiv J I ι) hy' hy

/-- A section of the tangent bundle of `Y`, continuous near `y₀` and over the identity there,
pushed forward by the derivative of a smooth map `ι` and read in the trivialisation at `ι y₀`, is
continuous at `y₀`. -/
theorem continuousAt_pushed_frame_coord [IsManifold I 1 M] [IsManifold J 1 Y] {ι : Y → M}
    (hι : ContMDiff J I ∞ ι) {y₀ : Y} {U : Set Y} (hU : U ∈ 𝓝 y₀) {v : Y → TangentBundle J Y}
    (hv : ContinuousOn v U) (hproj : ∀ y ∈ U, (v y).proj = y) :
    ContinuousAt (fun y => tangentCoordChange I (ι y) (ι y₀) (ι y) (mfderiv J I ι y (v y).2))
      y₀ := by
  have h := (continuousAt_mfderiv_coord hι y₀).clm_apply (continuousAt_frame_coord hU hv hproj)
  refine h.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := J) y₀] with y hy
  have hy₁ : y ∈ (extChartAt J y).source := mem_extChartAt_source y
  have hc : tangentCoordChange J y₀ y y (tangentCoordChange J y y₀ y (v y).2) = (v y).2 := by
    exact (tangentCoordChange_comp (v := show E' from (v y).2) ⟨⟨hy₁, hy⟩, hy₁⟩).trans
      (tangentCoordChange_self hy₁)
  show tangentCoordChange I (ι y) (ι y₀) (ι y)
    (mfderiv J I ι y (tangentCoordChange J y₀ y y (tangentCoordChange J y y₀ y (v y).2))) = _
  rw [hc]

/-- A section of the tangent bundle of `M`, continuous near `ι y₀` and over the identity there,
taken along a continuous map `ι` and read in the trivialisation at `ι y₀`, is continuous at
`y₀`. -/
theorem continuousAt_frame_comp_coord [IsManifold I 1 M] {ι : Y → M} (hι : Continuous ι)
    {y₀ : Y} {U : Set M} (hU : U ∈ 𝓝 (ι y₀)) {v : M → TangentBundle I M} (hv : ContinuousOn v U)
    (hproj : ∀ x ∈ U, (v x).proj = x) :
    ContinuousAt (fun y => tangentCoordChange I (ι y) (ι y₀) (ι y) (v (ι y)).2) y₀ :=
  ContinuousAt.comp (g := fun x => tangentCoordChange I x (ι y₀) x (v x).2)
    (continuousAt_frame_coord hU hv hproj) hι.continuousAt

end General

section Det

/-- The determinant, against a basis of the target, of a family carried by a linear map is that of
the image of any basis of the source times the determinant of the family against that basis. -/
theorem det_comp_eq {κ V W : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (b₀ : Basis κ ℝ W) (b : Basis κ ℝ V)
    (c : κ → V) : b₀.det (T ∘ c) = b₀.det (T ∘ b) * b.det c := by
  calc b₀.det (T ∘ c) = (b₀.det.compLinearMap T) c := rfl
    _ = ((b₀.det.compLinearMap T) b • b.det) c := by
      rw [← (b₀.det.compLinearMap T).eq_smul_basis_det b]
    _ = b₀.det (T ∘ b) * b.det c := by
      rw [AlternatingMap.smul_apply, smul_eq_mul]
      rfl

/-- The determinant against a fixed basis of a family of vectors, each continuous at a point, is
continuous at that point. -/
theorem continuousAt_basis_det {X κ V : Type*} [TopologicalSpace X] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Basis κ ℝ V) {F : X → κ → V} {x₀ : X}
    (hF : ∀ j, ContinuousAt (fun x => F x j) x₀) : ContinuousAt (fun x => b.det (F x)) x₀ := by
  simp only [Basis.det_apply]
  exact (b.continuous_toMatrix.matrix_det).continuousAt.comp (continuousAt_pi.2 hF)

end Det

section Half

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- The family `(dι e₁, …, dι eₙ, w)` at `y`, for a frame `e` of `Y`, read in the trivialisation
at `ι y₀`; the last vector `w y` is given in that trivialisation. -/
def pushedFamily (ι : Y → M) (y₀ : Y) (e : Fin n → Y → TangentBundle (𝓡 n) Y)
    (w : Y → ModelE n) (y : Y) : Fin (n + 1) → ModelE n :=
  Fin.snoc (α := fun _ => ModelE n)
    (fun i => tangentCoordChange (𝓑 n) (ι y) (ι y₀) (ι y) (mfderiv (𝓡 n) (𝓑 n) ι y (e i y).2))
    (w y)

/-- A frame `v` of `M` at `ι y`, read in the trivialisation at `ι y₀`. -/
def frameAlong (ι : Y → M) (y₀ : Y) (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M) (y : Y) :
    Fin (n + 1) → ModelE n :=
  fun j => tangentCoordChange (𝓑 n) (ι y) (ι y₀) (ι y) (v j (ι y)).2

/-- The determinant of `(dι e, w)` against the frame `v`, both read in the trivialisation at
`ι y₀`: the quotient of their determinants against a fixed basis `b₀` of the model space. -/
def frameDet (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) (ι : Y → M) (y₀ : Y)
    (e : Fin n → Y → TangentBundle (𝓡 n) Y) (w : Y → ModelE n)
    (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M) (y : Y) : ℝ :=
  b₀.det (pushedFamily ι y₀ e w y) / b₀.det (frameAlong ι y₀ v y)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- At the base point, the frame read in the trivialisation at its own image is the frame. -/
theorem frameAlong_self (ι : Y → M) (y₀ : Y) (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M) :
    frameAlong ι y₀ v y₀ = fun j => (v j (ι y₀)).2 := by
  funext j
  exact tangentCoordChange_self (I := 𝓑 n) (v := show ModelE n from (v j (ι y₀)).2)
    (mem_extChartAt_source (ι y₀))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- The determinant of the frame of `M` along `ι`, read in the trivialisation at `ι y₀`, is
continuous at `y₀`. -/
theorem continuousAt_frameAlong_det (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) {ι : Y → M}
    (hι : Continuous ι) {y₀ : Y} {U : Set M} (hU : U ∈ 𝓝 (ι y₀))
    {v : Fin (n + 1) → M → TangentBundle (𝓑 n) M} (hv : ∀ j, ContinuousOn (v j) U)
    (hproj : ∀ j, ∀ x ∈ U, (v j x).proj = x) :
    ContinuousAt (fun y => b₀.det (frameAlong ι y₀ v y)) y₀ :=
  continuousAt_basis_det b₀ fun j => continuousAt_frame_comp_coord hι hU (hv j) (hproj j)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- Where the frame of `M` is a basis at `ι y₀`, its determinant read in the trivialisation at
`ι y₀` does not vanish at `y₀`. -/
theorem frameAlong_det_ne_zero (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) (ι : Y → M) (y₀ : Y)
    (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M)
    (b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y₀)))
    (hb : ∀ j, b j = (v j (ι y₀)).2) : b₀.det (frameAlong ι y₀ v y₀) ≠ 0 := by
  have hfb : frameAlong ι y₀ v y₀ = ⇑b := by
    rw [frameAlong_self]
    funext j
    exact (hb j).symm
  rw [hfb]
  exact (b₀.isUnit_det b).ne_zero

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- Where the frame of `M` is a basis at `ι y₀`, its determinant read in the trivialisation at
`ι y₀` does not vanish near `y₀`. -/
theorem eventually_frameAlong_det_ne_zero (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) {ι : Y → M}
    (hι : Continuous ι) {y₀ : Y} {U : Set M} (hU : U ∈ 𝓝 (ι y₀))
    {v : Fin (n + 1) → M → TangentBundle (𝓑 n) M} (hv : ∀ j, ContinuousOn (v j) U)
    (hproj : ∀ j, ∀ x ∈ U, (v j x).proj = x)
    (b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y₀)))
    (hb : ∀ j, b j = (v j (ι y₀)).2) : ∀ᶠ y in 𝓝 y₀, b₀.det (frameAlong ι y₀ v y) ≠ 0 :=
  (continuousAt_frameAlong_det b₀ hι hU hv hproj).eventually_ne
    (frameAlong_det_ne_zero b₀ ι y₀ v b hb)

/-- The determinant of `(dι e, w)`, read in the trivialisation at `ι y₀`, is continuous at `y₀`
for a smooth `ι`, a continuous frame `e` of `Y` near `y₀` and `w` continuous at `y₀`. -/
theorem continuousAt_pushedFamily_det (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) {ι : Y → M}
    (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι) {y₀ : Y} {U : Set Y} (hU : U ∈ 𝓝 y₀)
    {e : Fin n → Y → TangentBundle (𝓡 n) Y} (he : ∀ i, ContinuousOn (e i) U)
    (hproj : ∀ i, ∀ y ∈ U, (e i y).proj = y) {w : Y → ModelE n} (hw : ContinuousAt w y₀) :
    ContinuousAt (fun y => b₀.det (pushedFamily ι y₀ e w y)) y₀ := by
  refine continuousAt_basis_det b₀ fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [pushedFamily] using hw
  · simpa [pushedFamily] using continuousAt_pushed_frame_coord hι hU (he i) (hproj i)

/-- The determinant of `(dι e, w)` against the frame `v` of `M`, both read in the trivialisation
at `ι y₀`, is continuous at `y₀`, when `v` is a basis at `ι y₀`. -/
theorem continuousAt_frameDet (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) {ι : Y → M}
    (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι) {y₀ : Y} {U' : Set Y} (hU' : U' ∈ 𝓝 y₀)
    {e : Fin n → Y → TangentBundle (𝓡 n) Y} (he : ∀ i, ContinuousOn (e i) U')
    (heproj : ∀ i, ∀ y ∈ U', (e i y).proj = y) {w : Y → ModelE n} (hw : ContinuousAt w y₀)
    {U : Set M} (hU : U ∈ 𝓝 (ι y₀)) {v : Fin (n + 1) → M → TangentBundle (𝓑 n) M}
    (hv : ∀ j, ContinuousOn (v j) U) (hvproj : ∀ j, ∀ x ∈ U, (v j x).proj = x)
    (b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y₀)))
    (hb : ∀ j, b j = (v j (ι y₀)).2) : ContinuousAt (frameDet b₀ ι y₀ e w v) y₀ :=
  (continuousAt_pushedFamily_det b₀ hι hU' he heproj hw).div
    (continuousAt_frameAlong_det b₀ hι.continuous hU hv hvproj)
    (frameAlong_det_ne_zero b₀ ι y₀ v b hb)

omit [IsManifold (𝓡 n) ∞ Y] in
/-- The quotient `frameDet` is the determinant of a basis `c = (dι e, ·)` of the tangent space at
`ι y` against the frame `b` there, when the last vector of `c`, read in the trivialisation at
`ι y₀`, is `w y` and the frame's determinant there does not vanish. -/
theorem frameDet_eq (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) (ι : Y → M) (y₀ : Y)
    (e : Fin n → Y → TangentBundle (𝓡 n) Y) (w : Y → ModelE n)
    (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M) {y : Y}
    (b c : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y))) (hb : ∀ j, b j = (v j (ι y)).2)
    (hc : ∀ i, c i.castSucc = mfderiv (𝓡 n) (𝓑 n) ι y (e i y).2)
    (hw : tangentCoordChange (𝓑 n) (ι y) (ι y₀) (ι y) (c (Fin.last n)) = w y)
    (hne : b₀.det (frameAlong ι y₀ v y) ≠ 0) : frameDet b₀ ι y₀ e w v y = b.det c := by
  set T : TangentSpace (𝓑 n) (ι y) →ₗ[ℝ] ModelE n :=
    (tangentCoordChange (𝓑 n) (ι y) (ι y₀) (ι y) : ModelE n →ₗ[ℝ] ModelE n)
  have hP : pushedFamily ι y₀ e w y = T ∘ c := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [pushedFamily, Fin.snoc_last, Function.comp_apply]
      exact hw.symm
    · simp only [pushedFamily, Fin.snoc_castSucc, Function.comp_apply, hc]
      rfl
  have hF : frameAlong ι y₀ v y = T ∘ b := by
    funext j
    simp only [frameAlong, Function.comp_apply, hb]
    rfl
  rw [hF] at hne
  rw [frameDet, hP, hF, det_comp_eq T b₀ b c, mul_div_cancel_left₀ _ hne]

/-- For orientations with continuous frames, a smooth `ι` and `w` continuous at `y₀`: there are a
frame `v` of `o` near `ι y₀` and a frame `e` of `σ` near `y₀`, each a basis of fixed sign for its
orientation wherever it is given, for which the determinant of `(dι e, w)` against `v`, read in the
trivialisation at `ι y₀`, is continuous at `y₀`, and the determinant of `v` there does not vanish
near `y₀`. -/
theorem exists_frames_continuousAt_frameDet (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) {ι : Y → M} (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι) (y₀ : Y)
    (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n)) {w : Y → ModelE n} (hw : ContinuousAt w y₀) :
    ∃ U ∈ 𝓝 (ι y₀), ∃ v : Fin (n + 1) → M → TangentBundle (𝓑 n) M, ∃ so : Bool,
      (∀ x ∈ U, ∃ b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) x),
        (∀ j, (v j x).proj = x ∧ b j = (v j x).2) ∧ (b.orientation = o.toFun x ↔ so)) ∧
    ∃ U' ∈ 𝓝 y₀, ∃ e : Fin n → Y → TangentBundle (𝓡 n) Y, ∃ sσ : Bool,
      (∀ y ∈ U', ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y),
        (∀ i, (e i y).proj = y ∧ b i = (e i y).2) ∧ (b.orientation = σ.toFun y ↔ sσ)) ∧
      ContinuousAt (frameDet b₀ ι y₀ e w v) y₀ ∧
      ∀ᶠ y in 𝓝 y₀, b₀.det (frameAlong ι y₀ v y) ≠ 0 := by
  obtain ⟨U, hU, v, hv, so, hvb⟩ := o.exists_frame (ι y₀)
  obtain ⟨U', hU', e, he, sσ, heb⟩ := σ.exists_frame y₀
  have hvproj : ∀ j, ∀ x ∈ U, (v j x).proj = x := fun j x hx => by
    obtain ⟨b, hb, -⟩ := hvb x hx
    exact (hb j).1
  have heproj : ∀ i, ∀ y ∈ U', (e i y).proj = y := fun i y hy => by
    obtain ⟨b, hb, -⟩ := heb y hy
    exact (hb i).1
  obtain ⟨b, hb, -⟩ := hvb (ι y₀) (mem_of_mem_nhds hU)
  have hb' : ∀ j, b j = (v j (ι y₀)).2 := fun j => (hb j).2
  exact ⟨U, hU, v, so, hvb, U', hU', e, sσ, heb,
    continuousAt_frameDet b₀ hι hU' he heproj hw hU hv hvproj b hb',
    eventually_frameAlong_det_ne_zero b₀ hι.continuous hU hv hvproj b hb'⟩

end Half

end NormalSide
