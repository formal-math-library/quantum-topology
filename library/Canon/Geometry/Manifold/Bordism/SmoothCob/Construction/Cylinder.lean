import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Reparam


open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SmoothCob

namespace SumObject

variable {n : ℕ}

def CylinderUnique (n : ℕ) : Prop :=
  ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (V V' : Cobordism Y₀ Y₁) (φ : Y₀ → Y₁),
    Function.Surjective φ → V.IsMappingCylinderFun φ → V'.IsMappingCylinderFun φ →
      V.Diffeomorphic V'

def CylinderOrientation (n : ℕ) : Prop :=
  ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (V V' : Cobordism Y₀ Y₁) (φ : Y₀ → Y₁)
    (F : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) V.W ∞)
    (F' : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) V'.W ∞),
    (∀ y, F (y, 0) = V.inclIn y) → (∀ y, F (y, 1) = V.inclOut (φ y)) →
    (∀ y, F' (y, 0) = V'.inclIn y) → (∀ y, F' (y, 1) = V'.inclOut (φ y)) →
    V.orientation.IsPreservedBy V'.orientation (F.symm.trans F')

theorem cylinderUnique_of_orientation (h : CylinderOrientation.{u} n) :
    CylinderUnique.{u} n := by
  intro Y₀ Y₁ V V' φ hφ ⟨F, h0, h1⟩ ⟨F', h0', h1'⟩
  refine ⟨F.symm.trans F', h V V' φ F F' h0 h1 h0' h1', funext fun y => ?_, funext fun y => ?_⟩
  · change F' (F.symm (V.inclIn y)) = V'.inclIn y
    rw [← h0 y, F.symm_apply_apply, h0' y]
  · obtain ⟨y₀, rfl⟩ := hφ y
    change F' (F.symm (V.inclOut (φ y₀))) = V'.inclOut (φ y₀)
    rw [← h1 y₀, F.symm_apply_apply, h1' y₀]

end SumObject

namespace OrientLocal
open Filter

section Pres

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {m : ℕ}

def PresAt (o : TangentOrientation I M m) (o' : TangentOrientation I N m) (f : M → N)
    (x : M) : Prop :=
  ∀ (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (b' : Module.Basis (Fin m) ℝ (TangentSpace I (f x))),
    (∀ i, b' i = mfderiv I I f x (b i)) →
      (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (f x))

theorem presAt_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) (x : M) (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x))
    (hL : ∀ v, L v = mfderiv I I f x v) :
    PresAt o o' f x ↔ Orientation.map (Fin m) L (o.toFun x) = o'.toFun (f x) := by
  constructor
  · intro H
    obtain ⟨U, hU, v, -, s, h⟩ := o.exists_frame x
    obtain ⟨b, -, -⟩ := h x (mem_of_mem_nhds hU)
    have key := H b (b.map L) (fun i => by simp [hL])
    rw [Module.Basis.orientation_map] at key
    rcases b.orientation_eq_or_eq_neg (o.toFun x) with h1 | h1
    · rw [h1]; exact (key.1 h1.symm)
    · rcases (b.map L).orientation_eq_or_eq_neg (o'.toFun (f x)) with h2 | h2
      · rw [Module.Basis.orientation_map] at h2
        exact absurd (h1.trans (congrArg Neg.neg (key.2 h2.symm))).symm
          (fun h => Module.Ray.ne_neg_self _ h.symm)
      · rw [h2, h1, Orientation.map_neg, Module.Basis.orientation_map]
  · intro H b b' hb
    have hb' : b' = b.map L := by
      ext i; simp [hb, hL]
    rw [hb', Module.Basis.orientation_map, ← H]
    exact (Orientation.map (Fin m) L).injective.eq_iff.symm

end Pres

theorem of_locally_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P : X → Prop) (h : ∀ x, ∀ᶠ z in 𝓝 x, (P z ↔ P x)) {a : X} (ha : P a) (b : X) : P b := by
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun x => by
    filter_upwards [h x] with z hz using propext hz
  exact hP.apply_eq_of_preconnectedSpace a b ▸ ha

section LocalOrient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {m : ℕ}

theorem continuousAt_det {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : Module.Basis (Fin m) ℝ F) (u : X → Fin m → F)
    {x₀ : X} (h : ∀ i, ContinuousAt (fun z => u z i) x₀) :
    ContinuousAt (fun z => B.det (u z)) x₀ := by
  have := Module.Finite.of_basis B
  simp only [Module.Basis.det_apply]
  have hd : Continuous fun M : Matrix (Fin m) (Fin m) ℝ => M.det := continuous_id.matrix_det
  refine hd.continuousAt.comp (f := fun z => B.toMatrix (u z)) (continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ?_)
  simp only [Module.Basis.toMatrix_apply]
  exact (LinearMap.continuous_of_finiteDimensional (B.coord i)).continuousAt.comp (h j)

theorem eventually_pos_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x₀ : X}
    (hg : ContinuousAt g x₀) (h0 : g x₀ ≠ 0) : ∀ᶠ z in 𝓝 x₀, (0 < g z ↔ 0 < g x₀) := by
  rcases h0.lt_or_gt with h | h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with z hz
    exact ⟨fun h' => absurd hz (not_lt.2 h'.le), fun h' => absurd h (not_lt.2 h'.le)⟩
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with z hz
    exact ⟨fun _ => h, fun _ => hz⟩

theorem orientation_eq_iff_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) (ω₁ ω₂ r : Orientation ℝ V (Fin m)) :
    ω₁ = ω₂ ↔ (ω₁ = r ↔ ω₂ = r) := by
  have hn : ∀ x : Orientation ℝ V (Fin m), x ≠ -x := Module.Ray.ne_neg_self
  rcases b.orientation_eq_or_eq_neg ω₁ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg ω₂ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg r with rfl | rfl <;>
  simp [hn, (hn _).symm]

theorem iff_aux (p q : Prop) : p ↔ ((p ↔ q) ↔ q) := by tauto

theorem eventually_presAt_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (φ : M → N) (hφ : ContMDiff I I ∞ φ) (x₀ : M)
    (hL : ∀ᶠ z in 𝓝 x₀, ∃ L : TangentSpace I z ≃ₗ[ℝ] TangentSpace I (φ z),
      ∀ v, L v = mfderiv I I φ z v) :
    ∀ᶠ z in 𝓝 x₀, (PresAt o o' φ z ↔ PresAt o o' φ x₀) := by
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  obtain ⟨U', hU', v', hv', s', h'⟩ := o'.exists_frame (φ x₀)
  set e' := trivializationAt E (TangentSpace I) (φ x₀) with he'
  have hbase : φ x₀ ∈ e'.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (φ x₀)
  let u : M → Fin m → E := fun z i => (e' (tangentMap I I φ (v i z))).2
  let u' : M → Fin m → E := fun z i => (e' (v' i (φ z))).2
  obtain ⟨b₀, -, -⟩ := h x₀ (mem_of_mem_nhds hU)
  let B0 : Module.Basis (Fin m) ℝ E := b₀
  have key : ∀ z, z ∈ U → φ z ∈ U' → φ z ∈ e'.baseSet →
      (∃ L : TangentSpace I z ≃ₗ[ℝ] TangentSpace I (φ z), ∀ v, L v = mfderiv I I φ z v) →
      ∃ d d' : Module.Basis (Fin m) ℝ E, ⇑d = u z ∧ ⇑d' = u' z ∧
      (PresAt o o' φ z ↔
        ((s = true ↔ 0 < B0.det (u z)) ↔ (s' = true ↔ 0 < B0.det (u' z)))) := by
    intro z hz hz' hzb ⟨L, hLv⟩
    obtain ⟨b, hbv, hbs⟩ := h z hz
    obtain ⟨b', hbv', hbs'⟩ := h' (φ z) hz'
    let T := (e'.continuousLinearEquivAt ℝ (φ z) hzb).toLinearEquiv
    have hd : ⇑((b.map L).map T) = u z := by
      funext i
      simp only [Module.Basis.map_apply, u]
      obtain ⟨hp, hb⟩ := hbv i
      erw [hb, hLv]
      generalize v i z = p at hp ⊢
      obtain ⟨q, w⟩ := p
      cases hp
      rfl
    have hd' : ⇑(b'.map T) = u' z := by
      funext i
      simp only [Module.Basis.map_apply, u']
      obtain ⟨hp, hb⟩ := hbv' i
      rw [hb]
      generalize v' i (φ z) = p at hp ⊢
      obtain ⟨q, w⟩ := p
      cases hp
      rfl
    refine ⟨_, _, hd, hd', ?_⟩
    rw [presAt_iff o o' φ z L hLv, ← (Orientation.map (Fin m) T).injective.eq_iff,
      orientation_eq_iff_iff B0 _ _ B0.orientation]
    have e1 := orientation_eq_iff_iff B0 (Orientation.map (Fin m) T
      (Orientation.map (Fin m) L (o.toFun z))) ((b.map L).map T).orientation B0.orientation
    have e2 := orientation_eq_iff_iff B0 (Orientation.map (Fin m) T (o'.toFun (φ z)))
      (b'.map T).orientation B0.orientation
    have g1 : Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun z)) =
        ((b.map L).map T).orientation ↔ s = true := by
      rw [Module.Basis.orientation_map, Module.Basis.orientation_map,
        (Orientation.map (Fin m) T).injective.eq_iff,
        (Orientation.map (Fin m) L).injective.eq_iff, eq_comm, hbs]
    have g2 : Orientation.map (Fin m) T (o'.toFun (φ z)) = (b'.map T).orientation ↔ s' = true := by
      rw [Module.Basis.orientation_map, (Orientation.map (Fin m) T).injective.eq_iff, eq_comm,
        hbs']
    have f1 := B0.orientation_eq_iff_det_pos ((b.map L).map T)
    have f2 := B0.orientation_eq_iff_det_pos (b'.map T)
    rw [hd, eq_comm] at f1
    rw [hd', eq_comm] at f2
    have k1 : Orientation.map (Fin m) T (Orientation.map (Fin m) L (o.toFun z)) = B0.orientation
        ↔ (s = true ↔ 0 < B0.det (u z)) := by
      rw [← g1, ← f1, e1]; exact iff_aux _ _
    have k2 : Orientation.map (Fin m) T (o'.toFun (φ z)) = B0.orientation
        ↔ (s' = true ↔ 0 < B0.det (u' z)) := by
      rw [← g2, ← f2, e2]; exact iff_aux _ _
    rw [k1, k2]
  have hu : ∀ i, ContinuousAt (fun z => u z i) x₀ := fun i => by
    have h1 : ContinuousAt (v i) x₀ := (hv i).continuousAt hU
    have h2 := (hφ.continuous_tangentMap (by simp)).continuousAt (x := v i x₀)
    have hp : (v i x₀).proj = x₀ := by
      obtain ⟨b, hbv, -⟩ := h x₀ (mem_of_mem_nhds hU); exact (hbv i).1
    have h3 : ContinuousAt e' (tangentMap I I φ (v i x₀)) :=
      e'.continuousAt (e'.mem_source.2 (by simp [tangentMap, hp, hbase]))
    exact (h3.comp_of_eq (h2.comp h1) rfl).snd
  have hu' : ∀ i, ContinuousAt (fun z => u' z i) x₀ := fun i => by
    have h1 : ContinuousAt (v' i) (φ x₀) := (hv' i).continuousAt hU'
    have hp : (v' i (φ x₀)).proj = φ x₀ := by
      obtain ⟨b, hbv, -⟩ := h' (φ x₀) (mem_of_mem_nhds hU'); exact (hbv i).1
    have h3 : ContinuousAt e' (v' i (φ x₀)) :=
      e'.continuousAt (e'.mem_source.2 (by rw [hp]; exact hbase))
    exact (h3.comp_of_eq (h1.comp hφ.continuous.continuousAt) rfl).snd
  have hV : ∀ᶠ z in 𝓝 x₀, z ∈ U ∧ φ z ∈ U' ∧ φ z ∈ e'.baseSet :=
    (Filter.inter_mem hU (Filter.inter_mem (hφ.continuous.continuousAt.preimage_mem_nhds hU')
      (hφ.continuous.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hbase))))
  obtain ⟨d, d', hd, hd', hx₀⟩ := key x₀ (mem_of_mem_nhds hU) (mem_of_mem_nhds hU') hbase
    hL.self_of_nhds
  have g0 : B0.det (u x₀) ≠ 0 := hd ▸ (B0.isUnit_det d).ne_zero
  have g0' : B0.det (u' x₀) ≠ 0 := hd' ▸ (B0.isUnit_det d').ne_zero
  filter_upwards [hV, hL, eventually_pos_iff (continuousAt_det B0 u hu) g0,
    eventually_pos_iff (continuousAt_det B0 u' hu') g0'] with z hz hLz hg hg'
  obtain ⟨-, -, -, -, hz'⟩ := key z hz.1 hz.2.1 hz.2.2 hLz
  rw [hz', hx₀, hg, hg']

end LocalOrient

theorem isPreservedBy_of_inclIn {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold n}
    (V V' : ClosedOrientedManifold.Cobordism Y₀ Y₁)
    (F : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (Y₀ × unitInterval) V.W ∞)
    (Φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) V.W V'.W ∞)
    (h0 : ∀ y, F (y, 0) = V.inclIn y)
    (hin : ∀ y, PresAt V.orientation V'.orientation Φ (V.inclIn y)) :
    V.orientation.IsPreservedBy V'.orientation Φ := by
  intro x
  change PresAt V.orientation V'.orientation Φ x
  have hloc : ∀ z, ∀ᶠ w in 𝓝 z, (PresAt V.orientation V'.orientation Φ w ↔
      PresAt V.orientation V'.orientation Φ z) := fun z =>
    eventually_presAt_iff _ _ Φ Φ.contMDiff z (Eventually.of_forall fun w =>
      ⟨(Φ.mfderivToContinuousLinearEquiv (by simp) w).toLinearEquiv, fun _ => rfl⟩)
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨⟨y, t⟩, rfl⟩ := F.toEquiv.surjective x
  have hγ : Continuous fun s : unitInterval => F (y, s) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  refine of_locally_const (fun s => PresAt V.orientation V'.orientation Φ (F (y, s)))
    (fun s => hγ.continuousAt.eventually (hloc _)) (a := 0) ?_ t
  rw [h0 y]
  exact hin y

end OrientLocal

namespace SumObject

variable {n : ℕ}

def CylinderOrientationIn (n : ℕ) : Prop :=
  ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (V V' : Cobordism Y₀ Y₁) (φ : Y₀ → Y₁)
    (F : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) V.W ∞)
    (F' : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) V'.W ∞),
    (∀ y, F (y, 0) = V.inclIn y) → (∀ y, F (y, 1) = V.inclOut (φ y)) →
    (∀ y, F' (y, 0) = V'.inclIn y) → (∀ y, F' (y, 1) = V'.inclOut (φ y)) →
    ∀ y, OrientLocal.PresAt V.orientation V'.orientation (F.symm.trans F') (V.inclIn y)

theorem cylinderOrientation_of_in (h : CylinderOrientationIn.{u} n) :
    CylinderOrientation.{u} n :=
  fun V V' φ F F' h0 h1 h0' h1' =>
    OrientLocal.isPreservedBy_of_inclIn V V' F (F.symm.trans F') h0 (h V V' φ F F' h0 h1 h0' h1')

local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)

lemma cyl_inward_coord {W : Type*} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] (x z : W) (hz : z ∈ (chartAt (ℍ n) x).source) :
    0 ≤ (extChartAt (𝓑 n) x z).2 0 ∧
      (z ∈ (𝓑 n).interior W ↔ 0 < (extChartAt (𝓑 n) x z).2 0) := by
  have hr : extChartAt (𝓑 n) x z ∈ range (𝓑 n) :=
    extChartAt_target_subset_range x ((extChartAt (𝓑 n) x).map_source (by simpa using hz))
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hr
  refine ⟨hr.2, ?_⟩
  have hi : interior (range (𝓑 n)) = univ ×ˢ {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} := by
    have h1 : interior {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} = {y | 0 < y 0} := by
      rw [← range_modelWithCornersEuclideanHalfSpace]
      exact interior_range_modelWithCornersEuclideanHalfSpace 1
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n), interior_univ,
      range_modelWithCornersEuclideanHalfSpace, h1]
  have := (𝓑 n).mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (ℍ n) z) (chart_mem_atlas (ℍ n) x) (mem_chart_source (ℍ n) z) hz
  have hx' : (chartAt (ℍ n) x).extend (𝓑 n) z ∈ interior ((chartAt (ℍ n) x).extend (𝓑 n)).target
      ↔ (chartAt (ℍ n) x).extend (𝓑 n) z ∈ interior (range (𝓑 n)) := by
    have hm := ((chartAt (ℍ n) x).extend (𝓑 n)).map_source
      (by rwa [(chartAt (ℍ n) x).extend_source])
    rw [(chartAt (ℍ n) x).extend_target] at hm
    rw [(chartAt (ℍ n) x).extend_target, interior_inter,
      ((chartAt (ℍ n) x).open_target.preimage (𝓑 n).continuous_symm).interior_eq, mem_inter_iff]
    exact and_iff_right hm.1
  rw [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.isInteriorPoint_iff]
  show (chartAt (ℍ n) z).extend (𝓑 n) z ∈ interior ((chartAt (ℍ n) z).extend (𝓑 n)).target ↔ _
  rw [this, hx', hi]
  simp [extChartAt]

lemma cyl_mem_range (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    q ∈ range (𝓑 n) ↔ 0 ≤ q.2 0 := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n),
    range_modelWithCornersEuclideanHalfSpace]
  simp

lemma cyl_deriv_pos {W : Type*} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] {f : W → ℝ} {x : W}
    {L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ}
    (hf : HasMFDerivAt (𝓑 n) 𝓘(ℝ) f x L) (h0 : f x = 0) (hnn : ∀ᶠ z in 𝓝 x, 0 ≤ f z)
    (hL : L ≠ 0) :
    0 < L ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
  set p := extChartAt (𝓑 n) x x
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓑 n) 𝓘(ℝ) x f) (range (𝓑 n)) p := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓑 n) x] at hnn
    filter_upwards [hnn] with q hq
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id, p, extChartAt_to_inv, h0]
    exact hq
  have hp : 0 ≤ p.2 0 := (cyl_mem_range p).1 (extChartAt_target_subset_range x
    (mem_extChartAt_target x))
  have hconv : Convex ℝ (range (𝓑 n)) := by
    intro a ha b hb s t hs ht hst
    rw [cyl_mem_range] at ha hb ⊢
    simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  have key : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      0 ≤ p.2 0 + w.2 0 → 0 ≤ L w := by
    intro w hw
    refine hmin.hasFDerivWithinAt_nonneg hf.2 (mem_posTangentConeAt_of_segment_subset
      (hconv.segment_subset ((cyl_mem_range p).2 hp) ?_))
    rw [cyl_mem_range]
    simpa using hw
  have hu : ∀ u : EuclideanSpace ℝ (Fin n), L (u, 0) = 0 := by
    intro u
    have h1 := key (u, 0) (by simpa using hp)
    have h2 := key (-u, 0) (by simpa using hp)
    have h3 : L (-u, 0) = - L (u, 0) := by
      rw [← map_neg]; congr 1; simp
    linarith
  have hv := key ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    (by simp; linarith)
  refine lt_of_le_of_ne hv fun h => hL (ContinuousLinearMap.ext fun w => ?_)
  have hw : w = (w.1, 0) +
      (w.2 0) • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i
    simp
  rw [hw, map_add, map_smul, hu, ← h]
  simp

theorem cyl_inward {W X : Type*} [TopologicalSpace W] [ChartedSpace (ℍ n) W]
    [IsManifold (𝓑 n) ∞ W] [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
    {G : W → X} {x : W} (hG : MDifferentiableAt (𝓑 n) (𝓑 n) G x)
    (hs : Function.Surjective (mfderiv (𝓑 n) (𝓑 n) G x)) (hx : G x ∈ (𝓑 n).boundary X) :
    0 < (mfderiv (𝓑 n) (𝓑 n) G x
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)).2 0 := by
  let κ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hed : HasMFDerivAt (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓑 n) (G x)) (G x) (ContinuousLinearMap.id ℝ _) := by
    rw [← mfderiv_extChartAt_self]
    exact (mdifferentiableAt_extChartAt (mem_chart_source _ _)).hasMFDerivAt
  have hf := (κ.hasMFDerivAt (x := extChartAt (𝓑 n) (G x) (G x))).comp x
    (hed.comp x hG.hasMFDerivAt)
  have key := cyl_deriv_pos hf ?_ ?_ ?_
  · exact key
  · have h := cyl_inward_coord (n := n) (G x) (G x) (mem_chart_source _ _)
    have hni : G x ∉ (𝓑 n).interior X := fun hi =>
      ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint (G x)).1 hi hx
    rw [h.2] at hni
    show (extChartAt (𝓑 n) (G x) (G x)).2 0 = 0
    linarith [not_lt.1 hni, h.1]
  · have hs' : (chartAt (ℍ n) (G x)).source ∈ 𝓝 (G x) :=
      (chartAt (ℍ n) (G x)).open_source.mem_nhds (mem_chart_source _ (G x))
    filter_upwards [hG.continuousAt.preimage_mem_nhds hs'] with p hp
    exact (cyl_inward_coord (n := n) (G x) (G p) hp).1
  · intro h0
    obtain ⟨w, hw⟩ := hs ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    have h1 := congrArg (fun L : _ →L[ℝ] ℝ => L w) h0
    have h2 : κ (mfderiv (𝓑 n) (𝓑 n) G x w) = 0 := h1
    erw [hw] at h2
    simp [κ] at h2

theorem cyl_tangent {Y : ClosedOrientedManifold.{u} n} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W] {ι : Y → W} {y : Y}
    (hι : MDifferentiableAt (𝓡 n) (𝓑 n) ι y) (hb : ∀ z, ι z ∈ (𝓑 n).boundary W)
    (u : EuclideanSpace ℝ (Fin n)) : (mfderiv (𝓡 n) (𝓑 n) ι y u).2 0 = 0 := by
  let κ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hed : HasMFDerivAt (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓑 n) (ι y)) (ι y) (ContinuousLinearMap.id ℝ _) := by
    rw [← mfderiv_extChartAt_self]
    exact (mdifferentiableAt_extChartAt (mem_chart_source _ _)).hasMFDerivAt
  have hf := (κ.hasMFDerivAt (x := extChartAt (𝓑 n) (ι y) (ι y))).comp y
    (hed.comp y hι.hasMFDerivAt)
  have hs' : (chartAt (ℍ n) (ι y)).source ∈ 𝓝 (ι y) :=
    (chartAt (ℍ n) (ι y)).open_source.mem_nhds (mem_chart_source _ (ι y))
  have hev : (κ ∘ extChartAt (𝓑 n) (ι y) ∘ ι) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hι.continuousAt.preimage_mem_nhds hs'] with z hz
    have h := cyl_inward_coord (n := n) (ι y) (ι z) hz
    have hni : ι z ∉ (𝓑 n).interior W := fun hi =>
      ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint (ι z)).1 hi (hb z)
    rw [h.2] at hni
    show (extChartAt (𝓑 n) (ι y) (ι z)).2 0 = 0
    linarith [not_lt.1 hni, h.1]
  have h1 := hf.mfderiv
  rw [hev.mfderiv_eq, mfderiv_const] at h1
  have h2 := ContinuousLinearMap.ext_iff.1 h1 u
  exact h2.symm

theorem cyl_presAt_of_basis {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I 1 N] {m : ℕ} (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) (x : M) (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x))
    (hL : ∀ v, L v = mfderiv I I f x v) (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (h : b.orientation = o.toFun x ↔ (b.map L).orientation = o'.toFun (f x)) :
    OrientLocal.PresAt o o' f x := by
  rw [OrientLocal.presAt_iff o o' f x L hL]
  rw [Module.Basis.orientation_map] at h
  rcases b.orientation_eq_or_eq_neg (o.toFun x) with h1 | h1
  · rw [h1]; exact h.1 h1.symm
  · rcases (b.map L).orientation_eq_or_eq_neg (o'.toFun (f x)) with h2 | h2
    · rw [Module.Basis.orientation_map] at h2
      exact absurd (h1.trans (congrArg Neg.neg (h.2 h2.symm))).symm
        (fun h => Module.Ray.ne_neg_self _ h.symm)
    · rw [h2, h1, Orientation.map_neg, Module.Basis.orientation_map]

theorem cyl_or_congr {M : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M] (o : TangentOrientation (𝓑 n) M (n + 1)) {p q : M} (h : p = q)
    (a : Orientation ℝ (TangentSpace (𝓑 n) p) (Fin (n + 1))) :
    a = o.toFun p ↔ a = o.toFun q := by
  subst h; rfl

theorem cyl_injective {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (V : Cobordism Y₀ Y₁)
    (F : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) V.W ∞)
    (h0 : ∀ y, F (y, 0) = V.inclIn y) (y : Y₀) :
    Function.Injective (mfderiv (𝓡 n) (𝓑 n) V.inclIn y) := by
  have hs : HasMFDerivAt (𝓡 n) (𝓑 n) (fun y : Y₀ => (y, (0 : unitInterval))) y
      ((ContinuousLinearMap.id ℝ _).prod 0) :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const _ _)
  have hF : MDifferentiableAt (𝓑 n) (𝓑 n) F (y, 0) := F.contMDiff.mdifferentiableAt (by simp)
  have h := hF.hasMFDerivAt.comp y hs
  have he : (F ∘ fun y : Y₀ => (y, (0 : unitInterval))) = V.inclIn := funext h0
  rw [he] at h
  rw [h.mfderiv]
  intro u v huv
  have h2 := (F.mfderivToContinuousLinearEquiv (by simp) (y, 0)).injective huv
  exact congrArg Prod.fst h2

theorem cylinderOrientationIn : CylinderOrientationIn.{u} n := by
  intro Y₀ Y₁ V V' φ F F' h0 h1 h0' h1' y
  set Φ := F.symm.trans F' with hΦ
  have hΦι : ∀ z, Φ (V.inclIn z) = V'.inclIn z := fun z => by
    show F' (F.symm (V.inclIn z)) = _
    rw [← h0 z, F.symm_apply_apply, h0' z]
  have hΦx := hΦι y
  let L := (Φ.mfderivToContinuousLinearEquiv (by simp) (V.inclIn y)).toLinearEquiv
  have hL : ∀ v, L v = mfderiv (𝓑 n) (𝓑 n) Φ (V.inclIn y) v := fun _ => rfl
  have hι := V.isSmoothEmbedding_inclIn.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hΦd : MDifferentiableAt (𝓑 n) (𝓑 n) Φ (V.inclIn y) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hinj := cyl_injective V F h0 y
  have hb : ∀ z, V.inclIn z ∈ (𝓑 n).boundary V.W := fun z => V.range_union ▸ Or.inl ⟨z, rfl⟩
  have hb' : ∀ z, V'.inclIn z ∈ (𝓑 n).boundary V'.W :=
    fun z => V'.range_union ▸ Or.inl ⟨z, rfl⟩
  let e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let w : TangentSpace (𝓑 n) (V.inclIn y) :=
    ((0 : EuclideanSpace ℝ (Fin n)), -EuclideanSpace.single 0 1)
  let d : Fin n → TangentSpace (𝓑 n) (V.inclIn y) :=
    fun i => mfderiv (𝓡 n) (𝓑 n) V.inclIn y (e i)
  let vv : Fin (n + 1) → TangentSpace (𝓑 n) (V.inclIn y) := Fin.snoc d w
  have hli : LinearIndependent ℝ vv := by
    rw [linearIndependent_finSnoc]
    refine ⟨e.linearIndependent.map' (mfderiv (𝓡 n) (𝓑 n) V.inclIn y).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj), fun hw => ?_⟩
    let κ : TangentSpace (𝓑 n) (V.inclIn y) →ₗ[ℝ] ℝ :=
      ((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ _ _)).toLinearMap
    have hsub : Submodule.span ℝ (range d) ≤ LinearMap.ker κ := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact cyl_tangent hι hb (e i))
    have h3 : κ w = 0 := hsub hw
    change (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 at h3
    simp at h3
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by
    show Fintype.card (Fin (n + 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
    simp)
  have hc : ∀ i, c i = vv i := fun i => by simp [c]
  have hvl : vv (Fin.last n) = w := by simp [vv]
  have hvc : ∀ i, vv i.castSucc = d i := fun i => by simp [vv]
  refine cyl_presAt_of_basis _ _ Φ (V.inclIn y) L hL c ?_
  have hch : ∀ u, mfderiv (𝓑 n) (𝓑 n) Φ (V.inclIn y) (mfderiv (𝓡 n) (𝓑 n) V.inclIn y u) =
      mfderiv (𝓡 n) (𝓑 n) V'.inclIn y u := fun u => by
    have hcomp := mfderiv_comp y hΦd hι
    rw [show Φ ∘ V.inclIn = V'.inclIn from funext hΦι] at hcomp
    rw [hcomp]; rfl
  have hpos := cyl_inward hΦd (Φ.mfderivToContinuousLinearEquiv (by simp) (V.inclIn y)).surjective
    (hΦx ▸ hb' y)
  have hV := V.isBoundaryOrientation_in y c e (fun i => by rw [hc, hvc]) (by
    rw [hc, hvl]
    change (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 0
    simp)
  have hw : w = -((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) :=
    Prod.ext (by simp [w]) rfl
  have hneg : mfderiv (𝓑 n) (𝓑 n) Φ (V.inclIn y) w = -(mfderiv (𝓑 n) (𝓑 n) Φ (V.inclIn y)
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)) := by
    rw [hw]; exact map_neg _ _
  have hV' := V'.isBoundaryOrientation_in y (c.map L) e (fun i => by
      show L (c i.castSucc) = _
      rw [hc, hvc, hL]
      exact hch (e i)) (by
      show (L (c (Fin.last n))).2 0 < 0
      rw [hc, hvl, hL, hneg]
      exact neg_neg_of_pos hpos)
  rw [hV, ← hV']
  exact cyl_or_congr V'.orientation hΦx.symm _

theorem cylinderUnique : CylinderUnique.{u} n :=
  cylinderUnique_of_orientation (cylinderOrientation_of_in cylinderOrientationIn)

end SumObject

end SmoothCob
