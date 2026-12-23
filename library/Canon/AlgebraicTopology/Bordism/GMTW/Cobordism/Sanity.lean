import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.Lemmas.Manifold.SphereBand
import Canon.Lemmas.Topology.TopCatCoend

/-!
# Tests of the cobordism category of Galatius–Madsen–Tillmann–Weiss

Objects lie at one time and contain the time direction in their planes; a point is an object over
the time line and not over a spatial line; the interval over it is a morphism in one direction
only, and intervals cut at any increasing times are strings with restrictions as faces; the
`0`-simplices are the objects, and a morphism joins its ends in the classifying space, on which
the time is a continuous surjective function.
-/

noncomputable section

namespace GMTW.CobordismSanity

open CategoryTheory Limits Manifold Opposite Set Topology
open scoped ContDiff Simplicial

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- Coordinate `0` of `ℝ^∞` is the time, the coordinates of `ℝ^N` follow. -/
theorem ambient_apply (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    time (ambient N (v, t)) = t ∧ ∀ i : Fin N, ambient N (v, t) (i.val + 1) = v i := by
  refine ⟨?_, fun i => ?_⟩
  · simp [time, ambient, Finsupp.mapDomain_of_notMem_range]
  · simp [ambient, Finsupp.mapDomain_apply Nat.succ_injective, TopCat.finiteCoordinates_apply]

/-- An object lies at its time. -/
theorem time_of_isObject {o : ℝ × Set ((ℕ →₀ ℝ) × X)} (h : IsObject θ o) {p} (hp : p ∈ o.2) :
    time p.1 = o.1 := by
  obtain ⟨N, M, _, _, _, _, q, rfl⟩ := h
  obtain ⟨m, rfl⟩ := hp
  exact (ambient_apply N _ _).1

/-- The planes of an object contain the time direction. -/
theorem single_mem_of_isObject {o : ℝ × Set ((ℕ →₀ ℝ) × X)} (h : IsObject θ o) {p}
    (hp : p ∈ o.2) : Finsupp.single 0 1 ∈ plane θ p.2 := by
  obtain ⟨N, M, _, _, _, _, q, rfl⟩ := h
  obtain ⟨m, rfl⟩ := hp
  rw [q.2 m]
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- An object carries one value of the structure at each of its points. -/
theorem isObject_functional {o : ℝ × Set ((ℕ →₀ ℝ) × X)} (h : IsObject θ o) {p : ℕ →₀ ℝ}
    {x y : X} (hx : (p, x) ∈ o.2) (hy : (p, y) ∈ o.2) : x = y := by
  obtain ⟨N, M, _, _, _, _, q, rfl⟩ := h
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', hm'⟩ := hy
  obtain ⟨hp, hgx⟩ := Prod.ext_iff.1 hm
  obtain ⟨hp', hgy⟩ := Prod.ext_iff.1 hm'
  have : m = m' := by
    refine q.1.2.1.2.isEmbedding.injective ((WithLp.ext_iff _).2 (funext fun i => ?_))
    have e := DFunLike.congr_fun (hp.trans hp'.symm) (i.val + 1)
    rwa [(ambient_apply N _ _).2, (ambient_apply N _ _).2] at e
  exact (hgx.symm.trans (congrArg q.1.2.2 this)).trans hgy

/-- A line of `ℝ^∞`. -/
def axis (i : ℕ) : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const Unit ⟨Submodule.span ℝ {Finsupp.single i 1}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (by simp)]⟩

/-- The segment of the time axis between two times, over the only point of `Unit`. -/
def segment (a b : ℝ) : Set ((ℕ →₀ ℝ) × Unit) :=
  {p | ∃ t ∈ Icc a b, p.1 = Finsupp.single 0 t}

theorem ambient_zero (v : EuclideanSpace ℝ (Fin 0)) (t : ℝ) :
    ambient 0 (v, t) = Finsupp.single 0 t := by
  rw [Subsingleton.elim v 0]; simp [ambient]

instance : CompactSpace (EuclideanSpace ℝ (Fin (1 - 1))) :=
  Finite.compactSpace (X := EuclideanSpace ℝ (Fin 0))

/-- The parameters of the point at time `a`: the point of `ℝ⁰` as a closed manifold in `ℝ⁰`. -/
def pointParam (a : ℝ) : ObjectParam (axis 0) 0 (EuclideanSpace ℝ (Fin (1 - 1))) :=
  ⟨(a, ⟨⟨id, contMDiff_id⟩, IsSmoothEmbedding.id⟩, ContinuousMap.const _ ()), fun m => by
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rintro _ ⟨v, -, rfl⟩
    rw [show v = (0 : EuclideanSpace ℝ (Fin 0)) from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _]
    simp [ambient_zero]⟩

theorem graph_pointParam (a : ℝ) : (pointParam a).graph = (a, segment a a) := by
  refine Prod.ext rfl ?_
  ext ⟨p, u⟩
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨a, ⟨le_rfl, le_rfl⟩, (Prod.ext_iff.1 hm).1.symm.trans (ambient_zero _ _)⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨0, Prod.ext ((ambient_zero _ _).trans (by
      show Finsupp.single 0 a = p
      rw [show p = _ from hp, le_antisymm ht.2 ht.1])) rfl⟩

/-- A point is an object over the time line. -/
theorem isObject_point (a : ℝ) : IsObject (axis 0) (a, segment a a) :=
  ⟨0, _, inferInstance, inferInstance, inferInstance, inferInstance, pointParam a,
    graph_pointParam a⟩

/-- Over a spatial line the point is no object. -/
theorem not_isObject_point (a : ℝ) : ¬ IsObject (axis 1) (a, segment a a) := fun h => by
  have h' := single_mem_of_isObject _ h (p := (Finsupp.single 0 a, ())) ⟨a, ⟨le_rfl, le_rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show Finsupp.single 0 (1 : ℝ) ∈
    Submodule.span ℝ {Finsupp.single 1 (1 : ℝ)} from h')
  have := DFunLike.congr_fun hc 0
  simp at this

/-- Two times are no object. -/
theorem not_isObject_segment {a b : ℝ} (h : a < b) : ¬ IsObject (axis 0) (a, segment a b) :=
  fun ho => absurd (time_of_isObject _ ho (p := (Finsupp.single 0 b, ())) ⟨b, ⟨h.le, le_rfl⟩, rfl⟩)
    (by simpa [time] using h.ne')

/-- The inclusion of the unit interval as the time axis of `ℝ⁰ × ℝ`. -/
def vertical (s : Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 0) × ℝ := (0, s.1)

theorem contMDiff_vertical :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) ∞ vertical :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).contMDiff.comp contMDiff_subtypeVal_Icc

/-- The differential of the vertical interval. -/
theorem mfderiv_vertical (s : Icc (0 : ℝ) 1) (v : TangentSpace (𝓡∂ 1) s) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) vertical s v =
      ((0, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s v) :
        EuclideanSpace ℝ (Fin 0) × ℝ) := by
  let L := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ
  show mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) (L ∘ Subtype.val) s v = _
  rw [mfderiv_comp s L.differentiableAt.mdifferentiableAt
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- The differential of the inclusion of the unit interval is injective. -/
theorem injective_mfderiv_val_Icc (s : Icc (0 : ℝ) 1) : Function.Injective
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s) := by
  set D := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s
  have h1 := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := (1 : ℝ)) s
  obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := ⟨_, fun h => by
    rw [h] at h1; exact zero_ne_one (α := ℝ) h1⟩
  have hfr : Module.finrank ℝ (TangentSpace (𝓡∂ 1) s) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u fun h => hu (by rw [h, map_zero])).1 hfr v
  have : c • D u = 0 := by rw [← map_smul]; exact hv
  rw [(smul_eq_zero.1 this).resolve_right hu, zero_smul]

/-- The interval `[0, 1]` embedded in `ℝ⁰ × ℝ`. -/
def verticalEmb : Emb (EuclideanSpace ℝ (Fin 0) × ℝ) (𝓡∂ 1) (Icc (0 : ℝ) 1) :=
  ⟨⟨vertical, contMDiff_vertical⟩,
    Manifold.HalfSpace.isImmersion_of_injective_mfderiv (by simp) contMDiff_vertical fun s x y h => by
      change mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) vertical s x =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) vertical s y at h
      rw [mfderiv_vertical, mfderiv_vertical] at h
      exact injective_mfderiv_val_Icc s (congrArg Prod.snd h),
    (LinearMap.isClosedEmbedding_of_injective
      (f := LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ) (LinearMap.ker_eq_bot.2
        fun x y h => (Prod.ext_iff.1 h).2)).isEmbedding.comp IsEmbedding.subtypeVal⟩

/-- The parameters of the time interval from `a` to `b`. -/
def segmentParam {a b : ℝ} (h : a < b) :
    MorphismParam (axis 0) 0 (1 / 2) (Icc (0 : ℝ) 1) := by
  refine ⟨((a, b), verticalEmb, ContinuousMap.const _ ()), h, fun m => m.2,
      fun m => ?_, fun v z s hs hs' => ⟨?_, ?_⟩, fun m => ?_⟩
  · rw [boundary_Icc]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  · exact iff_of_true ⟨⟨s, hs, by linarith⟩, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
      ⟨⟨0, by simp⟩, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
  · exact iff_of_true
      ⟨⟨1 - s, by linarith, by linarith⟩, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
      ⟨⟨1, by simp⟩, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
  · refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) ?_
    · refine ⟨((0, 1 / (b - a)) : EuclideanSpace ℝ (Fin 0) × ℝ),
        ⟨(1 / (b - a)) • (1 : TangentSpace (𝓡∂ 1) m), ?_⟩, ?_⟩
      · refine (mfderiv_vertical m _).trans (Prod.ext rfl ?_)
        show mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) m _ = _
        rw [map_smul, mfderiv_subtypeVal_Icc_one]
        exact mul_one (1 / (b - a))
      · simp [ambient_zero, show b - a ≠ 0 by linarith]
    · rintro _ ⟨⟨v, t⟩, -, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨(b - a) * t, ?_⟩
      simp [ambient_zero]

theorem graph_segmentParam {a b : ℝ} (h : a < b) :
    (segmentParam h).graph = ((a, b), segment a b) := by
  refine Prod.ext rfl ?_
  ext ⟨p, u⟩
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨a + (b - a) * m.1, ⟨?_, ?_⟩,
      (Prod.ext_iff.1 hm).1.symm.trans (ambient_zero _ _)⟩
    · nlinarith [m.2.1]
    · nlinarith [m.2.2]
  · rintro ⟨t, ht, hp⟩
    refine ⟨⟨(t - a) / (b - a), div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, Prod.ext ?_ rfl⟩
    refine (ambient_zero _ _).trans ((congrArg _ ?_).trans hp.symm)
    show a + (b - a) * ((t - a) / (b - a)) = t
    rw [mul_div_cancel₀ _ (by linarith)]
    ring

/-- A time interval is a morphism over the time line. -/
theorem isMorphism_segment {a b : ℝ} (h : a < b) : IsMorphism (axis 0) ((a, b), segment a b) :=
  ⟨0, ⟨1 / 2, by norm_num⟩, Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, segmentParam h, graph_segmentParam h⟩

/-- A morphism lies between its times, which increase. -/
theorem time_mem_of_isMorphism [NeZero d] {f : (ℝ × ℝ) × Set ((ℕ →₀ ℝ) × X)}
    (h : IsMorphism θ f) : f.1.1 < f.1.2 ∧ ∀ p ∈ f.2, time p.1 ∈ Icc f.1.1 f.1.2 := by
  obtain ⟨N, ε, M, _, _, _, _, q, rfl⟩ := h
  refine ⟨q.2.1, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm := q.2.2.1 m
  have hl : q.1.1.1 < q.1.1.2 := q.2.1
  simp only [(ambient_apply N _ _).1, mem_Icc]
  show q.1.1.1 ≤ _ ∧ _ ≤ q.1.1.2
  constructor <;> nlinarith [hm.1, hm.2]

/-- No interval runs backwards, and none has length `0`. -/
theorem not_isMorphism_backwards {a b : ℝ} (h : b ≤ a) (G : Set ((ℕ →₀ ℝ) × Unit)) :
    ¬ IsMorphism (axis 0) ((a, b), G) :=
  fun hm => absurd (time_mem_of_isMorphism _ hm).1 (not_lt.2 h)

/-- Every point of `ℝ` with the time line: the structures are functions. -/
def timeLine : C(ℝ, TopCat.infiniteGrassmannian 1) := ContinuousMap.const ℝ ((axis 0) ())

/-- A lift that moves along the whole interval is no morphism: morphisms are collared. -/
theorem not_isMorphism_moving :
    ¬ IsMorphism timeLine ((0, 1), range fun t : Icc (0 : ℝ) 1 => (Finsupp.single 0 t.1, t.1)) := by
  rintro ⟨N, ⟨ε, hε⟩, M, _, _, _, _, ⟨⟨ab, f, g⟩, hlt, hI, hbd, hc, hpl⟩, e⟩
  obtain ⟨rfl, eG⟩ := Prod.ext_iff.1 e
  obtain ⟨m₀, hm₀⟩ : (Finsupp.single 0 (0 : ℝ), (0 : ℝ)) ∈ range fun m : M =>
      (ambient N ((f.1 m).1, (0 : ℝ) + (1 - 0) * (f.1 m).2), g m) := by
    exact eG.symm.subset ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩
  have graph_time : ∀ m, g m = (f.1 m).2 := fun m => by
    obtain ⟨t, ht⟩ : (ambient N ((f.1 m).1, (0 : ℝ) + (1 - 0) * (f.1 m).2), g m) ∈
        range fun t : Icc (0 : ℝ) 1 => (Finsupp.single 0 t.1, t.1) := eG.subset ⟨m, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ht
    have h3 := congrArg time h1
    rw [(ambient_apply N _ _).1] at h3
    simp [time] at h3
    exact h2.symm.trans h3
  have h0 : g m₀ = 0 := (Prod.ext_iff.1 hm₀).2
  set s := min (ε / 2) 1 with hs
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  obtain ⟨m', hm'⟩ := (hc (f.1 m₀).1 (g m₀) s hs0.le
    ((min_le_left _ _).trans_lt (by linarith))).1.2 ⟨m₀, Prod.ext (Prod.ext rfl
      ((graph_time m₀).symm.trans h0)) rfl⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hm'
  have h3 : g m' = s := (graph_time m').trans (congrArg Prod.snd h1)
  exact hs0.ne (h0.symm.trans (h2.symm.trans h3))

theorem restrict_segment {a b c e : ℝ} (h : a ≤ c) (h' : e ≤ b) :
    restrict (segment a b) c e = segment c e := by
  ext ⟨p, u⟩
  constructor
  · rintro ⟨⟨t, -, hp⟩, ht⟩
    exact ⟨t, by simpa [time, show p = _ from hp] using ht, hp⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨⟨t, ⟨h.trans ht.1, ht.2.trans h'⟩, hp⟩, by simpa [time, show p = _ from hp] using ht⟩

/-- A time interval cut at increasing times is a string of morphisms. -/
theorem isChain_segment {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    IsChain (axis 0) (t, segment (t 0) (t (Fin.last k))) := by
  refine ⟨ht, ?_, fun i => ?_, fun i j hij => ?_⟩
  · rintro p ⟨s, hs, hp⟩
    simpa [hp, time] using hs
  · rw [restrict_segment (ht.monotone (Fin.zero_le i)) (ht.monotone (Fin.le_last i))]
    exact isObject_point _
  · rw [restrict_segment (ht.monotone (Fin.zero_le i)) (ht.monotone (Fin.le_last j))]
    exact isMorphism_segment (ht hij)

/-- The string of a time interval. -/
def segmentChain {k : ℕ} (t : Fin (k + 1) → ℝ) (ht : StrictMono t) : Chain (axis 0) k :=
  ⟨_, isChain_segment ht⟩

/-- Faces of strings of intervals are strings of the intervals between the times that remain. -/
theorem face_segmentChain {k m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) (t : Fin (m + 1) → ℝ)
    (ht : StrictMono t) : (Chain.face (axis 0) f (segmentChain t ht)).1.2 =
      segment (t (f 0)) (t (f (Fin.last k))) :=
  restrict_segment (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))

/-- Repeated times are no string. -/
theorem not_isChain_const (c : ℝ) (G : Set ((ℕ →₀ ℝ) × Unit)) :
    ¬ IsChain (axis 0) ((fun _ : Fin 2 => c), G) :=
  fun h => (lt_irrefl c) (h.1 (show (0 : Fin 2) < 1 by decide))

/-- The time of an object depends continuously on it. -/
theorem continuous_time : Continuous fun o : ObjectSpace θ => o.1.1 := by
  simp only [ObjectSpace]
  refine continuous_iSup_dom.2 fun N => continuous_iSup_dom.2 fun M => continuous_iSup_dom.2
    fun _ => continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
      continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 ?_
  exact (continuous_fst.comp continuous_subtype_val : Continuous fun q : ObjectParam θ N M => q.1.1)

/-- The `0`-simplices of the nerve are the objects. -/
theorem exists_homeomorph_chain_zero [NeZero d] :
    ∃ e : Chain θ 0 ≃ₜ ObjectSpace θ, ∀ x, e x = (Chain.parts θ x).1 0 := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hr : ∀ o : ObjectSpace θ, restrict o.1.2 o.1.1 o.1.1 = o.1.2 := fun o =>
    inter_eq_left.2 fun p hp => by simp [time_of_isObject θ o.2 hp]
  let inv : ObjectSpace θ → Chain θ 0 := fun o => ⟨(fun _ => o.1.1, o.1.2),
    Subsingleton.strictMono _, fun p hp => by simp [time_of_isObject θ o.2 hp],
    fun _ => by simpa only [hr] using o.2,
    fun i j h => absurd h (by simp [Subsingleton.elim i j])⟩
  refine ⟨{
    toFun x := (Chain.parts θ x).1 0
    invFun := inv
    left_inv x := Subtype.ext (Prod.ext (funext fun i => by
      show x.1.1 0 = x.1.1 i
      rw [Subsingleton.elim i 0]) (inter_eq_left.2 x.2.2.1))
    right_inv o := Subtype.ext (Prod.ext rfl (hr o))
    continuous_toFun := (continuous_apply (A := fun _ => ↥(ObjectSpace θ)) 0).comp
      (continuous_fst.comp continuous_induced_dom)
    continuous_invFun := continuous_induced_rng.2 (Continuous.prodMk
      (continuous_pi (A := fun _ => ↥(ObjectSpace θ)) fun _ => continuous_id.congr fun o =>
        Subtype.ext (Prod.ext rfl (hr o).symm))
      (continuous_pi (A := fun _ => ↥(MorphismSpace θ)) fun ij => absurd ij.2 (by simp [Subsingleton.elim ij.1.1 ij.1.2]))) },
    fun _ => rfl⟩

/-- The class of a simplex of the nerve and a point of its standard simplex. -/
def point [NeZero d] {k : ℕ} (x : Chain θ k)
    (u : SimplexCategory.toTop.{0}.obj ⦋k⦌) : classifyingSpace θ :=
  coend.ι ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (nerve θ)) ⦋k⦌ₛ (x, u)

/-- The source and the target of a morphism are joined in the classifying space. -/
theorem joined_ends [NeZero d] (x : Chain θ 1) (u : SimplexCategory.toTop.{0}.obj ⦋0⦌)
    (f g : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ) :
    Joined (point θ ((nerve θ).map f.op x) u) (point θ ((nerve θ).map g.op x) u) := by
  have key : ∀ h : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ, point θ ((nerve θ).map h.op x) u = point θ x
      (SimplexCategory.toTop.{0}.map (SemiSimplexCategory.toSimplexCategory.map h) u) := fun h =>
    ConcreteCategory.congr_hom (coend.condition
      ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
      h) (x, u)
  rw [key f, key g]
  have hc : Continuous (point θ x) :=
    (coend.ι ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
      (nerve θ)) ⦋1⦌ₛ).hom.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((isPathConnected_univ (X := SimplexCategory.toTop.{0}.obj ⦋1⦌)).joinedIn _ (mem_univ _)
    _ (mem_univ _)).joined.map hc

/-- The empty manifold is an object at every time. -/
theorem isObject_empty (a : ℝ) : IsObject θ (a, ∅) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) PEmpty :=
    ChartedSpace.empty _ _
  have : IsManifold (𝓡 (d - 1)) ∞ PEmpty := { compatible := fun he => absurd he (Set.notMem_empty _) }
  refine ⟨0, PEmpty, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(a, ⟨⟨PEmpty.elim, fun m => m.elim⟩,
      ⟨⟨PUnit, inferInstance, inferInstance, fun m => m.elim⟩, .of_subsingleton _⟩⟩,
      ⟨PEmpty.elim, continuous_of_discreteTopology⟩), fun m => m.elim⟩, Prod.ext rfl ?_⟩
  exact range_eq_empty _

/-- The empty manifold is a morphism between any increasing times. -/
theorem isMorphism_empty [NeZero d] {a b : ℝ} (h : a < b) : IsMorphism θ ((a, b), ∅) := by
  let _ : ChartedSpace (EuclideanHalfSpace d) PEmpty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ d) ∞ PEmpty := { compatible := fun he => absurd he (Set.notMem_empty _) }
  refine ⟨0, ⟨1, one_pos⟩, PEmpty, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨((a, b), ⟨⟨PEmpty.elim, fun m => m.elim⟩,
      ⟨⟨PUnit, inferInstance, inferInstance, fun m => m.elim⟩, .of_subsingleton _⟩⟩,
      ⟨PEmpty.elim, continuous_of_discreteTopology⟩),
      h, fun m => m.elim, fun m => m.elim, fun v z s _ _ => by simp, fun m => m.elim⟩,
    Prod.ext rfl ?_⟩
  exact range_eq_empty _

/-- The empty manifold over increasing times is a string of morphisms. -/
theorem isChain_empty [NeZero d] {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    IsChain θ (t, (∅ : Set ((ℕ →₀ ℝ) × X))) := by
  refine ⟨ht, empty_subset _, fun i => ?_, fun i j hij => ?_⟩
  · simpa [restrict] using isObject_empty θ (t i)
  · simpa [restrict] using isMorphism_empty θ (ht hij)

/-- An object of the space lies at its time and its planes contain the time direction. -/
theorem objectSpace_slice (o : ObjectSpace θ) {p} (hp : p ∈ o.1.2) :
    time p.1 = o.1.1 ∧ Finsupp.single 0 1 ∈ plane θ p.2 :=
  ⟨time_of_isObject θ o.2 hp, single_mem_of_isObject θ o.2 hp⟩

/-- An object of the space carries one value of the structure at each of its points. -/
theorem objectSpace_functional (o : ObjectSpace θ) {p : ℕ →₀ ℝ} {x y : X} (hx : (p, x) ∈ o.1.2)
    (hy : (p, y) ∈ o.1.2) : x = y :=
  isObject_functional θ o.2 hx hy

/-- Over the time line a point is an object at each time. -/
theorem exists_objectSpace_point (a : ℝ) :
    ∃ o : ObjectSpace (axis 0), o.1 = (a, segment a a) :=
  ⟨⟨_, isObject_point a⟩, rfl⟩

/-- Over a spatial line the only objects are empty, so a point is none. -/
theorem objectSpace_spatial_eq_empty (o : ObjectSpace (axis 1)) : o.1.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show Finsupp.single 0 (1 : ℝ) ∈
    Submodule.span ℝ {Finsupp.single 1 (1 : ℝ)} from single_mem_of_isObject _ o.2 hp)
  simpa using DFunLike.congr_fun hc 0

/-- The empty manifold is an object at every time. -/
theorem surjective_time_objectSpace :
    Function.Surjective fun o : ObjectSpace θ => o.1.1 :=
  fun a => ⟨⟨_, isObject_empty θ a⟩, rfl⟩

/-- An object depends continuously on its parameters. -/
theorem continuous_objectMk (N : ℕ) (M : Type) [tM : TopologicalSpace M]
    [cM : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [mM : IsManifold (𝓡 (d - 1)) ∞ M]
    [kM : CompactSpace M] :
    Continuous (Y := ↥(ObjectSpace θ)) fun q : ObjectParam θ N M =>
      (⟨q.graph, N, M, tM, cM, mM, kM, q, rfl⟩ : ObjectSpace θ) := by
  simp only [ObjectSpace]
  exact continuous_iff_coinduced_le.2 (le_iSup_of_le N (le_iSup_of_le M (le_iSup_of_le tM
    (le_iSup_of_le cM (le_iSup_of_le mM (le_iSup_of_le kM le_rfl))))))

/-- The point at time `a`. -/
def pointObject (a : ℝ) : ObjectSpace (axis 0) := ⟨_, isObject_point a⟩

theorem continuous_pointObject : Continuous pointObject := by
  have hq : Continuous pointParam :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact ((continuous_objectMk (axis 0) 0 (EuclideanSpace ℝ (Fin (1 - 1)))).comp hq).congr
    fun a => Subtype.ext (graph_pointParam a)

/-- The moving point is a copy of the line in the space of objects: the space is neither discrete
nor coarser than the times. -/
theorem isEmbedding_pointObject : IsEmbedding pointObject :=
  IsEmbedding.of_comp continuous_pointObject (continuous_time _) IsEmbedding.id

/-- A morphism depends continuously on its parameters. -/
theorem continuous_morphismMk [NeZero d] (N : ℕ) (ε : {ε : ℝ // 0 < ε}) (M : Type)
    [tM : TopologicalSpace M] [cM : ChartedSpace (EuclideanHalfSpace d) M]
    [mM : IsManifold (𝓡∂ d) ∞ M] [kM : CompactSpace M] :
    Continuous (Y := ↥(MorphismSpace θ)) fun q : MorphismParam θ N ε.1 M =>
      (⟨q.graph, N, ε, M, tM, cM, mM, kM, q, rfl⟩ : MorphismSpace θ) := by
  simp only [MorphismSpace]
  exact continuous_iff_coinduced_le.2 (le_iSup_of_le N (le_iSup_of_le ε (le_iSup_of_le M
    (le_iSup_of_le tM (le_iSup_of_le cM (le_iSup_of_le mM (le_iSup_of_le kM le_rfl)))))))

/-- A simplex of the nerve has increasing times and lies between the first and the last. -/
theorem nerve_simplex [NeZero d] {k : ℕ} (x : (nerve θ).obj (op ⦋k⦌ₛ)) :
    StrictMono x.1.1 ∧ ∀ p ∈ x.1.2, time p.1 ∈ Icc (x.1.1 0) (x.1.1 (Fin.last k)) :=
  ⟨x.2.1, x.2.2.1⟩

/-- A face keeps the times in its image, in their order, and the part between the outer two. -/
theorem nerve_map [NeZero d] {k m : ℕ} (f : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) (x : (nerve θ).obj (op ⦋m⦌ₛ)) :
    (((nerve θ).map f.op x).1.1 = fun i => x.1.1 (SemiSimplexCategory.homEquiv f i)) ∧
      ((nerve θ).map f.op x).1.2 = restrict x.1.2 (x.1.1 (SemiSimplexCategory.homEquiv f 0))
        (x.1.1 (SemiSimplexCategory.homEquiv f (Fin.last k))) :=
  ⟨rfl, rfl⟩

/-- A face along an inner vertex composes: it is the union of the two pieces. -/
theorem nerve_map_compose [NeZero d] (x : (nerve θ).obj (op ⦋2⦌ₛ)) (f g h : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ)
    (hf : SemiSimplexCategory.homEquiv f 0 = 0 ∧ SemiSimplexCategory.homEquiv f 1 = 2)
    (hg : SemiSimplexCategory.homEquiv g 0 = 0 ∧ SemiSimplexCategory.homEquiv g 1 = 1)
    (hh : SemiSimplexCategory.homEquiv h 0 = 1 ∧ SemiSimplexCategory.homEquiv h 1 = 2) :
    ((nerve θ).map f.op x).1.2 = ((nerve θ).map g.op x).1.2 ∪ ((nerve θ).map h.op x).1.2 := by
  rw [(nerve_map θ f x).2, (nerve_map θ g x).2, (nerve_map θ h x).2]
  simp only [show (Fin.last 1) = (1 : Fin 2) from rfl, hf, hg, hh, restrict]
  rw [← inter_union_distrib_left]
  refine congrArg _ (ext fun p => ?_)
  have h01 := (x.2.1.monotone (show (0 : Fin 3) ≤ 1 by decide))
  have h12 := (x.2.1.monotone (show (1 : Fin 3) ≤ 2 by decide))
  simp only [mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases le_total (time p.1) (x.1.1 1) with hle | hle
    · exact Or.inl ⟨h₁, hle⟩
    · exact Or.inr ⟨hle, h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨h₁, h₂.trans h12⟩
    · exact ⟨h01.trans h₁, h₂⟩

/-- A map to the simplices is continuous when its objects and all its composites are. -/
theorem continuous_nerve_iff [NeZero d] {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : Y → (nerve θ).obj (op ⦋k⦌ₛ)) :
    Continuous g ↔
      (∀ i, Continuous fun y => ((Chain.parts θ (g y)).1 i : ObjectSpace θ)) ∧
      ∀ ij, Continuous fun y => ((Chain.parts θ (g y)).2 ij : MorphismSpace θ) := by
  refine continuous_induced_rng.trans ⟨fun h => ⟨fun i =>
    (continuous_apply (A := fun _ => ↥(ObjectSpace θ)) i).comp (continuous_fst.comp h),
    fun ij => (continuous_apply (A := fun _ => ↥(MorphismSpace θ)) ij).comp
      (continuous_snd.comp h)⟩,
    fun h => Continuous.prodMk (continuous_pi (A := fun _ => ↥(ObjectSpace θ)) h.1)
      (continuous_pi (A := fun _ => ↥(MorphismSpace θ)) h.2)⟩

/-- The intervals cut at increasing times form a copy of the space of times among the strings, and
faces forget times. -/
theorem exists_isEmbedding_segment_nerve (k : ℕ) :
    ∃ c : {t : Fin (k + 1) → ℝ // StrictMono t} → (nerve (axis 0)).obj (op ⦋k⦌ₛ),
      IsEmbedding c ∧ ∀ t, (c t).1 = (t.1, segment (t.1 0) (t.1 (Fin.last k))) := by
  have hc : Continuous fun t : {t : Fin (k + 1) → ℝ // StrictMono t} =>
      segmentChain t.1 t.2 := by
    refine (continuous_nerve_iff (axis 0) (k := k) _).2 ⟨fun i => ?_, fun ij => ?_⟩
    · refine (continuous_pointObject.comp
        ((continuous_apply i).comp continuous_subtype_val)).congr fun t => Subtype.ext ?_
      exact congrArg (Prod.mk _) (restrict_segment (t.2.monotone (Fin.zero_le i))
        (t.2.monotone (Fin.le_last i))).symm
    · have hq : Continuous fun t : {t : Fin (k + 1) → ℝ // StrictMono t} =>
          segmentParam (t.2 ij.2) :=
        ((((continuous_apply ij.1.1).comp continuous_subtype_val).prodMk
          ((continuous_apply ij.1.2).comp continuous_subtype_val)).prodMk
            continuous_const).subtype_mk _
      exact ((continuous_morphismMk (axis 0) 0 ⟨1 / 2, by norm_num⟩ (Icc (0 : ℝ) 1)).comp
        hq).congr fun t => Subtype.ext ((graph_segmentParam (t.2 ij.2)).trans (congrArg (Prod.mk _)
          (restrict_segment (t.2.monotone (Fin.zero_le ij.1.1))
            (t.2.monotone (Fin.le_last ij.1.2))).symm))
  refine ⟨_, IsEmbedding.of_comp hc (g := fun x => x.1.1) ?_ IsEmbedding.subtypeVal, fun t => rfl⟩
  have hp : Continuous (Chain.parts (axis 0) (k := k)) := continuous_induced_dom
  exact continuous_pi fun i => (continuous_time (axis 0)).comp
    ((continuous_apply (A := fun _ => ↥(ObjectSpace (axis 0))) i).comp (continuous_fst.comp hp))

/-- The mean of the times of a string, weighted by a point of the simplex. -/
def meanTime [NeZero d] (k : SemiSimplexCategory) :
    C(Chain θ k.len × SimplexCategory.toTop.{0}.obj ⦋k.len⦌, ℝ) :=
  ⟨fun p => ∑ i : Fin (k.len + 1), p.2.down.1 i * p.1.1.1 i, by
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_apply (A := fun _ : Fin (k.len + 1) => ℝ) i).comp
        (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
    · have hp : Continuous (Chain.parts θ (k := k.len)) := continuous_induced_dom
      exact (continuous_time θ).comp ((continuous_apply (A := fun _ => ↥(ObjectSpace θ)) i).comp
        (continuous_fst.comp (hp.comp continuous_fst)))⟩

/-- The mean time does not see the faces. -/
theorem meanTime_face [NeZero d] {i j : SemiSimplexCategory} (g : i ⟶ j) (x : Chain θ j.len)
    (u : SimplexCategory.toTop.{0}.obj ⦋i.len⦌) :
    meanTime θ i ((nerve θ).map g.op x, u) =
      meanTime θ j (x, SimplexCategory.toTop.{0}.map (SemiSimplexCategory.toSimplexCategory.map g) u) := by
  change (∑ a, u.down.1 a * x.1.1 (SemiSimplexCategory.homEquiv g a)) =
    ∑ b, FunOnFinite.linearMap ℝ ℝ (SemiSimplexCategory.homEquiv g) u.down.1 b * x.1.1 b
  classical
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (SemiSimplexCategory.homEquiv g)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
    rw [(Finset.mem_filter.1 ha).2]

/-- The weighted times make a continuous surjective time on the classifying space, which so keeps
the ends of a morphism apart. -/
theorem exists_surjective_time [NeZero d] :
    ∃ f : C(classifyingSpace θ, ℝ), Function.Surjective f := by
  let f : classifyingSpace θ ⟶ TopCat.of ℝ :=
    coend.desc (F := (SimplexCategory.realizationBifunctor
      SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
      (fun k => TopCat.ofHom (meanTime θ k))
      (fun i j g => ConcreteCategory.hom_ext _ _ fun p => meanTime_face θ g p.1 p.2)
  refine ⟨f.hom, fun r => ⟨coend.ι ((SimplexCategory.realizationBifunctor
    SemiSimplexCategory.toSimplexCategory).obj (nerve θ)) ⦋0⦌ₛ
      (⟨(fun _ => r, ∅), isChain_empty θ (Subsingleton.strictMono (α := Fin 1) _)⟩, ⟨stdSimplex.vertex (0 : Fin 1)⟩), ?_⟩⟩
  refine (ConcreteCategory.congr_hom (coend.ι_desc
    (F := (SimplexCategory.realizationBifunctor
      SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
    (fun k => TopCat.ofHom (meanTime θ k))
    (fun i j g => ConcreteCategory.hom_ext _ _ fun p => meanTime_face θ g p.1 p.2) ⦋0⦌ₛ) _).trans ?_
  change ∑ i : Fin 1, (stdSimplex.vertex (S := ℝ) (0 : Fin 1)).1 i * r = r
  simp

/-- Every point of the classifying space is a point of a simplex of a string. -/
theorem exists_point_eq [NeZero d] (p : classifyingSpace θ) :
    ∃ (k : ℕ) (x : Chain θ k) (u : SimplexCategory.toTop.{0}.obj ⦋k⦌), point θ x u = p := by
  obtain ⟨j, ⟨x, u⟩, h⟩ := TopCat.exists_coend_ι_eq ((SimplexCategory.realizationBifunctor
    SemiSimplexCategory.toSimplexCategory).obj (nerve θ)) p
  exact ⟨j.len, x, u, h⟩

/-- The time of the point of a simplex is the mean of the times of the string with the weights of
the point, and it is continuous on the classifying space. -/
theorem exists_time_point [NeZero d] :
    ∃ f : C(classifyingSpace θ, ℝ), ∀ (k : ℕ) (x : Chain θ k)
      (u : SimplexCategory.toTop.{0}.obj ⦋k⦌), f (point θ x u) = ∑ i, u.down.1 i * x.1.1 i := by
  let f : classifyingSpace θ ⟶ TopCat.of ℝ :=
    coend.desc (F := (SimplexCategory.realizationBifunctor
      SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
      (fun k => TopCat.ofHom (meanTime θ k))
      (fun i j g => ConcreteCategory.hom_ext _ _ fun p => meanTime_face θ g p.1 p.2)
  exact ⟨f.hom, fun k x u => ConcreteCategory.congr_hom (coend.ι_desc
    (F := (SimplexCategory.realizationBifunctor
      SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
    (fun k => TopCat.ofHom (meanTime θ k))
    (fun i j g => ConcreteCategory.hom_ext _ _ fun p => meanTime_face θ g p.1 p.2) ⦋k⦌ₛ) (x, u)⟩

/-- Every point is joined to an object, namely to a vertex of its simplex: the path components
are classes of objects. -/
theorem exists_joined_object [NeZero d] (p : classifyingSpace θ) :
    ∃ z : Chain θ 0, Joined p (point θ z default) := by
  obtain ⟨k, x, u, rfl⟩ := exists_point_eq θ p
  let v : ⦋0⦌ₛ ⟶ ⦋k⦌ₛ := SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => (0 : Fin (k + 1)))
      (Subsingleton.strictMono (α := Fin 1) _))
  refine ⟨(nerve θ).map v.op x, ?_⟩
  let w : SimplexCategory.toTop.{0}.obj ⦋0⦌ := default
  rw [show point θ ((nerve θ).map v.op x) default = point θ x (SimplexCategory.toTop.{0}.map
      (SemiSimplexCategory.toSimplexCategory.map v) w) from
    ConcreteCategory.congr_hom (coend.condition
      ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj (nerve θ))
      v) (x, w)]
  have hc : Continuous (point θ x) :=
    (coend.ι ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
      (nerve θ)) ⦋k⦌ₛ).hom.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((isPathConnected_univ (X := SimplexCategory.toTop.{0}.obj ⦋k⦌)).joinedIn _ (mem_univ _)
    _ (mem_univ _)).joined.map hc

/-- With no possible tangent plane the category is the ordered line of times with the empty
manifold over it, and its classifying space is path connected. -/
theorem pathConnectedSpace_classifyingSpace_empty (θ : C(Empty, TopCat.infiniteGrassmannian 1)) :
    PathConnectedSpace (classifyingSpace θ) := by
  let z (r : ℝ) : Chain θ 0 :=
    ⟨(fun _ => r, ∅), isChain_empty θ (Subsingleton.strictMono (α := Fin 1) _)⟩
  have hz : ∀ y : Chain θ 0, y = z (y.1.1 0) := fun y => Subtype.ext (Prod.ext
    (funext fun i => congrArg y.1.1 (Subsingleton.elim (α := Fin 1) i 0))
    (Subsingleton.elim (α := Set ((ℕ →₀ ℝ) × Empty)) _ _))
  have hlt : ∀ a b : ℝ, a < b → Joined (point θ (z a) default) (point θ (z b) default) :=
    fun a b hab => by
    let x : Chain θ 1 := ⟨(![a, b], ∅), isChain_empty θ (Fin.strictMono_iff_lt_succ.2
      fun i => by fin_cases i; simpa using hab)⟩
    let v (i : Fin 2) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ := SemiSimplexCategory.homEquiv.symm
      (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (Subsingleton.strictMono (α := Fin 1) _))
    have e : ∀ i, (nerve θ).map (v i).op x = z (![a, b] i) := fun i => hz _
    have := joined_ends θ x default (v 0) (v 1)
    rwa [e, e] at this
  have hall : ∀ a b : ℝ, Joined (point θ (z a) default) (point θ (z b) default) := fun a b => by
    rcases lt_trichotomy a b with h | rfl | h
    exacts [hlt a b h, Joined.refl _, (hlt b a h).symm]
  refine ⟨⟨point θ (z 0) default⟩, fun p q => ?_⟩
  obtain ⟨y, hy⟩ := exists_joined_object θ p
  obtain ⟨y', hy'⟩ := exists_joined_object θ q
  rw [hz y] at hy
  rw [hz y'] at hy'
  exact hy.trans ((hall _ _).trans hy'.symm)

end GMTW.CobordismSanity

end
