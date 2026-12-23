/-
Framed immersed spheres pushed into general position along their framings.
-/
import Canon.Lemmas.DiscEmbedding.GeneralData.Persistence
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.ImmersedSurface
import Canon.Manifold.SelfIntersection
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Algebraically dual spheres in general position

Intersection numbers of discs and framed immersed spheres are read on pushoffs along small
vectors.  Choosing the vectors one sphere after the other, each small compared to the previous
ones, gives framed spheres, translates of the given ones along their framings, whose cores meet
each other and the discs transversely in finitely many points with the same algebraic numbers,
and no three of whose sheets meet.

## Main results

* `DiscEmbedding.eventually_pushoff`: small pushoffs have the double points and the
  self-intersection number of the core.
* `DiscEmbedding.exists_generalSpheres`: the translated spheres.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The two-sphere, parametrising immersed spheres. -/
abbrev TwoSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

omit [T2Space M] in
/-- The sphere and the pushoff vector together have a smooth image. -/
theorem contMDiff_toFun (g : FramedImmersedSphere M) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) 1 g.toFun :=
  g.contMDiff.of_le (by simp)

omit [T2Space M] in
/-- A pushoff is continuously differentiable. -/
theorem contMDiff_pushoff (g : FramedImmersedSphere M) (v : Plane) :
    ContMDiff (𝓡 2) (𝓡∂ 4) 1 (g.pushoff v) :=
  (contMDiff_toFun g).comp (contMDiff_id.prodMk contMDiff_const)

omit [T2Space M] in
/-- A framed immersed sphere is injective near every point. -/
theorem exists_injOn (g : FramedImmersedSphere M) (z : TwoSphere × Plane) :
    ∃ U ∈ 𝓝 z, InjOn g.toFun U := by
  obtain ⟨e, hze, he⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => g.contMDiff y)
    (g.bijective_mfderiv z)
  exact ⟨e.source, e.open_source.mem_nhds hze,
    fun x hx y hy h => e.toPartialEquiv.injOn hx hy (by rwa [← he hx, ← he hy])⟩

omit [T2Space M] in
/-- Only countably many vectors give pushoffs which go through a given countable set. -/
theorem countable_setOf_pushoff_mem (g : FramedImmersedSphere M) {T : Set M} (hT : T.Countable) :
    {v : Plane | ∃ x, g.pushoff v x ∈ T}.Countable := by
  choose U hU hUinj using fun z => exists_injOn g z
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds hU
  have hpre : (g.toFun ⁻¹' T).Countable := by
    refine Countable.mono (s₁ := g.toFun ⁻¹' T) (s₂ := ⋃ z ∈ s, U z ∩ g.toFun ⁻¹' T)
      (fun y hy => ?_) (hs.biUnion fun z _ => countable_of_injective_of_countable_image
        ((hUinj z).mono inter_subset_left) (hT.mono (image_subset_iff.2 fun y hy => hy.2)))
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hsU ▸ mem_univ y)
    exact mem_biUnion hz ⟨hyz, hy⟩
  exact (hpre.image Prod.snd).mono fun v ⟨x, hx⟩ =>
    (⟨(x, v), hx, rfl⟩ : v ∈ Prod.snd '' (g.toFun ⁻¹' T))

/-- Near the zero vector there are nonzero vectors with a given eventual property outside a
countable set. -/
theorem exists_notMem_of_eventually {p : Plane → Prop} (hp : ∀ᶠ v in 𝓝[≠] 0, p v) {T : Set Plane}
    (hT : T.Countable) : ∃ v, p v ∧ v ∉ T := by
  obtain ⟨U, hU, hUp⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hp) |>.imp
    fun U h => (⟨h.2, h.1⟩ : (IsOpen U ∧ (0 : Plane) ∈ U) ∧ ∀ x ∈ U, x ∈ ({0}ᶜ : Set Plane) → p x)
  obtain ⟨v, hvU, hv⟩ := ((hT.insert 0).dense_compl ℝ).inter_open_nonempty U hU.1 ⟨0, hU.2⟩
  simp only [mem_compl_iff, mem_insert_iff, not_or] at hv
  exact ⟨v, hUp v hvU hv.1, hv.2⟩

omit [T2Space M] in
/-- For all small vectors the pushoffs are injective near the diagonal, uniformly. -/
theorem exists_nhds_diagonal (g : FramedImmersedSphere M) :
    ∃ U : Set (TwoSphere × TwoSphere), IsOpen U ∧ (∀ x, (x, x) ∈ U) ∧
      ∀ᶠ v in 𝓝 (0 : Plane), ∀ p ∈ U, g.pushoff v p.1 = g.pushoff v p.2 → p.1 = p.2 := by
  set D : Set ((TwoSphere × TwoSphere) × Plane) :=
    interior {z | g.pushoff z.2 z.1.1 = g.pushoff z.2 z.1.2 → z.1.1 = z.1.2}
  have hsub : diagonal TwoSphere ×ˢ ({0} : Set Plane) ⊆ D := by
    rintro ⟨⟨x, y⟩, v⟩ ⟨rfl : x = y, rfl : v = 0⟩
    obtain ⟨U, hU, hinj⟩ := exists_injOn g (x, 0)
    have h1 : ∀ᶠ z : (TwoSphere × TwoSphere) × Plane in 𝓝 ((x, x), 0),
        (z.1.1, z.2) ∈ U ∧ (z.1.2, z.2) ∈ U :=
      ((continuous_fst.fst.prodMk continuous_snd).continuousAt.eventually_mem hU).and
        ((continuous_fst.snd.prodMk continuous_snd).continuousAt.eventually_mem hU)
    exact mem_interior_iff_mem_nhds.2
      (h1.mono fun z hz he => (Prod.mk.inj (hinj hz.1 hz.2 he)).1)
  obtain ⟨U, W, hU, hW, hdU, hW0, hUW⟩ :=
    generalized_tube_lemma isCompact_diagonal isCompact_singleton isOpen_interior hsub
  exact ⟨U, hU, fun x => hdU rfl, mem_of_superset (hW.mem_nhds (hW0 rfl))
    fun v hv p hp he => interior_subset (hUW (⟨hp, hv⟩ : (p, v) ∈ U ×ˢ W)) he⟩

open scoped Classical in
/-- The sum over the ordered pairs of distinct points is the sum over the complement of the
diagonal. -/
theorem finsum_mem_offDiag {A : Type*} (σ : A × A → ℤ) :
    ∑ᶠ p : A × A, (if p.1 = p.2 then 0 else σ p) = ∑ᶠ p ∈ {p : A × A | p.1 ≠ p.2}, σ p := by
  refine finsum_congr fun p => ?_
  by_cases h : p.1 = p.2 <;> simp [h]

/-- **Small pushoffs of a framed sphere have the double points of its core**: they are
transverse, finitely many, avoid what the core's double points avoid, and have the same signed
number. -/
theorem eventually_pushoff (g : FramedImmersedSphere M) (o : Manifold.Orientation (𝓡∂ 4) M)
    {C : Set M} (hC : IsClosed C) (hgC : ∀ x y, x ≠ y → g.core x = g.core y → g.core x ∉ C) :
    ∀ᶠ v in 𝓝 (0 : Plane), HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ ∧
      {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ g.pushoff v p.1 = g.pushoff v p.2}.Finite ∧
      selfIntersectionNumber (sphereOrientation 2) o (g.pushoff v) =
        selfIntersectionNumber (sphereOrientation 2) o g.core ∧
      ∀ x y, x ≠ y → g.pushoff v x = g.pushoff v y → g.pushoff v x ∉ C := by
  obtain ⟨U, hU, hdU, hUinj⟩ := exists_nhds_diagonal g
  have hF := contMDiff_toFun g
  have hpush : Continuous fun z : Plane × TwoSphere => g.pushoff z.1 z.2 :=
    hF.continuous.comp continuous_swap
  have hgt := g.doublePoints
  have hmeet : ∀ᶠ v in 𝓝 (0 : Plane), ∀ p ∈ {p : TwoSphere × TwoSphere | p.1 ≠ p.2},
      g.toFun (p.1, v) = g.toFun (p.2, v) → p ∈ Uᶜ :=
    hUinj.mono fun v hv p hp he hpU => hp (hv p hpU he)
  have hper := eventually_forall_meeting (sphereOrientation 2) (sphereOrientation 2) o hF hF
    (by simp) (O := {p : TwoSphere × TwoSphere | p.1 ≠ p.2}) (K := Uᶜ)
    (isOpen_ne_fun continuous_fst continuous_snd) hU.isClosed_compl.isCompact
    (fun p hp he => hp (by rcases p with ⟨x, y⟩; exact (show x = y from he) ▸ hdU x)) hmeet
    (fun p hp he => hgt.2 p.1 (mem_univ _) p.2 (mem_univ _) hp he)
  -- no triple points
  have h3 : ∀ᶠ v in 𝓝 (0 : Plane),
      ∀ t ∈ {t : TwoSphere × TwoSphere × TwoSphere |
        (t.1, t.2.1) ∉ U ∧ (t.1, t.2.2) ∉ U ∧ (t.2.1, t.2.2) ∉ U},
      ¬(g.pushoff v t.1 = g.pushoff v t.2.1 ∧ g.pushoff v t.1 = g.pushoff v t.2.2) := by
    refine IsCompact.eventually_forall_of_forall_eventually ?_ fun t ht => ?_
    · exact ((hU.isClosed_compl.preimage (by fun_prop)).inter
        ((hU.isClosed_compl.preimage (by fun_prop)).inter
          (hU.isClosed_compl.preimage (by fun_prop)))).isCompact
    have hne : ∀ {x y}, (x, y) ∉ U → x ≠ y := fun h hxy => h (hxy ▸ hdU _)
    have hno : ¬(g.pushoff 0 t.1 = g.pushoff 0 t.2.1 ∧ g.pushoff 0 t.1 = g.pushoff 0 t.2.2) := by
      rintro ⟨h1, h2⟩
      have hle := hgt.1 (g.pushoff 0 t.1)
      have hsub : ({t.1, t.2.1, t.2.2} : Set TwoSphere) ⊆
          univ ∩ (fun x => g.toFun (x, 0)) ⁻¹' {g.pushoff 0 t.1} := by
        rintro x (rfl | rfl | rfl) <;> refine ⟨mem_univ _, ?_⟩
        exacts [rfl, h1.symm, h2.symm]
      have hcard : ({t.1, t.2.1, t.2.2} : Set TwoSphere).encard = 3 := by
        rw [encard_insert_of_notMem (by simp [hne ht.1, hne ht.2.1]), encard_pair (hne ht.2.2)]
        rfl
      have := hcard ▸ (encard_le_encard hsub).trans hle
      norm_num at this
    have hc : ∀ π : TwoSphere × TwoSphere × TwoSphere → TwoSphere, Continuous π →
        Continuous fun z : Plane × TwoSphere × TwoSphere × TwoSphere => g.pushoff z.1 (π z.2) :=
      fun π hπ => hpush.comp (continuous_fst.prodMk (hπ.comp continuous_snd))
    exact ((isClosed_eq (hc _ continuous_fst) (hc _ continuous_snd.fst)).inter
      (isClosed_eq (hc _ continuous_fst) (hc _ continuous_snd.snd))).isOpen_compl.mem_nhds hno
  -- the double points avoid `C`
  have hCa : ∀ᶠ v in 𝓝 (0 : Plane), ∀ p ∈ Uᶜ,
      g.pushoff v p.1 = g.pushoff v p.2 → g.pushoff v p.1 ∉ C := by
    refine IsCompact.eventually_forall_of_forall_eventually hU.isClosed_compl.isCompact
      fun p hp => ?_
    have hno : ¬(g.pushoff 0 p.1 = g.pushoff 0 p.2 ∧ g.pushoff 0 p.1 ∈ C) := fun h =>
      hgC p.1 p.2 (fun he => hp (by rcases p with ⟨x, y⟩; exact (show x = y from he) ▸ hdU x))
        h.1 h.2
    have hc : ∀ π : TwoSphere × TwoSphere → TwoSphere, Continuous π →
        Continuous fun z : Plane × TwoSphere × TwoSphere => g.pushoff z.1 (π z.2) :=
      fun π hπ => hpush.comp (continuous_fst.prodMk (hπ.comp continuous_snd))
    have hcl := (isClosed_eq (hc _ continuous_fst) (hc _ continuous_snd)).inter
      (hC.preimage (hc _ continuous_fst))
    exact mem_of_superset (hcl.isOpen_compl.mem_nhds (x := ((0 : Plane), p)) hno)
      fun z hz he hm => hz ⟨he, hm⟩
  filter_upwards [hper, hmeet, h3, hCa] with v hv hvm hv3 hvC
  refine ⟨⟨fun q => ?_, fun x _ y _ hne he => hv.2.1 (x, y) hne he⟩, hv.1, ?_,
    fun x y hne he => hvC (x, y) (hvm (x, y) hne he) he⟩
  · by_contra hle
    obtain ⟨s, hs, hcard⟩ := exists_subset_encard_eq (k := 3)
      (Order.add_one_le_of_lt (not_le.1 hle) : (3 : ℕ∞) ≤ _)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 hcard
    have hx : g.pushoff v x = q := (hs (mem_insert _ _)).2
    have hy : g.pushoff v y = q := (hs (mem_insert_of_mem _ (mem_insert _ _))).2
    have hz : g.pushoff v z = q := (hs (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))).2
    exact hv3 (x, y, z) ⟨hvm (x, y) hxy (hx.trans hy.symm), hvm (x, z) hxz (hx.trans hz.symm),
      hvm (y, z) hyz (hy.trans hz.symm)⟩ ⟨hx.trans hy.symm, hx.trans hz.symm⟩
  · unfold selfIntersectionNumber
    rw [finsum_mem_offDiag, finsum_mem_offDiag]
    exact congrArg (· / 2) hv.2.2

/-- **Transversality to a core persists to its small pushoffs**, with the intersection number. -/
theorem eventually_transverse_pushoff (g : FramedImmersedSphere M)
    (o : Manifold.Orientation (𝓡∂ 4) M) {h : TwoSphere → M} (hh : ContMDiff (𝓡 2) (𝓡∂ 4) 1 h)
    (ht : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) g.core h) :
    ∀ᶠ v in 𝓝 (0 : Plane), Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g.pushoff v) h ∧
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o (g.pushoff v) h =
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o g.core h := by
  filter_upwards [eventually_forall_meeting (sphereOrientation 2) (sphereOrientation 2) o
    (contMDiff_toFun g) (G := fun z : TwoSphere × Plane => h z.1) (hh.comp contMDiff_fst) (by simp)
    (O := univ) (K := univ) isOpen_univ isCompact_univ subset_rfl
    (.of_forall fun _ _ _ _ => mem_univ _) fun p _ he => ht p.1 p.2 he] with v hv
  refine ⟨fun x y he => hv.2.1 (x, y) (mem_univ _) he, ?_⟩
  have := hv.2.2
  simp only [mem_univ, finsum_true] at this
  exact this

/-- A framed immersed sphere translated along its framing, when the new core has transverse
double points. -/
def translate (g : FramedImmersedSphere M) (v : Plane)
    (h : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) : FramedImmersedSphere M where
  toFun p := g.toFun (p.1, p.2 + v)
  contMDiff := g.contMDiff.comp
    (contMDiff_fst.prodMk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd))
  bijective_mfderiv p := by
    have h1 : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2))
        (fun q : TwoSphere × Plane => (q.1, q.2 + v)) p
        ((ContinuousLinearMap.fst ℝ Plane Plane).prod (ContinuousLinearMap.snd ℝ Plane Plane)) := by
      have hadd : HasMFDerivAt (𝓡 2) (𝓡 2) (fun u : Plane => u + v) p.2
          (ContinuousLinearMap.id ℝ Plane) :=
        ((hasFDerivAt_id p.2).add_const v).hasMFDerivAt
      exact (hasMFDerivAt_fst p).prodMk (hadd.comp p (hasMFDerivAt_snd p))
    have hc : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4)
        (g.toFun ∘ fun q : TwoSphere × Plane => (q.1, q.2 + v)) p _ :=
      (g.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1
    change Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4)
      (g.toFun ∘ fun q : TwoSphere × Plane => (q.1, q.2 + v)) p)
    rw [hc.mfderiv]
    exact (g.bijective_mfderiv _).comp bijective_id
  mem_interior p := g.mem_interior _
  doublePoints := by
    simp only [zero_add]
    exact h

omit [T2Space M] in
/-- The core of a translate is the pushoff. -/
theorem translate_core (g : FramedImmersedSphere M) (v : Plane)
    (h : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) :
    (translate g v h).core = g.pushoff v :=
  funext fun x => congrArg (fun u => g.toFun (x, u)) (zero_add v)

/-- The core of a framed immersed sphere has finitely many double points. -/
theorem finite_doublePoints (g : FramedImmersedSphere M)
    (o : Manifold.Orientation (𝓡∂ 4) M) :
    {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}.Finite :=
  (eventually_pushoff g o isClosed_empty fun _ _ _ _ => notMem_empty _).self_of_nhds.2.1

/-- A generic disc meets a transverse sphere of the interior in finitely many pairs of points,
none of them on the boundary circle. -/
theorem finite_setOf_disc_eq {f : Plane → M} (hf : IsGenericDiscImmersion f)
    (g : FramedImmersedSphere M) {v : Plane}
    (ht : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ OpenPartialHomeomorph.univUnitBall) (g.pushoff v)) :
    {p : Plane × TwoSphere | p.1 ∈ Metric.closedBall 0 1 ∧ f p.1 = g.pushoff v p.2}.Finite ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) 1, ∀ y, f x = g.pushoff v y → x ∈ Metric.ball 0 1 := by
  set u : Plane → Plane :=
    ⇑(OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph Plane Plane) with hu
  have hfu : ContMDiff (𝓡 2) (𝓡∂ 4) 1 (f ∘ u) :=
    (hf.contMDiffOn.of_le (by simp)).comp_contMDiff
      ((OpenPartialHomeomorph.contDiff_univUnitBall (E := Plane) (n := 1)).contMDiff)
      fun x => Metric.ball_subset_closedBall
        (OpenPartialHomeomorph.univUnitBall_target (E := Plane) ▸
          OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
  have hball : ∀ x ∈ Metric.closedBall (0 : Plane) 1, ∀ y, f x = g.pushoff v y →
      x ∈ Metric.ball 0 1 := fun x hx y he => by
    by_contra hnb
    have hs : x ∈ Metric.sphere (0 : Plane) 1 := by
      simp only [Metric.mem_ball, Metric.mem_closedBall, Metric.mem_sphere, not_lt] at hx hnb ⊢
      exact le_antisymm hx hnb
    have hb := (hf.mem_boundary_iff x hx).2 hs
    have hi := g.mem_interior (y, v)
    rw [he] at hb
    exact Set.disjoint_left.1 ((𝓡∂ 4).disjoint_interior_boundary) hi hb
  refine ⟨?_, hball⟩
  set C : Set (Plane × TwoSphere) := {p | p.1 ∈ Metric.closedBall 0 1 ∧ f p.1 = g.pushoff v p.2}
  have hcC : IsCompact C := by
    have hcont : ContinuousOn (fun p : Plane × TwoSphere => (f p.1, g.pushoff v p.2))
        (Metric.closedBall 0 1 ×ˢ univ) :=
      (hf.contMDiffOn.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
        ((contMDiff_pushoff g v).continuous.comp continuous_snd).continuousOn
    have hcl := hcont.preimage_isClosed_of_isClosed
      (Metric.isClosed_closedBall.prod isClosed_univ) isClosed_diagonal
    refine ((isCompact_closedBall _ _).prod isCompact_univ).of_isClosed_subset ?_
      fun p hp => ⟨hp.1, mem_univ _⟩
    convert hcl using 1
    ext p
    simp [C]
  have hloc : ∀ p ∈ C, ∃ W ∈ 𝓝 p, ∀ q ∈ W, q ∈ C → q = p := by
    rintro ⟨x, y⟩ ⟨hx, hxy⟩
    set e := (OpenPartialHomeomorph.univUnitBall (E := Plane))
    have hxb : x ∈ e.target := by
      rw [OpenPartialHomeomorph.univUnitBall_target]
      exact hball x hx y hxy
    have hee : e (e.symm x) = x := e.right_inv hxb
    obtain ⟨W, hW, hWeq⟩ := Transverse.exists_mem_nhds_forall_eq hfu (contMDiff_pushoff g v) ht
      (by simp) (a := e.symm x) (b := y) (by rw [comp_apply, hu]; exact hee.symm ▸ hxy)
    have hmap : ContinuousAt (fun q : Plane × TwoSphere => (e.symm q.1, q.2)) (x, y) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (x, y)) (e.continuousAt_symm hxb)
        continuousAt_fst).prodMk continuousAt_snd
    refine ⟨_, inter_mem (hmap.preimage_mem_nhds hW)
      (continuousAt_fst.preimage_mem_nhds (e.open_target.mem_nhds hxb)), fun q hq hqC => ?_⟩
    have := hWeq _ hq.1 (by
      show f (u (e.symm q.1)) = _
      rw [hu, e.right_inv hq.2]
      exact hqC.2)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact Prod.ext (by rw [← e.right_inv hq.2, h1, hee]) h2
  choose! W hW hWeq using hloc
  obtain ⟨t, htC, ht'⟩ := hcC.elim_nhds_subcover W fun p hp => hW p hp
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht' hq)
  exact (hWeq p (htC p hp) q hqp hq).symm ▸ hp

/-- What is asked of the vectors chosen for the spheres of the set `s`. -/
def IsGeneralChoice (o : Manifold.Orientation (𝓡∂ 4) M) {n : ℕ} (f : Fin n → Plane → M)
    (g : Fin n → FramedImmersedSphere M) (s : Finset (Fin n)) (v : Fin n → Plane) : Prop :=
  (∀ j ∈ s, HasTransverseDoublePointsOn (𝓡 2) ((g j).pushoff (v j)) univ ∧
    selfIntersectionNumber (sphereOrientation 2) o ((g j).pushoff (v j)) = 0 ∧
    ∀ i, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ OpenPartialHomeomorph.univUnitBall)
        ((g j).pushoff (v j)) ∧
      intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f i ∘ OpenPartialHomeomorph.univUnitBall) ((g j).pushoff (v j)) =
          if i = j then 1 else 0) ∧
  (∀ j ∈ s, ∀ k ∈ s, j ≠ k →
    Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) ((g j).pushoff (v j)) ((g k).pushoff (v k)) ∧
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
        ((g j).pushoff (v j)) ((g k).pushoff (v k)) = 0 ∧
      (∀ x y z, x ≠ y → (g j).pushoff (v j) x = (g j).pushoff (v j) y →
        (g j).pushoff (v j) x ≠ (g k).pushoff (v k) z) ∧
      ∀ l ∈ s, j ≠ l → k ≠ l → ∀ x y z, (g j).pushoff (v j) x = (g k).pushoff (v k) y →
        (g j).pushoff (v j) x ≠ (g l).pushoff (v l) z) ∧
  ∀ i ∉ s, ∀ j ∈ s, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff (v j)) ∧
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
        (g i).core ((g j).pushoff (v j)) = 0 ∧
      ∀ x y z, x ≠ y → (g i).core x = (g i).core y → (g i).core x ≠ (g j).pushoff (v j) z

/-- The vectors can be chosen one after the other. -/
theorem exists_isGeneralChoice (o : Manifold.Orientation (𝓡∂ 4) M) {n : ℕ}
    (f : Fin n → Plane → M) (g : Fin n → FramedImmersedSphere M)
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, selfIntersectionNumber (sphereOrientation 2) o (g i).core = 0)
    (s : Finset (Fin n)) : ∃ v, IsGeneralChoice o f g s v := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, hs, hss, hcs⟩ := ih
    set h : Fin n → TwoSphere → M := fun j => (g j).pushoff (v j) with hh
    have hsym : ∀ {p q : TwoSphere → M}, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) p q →
        Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) q p := fun hpq b a' hab => by
      rw [sumDeriv_swap]
      exact (hpq a' b hab.symm).comp (LinearEquiv.prodComm ℝ Plane Plane).surjective
    have hswap : ∀ p q : TwoSphere → M,
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o q p =
          intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o p q := fun p q => by
      rw [intersectionNumber_swap]
      simp
    -- the finitely many points to be avoided
    set T₁ : Set M := ⋃ j ∈ s, (fun p : TwoSphere × TwoSphere => h j p.1) ''
      {p | p.1 ≠ p.2 ∧ h j p.1 = h j p.2}
    set T₂ : Set M := ⋃ j ∈ s, ⋃ k ∈ s.erase j, (fun p : TwoSphere × TwoSphere => h j p.1) ''
      {p | h j p.1 = h k p.2}
    set T₃ : Set M := ⋃ i, (fun p : TwoSphere × TwoSphere => (g i).core p.1) ''
      {p | p.1 ≠ p.2 ∧ (g i).core p.1 = (g i).core p.2}
    have hdbl : ∀ j ∈ s, {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ h j p.1 = h j p.2}.Finite :=
      fun j hj => by
        have := finite_doublePoints (translate (g j) (v j) (hs j hj).1) o
        rwa [translate_core] at this
    have hT : (T₁ ∪ T₂ ∪ T₃).Countable := by
      refine (((s.countable_toSet.biUnion fun j hj => ((hdbl j hj).image _).countable)).union
        (s.countable_toSet.biUnion fun j hj => (s.erase j).countable_toSet.biUnion
          fun k hk => ((Transverse.finite_setOf_eq (contMDiff_pushoff _ _)
            (contMDiff_pushoff _ _) (hss j hj k (Finset.mem_of_mem_erase hk)
              (Finset.ne_of_mem_erase hk).symm).1 (by simp)).image _).countable)).union
        (countable_iUnion fun i => ((finite_doublePoints (g i) o).image _).countable)
    have hcl : IsClosed (⋃ j ∈ s, range (h j)) :=
      isClosed_biUnion_finset fun j _ =>
        (isCompact_range (contMDiff_pushoff (g j) (v j)).continuous).isClosed
    have hgood : ∀ᶠ w in 𝓝[≠] (0 : Plane),
        (HasTransverseDoublePointsOn (𝓡 2) ((g a).pushoff w) univ ∧
          selfIntersectionNumber (sphereOrientation 2) o ((g a).pushoff w) = 0 ∧
          ∀ x y, x ≠ y → (g a).pushoff w x = (g a).pushoff w y →
            (g a).pushoff w x ∉ ⋃ j ∈ s, range (h j)) ∧
        (∀ i, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ OpenPartialHomeomorph.univUnitBall)
            ((g a).pushoff w) ∧
          intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
            (f i ∘ OpenPartialHomeomorph.univUnitBall) ((g a).pushoff w) =
              if i = a then 1 else 0) ∧
        (∀ j ∈ s, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) ((g a).pushoff w) (h j) ∧
          intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
            ((g a).pushoff w) (h j) = 0) ∧
        ∀ i, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g a).pushoff w) ∧
          intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
            (g i).core ((g a).pushoff w) = 0 := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
      · refine nhdsWithin_le_nhds ((eventually_pushoff (g a) o hcl fun x y hne he hmem => ?_).mono
          fun w hw => ⟨hw.1, hw.2.2.1.trans (hμ a), hw.2.2.2⟩)
        obtain ⟨j, hj, z, hz⟩ := mem_iUnion₂.1 hmem
        exact (hcs a ha j hj).2.2 x y z hne he hz.symm
      · exact eventually_all.2 fun i => hfg i a
      · exact nhdsWithin_le_nhds ((Filter.eventually_all_finset s).2 fun j hj =>
          (eventually_transverse_pushoff (g a) o (contMDiff_pushoff _ _) (hcs a ha j hj).1).mono
            fun w hw => ⟨hw.1, hw.2.trans (hcs a ha j hj).2.1⟩)
      · exact eventually_all.2 fun i => hgg i a
    obtain ⟨w, ⟨⟨hwd, hwμ, hwC⟩, hwf, hwh, hwg⟩, hwT⟩ :=
      exists_notMem_of_eventually hgood (countable_setOf_pushoff_mem (g a) hT)
    have hne : ∀ {x}, x ∈ s → x ≠ a := fun hx he => ha (he ▸ hx)
    have havoid : ∀ z, (g a).pushoff w z ∉ T₁ ∪ T₂ ∪ T₃ := fun z hz => hwT ⟨z, hz⟩
    -- double points of the others are off the new sphere, and so are triple points
    have hd : ∀ j ∈ s, ∀ x y z, x ≠ y → h j x = h j y → h j x ≠ (g a).pushoff w z :=
      fun j hj x y z hxy he hz => havoid z (Or.inl (Or.inl (mem_iUnion₂.2
        ⟨j, hj, (x, y), ⟨hxy, he⟩, hz⟩)))
    have htr : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ x y z, h j x = h k y →
        h j x ≠ (g a).pushoff w z := fun j hj k hk hjk x y z he hz =>
      havoid z (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2
        ⟨k, Finset.mem_erase.2 ⟨hjk.symm, hk⟩, (x, y), he, hz⟩⟩)))
    refine ⟨update v a w, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with hja | hj
      · subst j
        rw [update_self]
        exact ⟨hwd, hwμ, hwf⟩
      · rw [update_of_ne (hne hj)]
        exact hs j hj
    · intro j hj k hk hjk
      rcases Finset.mem_insert.1 hj with hja | hj <;>
        rcases Finset.mem_insert.1 hk with hka | hk
      · exact absurd (hja.trans hka.symm) hjk
      · subst j
        rw [update_self, update_of_ne (hne hk)]
        refine ⟨(hwh k hk).1, (hwh k hk).2, fun x y z hxy he hz => hwC x y hxy he
          (mem_iUnion₂.2 ⟨k, hk, z, hz.symm⟩), fun l hl hal hkl x y z he hz => ?_⟩
        rw [update_of_ne (hal.symm)] at hz
        exact htr k hk l ((Finset.mem_insert.1 hl).resolve_left hal.symm) hkl y z x
          (he.symm.trans hz) he.symm
      · subst k
        rw [update_self, update_of_ne (hne hj)]
        refine ⟨hsym (hwh j hj).1, (hswap _ _).trans (hwh j hj).2,
          fun x y z hxy he => hd j hj x y z hxy he, fun l hl hjl hal x y z he hz => ?_⟩
        rw [update_of_ne (hal.symm)] at hz
        exact htr j hj l ((Finset.mem_insert.1 hl).resolve_left hal.symm) hjl x z y hz he
      · rw [update_of_ne (hne hj), update_of_ne (hne hk)]
        refine ⟨(hss j hj k hk hjk).1, (hss j hj k hk hjk).2.1, (hss j hj k hk hjk).2.2.1,
          fun l hl hjl hkl x y z he => ?_⟩
        rcases Finset.mem_insert.1 hl with hla | hl
        · subst l
          rw [update_self]
          exact htr j hj k hk hjk x y z he
        · rw [update_of_ne (hne hl)]
          exact (hss j hj k hk hjk).2.2.2 l hl hjl hkl x y z he
    · intro i hi j hj
      rw [Finset.mem_insert, not_or] at hi
      rcases Finset.mem_insert.1 hj with hja | hj
      · subst j
        rw [update_self]
        exact ⟨(hwg i).1, (hwg i).2, fun x y z hxy he hz =>
          havoid z (Or.inr (mem_iUnion.2 ⟨i, (x, y), ⟨hxy, he⟩, hz⟩))⟩
      · rw [update_of_ne (hne hj)]
        exact hcs i hi.2 j hj

/-- **Algebraically dual spheres in general position**: translates of the given framed spheres
along small vectors of their framings meet each other and the discs transversely in finitely many
points, with the given algebraic numbers, and no three of their sheets meet. -/
theorem exists_generalSpheres (o : Manifold.Orientation (𝓡∂ 4) M) {n : ℕ}
    (f : Fin n → Plane → M) (g : Fin n → FramedImmersedSphere M)
    (hf : ∀ i, IsGenericDiscImmersion (f i))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, selfIntersectionNumber (sphereOrientation 2) o (g i).core = 0) :
    ∃ g' : Fin n → FramedImmersedSphere M,
      (∀ j, ∃ v : Plane, ∀ p, (g' j).toFun p = (g j).toFun (p.1, p.2 + v)) ∧
      (∀ j, {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ (g' j).core p.1 = (g' j).core p.2}.Finite ∧
        selfIntersectionNumber (sphereOrientation 2) o (g' j).core = 0) ∧
      (∀ i j, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ OpenPartialHomeomorph.univUnitBall)
          (g' j).core ∧
        intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
          (f i ∘ OpenPartialHomeomorph.univUnitBall) (g' j).core = (if i = j then 1 else 0) ∧
        {p : Plane × TwoSphere | p.1 ∈ Metric.closedBall 0 1 ∧ f i p.1 = (g' j).core p.2}.Finite ∧
        ∀ x ∈ Metric.closedBall (0 : Plane) 1, ∀ y, f i x = (g' j).core y → x ∈ Metric.ball 0 1) ∧
      ∀ i j, i ≠ j → Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g' i).core (g' j).core ∧
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
          (g' i).core (g' j).core = 0 ∧
        {p : TwoSphere × TwoSphere | (g' i).core p.1 = (g' j).core p.2}.Finite ∧
        (∀ x y z, x ≠ y → (g' i).core x = (g' i).core y → (g' i).core x ≠ (g' j).core z) ∧
        ∀ k, i ≠ k → j ≠ k → ∀ x y z, (g' i).core x = (g' j).core y →
          (g' i).core x ≠ (g' k).core z := by
  obtain ⟨v, hs, hss, -⟩ := exists_isGeneralChoice o f g hfg hgg hμ Finset.univ
  refine ⟨fun j => translate (g j) (v j) (hs j (Finset.mem_univ _)).1,
    fun j => ⟨v j, fun p => rfl⟩, fun j => ?_, fun i j => ?_, fun i j hij => ?_⟩
  · simp only [translate_core]
    refine ⟨?_, (hs j (Finset.mem_univ _)).2.1⟩
    have := finite_doublePoints (translate (g j) (v j) (hs j (Finset.mem_univ _)).1) o
    rwa [translate_core] at this
  · simp only [translate_core]
    have h := (hs j (Finset.mem_univ _)).2.2 i
    exact ⟨h.1, h.2, finite_setOf_disc_eq (hf i) (g j) h.1⟩
  · simp only [translate_core]
    have h := hss i (Finset.mem_univ _) j (Finset.mem_univ _) hij
    exact ⟨h.1, h.2.1, Transverse.finite_setOf_eq (contMDiff_pushoff _ _) (contMDiff_pushoff _ _)
      h.1 (by simp), h.2.2.1, fun k hik hjk => h.2.2.2 k (Finset.mem_univ _) hik hjk⟩

end DiscEmbedding
