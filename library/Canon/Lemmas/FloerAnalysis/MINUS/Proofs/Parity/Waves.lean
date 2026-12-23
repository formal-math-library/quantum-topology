/-
Systems of waves in bands about a cut system through a tuple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Graphs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Waves over a cut system

In disjoint bands about the circles of a cut system, each starting at the entry of a common tuple,
the multiples of waves form cut systems through the tuple.  Two of them with different multiples
in each band are transverse, meet only at the zeros of the waves, and each is a graph over the
other with two zeros.

## Main definitions

* `FloerAnalysis.MinusParity.IsBandSystem γ Z e`: disjoint bands about the circles, starting at
  the entries of the tuple.
* `FloerAnalysis.MinusParity.waves he p R`: the graphs of `R i • wave (p i)`.

## Main results

* `FloerAnalysis.MinusParity.exists_isBandSystem`: bands exist.
* `FloerAnalysis.MinusParity.exists_map_of_disjoint`: maps supported in disjoint sets combine.
* `FloerAnalysis.MinusParity.IsBandSystem.isTransversePair_waves`, `isGraphOver_waves`,
  `inter_waves_subset`.
* `FloerAnalysis.MinusParity.IsBandSystem.exists_multiple`: generic multiples in given open sets.
-/

noncomputable section

open Set Function Filter Topology Canon MeasureTheory
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MinusParity

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a curve depends only on the point. -/
theorem velocity_eq_of_apply_eq (g : SimpleClosedCurve (𝓡 2) F) {s t : ℝ} (h : g s = g t) :
    g.velocity t = g.velocity s := by
  obtain ⟨m, rfl⟩ := g.injective_mod s t h
  exact g.velocity_add_int s m

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- Disjoint compact sets lie in disjoint open sets. -/
theorem exists_pairwise_disjoint_open [T2Space F] {K : Fin n → Set F} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : Fin n → Set F, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have h : ∀ i j, ∃ u v : Set F, IsOpen u ∧ IsOpen v ∧ K i ⊆ u ∧ K j ⊆ v ∧
      (i ≠ j → Disjoint u v) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨u, v, hu, hv, hiu, hjv, hdis⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨u, v, hu, hv, hiu, hjv, fun _ => hdis⟩
  choose u v hu hv hiu hjv hdis using h
  refine ⟨fun i => ⋂ j, u i j ∩ v j i, fun i => isOpen_iInter_of_finite fun j =>
    (hu i j).inter (hv j i), fun i => subset_iInter fun j => subset_inter (hiu i j) (hjv j i),
    fun i j hij => ?_⟩
  exact (hdis i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [TopologicalSpace F] in
/-- Maps of a class, each fixing the complement of one of disjoint sets, combine to one of the
class. -/
theorem exists_map_of_disjoint (G : (F → F) → Prop) (hid : G id)
    (hcomp : ∀ g h, G g → G h → G (g ∘ h)) {U : Fin n → Set F}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {g : Fin n → F → F} (hg : ∀ i, G (g i))
    (hfix : ∀ i, EqOn (g i) id (U i)ᶜ) (hmaps : ∀ i, MapsTo (g i) (U i) (U i)) :
    ∃ h, G h ∧ (∀ i, EqOn h (g i) (U i)) ∧ EqOn h id (⋃ i, U i)ᶜ := by
  suffices H : ∀ s : Finset (Fin n), ∃ h, G h ∧ (∀ i ∈ s, EqOn h (g i) (U i)) ∧
      ∀ x, (∀ i ∈ s, x ∉ U i) → h x = x by
    obtain ⟨h, hh, h1, h2⟩ := H Finset.univ
    exact ⟨h, hh, fun i => h1 i (Finset.mem_univ i), fun x hx => h2 x fun i _ hi =>
      hx (mem_iUnion_of_mem i hi)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, hid, by simp, fun x _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, hh, h1, h2⟩ := ih
    refine ⟨g a ∘ h, hcomp _ _ (hg a) hh, fun i hi x hx => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · show g i (h x) = g i x
        rw [h2 x fun j hj hxj => disjoint_left.1 (hU (ne_of_mem_of_not_mem hj ha).symm) hx hxj]
      · show g a (h x) = g i x
        rw [h1 i his hx]
        exact hfix a fun hxa =>
          disjoint_left.1 (hU (ne_of_mem_of_not_mem his ha)) (hmaps i hx) hxa
    · show g a (h x) = x
      rw [h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
      exact hfix a (hx a (Finset.mem_insert_self a s))

/-- Disjoint bands about the circles of a system which start at the entries of a tuple. -/
structure IsBandSystem (γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F)
    (e : Fin n → ℝ × ℝ → F) : Prop where
  band : ∀ i, IsAnnularBand (𝓡 2) (e i)
  disjoint : Pairwise fun i j => Disjoint (range (e i)) (range (e j))
  core : ∀ i, (range fun t => e i (t, 0)) = (γ i).range
  start : ∀ i, e i (0, 0) = Z i

/-- The circles of a system through a tuple have bands which start at the tuple, as thin as
wanted. -/
theorem exists_isBandSystem [T2Space F] (o : ManifoldOrientation (𝓡 2) F)
    {γ : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) (hZ : ∀ i, Z i ∈ (γ i).range)
    {W : Fin n → Set F} (hW : ∀ i, IsOpen (W i)) (hγW : ∀ i, (γ i).range ⊆ W i) :
    ∃ e, IsBandSystem γ Z e ∧ ∀ i, range (e i) ⊆ W i := by
  obtain ⟨U, hU, hγU, hUd⟩ :=
    exists_pairwise_disjoint_open (fun i => (γ i).isCompact_range) hγ
  choose e he hcore heU using fun i => exists_annularBand_subset o ((hU i).inter (hW i))
    (subset_inter (hγU i) (hγW i))
  choose a ha using hZ
  refine ⟨fun i => shearBand (e i) (fun _ => 0) (a i),
    ⟨fun i => isAnnularBand_shearBand (he i) contDiff_const (fun _ => rfl) (a i),
      fun i j hij => (hUd hij).mono ((range_shearBand_subset _ _ _).trans
        ((heU i).trans inter_subset_left)) ((range_shearBand_subset _ _ _).trans
          ((heU j).trans inter_subset_left)), fun i => ?_, fun i => ?_⟩,
    fun i => (range_shearBand_subset _ _ _).trans ((heU i).trans inter_subset_right)⟩
  · rw [← hcore i]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t + a i, by simp [shearBand,
      IsAnnularBand.parallel]⟩) (range_subset_iff.2 fun t => ⟨t - a i, by simp [shearBand,
      IsAnnularBand.parallel]⟩)
  · rw [← ha i, ← hcore i]
    simp [shearBand, IsAnnularBand.parallel]

variable {γ : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F} {e : Fin n → ℝ × ℝ → F}

namespace IsBandSystem

variable (hb : IsBandSystem γ Z e)
include hb

omit [IsManifold (𝓡 2) ∞ F] in
/-- Each circle lies in its band. -/
theorem range_subset (i : Fin n) : (γ i).range ⊆ range (e i) :=
  (hb.core i).symm.subset.trans (range_subset_iff.2 fun _ => ⟨_, rfl⟩)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The multiples of waves in the bands. -/
def waves (p R : Fin n → ℝ) (i : Fin n) : SimpleClosedCurve (𝓡 2) F :=
  graph (hb.band i) (f := fun t => R i * wave (p i) t) (contDiff_const.mul (contDiff_wave _))
    fun t => by simp only; rw [periodic_wave]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The points of a wave. -/
theorem waves_apply (p R : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    waves hb p R i t = e i (t, R i * wave (p i) t) :=
  graph_apply _ _ _ t

omit [IsManifold (𝓡 2) ∞ F] in
/-- The waves lie in the bands. -/
theorem range_waves_subset (p R : Fin n → ℝ) (i : Fin n) :
    (waves hb p R i).range ⊆ range (e i) :=
  range_subset_iff.2 fun t => ⟨_, (waves_apply hb p R i t).symm⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The waves of multiple zero are the circles. -/
theorem range_waves_zero (p : Fin n → ℝ) (i : Fin n) : (waves hb p 0 i).range = (γ i).range := by
  rw [← hb.core i, SimpleClosedCurve.range]
  exact congrArg range (funext fun t => by simp [waves_apply])

omit [IsManifold (𝓡 2) ∞ F] in
/-- Every wave passes through the entries of the tuple. -/
theorem mem_waves (p R : Fin n → ℝ) (i : Fin n) : Z i ∈ (waves hb p R i).range :=
  ⟨0, by rw [waves_apply, wave_zero, mul_zero, hb.start]⟩

variable [T2Space F]

/-- The waves over a cut system form one. -/
theorem isCutSystem_waves (o : ManifoldOrientation (𝓡 2) F) (hγ : IsCutSystem γ)
    (p R : Fin n → ℝ) : IsCutSystem (waves hb p R) := by
  have hper : ∀ i u, Periodic (fun t => u * R i * wave (p i) t) 1 := fun i u t => by
    simp only; rw [periodic_wave]
  choose g hg hgmove using fun i => exists_isIsotopicToIdIn_of_family o
    (H := fun z : ℝ × ℝ => e i (z.2, z.1 * R i * wave (p i) z.2))
    ((hb.band i).contMDiff.comp (contDiff_snd.prodMk ((contDiff_fst.mul contDiff_const).mul
      ((contDiff_wave _).comp contDiff_snd))).contMDiff)
    (fun u _ => ⟨graph (hb.band i) (contDiff_const.mul (contDiff_wave _)) (hper i u),
      fun t => graph_apply _ _ _ t⟩)
    (fun u t => by simp only; rw [periodic_wave, (hb.band i).periodic])
    (hb.band i).isOpen_range fun u _ t => mem_range_self _
  obtain ⟨h, hh, hh1, -⟩ := exists_map_of_disjoint (IsTwistGenerated (𝓡 2)) .id
    (fun _ _ hg hh => hg.comp hh) hb.disjoint
    (fun i => .of_isotopy (hg i).isCompactlyIsotopicToId)
    (fun i x hx => (hg i).apply_of_notMem hx) fun i => (hg i).mapsTo
  have him : ∀ i, (waves hb p R i).range = h '' (γ i).range := fun i => by
    rw [← hb.core i, ← range_comp, SimpleClosedCurve.range]
    refine congrArg range (funext fun t => ?_)
    show waves hb p R i t = h (e i (t, 0))
    rw [hh1 i (mem_range_self _), waves_apply]
    simpa using (hgmove i t).symm
  refine ⟨fun i j hij => (hb.disjoint hij).mono (range_waves_subset hb p R i)
    (range_waves_subset hb p R j), ?_⟩
  rw [iUnion_congr him, ← image_iUnion, ← image_compl_eq hh.bijective]
  exact hγ.2.image h hh.contMDiff.continuous.continuousOn

variable {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A wave read in the band of another. -/
theorem waves_eq_shearBand (a b : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    waves hb p b i t =
      shearBand (e i) (fun t => a i * wave (p i) t) 0 (t, (b i - a i) * wave (p i) t) := by
  rw [waves_apply]
  simp only [shearBand, add_zero]
  rw [show (b i - a i) * wave (p i) t + a i * wave (p i) t = b i * wave (p i) t by ring]

include hp

/-- Waves of different multiples are transverse. -/
theorem isTransversePair_waves (o : ManifoldOrientation (𝓡 2) F) (hγ : IsCutSystem γ)
    {a b : Fin n → ℝ} (hab : ∀ i, a i ≠ b i) :
    IsTransversePair (waves hb p a) (waves hb p b) Z := by
  refine ⟨isCutSystem_waves hb o hγ p a, isCutSystem_waves hb o hγ p b, fun i j => ?_,
    fun i => ⟨mem_waves hb p a i, mem_waves hb p b i⟩⟩
  rcases eq_or_ne i j with rfl | hij
  · have hper : Periodic (fun t => a i * wave (p i) t) 1 := fun t => by simp [periodic_wave _ t]
    have hs := isAnnularBand_shearBand (hb.band i) (contDiff_const.mul (contDiff_wave (p i)))
      hper 0
    show (hs.parallel 0).IsTransverse _
    rw [IsAnnularBand.isTransverse_parallel_iff]
    intro t _ ht
    have hfun : (fun u => bandHeight (shearBand (e i) (fun t => a i * wave (p i) t) 0)
        (waves hb p b i u)) = fun u => (b i - a i) * wave (p i) u := funext fun u => by
      rw [waves_eq_shearBand hb a b i u, hs.bandHeight_apply]
    rw [waves_eq_shearBand hb a b i t, hs.bandHeight_apply] at ht
    have hw : wave (p i) t = 0 :=
      (mul_eq_zero.1 ht).resolve_left (sub_ne_zero.2 (Ne.symm (hab i)))
    rw [hfun, deriv_const_mul_field]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm (hab i))) (deriv_wave_ne_zero (hp i) hw)
  · exact SimpleClosedCurve.isTransverse_of_disjoint ((hb.disjoint hij).mono
      (range_waves_subset hb p a i) (range_waves_subset hb p b j))

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Waves of different multiples are graphs over each other with two zeros. -/
theorem isGraphOver_waves {a b : Fin n → ℝ} (hab : ∀ i, a i ≠ b i) :
    IsGraphOver (waves hb p a) (waves hb p b) Z := by
  refine ⟨fun i => shearBand (e i) (fun t => a i * wave (p i) t) 0,
    fun i t => (b i - a i) * wave (p i) t,
    fun i => isAnnularBand_shearBand (hb.band i) (contDiff_const.mul (contDiff_wave _))
      (fun t => by simp only; rw [periodic_wave]) 0,
    fun i j hij => (hb.disjoint hij).mono (range_shearBand_subset _ _ _)
      (range_shearBand_subset _ _ _),
    fun i => ⟨rfl, contDiff_const.mul (contDiff_wave _),
      fun t => by simp only; rw [periodic_wave], ?_, ?_, by simp, ?_, p i, hp i, ?_,
      fun t ht => ?_⟩⟩
  · exact congrArg range (funext fun t => (waves_eq_shearBand hb a b i t).symm)
  · simp [shearBand, hb.start i]
  · rw [deriv_const_mul_field]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm (hab i))) (deriv_wave_ne_zero (hp i) (wave_zero _))
  · rw [deriv_const_mul_field]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm (hab i))) (deriv_wave_ne_zero (hp i) (wave_self _))
  · rw [mul_eq_zero, or_iff_right (sub_ne_zero.2 (Ne.symm (hab i))), wave_eq_zero_iff (hp i) ht]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Waves of different multiples meet only at the zeros of the waves. -/
theorem inter_waves_subset {a b : Fin n → ℝ} (hab : ∀ i, a i ≠ b i) (i j : Fin n) :
    (waves hb p a i).range ∩ (waves hb p b j).range ⊆
      range Z ∪ range fun k => e k (p k, 0) := by
  rintro x ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
  rw [waves_apply, waves_apply] at ht
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hb.disjoint hij) ⟨_, rfl⟩ ⟨_, ht⟩
  obtain ⟨h2, m, h1⟩ := (hb.band i).injective_mod _ _ ht
  simp only at h1 h2
  have hw : wave (p i) s = wave (p i) t := by
    rw [h1]
    simpa using (periodic_wave (p i)).int_mul m t
  rw [waves_apply]
  rw [hw] at h2
  have hwt : wave (p i) t = 0 := by
    by_contra hne
    exact hab i (mul_right_cancel₀ hne h2.symm)
  rw [hw, hwt, mul_zero]
  have hfr : e i (s, 0) = e i (Int.fract s, 0) := ((hb.band i).apply_fract s 0).symm
  have hwf : wave (p i) (Int.fract s) = 0 := by
    rw [← hwt, ← hw, show Int.fract s = s - (⌊s⌋ : ℝ) * 1 by rw [Int.fract, mul_one]]
    exact (periodic_wave (p i)).sub_int_mul_eq _
  rcases (wave_eq_zero_iff (hp i) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩).1 hwf with h | h
  · exact .inl ⟨i, by rw [hfr, h, hb.start]⟩
  · exact .inr ⟨i, by rw [hfr, h]⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Generic multiples: in given open sets, off given finite sets, with waves transverse to given
curves. -/
theorem exists_multiple {ι : Type*} [Finite ι] (c : ι → SimpleClosedCurve (𝓡 2) F) (i : Fin n)
    {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) {S : Set ℝ} (hS : S.Finite) :
    ∃ r ∈ O, r ∉ S ∧ ∀ (R : Fin n → ℝ) k, R i = r → (waves hb p R i).IsTransverse (c k) := by
  have hbad : ∀ k, volume {r : ℝ | ¬ (graph (hb.band i) (f := fun t => 0 + r * wave (p i) t)
      (contDiff_const.add (contDiff_const.mul (contDiff_wave _)))
      (fun t => by simp only; rw [periodic_wave])).IsTransverse (c k)} = 0 := fun k =>
    volume_not_isTransverse_graph (hb.band i) (f := fun _ => 0) contDiff_const (fun _ => rfl)
      (contDiff_wave _) (periodic_wave _) (fun _ h => deriv_wave_ne_zero (hp i) h) _ _ (c k)
  obtain ⟨r, hr, hr'⟩ := not_subset.1 fun h : O ⊆ (⋃ k, _) ∪ S =>
    (hO.measure_pos volume hne).ne' (measure_mono_null h
      (measure_union_null (measure_iUnion_null hbad) (hS.measure_zero _)))
  rw [mem_union, mem_iUnion, not_or, not_exists] at hr'
  refine ⟨r, hr, hr'.2, fun R k hR => ?_⟩
  have h := not_not.1 (hr'.1 k)
  convert h using 1
  refine SimpleClosedCurve.ext_toFun (funext fun t => ?_)
  refine (waves_apply hb p R i t).trans (Eq.trans ?_ (graph_apply _ _ _ t).symm)
  simp only [zero_add, hR]

end IsBandSystem

end FloerAnalysis.MinusParity
