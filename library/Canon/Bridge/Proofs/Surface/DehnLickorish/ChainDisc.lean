/-
The complement of a chain of 2 g curves on a closed surface of genus g.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.SphereTree
import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointPair
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The complement of a chain of curves

On a closed surface of genus `g` let each of `2 g` curves cross the next one once and be disjoint
from the others.  Cut along the curves of odd number and capped, the surface is a sphere, in which
those of even number become arcs that join the `2 g` centres into one arc.  So the complement of
the chain is an open disc.

## Main definitions

* `Canon.IsTransverseChain c n`: the curves `c 1, …, c n` form a chain.
* `Canon.chainSupport c n`: their union.

## Main results

* `Canon.IsTransverseChain.isSimplyConnected_compl`,
  `Canon.IsTransverseChain.nonempty_homeomorph_complex`: the complement is an open disc.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Each of the curves `c 1, …, c n` crosses the next one transversally in one point and is
disjoint from the others. -/
structure IsTransverseChain (c : ℕ → SimpleClosedCurve (𝓡 2) F) (n : ℕ) : Prop where
  /-- Neighbours are transverse. -/
  isTransverse : ∀ i, 1 ≤ i → i + 1 ≤ n → (c i).IsTransverse (c (i + 1))
  /-- Neighbours meet once. -/
  ncard_inter : ∀ i, 1 ≤ i → i + 1 ≤ n → ((c i).range ∩ (c (i + 1)).range).ncard = 1
  /-- Other curves are disjoint. -/
  disjoint : ∀ i j, 1 ≤ i → i + 1 < j → j ≤ n → Disjoint (c i).range (c j).range

/-- The union of the curves `c 1, …, c n`. -/
def chainSupport (c : ℕ → SimpleClosedCurve (𝓡 2) F) (n : ℕ) : Set F :=
  ⋃ i ∈ Finset.Icc 1 n, (c i).range

/-- A point is on a chain when it is on one of its curves. -/
theorem mem_chainSupport {c : ℕ → SimpleClosedCurve (𝓡 2) F} {n : ℕ} {x : F} :
    x ∈ chainSupport c n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ x ∈ (c i).range := by
  simp [chainSupport, and_assoc]

/-- Two curves with one common point meet at the parameters differing from one by integers. -/
theorem SimpleClosedCurve.exists_param_of_ncard_eq_one {γ δ : SimpleClosedCurve (𝓡 2) F}
    (h : (γ.range ∩ δ.range).ncard = 1) :
    ∃ s, γ s ∈ δ.range ∧ ∀ t, γ t ∈ δ.range → ∃ m : ℤ, t = s + m := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h
  obtain ⟨⟨s, hs⟩, hpδ⟩ : p ∈ γ.range ∩ δ.range := hp ▸ mem_singleton p
  refine ⟨s, hs ▸ hpδ, fun t ht => γ.injective_mod s t ?_⟩
  have : γ.toFun t ∈ ({p} : Set F) := hp ▸ ⟨⟨t, rfl⟩, ht⟩
  exact hs.trans (mem_singleton_iff.1 this).symm

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve transverse to the core of a band leaves a crossing to the one side and comes to it
from the other. -/
theorem IsAnnularBand.exists_side_of_transverse (he : IsAnnularBand (𝓡 2) e)
    {γ : SimpleClosedCurve (𝓡 2) F} (ht : (he.parallel 0).IsTransverse γ) {s : ℝ}
    (hs : γ s ∈ (he.parallel 0).range) :
    ∃ b, (∀ᶠ t in 𝓝[>] s, γ t ∈ range e ∧ 0 < coreSide b * bandHeight e (γ t)) ∧
      ∀ᶠ t in 𝓝[<] s, γ t ∈ range e ∧ 0 < coreSide (!b) * bandHeight e (γ t) := by
  obtain ⟨hsr, h0⟩ := he.mem_range_parallel_iff.1 hs
  have hd := ((he.contDiffAt_height_comp γ hsr).differentiableAt (by simp)).hasDerivAt
  set d := deriv (fun u => bandHeight e (γ u)) s
  have hne : d ≠ 0 := (he.isTransverse_parallel_iff γ 0).1 ht s hsr h0
  have hin : ∀ᶠ t in 𝓝 s, γ t ∈ range e :=
    γ.contMDiff_toFun.continuous.continuousAt.eventually (he.isOpen_range.mem_nhds hsr)
  obtain ⟨b, hb⟩ : ∃ b, 0 < coreSide b * d := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨false, by simpa [coreSide] using h⟩
    · exact ⟨true, by simpa [coreSide] using h⟩
  have hlim := (hasDerivAt_iff_tendsto_slope.1 (hd.const_mul (coreSide b)))
  have hpos : ∀ᶠ t in 𝓝[≠] s,
      0 < slope (fun u => coreSide b * bandHeight e (γ u)) s t :=
    hlim.eventually (lt_mem_nhds hb)
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hin, nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hpos,
      self_mem_nhdsWithin] with t h1 h2 h3
    refine ⟨h1, ?_⟩
    rw [slope_def_field, h0, mul_zero, sub_zero] at h2
    exact (div_pos_iff_of_pos_right (sub_pos.2 h3)).1 h2
  · filter_upwards [nhdsWithin_le_nhds hin, nhdsWithin_mono _ (fun t ht => ne_of_lt ht) hpos,
      self_mem_nhdsWithin] with t h1 h2 h3
    refine ⟨h1, ?_⟩
    rw [slope_def_field, h0, mul_zero, sub_zero] at h2
    rcases div_pos_iff.1 h2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd (sub_pos.1 h) (not_lt.2 (le_of_lt h3))
    · cases b <;> simp [coreSide] at h ⊢ <;> linarith

variable {S : ClosedOrientedManifold 2}

/-- A curve running on one side of the core of a band into the core runs into the centre of the
disc of that side. -/
theorem BandCapping.tendsto_toFun {n : ℕ} {e : Fin n → ℝ × ℝ → S.carrier} (C : BandCapping S e)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) {γ : SimpleClosedCurve (𝓡 2) S.carrier} {i : Fin n}
    {b : Bool} {s : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 s) (hs : γ s ∈ ((he i).parallel 0).range)
    (h : ∀ᶠ t in l, γ t ∈ range (e i) ∧ 0 < coreSide b * bandHeight (e i) (γ t)) :
    Tendsto (fun t => C.toFun (γ t)) l (𝓝 (C.disc (i, b) 0)) := by
  obtain ⟨hsr, h0⟩ := (he i).mem_range_parallel_iff.1 hs
  have hH : Tendsto (fun t => bandHeight (e i) (γ t)) l (𝓝 0) :=
    h0 ▸ (((he i).contDiffAt_height_comp γ hsr).continuousAt.tendsto.mono_left hl)
  have hev : ∀ᶠ t in l, ∃ v, C.toFun (γ t) = C.disc (i, b) v ∧
      ‖v‖ = |bandHeight (e i) (γ t)| := h.mono fun t ht => by
    obtain ⟨⟨q, hq⟩, hp⟩ := ht
    rw [← hq, (he i).bandHeight_apply] at hp ⊢
    refine ⟨_, C.toFun_band i b q hp, ?_⟩
    rw [norm_turnPolar, abs_mul]
    cases b <;> simp [coreSide]
  choose! v hv using show ∀ t, (∃ v, C.toFun (γ t) = C.disc (i, b) v ∧
      ‖v‖ = |bandHeight (e i) (γ t)|) → ∃ v, C.toFun (γ t) = C.disc (i, b) v ∧
      ‖v‖ = |bandHeight (e i) (γ t)| from fun t h => h
  replace hv : ∀ᶠ t in l, C.toFun (γ t) = C.disc (i, b) (v t) ∧
      ‖v t‖ = |bandHeight (e i) (γ t)| := hev.mono hv
  have hv0 : Tendsto v l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (Tendsto.congr' ?_ (by simpa using hH.abs))
    exact hv.mono fun t ht => ht.2.symm
  exact (((C.isLocalDiffeomorph_disc (i, b)).contMDiff.continuous.tendsto 0).comp hv0).congr'
    (hv.mono fun t ht => ht.1.symm)

variable [ConnectedSpace S.carrier]

/-- A closed connected surface of Euler characteristic two is the round sphere. -/
theorem nonempty_homeomorph_sphere_of_hasEulerChar (h : HasEulerChar S.carrier 2) :
    Nonempty (S.carrier ≃ₜ Sphere2) := by
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain rfl : m = 0 := by
    have := h.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph D.toHomeomorph.symm)
    omega
  obtain ⟨D', -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType SphereCurves.sphere₂
    isSurfaceOfType_sphere
  exact ⟨D.toHomeomorph.trans D'.toHomeomorph.symm⟩

variable {g : ℕ} {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

namespace IsTransverseChain

omit [ConnectedSpace S.carrier] in
/-- The union of a chain is compact. -/
theorem isCompact_support (n : ℕ) : IsCompact (chainSupport c n) :=
  (Finset.Icc 1 n).isCompact_biUnion fun i _ => (c i).isCompact_range

/-- Some point is off the chain. -/
theorem nonempty_compl (n : ℕ) : (chainSupport c n)ᶜ.Nonempty := by
  by_contra h
  have hi : interior (chainSupport c (n)) = ∅ := by
    refine interior_eq_empty_of_subset_curves (I := 𝓡 2)
      (γ := fun i : Finset.Icc 1 (n) => (c i).toFun) (s := fun _ => univ) (by simp)
      (fun i t _ => ((c i).contMDiff_toFun t).of_le (by simp)) fun x hx => ?_
    obtain ⟨i, h1, h2, hi⟩ := mem_chainSupport.1 hx
    exact mem_iUnion.2 ⟨⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, image_univ ▸ hi⟩
  rw [compl_empty_iff.1 (not_nonempty_iff_eq_empty.1 h), interior_univ] at hi
  exact univ_nonempty.ne_empty hi

variable (hc : IsTransverseChain c (2 * g))
include hc

/-- The curves of odd number do not separate together. -/
theorem isPreconnected_compl_odd :
    ∀ k ≤ g, IsPreconnected (⋃ j : Fin k, (c (2 * j + 1)).range)ᶜ := by
  intro k
  induction k with
  | zero => intro; simpa using isPreconnected_univ
  | succ k ih =>
    intro hk
    set U := (⋃ j : Fin k, (c (2 * j + 1)).range)ᶜ
    have hU : IsOpen U :=
      (isClosed_iUnion_of_finite fun j => (c _).isCompact_range.isClosed).isOpen_compl
    have hsub : ∀ i, 2 * k + 1 ≤ i → i ≤ 2 * g → (c i).range ⊆ U := fun i hi hig x hx h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hc.disjoint (2 * j + 1) i (by omega) (by omega) hig) hj hx
    have h := isPreconnected_diff_of_odd S.orientation hU (ih (by omega))
      (hsub (2 * k + 1) le_rfl (by omega)) (hsub (2 * k + 2) (by omega) (by omega))
      (hc.isTransverse (2 * k + 1) (by omega) (by omega))
      (by rw [hc.ncard_inter (2 * k + 1) (by omega) (by omega)]; exact odd_one)
    refine Eq.mpr (congrArg IsPreconnected (Set.ext fun x => ?_)) h
    simp only [U, mem_compl_iff, mem_iUnion, Set.mem_sdiff, not_exists]
    exact Fin.forall_fin_succ'

/-- The complement of a chain of `2 g` curves is homeomorphic to the complement in the sphere of a
continuum that does not separate and has more than one point. -/
theorem exists_homeomorph_compl (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g)) :
    ∃ X : Set Sphere2, Sphere2.IsFullContinuum X ∧ X.Nonempty ∧
      Nonempty (((chainSupport c (2 * g))ᶜ : Set S.carrier) ≃ₜ (Xᶜ : Set Sphere2)) := by
  classical
  -- disjoint bands about the curves of odd number
  have hdo : Pairwise fun i j : Fin g =>
      Disjoint (c (2 * i + 1)).range (c (2 * j + 1)).range := fun i j hij => by
    rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact hc.disjoint _ _ (by omega) (by omega) (by omega)
    · exact (hc.disjoint _ _ (by omega) (by omega) (by omega)).symm
  obtain ⟨O, hO, hOd⟩ :=
    exists_pairwise_disjoint_open (fun i : Fin g => (c (2 * i + 1)).isCompact_range) hdo
  choose e he hpar heO using fun i : Fin g =>
    exists_annularBand_subset S.orientation (hO i).1 (hO i).2
  have hd : Pairwise (Disjoint on fun i => range (e i)) := fun i j hij =>
    (hOd hij).mono (heO i) (heO j)
  have hcore : coreCompl e = (⋃ j : Fin g, (c (2 * j + 1)).range)ᶜ := by
    ext y
    simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, ← hpar]
    exact ⟨fun h i ⟨t, ht⟩ => h i t ht, fun h i t ht => h i ⟨t, ht⟩⟩
  have hne : (coreCompl e).Nonempty :=
    ⟨_, apply_mem_coreCompl he hd (⟨0, hg⟩ : Fin g) (q := (0, 1)) one_ne_zero⟩
  have hconn : IsConnected (coreCompl e) := ⟨hne, hcore ▸ hc.isPreconnected_compl_odd g le_rfl⟩
  obtain ⟨C⟩ := nonempty_bandCapping e he hd
  have := C.connectedSpace hconn
  obtain ⟨h⟩ := nonempty_homeomorph_sphere_of_hasEulerChar (S := C.surface)
    (by simpa using C.hasEulerChar _ (ClosedOrientedManifold.hasEulerChar_of_homTwoCard hS))
  set φ : S.carrier → Sphere2 := fun x => h (C.toFun x) with hφ
  set P : Fin g × Bool → Sphere2 := fun k => h (C.disc k 0) with hP
  have hPi : Injective P := fun k k' hk => by_contra fun hne =>
    disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩ ⟨0, (h.injective hk).symm⟩
  have hφP : ∀ x ∈ coreCompl e, ∀ k, φ x ≠ P k := fun x hx k hk =>
    C.mapsTo_toFun hx ⟨k, (h.injective hk).symm⟩
  have hφi : InjOn φ (coreCompl e) := fun x hx y hy hxy =>
    C.leftInvOn.injOn hx hy (h.injective hxy)
  have hφc : ContinuousOn φ (coreCompl e) :=
    h.continuous.comp_continuousOn C.contMDiffOn_toFun.continuousOn
  -- where the even curves meet the others
  have hoff : ∀ (i : Fin g) (t : ℝ), (∀ j : Fin g, (j = i ∨ (j : ℕ) = i + 1) →
      c (2 * i + 2) t ∉ (c (2 * j + 1)).range) → c (2 * i + 2) t ∈ coreCompl e := by
    intro i t ht
    rw [hcore, mem_compl_iff, mem_iUnion]
    rintro ⟨j, hj⟩
    rcases lt_trichotomy (j : ℕ) i with hji | hji | hji
    · exact disjoint_left.1 (hc.disjoint _ _ (by omega) (by omega) (by omega)) hj ⟨t, rfl⟩
    · exact ht j (.inl (Fin.ext hji)) hj
    · rcases (Nat.succ_le_of_lt hji).eq_or_lt with hji' | hji'
      · exact ht j (.inr hji'.symm) hj
      · exact disjoint_left.1 (hc.disjoint (2 * i + 2) (2 * j + 1) (by omega) (by omega)
          (by omega)) ⟨t, rfl⟩ hj
  -- the even curves at a crossing
  have hend : ∀ (i j : Fin g), (j = i ∨ (j : ℕ) = i + 1) →
      ∀ s, c (2 * i + 2) s ∈ (c (2 * j + 1)).range → ∃ b,
        Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[>] s) (𝓝 (P (j, b))) ∧
        Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[<] s) (𝓝 (P (j, !b))) := by
    intro i j hij s hs
    have htr : ((he j).parallel 0).IsTransverse (c (2 * i + 2)) := by
      rw [hpar]
      rcases hij with rfl | hij
      · exact hc.isTransverse (2 * j + 1) (by omega) (by omega)
      · intro u t hut
        rw [Set.pair_comm]
        have hti := hc.isTransverse (2 * i + 2) (by omega) (by omega)
        rw [show 2 * (i : ℕ) + 2 + 1 = 2 * j + 1 by omega] at hti
        exact hti t u hut.symm
    rw [← hpar j] at hs
    obtain ⟨b, hr, hl⟩ := (he j).exists_side_of_transverse htr hs
    exact ⟨b, (h.continuous.tendsto _).comp (C.tendsto_toFun he nhdsWithin_le_nhds hs hr),
      (h.continuous.tendsto _).comp (C.tendsto_toFun he nhdsWithin_le_nhds hs hl)⟩
  -- the arc of an even curve between two crossings
  have harc : ∀ (i : Fin g) (a b : ℝ) (k k' : Fin g × Bool), a < b → b ≤ a + 1 → k ≠ k' →
      (∀ t ∈ Ioo a b, c (2 * i + 2) t ∈ coreCompl e) →
      Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[>] a) (𝓝 (P k)) →
      Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[<] b) (𝓝 (P k')) →
      Sphere2.IsFullContinuum (insert (P k) (insert (P k')
        ((fun t => φ (c (2 * i + 2) t)) '' Ioo a b))) := by
    intro i a b k k' hab hb hk hmem hka hkb
    refine Sphere2.isFullContinuum_arc hab
      (hφc.comp (c _).contMDiff_toFun.continuous.continuousOn hmem) (fun t ht u hu htu => ?_)
      (fun ⟨t, ht, htk⟩ => hφP _ (hmem t ht) k htk) (fun ⟨t, ht, htk⟩ => hφP _ (hmem t ht) k' htk)
      (hPi.ne hk) hka hkb
    obtain ⟨m, rfl⟩ := (c _).injective_mod t u (hφi (hmem t ht) (hmem u hu) htu)
    have : |((m : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.2, hu.1], by linarith [ht.1, hu.2]⟩
    simp [Int.abs_lt_one_iff.1 (by exact_mod_cast this : |m| < 1)]
  let T : ℕ → Set Sphere2 := fun k => P '' {q | k ≤ (q.1 : ℕ)} ∪
    φ '' ({x | ∃ i : Fin g, k ≤ (i : ℕ) ∧ x ∈ (c (2 * i + 2)).range} ∩ coreCompl e)
  have hT : ∀ d k, k + d + 1 = g → Sphere2.IsFullContinuum (T k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      let i : Fin g := ⟨k, by omega⟩
      obtain ⟨s, hs, hsu⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
        (γ := c (2 * i + 2)) (δ := c (2 * i + 1))
        (by rw [inter_comm]; exact hc.ncard_inter (2 * i + 1) (by omega) (by omega))
      obtain ⟨b, hr, hl⟩ := hend i i (.inl rfl) s hs
      have hl' : Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[<] (s + 1)) (𝓝 (P (i, !b))) := by
        have hm : Tendsto (fun t : ℝ => t - 1) (𝓝[<] (s + 1)) (𝓝[<] s) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right 1).tendsto' _ _ (by ring)).mono_left
            nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
              simp only [mem_Iio] at ht ⊢; linarith⟩
        refine (hl.comp hm).congr fun t => ?_
        exact congrArg φ ((c (2 * i + 2)).periodic.sub_eq t)
      have hmem : ∀ t ∈ Ioo s (s + 1), c (2 * i + 2) t ∈ coreCompl e := fun t ht =>
        hoff i t fun j hj hjt => by
          obtain rfl : j = i := hj.resolve_right (by simp only [i]; omega)
          obtain ⟨m, rfl⟩ := hsu t hjt
          have h1 : (0 : ℝ) < m ∧ (m : ℝ) < (1 : ℤ) := by
            constructor <;> [skip; push_cast] <;> linarith [ht.1, ht.2]
          have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          omega
      convert harc i s (s + 1) (i, b) (i, !b) (by linarith) le_rfl (by simp) hmem hr hl' using 1
      have hiff : ∀ j : Fin g, k ≤ (j : ℕ) ↔ j = i := fun j =>
        ⟨fun hj => Fin.ext (by simp only [i]; omega), fun hj => hj ▸ le_rfl⟩
      ext z
      constructor
      · rintro (⟨⟨j, a⟩, hj, rfl⟩ | ⟨x, ⟨⟨j, hj, t, rfl⟩, hx⟩, rfl⟩)
        · obtain rfl := (hiff j).1 hj
          cases a <;> cases b <;> simp
        · obtain rfl := (hiff j).1 hj
          refine .inr (.inr ⟨t - ⌊t - s⌋, ⟨?_, ?_⟩, congrArg φ
            ((c (2 * i + 2)).periodic.sub_int_mul_eq ⌊t - s⌋ |>.trans rfl |> fun h => by
              simpa using h)⟩)
          · rcases (Int.floor_le (t - s)).eq_or_lt with h' | h'
            · refine absurd hx fun hx' => ?_
              obtain ⟨u, hu⟩ := hs
              refine hx' i u ((congrFun (congrArg SimpleClosedCurve.toFun (hpar i)) u).trans
                (hu.trans ?_))
              have := (c (2 * i + 2)).periodic.sub_int_mul_eq (x := t) ⌊t - s⌋
              rw [mul_one, h', sub_sub_cancel] at this
              exact this
            · linarith
          · linarith [Int.lt_floor_add_one (t - s)]
      · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
        · exact .inl ⟨_, (show k ≤ k from le_rfl), rfl⟩
        · exact .inl ⟨_, (show k ≤ k from le_rfl), rfl⟩
        · exact .inr ⟨_, ⟨⟨i, le_rfl, t, rfl⟩, hmem t ht⟩, rfl⟩
    | succ d ih =>
      intro k hk
      let i : Fin g := ⟨k, by omega⟩
      let j : Fin g := ⟨k + 1, by omega⟩
      obtain ⟨s, hs, hsu⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
        (γ := c (2 * i + 2)) (δ := c (2 * i + 1))
        (by rw [inter_comm]; exact hc.ncard_inter (2 * i + 1) (by omega) (by omega))
      obtain ⟨s₀, hs₀, hsu₀⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
        (γ := c (2 * i + 2)) (δ := c (2 * j + 1))
        (by rw [show 2 * (j : ℕ) + 1 = 2 * i + 2 + 1 by simp only [i, j]; omega]
            exact hc.ncard_inter (2 * i + 2) (by omega) (by simp only [i]; omega))
      have hper : ∀ (n : ℤ) (t : ℝ), c (2 * i + 2) (t + n) = c (2 * i + 2) t := fun n t => by
        simpa using ((c (2 * i + 2)).periodic.int_mul n) t
      set s' := s₀ - ⌊s₀ - s⌋ with hs'
      have hs'c : c (2 * i + 2) s' ∈ (c (2 * j + 1)).range := by
        have := hper (-⌊s₀ - s⌋) s₀
        push_cast at this
        rw [hs', sub_eq_add_neg, this]
        exact hs₀
      have hne : ∀ t, c (2 * i + 2) t ∈ (c (2 * i + 1)).range →
          c (2 * i + 2) t ∉ (c (2 * j + 1)).range :=
        fun t h1 h2 => disjoint_left.1 (hdo (Fin.ne_of_val_ne (by simp [i, j]))) h1 h2
      have hs1 : s < s' := by
        rcases (Int.floor_le (s₀ - s)).eq_or_lt with h' | h'
        · exact absurd hs'c (hne s' (by rw [hs', h', sub_sub_cancel]; exact hs))
        · linarith
      have hs2 : s' < s + 1 := by linarith [Int.lt_floor_add_one (s₀ - s)]
      obtain ⟨b, hr, hl⟩ := hend i i (.inl rfl) s hs
      obtain ⟨b', hr', hl'⟩ := hend i j (.inr rfl) s' hs'c
      have hl1 : Tendsto (fun t => φ (c (2 * i + 2) t)) (𝓝[<] (s + 1)) (𝓝 (P (i, !b))) := by
        have hm : Tendsto (fun t : ℝ => t - 1) (𝓝[<] (s + 1)) (𝓝[<] s) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right 1).tendsto' _ _ (by ring)).mono_left
            nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
              simp only [mem_Iio] at ht ⊢; linarith⟩
        refine (hl.comp hm).congr fun t => ?_
        exact congrArg φ ((c (2 * i + 2)).periodic.sub_eq t)
      have hsolve : ∀ t ∈ Icc s (s + 1), t ≠ s → t ≠ s + 1 → t ≠ s' →
          c (2 * i + 2) t ∈ coreCompl e := by
        intro t ht h1 h2 h3
        refine hoff i t fun l hl hlt => ?_
        rcases hl with rfl | hl
        · obtain ⟨m, rfl⟩ := hsu t hlt
          have h4 : (0 : ℝ) ≤ m ∧ (m : ℝ) ≤ (1 : ℤ) := by
            constructor <;> [skip; push_cast] <;> linarith [ht.1, ht.2]
          have h5 : (0 : ℤ) ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · exact h1 (by simp)
          · exact h2 (by simp)
        · obtain rfl : l = j := Fin.ext hl
          obtain ⟨m, rfl⟩ := hsu₀ t hlt
          have h4 : |((m + ⌊s₀ - s⌋ : ℤ) : ℝ)| < 1 := by
            push_cast
            exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h5 : m = -⌊s₀ - s⌋ := by
            linarith [Int.abs_lt_one_iff.1 (by exact_mod_cast h4 : |m + ⌊s₀ - s⌋| < 1)]
          exact h3 (by rw [h5, hs']; push_cast; ring)
      have hm1 : ∀ t ∈ Ioo s s', c (2 * i + 2) t ∈ coreCompl e := fun t ht =>
        hsolve t ⟨ht.1.le, by linarith [ht.2]⟩ ht.1.ne' (by linarith [ht.2]) ht.2.ne
      have hm2 : ∀ t ∈ Ioo s' (s + 1), c (2 * i + 2) t ∈ coreCompl e := fun t ht =>
        hsolve t ⟨by linarith [ht.1], ht.2.le⟩ (by linarith [ht.1]) ht.2.ne ht.1.ne'
      have hij : i ≠ j := Fin.ne_of_val_ne (by simp [i, j])
      have h₁ := harc i s s' (i, b) (j, !b') hs1 hs2.le (by simp [hij]) hm1 hr hl'
      have h₂ := harc i s' (s + 1) (j, b') (i, !b) hs2 (by linarith) (by simp [hij.symm]) hm2 hr'
        hl1
      set f := fun t => φ (c (2 * i + 2) t)
      set A₁ := insert (P (i, b)) (insert (P (j, !b')) (f '' Ioo s s'))
      set A₂ := insert (P (j, b')) (insert (P (i, !b)) (f '' Ioo s' (s + 1)))
      have hPT : ∀ q, P q ∈ T (k + 1) ↔ k + 1 ≤ (q.1 : ℕ) := fun q => by
        refine ⟨?_, fun hq => .inl ⟨q, hq, rfl⟩⟩
        rintro (⟨q', hq', hqq⟩ | ⟨x, ⟨-, hx⟩, hxq⟩)
        · exact hPi hqq ▸ hq'
        · exact absurd hxq (hφP x hx q)
      have hfT : ∀ t, c (2 * i + 2) t ∈ coreCompl e → f t ∉ T (k + 1) := fun t ht => by
        rintro (⟨q, -, hq⟩ | ⟨x, ⟨⟨l, hl, hxl⟩, hx⟩, hxt⟩)
        · exact hφP _ ht q hq.symm
        · rw [hφi hx ht hxt] at hxl
          exact disjoint_left.1 (hc.disjoint (2 * i + 2) (2 * l + 2) (by omega)
            (by simp only [i]; omega) (by omega)) ⟨t, rfl⟩ hxl
      have hPf : ∀ q t, c (2 * i + 2) t ∈ coreCompl e → P q ≠ f t := fun q t ht h' =>
        hφP _ ht q h'.symm
      have hI₁ : A₁ ∩ T (k + 1) = {P (j, !b')} := by
        ext z
        constructor
        · rintro ⟨rfl | rfl | ⟨t, ht, rfl⟩, hz⟩
          · have := (hPT _).1 hz
            simp [i] at this
          · rfl
          · exact absurd hz (hfT t (hm1 t ht))
        · rintro rfl
          exact ⟨.inr (.inl rfl), (hPT _).2 le_rfl⟩
      have hI₂ : (A₁ ∪ T (k + 1)) ∩ A₂ = {P (j, b')} := by
        ext z
        constructor
        · rintro ⟨hz, rfl | rfl | ⟨t, ht, rfl⟩⟩
          · rfl
          · rcases hz with (hz | hz | ⟨t, ht, hz⟩) | hz
            · exact absurd (hPi hz) (by simp)
            · exact absurd (hPi hz) (by simp [hij])
            · exact absurd hz.symm (hPf _ t (hm1 t ht))
            · have := (hPT _).1 hz
              simp [i] at this
          · rcases hz with (hz | hz | ⟨u, hu, hz⟩) | hz
            · exact absurd hz.symm (hPf _ t (hm2 t ht))
            · exact absurd hz.symm (hPf _ t (hm2 t ht))
            · obtain ⟨m, rfl⟩ :=
                (c (2 * i + 2)).injective_mod u t (hφi (hm1 u hu) (hm2 t ht) hz)
              have h4 : (0 : ℝ) < m ∧ (m : ℝ) < (1 : ℤ) := by
                constructor <;> [skip; push_cast] <;> linarith [hu.1, hu.2, ht.1, ht.2]
              have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
              omega
            · exact absurd hz (hfT t (hm2 t ht))
        · rintro rfl
          exact ⟨.inr ((hPT _).2 le_rfl), .inl rfl⟩
      convert (h₁.union (ih (k + 1) (by omega)) hI₁).union h₂ hI₂ using 1
      ext z
      constructor
      · rintro (⟨⟨l, a⟩, hl, rfl⟩ | ⟨x, ⟨⟨l, hl, t, rfl⟩, hx⟩, rfl⟩)
        · rcases eq_or_lt_of_le (α := ℕ) hl with h' | h'
          · obtain rfl : l = i := Fin.ext h'.symm
            cases a <;> cases b <;>
              first
                | exact .inl (.inl (.inl rfl))
                | exact .inr (.inr (.inl rfl))
          · exact .inl (.inr ((hPT _).2 h'))
        · rcases eq_or_lt_of_le hl with h' | h'
          · obtain rfl : l = i := Fin.ext h'.symm
            set u := t - ⌊t - s⌋
            have hu : c (2 * i + 2) u = c (2 * i + 2) t := by
              have := hper (-⌊t - s⌋) t
              push_cast at this
              simpa [u, sub_eq_add_neg] using this
            have hux : c (2 * i + 2) u ∈ coreCompl e := hu ▸ hx
            have hnot : ∀ v, c (2 * i + 2) v ∈ coreCompl e → v ≠ s ∧ v ≠ s' := fun v hv => by
              rw [hcore, mem_compl_iff, mem_iUnion] at hv
              exact ⟨fun h => hv ⟨i, h ▸ hs⟩, fun h => hv ⟨j, h ▸ hs'c⟩⟩
            have h6 : s < u := by
              rcases (Int.floor_le (t - s)).eq_or_lt with h'' | h''
              · exact absurd (show u = s by simp only [u]; linarith) (hnot u hux).1
              · simp only [u]; linarith
            have h7 : u < s + 1 := by simp only [u]; linarith [Int.lt_floor_add_one (t - s)]
            rw [show φ (c (2 * i + 2) t) = f u from congrArg φ hu.symm]
            rcases lt_or_gt_of_ne (hnot u hux).2 with h8 | h8
            · exact .inl (.inl (.inr (.inr ⟨u, ⟨h6, h8⟩, rfl⟩)))
            · exact .inr (.inr (.inr ⟨u, ⟨h8, h7⟩, rfl⟩))
          · exact .inl (.inr (.inr ⟨_, ⟨⟨l, h', t, rfl⟩, hx⟩, rfl⟩))
      · rintro (((rfl | rfl | ⟨t, ht, rfl⟩) | hz) | rfl | rfl | ⟨t, ht, rfl⟩)
        · exact .inl ⟨_, (show k ≤ k from le_rfl), rfl⟩
        · exact .inl ⟨_, Nat.le_succ k, rfl⟩
        · exact .inr ⟨_, ⟨⟨i, le_rfl, t, rfl⟩, hm1 t ht⟩, rfl⟩
        · rcases hz with ⟨q, hq, rfl⟩ | ⟨x, ⟨⟨l, hl, hxl⟩, hx⟩, rfl⟩
          · exact .inl ⟨q, (Nat.le_succ k).trans hq, rfl⟩
          · exact .inr ⟨x, ⟨⟨l, (Nat.le_succ k).trans hl, hxl⟩, hx⟩, rfl⟩
        · exact .inl ⟨_, Nat.le_succ k, rfl⟩
        · exact .inl ⟨_, (show k ≤ k from le_rfl), rfl⟩
        · exact .inr ⟨_, ⟨⟨i, le_rfl, t, rfl⟩, hm2 t ht⟩, rfl⟩
  refine ⟨T 0, hT (g - 1) 0 (by omega), ⟨_, .inl ⟨(⟨0, hg⟩, true), Nat.zero_le _, rfl⟩⟩, ?_⟩
  have hout : ∀ x ∈ (chainSupport c (2 * g))ᶜ, x ∈ coreCompl e := fun x hx => by
    rw [hcore, mem_compl_iff, mem_iUnion]
    rintro ⟨i, hi⟩
    exact hx (mem_chainSupport.2 ⟨_, Nat.le_add_left 1 _, by omega, hi⟩)
  have hto : ∀ x ∈ (chainSupport c (2 * g))ᶜ, φ x ∉ T 0 := fun x hx => by
    rintro (⟨q, -, hq⟩ | ⟨y, ⟨⟨i, -, hyi⟩, hy⟩, hyx⟩)
    · exact hφP x (hout x hx) q hq.symm
    · exact hx (mem_chainSupport.2 ⟨2 * i + 2, by omega, by omega, hφi hy (hout x hx) hyx ▸ hyi⟩)
  have hback : ∀ z ∉ T 0, h.symm z ∈ (range fun k => C.disc k 0)ᶜ := fun z hz ⟨k, hk⟩ =>
    hz (.inl ⟨k, Nat.zero_le _, (congrArg h hk).trans (h.apply_symm_apply z)⟩)
  have hinv : ∀ z ∉ T 0, C.invFun (h.symm z) ∈ (chainSupport c (2 * g))ᶜ := fun z hz hmem => by
    have hcc := C.mapsTo_invFun (hback z hz)
    obtain ⟨l, hl1, hlg, hl⟩ := mem_chainSupport.1 hmem
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · refine hz (.inr ⟨_, ⟨⟨⟨m - 1, by omega⟩, Nat.zero_le _, ?_⟩, hcc⟩, ?_⟩)
      · rwa [show 2 * (m - 1) + 2 = 2 * m by omega]
      · simp only [hφ]
        rw [C.rightInvOn (hback z hz), h.apply_symm_apply]
    · rw [hcore, mem_compl_iff, mem_iUnion] at hcc
      exact hcc ⟨⟨m, by omega⟩, hl⟩
  exact ⟨{
    toFun := fun x => ⟨φ x, hto x x.2⟩
    invFun := fun z => ⟨C.invFun (h.symm z), hinv z z.2⟩
    left_inv := fun x => Subtype.ext (by simp [hφ, C.leftInvOn (hout x x.2)])
    right_inv := fun z => Subtype.ext (by simp [hφ, C.rightInvOn (hback z z.2)])
    continuous_toFun := (hφc.comp_continuous continuous_subtype_val
      fun x => hout x x.2).subtype_mk _
    continuous_invFun := (C.contMDiffOn_invFun.continuousOn.comp_continuous
      (h.symm.continuous.comp continuous_subtype_val) fun z => hback z z.2).subtype_mk _ }⟩

variable (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
include hg hS

/-- The complement of a chain of `2 g` curves is simply connected. -/
theorem isSimplyConnected_compl : IsSimplyConnected (chainSupport c (2 * g))ᶜ := by
  obtain ⟨X, hX, ⟨v, hv⟩, ⟨Θ⟩⟩ := hc.exists_homeomorph_compl hg hS
  obtain ⟨x, hx⟩ := nonempty_compl (c := c) (2 * g)
  have := (hX.isSimplyConnected_compl ⟨_, (Θ ⟨x, hx⟩).2⟩ hv).simplyConnectedSpace
  exact Θ.toHomotopyEquiv.simplyConnectedSpace

/-- The complement of a chain of `2 g` curves is a plane. -/
theorem nonempty_homeomorph_complex : Nonempty (ℂ ≃ₜ ↥(chainSupport c (2 * g))ᶜ) := by
  have hsc := (hc.isSimplyConnected_compl hg hS).simplyConnectedSpace
  have hop := (isCompact_support (c := c) (2 * g)).isClosed.isOpen_compl
  set U : Set S.carrier := (chainSupport c (2 * g))ᶜ
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : SigmaCompactSpace U := by
    have : LocallyCompactSpace U :=
      have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
      hop.locallyCompactSpace
    infer_instance
  refine HasPlaneCharts.nonempty_homeomorph_complex (fun x => ?_) fun hcp => ?_
  · let L := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
    let E := (chartAt (EuclideanSpace ℝ (Fin 2)) (x : S.carrier)).transHomeomorph L
    exact ⟨E.subtypeRestr (s := ⟨U, hop⟩) ⟨x⟩, by simp [E]⟩
  · have hcl : IsClosed U := (isCompact_iff_compactSpace.2 hcp).isClosed
    rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
    · exact (nonempty_compl (c := c) (2 * g)).ne_empty h
    · have hmem : c 1 0 ∈ U := h ▸ mem_univ _
      exact hmem (mem_chainSupport.2 ⟨1, le_rfl, by omega, 0, rfl⟩)

end IsTransverseChain

end Canon
