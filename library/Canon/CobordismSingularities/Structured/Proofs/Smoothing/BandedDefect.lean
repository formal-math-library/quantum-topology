import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded

/-!
# Defects of banded families

A banded field of projections along a banded family gives a banded defect.  Near each point of a
stratum the foot along the field is the only one, so whatever carries a foot to a foot along the
field carries the defect to the defect: the reflections, the moves of radial coordinates, the
projections to the deeper strata and that to the coordinates of the stratum.

## Main results

* `StrataCoords.exists_bandedDefect`: the banded defect, in bands of half the width.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : Set (V → V)} {S W : Set (E × V)} {C : E × V → E →L[ℝ] E}
  {g : E × V → E}

/-- Another foot along the field, near a point of the family, gives the value of the defect. -/
theorem IsFieldDefect.eventually_eq (h : IsFieldDefect Γ S C g W) {X : Type*}
    [TopologicalSpace X] {x₀ : X} {p : E × V} (hp : p ∈ S) {q : X → E × V} {y : X → E}
    (hq : Tendsto q (𝓝 x₀) (𝓝 p)) (hy : Tendsto y (𝓝 x₀) (𝓝 p.1)) :
    ∀ᶠ x in 𝓝 x₀, (y x, (q x).2) ∈ S →
      C (y x, (q x).2) ((q x).1 - y x) = (q x).1 - y x → g (q x) = (q x).1 - y x :=
  (hq.prodMk_nhds hy).eventually (h.eventually_unique p hp)

/-- Near a point of the family the foot is near it. -/
theorem IsFieldDefect.eventually_foot (h : IsFieldDefect Γ S C g W) {p : E × V} (hp : p ∈ S)
    {U : Set (E × V)} (hU : IsOpen U) (hpU : p ∈ U) :
    ∀ᶠ q in 𝓝 p, q ∈ W ∧ (q.1 - g q, q.2) ∈ S ∧ (q.1 - g q, q.2) ∈ U := by
  filter_upwards [h.isOpen.mem_nhds (h.subset hp),
    (h.tendsto_foot hp).eventually (hU.mem_nhds hpU)] with q hq hqU
  exact ⟨hq, h.foot_mem q hq, hqU⟩

/-- A defect of a field restricted to a smaller neighbourhood of the family is one. -/
theorem IsFieldDefect.mono (h : IsFieldDefect Γ S C g W) {W' : Set (E × V)} (hW' : IsOpen W')
    (hsub : W' ⊆ W) (hS : S ⊆ W') : IsFieldDefect Γ S C g W' :=
  ⟨hW', hS, h.controlled.mono hsub, h.eq_zero, fun q hq ↦ h.foot_mem q (hsub hq),
    fun q hq ↦ h.fixed q (hsub hq), h.fibreDeriv_eq, h.eventually_unique⟩

namespace StrataCoords

variable {k : ℕ} (B : StrataCoords E k) [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {d : Fin (k + 1) → ℕ} {D : Set (E × V)} {ε w : E × V → ℝ} {S : Fin (k + 1) → Set (E × V)}
  {C : Fin (k + 1) → E × V → E →L[ℝ] E} {W : Fin (k + 1) → Set (E × V)}

/-- **Banded defects.** A banded field along a banded family gives a banded defect, in bands of
half the width, which is a defect along the field. -/
theorem exists_bandedDefect (h : B.IsBandedStrata d S D ε) (hΓ : IsSmoothAlong d S D ε Γ)
    (hw : B.IsWidthOn D w) (hwε : ∀ q ∈ D, w q ≤ ε q)
    (hC : B.IsBandedField Γ S w C W) :
    ∃ (g : Fin (k + 1) → E × V → E) (W' : Fin (k + 1) → Set (E × V)),
      B.IsBandedDefect Γ S (fun q ↦ w q / 2) g W' ∧
        ∀ j, IsFieldDefect Γ (S j) (C j) (g j) (W' j) := by
  have hex : ∀ j, ∃ (g : E × V → E) (U : Set (E × V)), IsFieldDefect Γ (S j) (C j) g U := by
    intro j
    obtain ⟨g₀, W₀, h₀, hg₀, -⟩ :=
      exists_normalField (fun ψ hψ ↦ ⟨(hΓ ψ hψ).1, (hΓ ψ hψ).2.2 j⟩) B.form_pos
        (h.submanifold j)
    exact exists_fieldDefect (fun ψ hψ ↦ (hΓ ψ hψ).1.continuous) h₀ hg₀ (hC.field j)
  choose g U hg using hex
  -- the properties of the defect of one stratum
  let Good : Fin (k + 1) → E × V → Prop := fun j q ↦
    g j q = g j (B.proj j q.1, q.2) + (q.1 - B.proj j q.1) ∧
    ∀ i : Fin k, j ≤ i.castSucc → g j (B.flip i q.1, q.2) = B.flip i (g j q) ∧
      (|B.radial i q.1| < w q / 2 →
        B.radial i (g j q) = 0 ∧
        (∀ a : ℝ, |a| < w q / 2 → g j (B.slide i a q.1, q.2) = g j q) ∧
        B.proj i.succ (g j q) = g i.succ (B.proj i.succ q.1, q.2))
  have hgood : ∀ j, ∀ p ∈ S j, ∀ᶠ q in 𝓝 p, Good j q := by
    intro j p hp
    have hpD : p ∈ D := h.dom j p hp
    have hwp : ContinuousAt w p := hw.smooth.continuousOn.continuousAt (hw.isOpen.mem_nhds hpD)
    have hfoot : Tendsto (fun q : E × V ↦ q.1 - g j q) (𝓝 p) (𝓝 p.1) :=
      (continuous_fst.tendsto _).comp ((hg j).tendsto_foot hp)
    refine Eventually.and ?_ (eventually_all.2 fun i ↦ ?_)
    · -- the projection to the coordinates of the stratum
      let πj : E × V → E × V := fun q ↦ (B.proj j q.1, q.2)
      have hπ : Tendsto πj (𝓝 p) (𝓝 p) := by
        have hc : Continuous πj := by fun_prop
        have := hc.tendsto p
        rwa [show πj p = p from Prod.ext (h.support j p hp) rfl] at this
      filter_upwards [hπ.eventually ((hg j).eventually_foot hp isOpen_univ (mem_univ _)),
        (hg j).eventually_eq hp (q := fun q ↦ q)
          (y := fun q ↦ B.proj j q.1 - g j (πj q)) tendsto_id (hfoot.comp hπ)]
        with q ⟨hqW, hqS, _⟩ huniq
      have hfix := (hg j).fixed _ hqW
      refine (huniq hqS ?_).trans (by abel)
      rw [show q.1 - (B.proj j q.1 - g j (πj q)) = g j (πj q) + (q.1 - B.proj j q.1) by abel,
        map_add, show C j (B.proj j q.1 - g j (πj q), q.2) (g j (πj q)) = g j (πj q) from hfix,
        (hC.support j _ hqS q.1).1]
    by_cases hji : j ≤ i.castSucc
    swap
    · exact Eventually.of_forall fun q hle ↦ absurd hle hji
    -- the reflection
    have hflip : ∀ᶠ q in 𝓝 p, g j (B.flip i q.1, q.2) = B.flip i (g j q) := by
      have hc : Continuous fun q : E × V ↦ (B.flip i q.1, q.2) := by fun_prop
      filter_upwards [(hg j).eventually_foot hp isOpen_univ (mem_univ _),
        (hg j).eventually_eq (h.flip_mem i j hji p hp) (q := fun q ↦ (B.flip i q.1, q.2))
          (y := fun q ↦ B.flip i (q.1 - g j q)) (hc.tendsto p)
          (((B.flip i).continuous.tendsto _).comp hfoot)] with q ⟨hqW, hqS, _⟩ huniq
      have h1 := huniq (h.flip_mem i j hji _ hqS) ?_
      · rw [h1, map_sub]
        abel
      rw [show B.flip i q.1 - B.flip i (q.1 - g j q) = B.flip i (g j q) by rw [map_sub]; abel,
        hC.flip i j hji _ hqS, (hg j).fixed q hqW]
    by_cases hband : |B.radial i p.1| < w p
    swap
    · have hev : ∀ᶠ q in 𝓝 p, w q / 2 < |B.radial i q.1| := by
        refine (hwp.div_const 2).eventually_lt
          (((B.radial i).continuous.comp continuous_fst).abs.continuousAt) ?_
        have := hw.pos p hpD
        push Not at hband
        show w p / 2 < |B.radial i p.1|
        linarith
      filter_upwards [hflip, hev] with q h1 h2 hle
      exact ⟨h1, fun h3 ↦ absurd h3 (not_lt.2 h2.le)⟩
    let Ub : Set (E × V) := interior {q | q ∈ D ∧ |B.radial i q.1| < w q}
    have hU : p ∈ Ub := mem_interior_iff_mem_nhds.2 <| Filter.inter_mem
      (hw.isOpen.mem_nhds hpD)
      ((((B.radial i).continuous.comp continuous_fst).abs.continuousAt).eventually_lt hwp hband)
    have hrad : ∀ᶠ q in 𝓝 p, (q ∈ U j ∧ (q.1 - g j q, q.2) ∈ S j ∧
        |B.radial i (q.1 - g j q)| < w (q.1 - g j q, q.2)) ∧ B.radial i (g j q) = 0 := by
      filter_upwards [(hg j).eventually_foot hp isOpen_interior hU] with q ⟨hqW, hqS, hqU⟩
      have hqb : |B.radial i (q.1 - g j q)| < w (q.1 - g j q, q.2) := (interior_subset hqU :).2
      refine ⟨⟨hqW, hqS, hqb⟩, ?_⟩
      rw [← (hg j).fixed q hqW]
      exact hC.radial_eq_zero i j hji _ hqS hqb _
    -- the moves of the radial coordinate
    have hslide : ∀ᶠ q in 𝓝 p, ∀ a : ℝ, |a| < w q / 2 →
        g j (B.slide i a q.1, q.2) = g j q := by
      have hK : IsCompact (Icc (-(3 / 4 * w p)) (3 / 4 * w p)) := isCompact_Icc
      have hev : ∀ᶠ q in 𝓝 p, w q / 2 < 3 / 4 * w p :=
        (hwp.div_const 2).eventually_lt
          continuousAt_const (show w p / 2 < 3 / 4 * w p by linarith [hw.pos p hpD])
      have htube : ∀ᶠ q in 𝓝 p, ∀ a ∈ Icc (-(3 / 4 * w p)) (3 / 4 * w p),
          g j (B.slide i a q.1, q.2) = g j q := by
        refine hK.eventually_forall_of_forall_eventually fun a₀ ha₀ ↦ ?_
        have ha₀' : |a₀| < w p :=
          lt_of_le_of_lt (abs_le.2 ⟨ha₀.1, ha₀.2⟩) (by linarith [hw.pos p hpD])
        have hc : Continuous fun x : (E × V) × ℝ ↦ (B.slide i x.2 x.1.1, x.1.2) := by
          unfold StrataCoords.slide
          fun_prop
        have hy : Tendsto (fun x : (E × V) × ℝ ↦ B.slide i x.2 (x.1.1 - g j x.1))
            (𝓝 (p, a₀)) (𝓝 (B.slide i a₀ p.1)) := by
          have hc' : Continuous fun x : E × ℝ ↦ B.slide i x.2 x.1 := by
            unfold StrataCoords.slide
            fun_prop
          exact (hc'.tendsto (p.1, a₀)).comp
            ((hfoot.comp (continuous_fst.tendsto (p, a₀))).prodMk_nhds
              (continuous_snd.tendsto (p, a₀)))
        have hfp : Tendsto (fun x : (E × V) × ℝ ↦ w (x.1.1 - g j x.1, x.1.2)) (𝓝 (p, a₀))
            (𝓝 (w p)) :=
          (hwp.tendsto.comp ((hg j).tendsto_foot hp)).comp (continuous_fst.tendsto (p, a₀))
        filter_upwards [(continuous_fst.tendsto (p, a₀)).eventually hrad,
          ((continuous_abs.comp continuous_snd).tendsto (p, a₀)).eventually_lt hfp ha₀',
          (hg j).eventually_eq (h.slide_mem i j hji p hp (hband.trans_le (hwε _ hpD)) a₀
            (ha₀'.trans_le (hwε _ hpD))) (q := fun x : (E × V) × ℝ ↦ (B.slide i x.2 x.1.1, x.1.2))
            (y := fun x ↦ B.slide i x.2 (x.1.1 - g j x.1)) (hc.tendsto _) hy]
          with x ⟨⟨hqW, hqS, hqb⟩, hr⟩ ha huniq
        have he : B.slide i x.2 x.1.1 - B.slide i x.2 (x.1.1 - g j x.1) = g j x.1 := by
          simp only [slide, map_sub, hr, sub_zero]
          abel
        refine (huniq (h.slide_mem i j hji _ hqS (hqb.trans_le (hwε _ (h.dom j _ hqS))) _
          (ha.trans_le (hwε _ (h.dom j _ hqS)))) ?_).trans he
        rw [he, hC.slide i j hji _ hqS hqb _ ha]
        exact (hg j).fixed _ hqW
      filter_upwards [htube, hev] with q hq hq' a ha
      exact hq a ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
    -- the projection to the deeper stratum
    have hproj : ∀ᶠ q in 𝓝 p, B.proj i.succ (g j q) = g i.succ (B.proj i.succ q.1, q.2) := by
      have hc : Continuous fun q : E × V ↦ (B.proj i.succ q.1, q.2) := by fun_prop
      filter_upwards [hrad, (hg i.succ).eventually_eq (h.proj_mem i j hji p hp
          (hband.trans_le (hwε _ hpD))) (q := fun q ↦ (B.proj i.succ q.1, q.2))
          (y := fun q ↦ B.proj i.succ (q.1 - g j q)) (hc.tendsto p)
          (((B.proj i.succ).continuous.tendsto _).comp hfoot)]
        with q ⟨⟨hqW, hqS, hqb⟩, _⟩ huniq
      have he : B.proj i.succ q.1 - B.proj i.succ (q.1 - g j q) = B.proj i.succ (g j q) := by
        rw [map_sub]
        abel
      refine ((huniq (h.proj_mem i j hji _ hqS (hqb.trans_le (hwε _ (h.dom j _ hqS))))
        ?_).trans he).symm
      rw [he, ← hC.proj i j hji _ hqS hqb, (hg j).fixed q hqW]
    filter_upwards [hflip, hrad, hslide, hproj] with q h1 h2 h3 h4 hle
    exact ⟨h1, fun _ ↦ ⟨h2.2, h3, h4⟩⟩
  refine ⟨g, fun j ↦ U j ∩ interior {q | Good j q}, ?_, fun j ↦ (hg j).mono
    ((hg j).isOpen.inter isOpen_interior) inter_subset_left
    fun q hq ↦ ⟨(hg j).subset hq, mem_interior_iff_mem_nhds.2 (hgood j q hq)⟩⟩
  have hmem : ∀ j, ∀ q ∈ U j ∩ interior {q | Good j q}, Good j q := fun j q hq ↦
    (interior_subset hq.2 :)
  exact
  { isOpen := fun j ↦ (hg j).isOpen.inter isOpen_interior
    subset := fun j q hq ↦ ⟨(hg j).subset hq, mem_interior_iff_mem_nhds.2 (hgood j q hq)⟩
    controlled := fun j ↦ (hg j).controlled.mono inter_subset_left
    eq_zero := fun j ↦ (hg j).eq_zero
    foot_mem := fun j q hq ↦ (hg j).foot_mem q hq.1
    idem := fun j q hq ↦ by
      rw [(hg j).fibreDeriv_eq q hq]
      exact (hC.field j).idem q hq
    ker_eq := fun j q hq ↦ by
      rw [(hg j).fibreDeriv_eq q hq]
      exact (hC.field j).ker_eq q hq
    support := fun j q hq _ ↦ (hmem j q hq).1
    flip := fun i j hle q hq _ ↦ ((hmem j q hq).2 i hle).1
    radial_eq_zero := fun i j hle q hq hb ↦ (((hmem j q hq).2 i hle).2 hb).1
    slide := fun i j hle q hq hb a ha _ ↦ (((hmem j q hq).2 i hle).2 hb).2.1 a ha
    proj := fun i j hle q hq hb _ ↦ (((hmem j q hq).2 i hle).2 hb).2.2 }

end StrataCoords

end CobordismSingularities.StrataSmoothing
