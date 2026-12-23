/-
Maps of strips which are immersed and injective near the cores.
-/
import Canon.Bridge.Proofs.Skein.Marked.Thin
import Canon.Bridge.Proofs.Skein.Marked.WindowGerm
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Maps of strips near the cores

Smooth periodic maps of the strips of the components of framed curves which are the curves on the
cores and are transversal to their framings, and good at the ends, are immersed and injective,
and meet the boundary only in the ends, near the cores; they avoid a compact set near the parts
of the cores which avoid it.

## Main results

* `Skein.MarkedBridge.exists_pos_forall_strip_germ`: the neighbourhood of the cores.
* `Skein.MarkedBridge.exists_pos_forall_notMem_image`: avoidance near the cores.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- A transversal band is immersed along its core. -/
theorem IsTransversalAt.injective {D : Set (ℝ × ℝ)} {G : ℝ × ℝ → F × ℝ} {t : ℝ} {w : Vec3}
    (h : IsTransversalAt D G t w) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0)) := by
  let L : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0)
  show Injective L
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  have hz := Fintype.linearIndependent_iff.1 h ![u.1, u.2, 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    show u.1 • L ((1 : ℝ), (0 : ℝ)) + u.2 • L ((0 : ℝ), (1 : ℝ)) + (0 : ℝ) • w = 0
    rw [zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add]
    simpa using hu)
  exact Prod.ext (hz 0) (hz 1)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Two periods of one loop in one value. -/
theorem apply_fract_of_periodic {X : Type*} {G : Fin n ⊕ Fin m → ℝ × ℝ → X}
    (hper : ∀ i t s, G (Sum.inl i) (t + 1, s) = G (Sum.inl i) (t, s)) (i : Fin n) (t s : ℝ) :
    G (Sum.inl i) (Int.fract t, s) = G (Sum.inl i) (t, s) := by
  have hp : Periodic (fun t => G (Sum.inl i) (t, s)) 1 := fun t => hper i t s
  simpa [Int.self_sub_floor] using hp.sub_int_mul_eq ⌊t⌋ (x := t)

variable [T2Space F]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Near the parts of the cores which avoid a compact set the maps avoid it. -/
theorem exists_pos_forall_notMem_image {G : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ}
    (hc : ∀ k, ContinuousOn (G k) (coreDom k ×ˢ univ))
    (hper : ∀ i t s, G (Sum.inl i) (t + 1, s) = G (Sum.inl i) (t, s))
    {S : Set (F × ℝ)} (hS : IsCompact S) {g : Fin n ⊕ Fin m → ℝ → ℝ} (hg : ∀ k, Continuous (g k))
    (hgper : ∀ i t, g (Sum.inl i) (t + 1) = g (Sum.inl i) t)
    (h : ∀ k, ∀ t ∈ coreDom k, 0 ≤ g k t → G k (t, 0) ∉ S) :
    ∃ ε > 0, ∀ k, ∀ t ∈ coreDom k, ∀ u, |u| ≤ ε → 0 ≤ g k t → G k (t, u) ∉ S := by
  have key : ∀ k, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ Icc (0 : ℝ) 1 → 0 ≤ g k t → G k (t, u) ∉ S := by
    intro k
    have hI : Icc (0 : ℝ) 1 ⊆ coreDom k := by
      cases k
      exacts [subset_univ _, subset_rfl]
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (u t : ℝ) => t ∈ Icc (0 : ℝ) 1 → 0 ≤ g k t → G k (t, u) ∉ S) fun t ht => ?_
    rcases lt_or_ge (g k t) 0 with hlt | hge
    · filter_upwards [((hg k).comp continuous_snd).continuousAt.eventually_lt
        (continuousAt_const (x := ((0 : ℝ), t))) hlt] with z hz _ hz'
      exact absurd hz' (not_le.2 hz)
    · have h1 : ∀ᶠ q in 𝓝[coreDom k ×ˢ univ] ((t, 0) : ℝ × ℝ), G k q ∉ S :=
        ((hc k) (t, 0) ⟨hI ht, mem_univ _⟩).eventually
          (hS.isClosed.isOpen_compl.mem_nhds (h k t (hI ht) hge))
      have h2 := (continuous_swap.tendsto ((0 : ℝ), t)).eventually
        (eventually_nhdsWithin_iff.1 h1)
      cases k with
      | inl i => filter_upwards [h2] with z hz _ _ using hz ⟨mem_univ _, mem_univ _⟩
      | inr j => filter_upwards [h2] with z hz hz2 _ using hz ⟨hz2, mem_univ _⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨ε / 2, by linarith, fun k t ht u hu hgt => ?_⟩
  have hu' : dist u 0 < ε := by rw [Real.dist_eq, sub_zero]; linarith
  cases k with
  | inl i =>
    have e : g (Sum.inl i) (Int.fract t) = g (Sum.inl i) t := by
      have hp : Periodic (g (Sum.inl i)) 1 := hgper i
      simpa [Int.self_sub_floor] using hp.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [← apply_fract_of_periodic hper i t u]
    have hI : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    exact hε' hu' _ _ hI hI (e ▸ hgt)
  | inr j => exact hε' hu' _ t ht ht hgt

variable [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F}

/-- **Maps of strips near their cores.** -/
theorem exists_pos_forall_strip_germ {G : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ}
    (hmc : IsMarkedCurves B loop arc)
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (G k) (coreDom k ×ˢ univ))
    (hper : ∀ i t s, G (Sum.inl i) (t + 1, s) = G (Sum.inl i) (t, s))
    (hcore : ∀ k, ∀ t ∈ coreDom k, G k (t, 0) = curvePoint loop arc k t)
    (htr : ∀ k, ∀ t ∈ coreDom k, IsTransversalAt (stripDom k) (G k) t (curveVector loop arc k t))
    (hends : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      G (Sum.inr j) p ∈ thickeningModel.boundary (F × ℝ))
    (hgood : ∀ j, IsGood (G (Sum.inr j))) :
    ∃ ε > 0, ε ≤ 1 ∧
      (∀ k, ∀ t ∈ coreDom k, ∀ u, |u| ≤ ε →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G k) (stripDom k) (t, u)) ∧
        (G k (t, u) ∈ thickeningModel.boundary (F × ℝ) ↔ k.isRight ∧ (t = 0 ∨ t = 1))) ∧
      ∀ k, ∀ t ∈ coreDom k, ∀ k', ∀ t' ∈ coreDom k', ∀ u u', |u| ≤ ε → |u'| ≤ ε →
        G k (t, u) = G k' (t', u') → k = k' ∧ u = u' ∧ ∃ z : ℤ, t' = t + z ∧ (k.isRight → z = 0) :=
            by
  set C : Fin n → ℝ × ℝ → F × ℝ := fun i => G (Sum.inl i)
  have hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (C i) := fun i =>
    contMDiffOn_univ.1 ((hs (Sum.inl i)).mono fun p _ => ⟨mem_univ _, mem_univ _⟩)
  have hgerm : IsBandGerm thickeningModel C := by
    refine ⟨hC, hper, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩
    · have h := (htr (Sum.inl i) s (mem_univ _)).injective
      rwa [show stripDom (m := m) (Sum.inl i) = univ from rfl, mfderivWithin_univ] at h
    · simp only [C, hcore (Sum.inl i) s (mem_univ _), hcore (Sum.inl j) s' (mem_univ _)] at e
      obtain ⟨h1, z, h2, -⟩ :=
        hmc.eq_of_curvePoint_eq (k := Sum.inl i) (k' := Sum.inl j) (mem_univ _) (mem_univ _) e
      exact ⟨Sum.inl.inj h1, z, h2⟩
    · refine isInteriorPoint_prod_real_iff.2 ?_
      simp only [C, hcore (Sum.inl i) s (mem_univ _)]
      exact hmc.loop_interior i s
  have hCΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      fun p : ℝ × ℝ × ℝ => C i p.2 := fun i => (hC i).comp contDiff_snd.contMDiff
  obtain ⟨ε₁, hε₁, hloop₁⟩ := exists_pos_forall_injective_mfderiv_of_isBandGerm
    (Φ := fun _ => C) hCΦ (fun _ _ => hgerm)
  obtain ⟨ε₂, hε₂, hloop₂⟩ := exists_pos_forall_eq_of_isBandGerm
    (Φ := fun _ => C) hCΦ (fun _ _ => hgerm)
  -- the arcs
  have hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      (fun x : ℝ × (ℝ × ℝ) => G (Sum.inr j) x.2) (univ ×ˢ bandRect) := fun j =>
    (hs (Sum.inr j)).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => ⟨hx.2.1, mem_univ _⟩
  have hz : ∀ x : ℝ × (ℝ × ℝ), x.2 ∈ bandRect → |x.2.2| ≤ 0 →
      x.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.2 = 0 := fun x hx h => ⟨hx.1, abs_nonpos_iff.1 h⟩
  obtain ⟨ε₃, hε₃, harc₁, harc₂⟩ := exists_pos_forall_isBand_near (P := ℝ)
    (Φ := fun j x => G (Sum.inr j) x.2) hA
    (fun j x hx he => hends j x.2 hx.2 he)
    (K := ({0} : Set ℝ) ×ˢ bandRect) (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc))
    (prod_mono (subset_univ _) subset_rfl) (h := fun x => |x.2.2|) (by fun_prop)
    (fun j x hx h => by
      obtain ⟨r, t, s⟩ := x
      obtain ⟨ht, rfl⟩ := hz _ hx.2 h
      exact (htr (Sum.inr j) t ht).injective)
    (fun i j x hx y hy h h' hxy e => by
      obtain ⟨r, t, s⟩ := x
      obtain ⟨r', t', s'⟩ := y
      obtain ⟨ht, rfl⟩ := hz _ hx.2 h
      obtain ⟨ht', rfl⟩ := hz _ hy.2 h'
      simp only [hcore (Sum.inr i) t ht, hcore (Sum.inr j) t' ht'] at e
      obtain ⟨rfl, rfl⟩ := hmc.injective i j t ht t' ht' e
      obtain rfl : r = r' := hxy
      exact ⟨rfl, rfl⟩)
    (fun j x hx h hb => by
      obtain ⟨r, t, s⟩ := x
      obtain ⟨ht, rfl⟩ := hz _ hx.2 h
      rw [hcore (Sum.inr j) t ht] at hb
      by_contra hne
      simp only [not_or] at hne
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (TangleStack.mem_boundary_prod_real_iff.1 hb)
        (hmc.arc_interior j t ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩))
    fun j x hx h he => hgood j x.2 hx.2 he
  -- loops and arcs
  have hmix : ∀ i j, ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      q.2 ∈ Icc (0 : ℝ) 1 → C i (q.1, z.1) ≠ G (Sum.inr j) (q.2, z.2) := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun (z q : ℝ × ℝ) => q.2 ∈ Icc (0 : ℝ) 1 →
        C i (q.1, z.1) ≠ G (Sum.inr j) (q.2, z.2)) fun q hq => ?_
    set D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.2.2 ∈ Icc (0 : ℝ) 1}
    have h1 : ContinuousWithinAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
        (C i (x.2.1, x.1.1), G (Sum.inr j) (x.2.2, x.1.2))) D ((0, 0), q) :=
      ((hC i).continuous.comp (by fun_prop)).continuousWithinAt.prodMk
        ((((hs (Sum.inr j)).continuousOn.comp (by fun_prop) fun x hx => ⟨hx, mem_univ _⟩ :
          ContinuousOn (fun x : (ℝ × ℝ) × (ℝ × ℝ) => G (Sum.inr j) (x.2.2, x.1.2)) D)) _ hq.2)
    refine eventually_nhdsWithin_iff.1 (h1.eventually (isOpen_ne_fun continuous_fst
      continuous_snd |>.mem_nhds ?_))
    show C i (q.1, 0) ≠ G (Sum.inr j) (q.2, 0)
    simp only [C, hcore (Sum.inl i) q.1 (mem_univ _), hcore (Sum.inr j) q.2 hq.2]
    exact hmc.disjoint i j q.1 q.2 hq.2
  obtain ⟨ε₄, hε₄, hmix'⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => eventually_all.2 fun j => hmix i j)
  set ε := min (min ε₁ ε₂) (min ε₃ (min (ε₄ / 2) (1 / 2)))
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ ε₄ / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have l5 : ε ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrect : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ ε →
      ((0 : ℝ), ((t, u) : ℝ × ℝ)) ∈ ({0} : Set ℝ) ×ˢ bandRect :=
    fun t ht u hu => ⟨rfl, ht, abs_le.1 (hu.trans (by linarith))⟩
  have hne : ∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ u u', |u| ≤ ε → |u'| ≤ ε →
      C i (t, u) ≠ G (Sum.inr j) (t', u') := by
    intro i j t t' ht' u u' hu hu'
    rw [show C i (t, u) = C i (Int.fract t, u) from (apply_fract_of_periodic hper i t u).symm]
    have hd : dist ((u, u') : ℝ × ℝ) ((0, 0) : ℝ × ℝ) < ε₄ := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      constructor <;> linarith
    exact hmix' hd i j (Int.fract t, t')
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ht'⟩ ht'
  refine ⟨ε, lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min (by linarith) (by norm_num))),
    l5.trans (by norm_num), fun k t ht u hu => ?_, fun k t ht k' t' ht' u u' hu hu' e => ?_⟩
  · cases k with
    | inl i =>
      obtain ⟨h1, h2⟩ := hloop₁ 0 ⟨le_rfl, zero_le_one⟩ i t u (hu.trans l1)
      rw [show stripDom (m := m) (Sum.inl i) = univ from rfl, mfderivWithin_univ]
      exact ⟨h1, iff_of_false
        ((thickeningModel).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 h2) (by simp)⟩
    | inr j =>
      obtain ⟨h1, h2, -⟩ := harc₁ j _ (hrect t ht u hu) (hu.trans l3)
      exact ⟨h1, h2.trans (by simp)⟩
  · rcases k with i | i <;> rcases k' with j | j
    · obtain ⟨rfl, hu', z, hz⟩ :=
        hloop₂ 0 ⟨le_rfl, zero_le_one⟩ i j t u t' u' (hu.trans l2) (hu'.trans l2) e
      exact ⟨rfl, hu', z, hz, by simp⟩
    · exact absurd e (hne i j t t' ht' u u' hu hu')
    · exact absurd e.symm (hne j i t' t ht u' u hu' hu)
    · obtain ⟨rfl, hp⟩ := harc₂ i j _ (hrect t ht u hu) _ (hrect t' ht' u' hu')
        (hu.trans l3) (hu'.trans l3) rfl e
      simp only [Prod.mk.injEq, true_and] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨rfl, rfl, 0, by simp, fun _ => rfl⟩

end Skein.MarkedBridge
