/-
The nonnegative classes of a diagram with a belt pair.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltPair
import Canon.Lemmas.FloerAnalysis.BP.FingerModel
import Canon.Lemmas.FloerAnalysis.BP.PairPolygon
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex

/-!
# The classes of a diagram with a belt pair

Let a belt pair be added to a diagram.  The classes of the smaller diagram that vanish at its
basepoints are classes of the larger one, with any common point of the new circles appended, and
every nonnegative class that vanishes at the basepoints and keeps this point comes from one.  The
other nonnegative classes that vanish at the basepoints move the point downwards.

## Main results

* `ComparisonTheorems.HatHomology.IsBeltPair.hasClass_up`,
  `ComparisonTheorems.HatHomology.IsBeltPair.hasClass_down`: the classes correspond.
* `ComparisonTheorems.HatHomology.IsBeltPair.isPolygonDomain_up`: polygons stay polygons.
* `ComparisonTheorems.HatHomology.IsBeltPair.hasNoFlatDomainsBelow`: there are no new flat domains.
* `ComparisonTheorems.HatHomology.IsBeltPair.exists_height`: the height of the common points.
* `ComparisonTheorems.HatHomology.IsBeltPair.exists_points`: the classes from one to the other.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer SymmetricProductSpace

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.BP.PairData

variable {D : PointedDiagram} {P : PairData D} {Z W : Set D.Surface}

/-- A function constant near the points off the old circles has one value at a common point of the
new circles, at the new basepoint and at an old one. -/
theorem IsBeltPair.apply_eq (h : IsBeltPair P Z W) {e : D.Surface} (he : e ∈ range P.a ∩ range P.b)
    {g : D.Surface → ℤ} (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) :
    g P.p = g e ∧ ∃ j, D.w j ∈ W ∧ g (D.w j) = g e := by
  obtain ⟨c, j, hW, hc, hp, hj⟩ := h.quarters e he
  obtain ⟨d, hdt, hd0, -, hds⟩ := exists_chart_of_isCrossingChart_univ hc
  have heO : e ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 he.1
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 ((d.continuousAt_symm
    (by simp [hdt] : (0 : ℂ) ∈ d.target)).preimage_mem_nhds (hd0.symm ▸ hg e heO))
  have key : ∀ (i : ZMod 4) (x : D.Surface), cornerSet c i ⊆ connectedComponentIn
      (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ x → g x = g e := by
    intro i x hx
    obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball i hr
    have h' := eq_of_mem_connectedComponentIn
      (U' := (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ)
      (fun y hy => hg y (P.compl_subset_compl_old hy)) (hx (hds i ▸ mem_image_of_mem _ hz))
    rw [← h', show g (d.symm z) = g (d.symm 0) from hrv hzr, hd0]
  exact ⟨key 0 P.p hp, j, hW, key 2 (D.w j) hj⟩

/-- A function constant on the regions that vanishes near a crossing off the circles vanishes in the
four quarters there. -/
theorem apply_quadrantPoint_eq_zero {X : Type*} [TopologicalSpace X] {A B : Set X} {f : X → ℤ}
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x) {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c)
    (h0 : ∀ᶠ q in 𝓝 p, q ∉ A ∪ B → f q = 0) (i : ZMod 4) : f (quadrantPoint c i) = 0 := by
  obtain ⟨d, hdt, hd0, -, hds⟩ := exists_chart_of_isCrossingChart_univ hc
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 ((d.continuousAt_symm
    (by simp [hdt] : (0 : ℂ) ∈ d.target)).preimage_mem_nhds (hd0.symm ▸ h0))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball i hr
  have hzc : d.symm z ∈ cornerSet c i := hds i ▸ mem_image_of_mem _ hz
  have hm : quadrantPoint c i ∈ cornerSet c i :=
    mem_image_of_mem _ (CornerChart.middle_mem_sector i)
  rw [← hf _ (hc.cornerSet_subset i hm).2 _
    ((hc.isPreconnected_cornerSet i).subset_connectedComponentIn hm
      (fun y hy => (hc.cornerSet_subset i hy).2) hzc)]
  exact hrv hzr (hc.cornerSet_subset i hzc).2

/-- The index of a class of a pointed diagram is that of its domain. -/
theorem indexDeterminedByDomain (E : PointedDiagram) : IndexDeterminedByDomain E := by
  rintro x y f μ μ' ⟨φ, hφ, hμ⟩ ⟨ψ, hψ, hμ'⟩
  exact_mod_cast (E.maslovIndex_eq_measures x y hμ hφ).trans
    (E.maslovIndex_eq_measures x y hμ' hψ).symm

/-- A class of the smaller diagram that vanishes at the basepoints in `W` is one of the larger
diagram with a common point appended.  Its domain vanishes at the new basepoint too. -/
theorem IsBeltPair.hasClass_append (h : IsBeltPair P Z W) {t t' : D.Generator} {u : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g μ)
    (hw : ∀ m, D.w m ∈ W → g (D.w m) = 0) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u)) g μ ∧
      g u = 0 ∧ g P.p = 0 := by
  obtain ⟨φ, hφ, hμ⟩ := hg
  have huO : u ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hu.1
  obtain ⟨hp, j, hW, hj⟩ := h.apply_eq hu (eventually_domain_eq D hφ)
  have hgu : g u = 0 := hj.symm.trans (hw j hW)
  have := P.isMaslovIndex_liftClass ⟨u, hu⟩ t.2 t'.2 hμ ((hφ u huO (g u)).2 rfl)
  rw [hgu, mul_zero, add_zero] at this
  exact ⟨⟨P.liftClass ⟨u, hu⟩ φ, P.isDomain_liftClass hφ, this⟩, hgu, hp.trans hgu⟩

/-- **Classes go up.**  A class of the smaller diagram that vanishes at its basepoints is one of the
larger diagram with a common point appended.  Its domain vanishes at the new basepoint too. -/
theorem IsBeltPair.hasClass_up (h : IsBeltPair P Z W) {t t' : D.Generator} {u : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g μ)
    (hw : ∀ m, g (D.w m) = 0) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u)) g μ ∧
      g u = 0 ∧ ∀ m, g (P.addPair.w m) = 0 := by
  obtain ⟨hup, hgu, hp⟩ := h.hasClass_append hu hg fun m _ => hw m
  exact ⟨hup, hgu, Fin.cases hp hw⟩

/-- Polygons of the smaller diagram off its basepoints are polygons of the larger one. -/
theorem IsBeltPair.isPolygonDomain_up (h : IsBeltPair P Z W) {t t' : D.Generator} {u : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g μ)
    (hw : ∀ m, g (D.w m) = 0) {n : ℕ}
    (hn : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) n
      (t : SymmetricProductSpace D.Surface D.d) t' g) :
    IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) n
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u)) g := by
  obtain ⟨⟨ψ, hψ, -⟩, hgu, -⟩ := h.hasClass_up hu hg hw
  obtain ⟨φ, hφ, -⟩ := hg
  exact (P.isEmptyPolygon_iff (eventually_domain_eq D hφ) hu hgu ⟨ψ, hψ⟩ ⟨φ, hφ⟩).2 hn

/-- What holds off all circles for the values of two functions that are constant near the points
off the old circles holds there. -/
theorem forall_offCurves_of_forall (P : PairData D) {f g : D.Surface → ℤ}
    (hf : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, f y = f x)
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) {p : ℤ → ℤ → Prop}
    (h : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), p (f x) (g x)) :
    ∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), p (f x) (g x) := fun x hx => by
  obtain ⟨y, hy, hyo⟩ :=
    mem_closure_iff_nhds.1 (P.old_compl_subset_closure hx) _ ((hf x hx).and (hg x hx))
  rw [← hy.1, ← hy.2]
  exact h y hyo

/-- **Classes come down.**  A nonnegative class that vanishes at the basepoints and keeps the point
on the new circles is one of the smaller diagram, again nonnegative and zero at the basepoints. -/
theorem IsBeltPair.hasClass_down (h : IsBeltPair P Z W) (hd : 2 ≤ D.d) {t t' : D.Generator}
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) {f : D.Surface → ℤ} {μ : ℤ}
    (hf : HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u)) f μ)
    (h0 : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x)
    (hw : ∀ m, f (P.addPair.w m) = 0) :
    ∃ g : D.Surface → ℤ, HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g μ ∧
      (∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g x) ∧ (∀ m, g (D.w m) = 0) ∧
        EqOn f g (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) := by
  obtain ⟨ψ, hψ, hμ⟩ := id hf
  obtain ⟨φ, g, hφ, hgu, hgc, hfg⟩ := h.exists_domain_eq hd hu hψ h0 hw
  obtain ⟨g', ν, hg', hν⟩ := exists_hasClass φ
  have hgw : ∀ m, g (D.w m) = 0 := fun m =>
    (hfg _ (P.addPair.w_notMem m.succ)).symm.trans (hw m.succ)
  have hup := (h.hasClass_up hu ⟨φ, hφ, hν⟩ hgw).1
  have := indexDeterminedByDomain P.addPair ⟨_, mem_tori t hu⟩ ⟨_, mem_tori t' hu⟩ f μ ν hf
    (hup.congr fun x hx => (hfg x hx).symm)
  exact ⟨g, ⟨φ, hφ, this ▸ hν⟩, forall_offCurves_of_forall P hgc hgc (p := fun a _ => 0 ≤ a)
    fun x hx => (hfg x hx).symm ▸ h0 x hx, hgw, hfg⟩

/-- **No flat domains.**  A function without flat domains below in the smaller diagram has none in
the larger one. -/
theorem IsBeltPair.hasNoFlatDomainsBelow (h : IsBeltPair P Z W) (hd : 2 ≤ D.d) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) (hw : ∀ m, g (D.w m) = 0)
    (hflat : Cells.HasNoFlatDomainsBelow D g) : Cells.HasNoFlatDomainsBelow P.addPair g := by
  intro x y φ f μ hf hfw h0 hfg hμ hμ0
  obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
  obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
  -- the domain vanishes near the point `u`, so this point stays
  obtain rfl : u = v := by
    classical
    have hu := u.2
    obtain ⟨c, j, -, hc, -⟩ := h.quarters u hu
    obtain ⟨σ, hσ, hsum⟩ := exists_sign_alternatingSum P.addPair (mem_crossings P hu) hc
    have hsum := hsum _ _ φ f hf
    have hgu : g u = 0 := by
      obtain ⟨-, j, -, hj⟩ := h.apply_eq hu hg
      exact hj.symm.trans (hw j)
    have hzero := apply_quadrantPoint_eq_zero (eq_on_region_of_isDomain hf) hc
      ((hg u (disjoint_left.1 P.disjoint_new.1 hu.1)).mono fun q hq hqF =>
        le_antisymm ((hfg q hqF).trans (hq.trans hgu).le) (h0 q hqF))
    rw [P.coe_generatorEquiv, P.coe_generatorEquiv, count_points_generator P t (Or.inl hu.1),
      count_points_generator P t' (Or.inl hu.1), CornerChart.alternatingSum, hzero, hzero, hzero,
      hzero] at hsum
    by_contra huv
    rw [if_pos rfl, if_neg fun e => huv (Subtype.ext e)] at hsum
    omega
  obtain ⟨f', ν, hf', hν⟩ := BP.exists_hasClass φ
  obtain rfl : μ = ν := by
    exact_mod_cast hμ.trans (P.addPair.maslovIndex_eq_measures _ _ hν hf).symm
  obtain ⟨g', ⟨ψ, hψ, hψμ⟩, hg0, hgw, hfg'⟩ := h.hasClass_down hd u.2 ⟨φ, hf, hν⟩ h0 hfw
  obtain ⟨hz, rfl⟩ := hflat t t' ψ g' μ hψ hgw hg0
    (forall_offCurves_of_forall P (eventually_domain_eq D hψ) hg (p := fun a b => a ≤ b)
      fun x hx => hfg' hx ▸ hfg x hx)
    (D.maslovIndex_eq_measures t t' hψμ hψ) hμ0
  exact ⟨fun q hq => (hfg' hq).trans (hz q (P.offCurves_subset hq)), rfl⟩

/-- **The point on the new circles only goes down**: for some height of the common points, a
nonnegative class that vanishes at the basepoints and moves the point on the new circles moves it to
a lower one. -/
theorem IsBeltPair.exists_height (h : IsBeltPair P Z W) : ∃ height : D.Surface → ℕ,
    ∀ (t t' : D.Generator) (u v : D.Surface) (f : D.Surface → ℤ) (μ : ℤ),
      u ∈ range P.a ∩ range P.b → v ∈ range P.a ∩ range P.b → u ≠ v →
      HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v)) f μ →
      (∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x) →
      (∀ m, f (P.addPair.w m) = 0) → height v < height u := by
  classical
  set A : Set D.Surface := {u | ∃ (t t' : D.Generator) (v : D.Surface) (f : D.Surface → ℤ) (μ : ℤ),
    u ∈ range P.a ∩ range P.b ∧ v ∈ range P.a ∩ range P.b ∧ u ≠ v ∧
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v)) f μ ∧
    (∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x) ∧
    ∀ m, f (P.addPair.w m) = 0} with hA
  refine ⟨A.indicator 1, fun t t' u v f μ hu hv huv hf h0 hw => ?_⟩
  have huA : u ∈ A := ⟨t, t', v, f, μ, hu, hv, huv, hf, h0, hw⟩
  suffices hvA : v ∉ A by
    rw [indicator_of_mem huA, indicator_of_notMem hvA]
    exact one_pos
  rintro ⟨s, s', v', f', μ', -, hv', hvv', hf', h0', hw'⟩
  obtain ⟨c, j, hc, hval⟩ := h.exists_chart hv
  obtain ⟨σ, hσ, hsum⟩ := exists_sign_alternatingSum P.addPair (mem_crossings P hv) hc
  -- such a domain has a nonpositive alternating sum at `v`
  have key : ∀ {x y : SymmetricProductSpace D.Surface (D.d + 1)} {f : D.Surface → ℤ} {μ : ℤ},
      HasClass P.addPair x y f μ →
      (∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x) →
      (∀ m, f (P.addPair.w m) = 0) → σ * ((points x).count v - (points y).count v) ≤ 0 := by
    rintro x y f μ ⟨φ, hφ, -⟩ h0 hw
    obtain ⟨hp, hj⟩ := hval f (eq_on_region_of_isDomain hφ)
    have hq : ∀ i, 0 ≤ f (quadrantPoint c i) := fun i =>
      h0 _ (hc.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))).2
    have := hq 1
    have := hq 3
    rw [← hsum x y φ f hφ, CornerChart.alternatingSum, hp, hj, show f P.p = 0 from hw 0,
      show f (D.w j) = 0 from hw j.succ]
    linarith
  have k1 := key hf h0 hw
  have k2 := key hf' h0' hw'
  rw [count_points_generator P t (Or.inl hv.1), count_points_generator P t' (Or.inl hv.1),
    if_pos rfl, if_neg huv.symm] at k1
  rw [count_points_generator P s (Or.inl hv.1), count_points_generator P s' (Or.inl hv.1),
    if_pos rfl, if_neg hvv'] at k2
  rcases hσ with rfl | rfl <;> omega

/-- From one common point of a belt pair to another there is a class that passes only the new
basepoint. -/
theorem IsBeltPair.exists_points (h : IsBeltPair P Z W) : ∃ c : Bool ≃ ↥(range P.a ∩ range P.b),
    ∀ (t : D.Generator) (b b' : Bool), ∃ f,
      HasClass P.addPair (P.generatorEquiv (t, c b)).1 (P.generatorEquiv (t, c b')).1 f
          (b.toNat - b'.toNat) ∧
        f P.p = b.toNat - b'.toNat ∧ (∀ m, f (D.w m) = 0) ∧ ∀ z ∈ Z, f z = 0 := by
  obtain ⟨u, v, huv, hab, f, hp, hw, hZ, hf⟩ := h.bigon
  have hmem : ∀ b : Bool, (bif b then u else v) ∈ range P.a ∩ range P.b := by
    rintro (_ | _) <;> simp [hab]
  refine ⟨Equiv.ofBijective (fun b => ⟨bif b then u else v, hmem b⟩) ⟨?_, ?_⟩, fun t b b' => ?_⟩
  · rintro (_ | _) (_ | _) e <;> simp_all [eq_comm]
  · rintro ⟨x, hx⟩
    rcases hab.subset hx with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  · have hu := mem_tori t (hmem true)
    have hv := mem_tori t (hmem false)
    have hs := (hf t).symm hu hv
    rcases b with _ | _ <;> rcases b' with _ | _
    · exact ⟨0, HasClass.refl hv ⟨_, _, hs⟩ hu, by simp⟩
    · exact ⟨-f, hs, by simp [hp], by simpa using hw, by simpa using hZ⟩
    · exact ⟨f, hf t, by simp [hp], hw, hZ⟩
    · exact ⟨0, HasClass.refl hu ⟨_, _, hf t⟩ hv, by simp⟩

end ComparisonTheorems.HatHomology
