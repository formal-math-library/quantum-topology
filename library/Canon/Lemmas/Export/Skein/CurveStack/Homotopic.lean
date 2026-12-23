/-
Tangles over homotopic simple multicurves are isotopic.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Push
import Canon.Lemmas.Export.Skein.CurveStack.Curves
import Canon.Lemmas.Export.Skein.CurveStack.Loops
import Canon.Lemmas.Export.Skein.DiagramCurves
import Canon.Lemmas.Surface.NormalCurveClass

/-!
# Tangles over homotopic simple multicurves

A homotopy of simple multicurves in general position is pushed off the boundary.  It moves the
arcs, stacked at rising heights, through tangles, and the closed curves are moved below them by an
isotopy of the surface.  So the two multicurves carry isotopic tangles.

## Main results

* `Export.IsDiagramCurves.exists_isotopic`: isotopic tangles over the two multicurves.
* `Export.homotopicMulticurves_of_mk_eq`: simple multicurves of one class are homotopic.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves Surface CurveStack BoundaryPush

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} {n : ℕ}
  {D D' E : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}

/-- The loops of a simple multicurve, run forwards or backwards, are a curve system. -/
theorem IsDiagramCurves.isCurveSystem (hD : IsDiagramCurves D) (hl : ∀ i, (E i).loop = (D i).loop)
    (hE : ∀ i, (E i).toFun = (D i).toFun ∨ (E i).toFun = fun t => (D i).toFun (1 - t)) {a : ℕ}
    {e : Fin a → Fin n} (he : Function.Injective e) (hloop : ∀ j, (D (e j)).loop = true) :
    IsCurveSystem fun j => (E (e j)).toFun := by
  have hdom : ∀ j, MarkedCurve.domain (E (e j)).loop = univ := fun j => by
    rw [hl, hloop]
    rfl
  refine ⟨fun j => ?_, fun j => (E (e j)).2.1 ((hl _).trans (hloop j)), fun j t => ?_,
    fun i j t t' h => ?_, fun j t => ?_⟩
  · have h : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (E (e j)).toFun (MarkedCurve.domain (E (e j)).loop) :=
      (E (e j)).2.2.2.1
    rwa [hdom, contMDiffOn_univ] at h
  · have h : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (E (e j)).toFun (MarkedCurve.domain (E (e j)).loop) t ≠ 0 :=
      (E (e j)).2.2.2.2.1 t (by
        show t ∈ MarkedCurve.domain (E (e j)).loop
        rw [hdom]
        exact mem_univ t)
    rwa [hdom, mfderivWithin_univ] at h
  · have hflip : ∀ i, ∃ b ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ t, (E i).toFun t = (D i).toFun (b + ε * t) := fun i => by
      rcases hE i with h | h
      · exact ⟨0, 1, Or.inl rfl, fun t => by rw [h, zero_add, one_mul]⟩
      · exact ⟨1, -1, Or.inr rfl, fun t => by rw [h, neg_one_mul, ← sub_eq_add_neg]⟩
    choose b ε hε hb using hflip
    rw [hb, hb] at h
    obtain ⟨hij, k, hk⟩ := hD.eq_and_period (Or.inl (hloop i)) (Or.inl (hloop j)) h
    obtain rfl := he hij
    refine ⟨rfl, ?_⟩
    rcases hε (e i) with h1 | h1 <;> rw [h1] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · rcases hE (e j) with h | h <;> rw [h]
    exacts [hD.interior _ _ (Or.inl (hloop j)), hD.interior _ _ (Or.inl (hloop j))]

/-- **Two homotopic simple multicurves in general position carry isotopic tangles**: over each of
them there is a tangle of vertical bands, at some heights, and the two tangles are isotopic. -/
theorem IsDiagramCurves.exists_isotopic [T2Space S] [CompactSpace S] (hD : IsDiagramCurves D)
    (hD' : IsDiagramCurves D') (h : ∀ i, (D i).Homotopic (D' i)) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) :
    ∃ (T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ) (η η' : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧
      (∀ i, (ContDiff ℝ ∞ (η i) ∧ ((D i).loop = true → Function.Periodic (η i) 1)) ∧
        ContDiff ℝ ∞ (η' i) ∧ ((D' i).loop = true → Function.Periodic (η' i) 1)) ∧
      T.1.1 = ⋃ i, verticalBand (D i).toFun (η i) r ''
        (MarkedCurve.domain (D i).loop ×ˢ Icc (-1) 1) ∧
      T'.1.1 = ⋃ i, verticalBand (D' i).toFun (η' i) r ''
        (MarkedCurve.domain (D' i).loop ×ˢ Icc (-1) 1) ∧
      (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) (U : Set S)ᶜ Unit) = Quot.mk _ T' := by
  choose hl E G hEl hE hG hG0 hG1 using fun i => exists_isCurveFamily (h i)
  obtain ⟨P, hP⟩ := exists_isPush hfin
  let eA := (Fintype.equivFin {i // (D i).loop = true}).symm
  let eB := (Fintype.equivFin {i // (D i).loop = false}).symm
  have hkB : Function.Injective fun j => ((eB j : Fin n) : ℕ) :=
    Fin.val_injective.comp (Subtype.val_injective.comp eB.injective)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (𝓡∂ 2).IsInteriorPoint x →
      (𝓡∂ 2).IsInteriorPoint (P s x) := fun s hs x hx => by
    rcases hP.eq_or_isInteriorPoint s hs x with e | e
    · rwa [e]
    · exact e
  have ev1 := eventually_isotopicB hb hkB (G := fun j s t => P s ((D (eB j)).toFun t))
    (p := fun j => (D (eB j)).toFun 0) (q := fun j => (D (eB j)).toFun 1) (fun j => by
      have := hP.family (isCurveFamily_const (D (eB j))) contDiff_id fun _ h => h
      rwa [(eB j).2] at this) (fun j s hs t ht => hint s hs _ (hD.interior _ t (Or.inr ht)))
    (γ := fun j => (D (eB j)).toFun) (γ' := fun j t => P 1 ((D (eB j)).toFun t))
    (fun j => funext fun t => hP.zero _) (fun j => rfl) (fun _ _ => ())
  have hint1 : ∀ x, x ∉ (U : Set S)ᶜ → (𝓡∂ 2).IsInteriorPoint (P 1 x) := fun x hx => by
    by_cases hx' : (𝓡∂ 2).IsInteriorPoint x
    · exact hint 1 h1 x hx'
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hx'
      exact hP.isInteriorPoint 1 (right_mem_Ioc.2 one_pos) x hx' hx
  have ev2 := eventually_isotopicB hb hkB (G := fun j s t => P 1 (G (eB j) s t))
    (p := fun j => (D (eB j)).toFun 0) (q := fun j => (D (eB j)).toFun 1) (fun j => by
      have := hP.family (hG (eB j)) (τ := fun _ => 1) contDiff_const fun _ _ => h1
      rwa [(eB j).2] at this) (fun j s hs t ht => hint1 _ ((hG (eB j)).notMem s hs t (Or.inr ht)))
    (γ := fun j t => P 1 ((D (eB j)).toFun t)) (γ' := fun j t => P 1 ((E (eB j)).toFun t))
    (fun j => by simp only [hG0]) (fun j => by simp only [hG1]) (fun _ _ => ())
  have hEint : ∀ i t, ((E i).loop = true ∨ t ∈ Ioo (0 : ℝ) 1) →
      (𝓡∂ 2).IsInteriorPoint ((E i).toFun t) := fun i t ht => by
    rcases hE i with e | e <;> rw [e]
    · exact hD'.interior i t (ht.imp_left fun h => (hl i).trans ((hEl i).symm.trans h))
    · exact hD'.interior i _ (ht.imp (fun h => (hl i).trans ((hEl i).symm.trans h))
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
  have ev3 := eventually_isotopicB hb hkB (G := fun j s t => P (1 - s) ((E (eB j)).toFun t))
    (p := fun j => (E (eB j)).toFun 0) (q := fun j => (E (eB j)).toFun 1) (fun j => by
      have := hP.family (isCurveFamily_const (E (eB j))) (τ := fun s => 1 - s)
        (contDiff_const.sub contDiff_id) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rwa [hEl, (eB j).2] at this) (fun j s hs t ht => hint (1 - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ (hEint _ t (Or.inr ht)))
    (γ := fun j t => P 1 ((E (eB j)).toFun t)) (γ' := fun j => (E (eB j)).toFun)
    (fun j => by simp only [sub_zero]) (fun j => by simp only [sub_self, hP.zero]) (fun _ _ => ())
  obtain ⟨r, ⟨⟨i1, i2⟩, i3⟩, hr⟩ := (((ev1.and ev2).and ev3).and self_mem_nhdsWithin).exists
  -- the closed curves
  have hδ : IsCurveSystem fun j => (D (eA j)).toFun :=
    hD.isCurveSystem (fun _ => rfl) (fun _ => Or.inl rfl)
      (Subtype.val_injective.comp eA.injective) fun j => (eA j).2
  have hδ' : IsCurveSystem fun j => (E (eA j)).toFun :=
    hD'.isCurveSystem (fun i => (hEl i).trans (hl i).symm) hE
      (Subtype.val_injective.comp eA.injective) fun j => (hl _).trans (eA j).2
  have hiso : SmoothIsotopic (⋃ j, range (D (eA j)).toFun) (⋃ j, range (E (eA j)).toFun) := by
    refine (hδ.smoothIsotopic_of_homotopic o hδ' ⟨_, fun j => range (D (eA j)).toFun, fun j =>
      ⟨hδ.isSmoothSimpleClosedCurve j, fun hd => ?_⟩, hδ.pairwise_disjoint_range, rfl⟩
      fun j => ?_).2
    · refine (hD.simple.2.2 _ (Multiset.mem_map_of_mem D (Finset.mem_univ_val (eA j : Fin n)))).1
        (isUnknot_of_boundsSmoothDisk hb (eA j).2 (fun t ht t' ht' e => ?_)
          (fun t => hD.interior _ t (Or.inl (eA j).2)) hd)
      obtain ⟨-, k, hk⟩ := hD.eq_and_period (Or.inl (eA j).2) (Or.inl (eA j).2) e
      have h3 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
      have h4 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
      obtain rfl : k = 0 := by
        have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
        have h6 : k < 1 := by exact_mod_cast h4
        omega
      simpa using hk.symm
    · have hI : ∀ u : ℝ, ((projIcc 0 1 zero_le_one u : Icc (0 : ℝ) 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        fun u => (projIcc 0 1 zero_le_one u).2
      have hc : Continuous fun u : ℝ => ((projIcc 0 1 zero_le_one u : Icc (0 : ℝ) 1) : ℝ) :=
        continuous_subtype_val.comp continuous_projIcc
      refine ⟨fun z => G (eA j) (projIcc 0 1 zero_le_one z.1) z.2,
        (hG (eA j)).contMDiffOn.continuousOn.comp_continuous
          ((hc.comp continuous_fst).prodMk continuous_snd) fun z => mk_mem_prod (hI z.1) ?_,
        fun t => ?_, fun t => ?_, fun u t => (hG (eA j)).periodic _ (hI u) (eA j).2 t⟩
      · rw [(eA j).2]
        exact mem_univ z.2
      · simp [hG0]
      · simp [hG1]
  obtain ⟨k0, k1, j1⟩ := i1 hδ
  obtain ⟨k1', k2, j2⟩ := i2 hδ
  obtain ⟨k2', k3, j3⟩ := i3 hδ
  have j4 := isotopicB_of_smoothIsotopic hδ hδ' hiso hr (fun δ hδ => (i3 hδ).2.1)
    (fun _ _ => ())
  have hη : ∀ i : Fin n, ContDiff ℝ ∞ (fun t => if (D i).loop then 0 else level i t) ∧
      ((D i).loop = true → Function.Periodic (fun t => if (D i).loop then 0 else level i t) 1) :=
    fun i => by
      cases (D i).loop
      · exact ⟨contDiff_const.add contDiff_id, by simp⟩
      · exact ⟨contDiff_const, fun _ _ => rfl⟩
  choose η' hη' hp' hset using fun i => exists_height_eq (hE i) (hη i).1 (hη i).2 r
  refine ⟨_, _, _, η', r, hr, fun i => ⟨hη i, hη' i, fun h => hp' i ((hl i).symm.trans h)⟩,
    bandSystemSet_eq (fun i => (D i).toFun) eA eB r,
    (bandSystemSet_eq (fun i => (E i).toFun) eA eB r).trans (iUnion_congr fun i => ?_),
    (Quot.sound j1).trans ((Quot.sound j2).trans ((Quot.sound j3).trans (Quot.sound j4)))⟩
  rw [hl]
  exact hset i

/-- Homotopy of multicurves is reflexive. -/
theorem homotopicMulticurves_refl {M : Set S} (X : Multiset (MarkedCurve (𝓡∂ 2) S M)) :
    HomotopicMulticurves X X :=
  ⟨Equiv.refl _, fun x => by
    have hG := isCurveFamily_const x.1
    exact homotopic_of_family rfl _ hG.contMDiffOn hG.periodic hG.immersed hG.notMem
      (fun hl => (hG.ends hl).2.2) (eqOn_refl _ _) (eqOn_refl _ _)⟩

/-- Simple multicurves of one class are homotopic. -/
theorem homotopicMulticurves_of_mk_eq {M : Set S} {X Y : Multiset (MarkedCurve (𝓡∂ 2) S M)}
    {hX : IsSimpleMulticurve X} {hY : IsSimpleMulticurve Y}
    (h : SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY) :
    HomotopicMulticurves X Y := by
  have he : Equivalence fun X Y : {X : Multiset (MarkedCurve (𝓡∂ 2) S M) // IsSimpleMulticurve X} =>
      HomotopicMulticurves X.1 Y.1 :=
    ⟨fun X => homotopicMulticurves_refl X.1, fun h => homotopicMulticurves_symm h,
      fun h h' => homotopicMulticurves_trans h h'⟩
  exact he.eqvGen_iff.1 (Quot.eqvGen_exact h)

end Export

end
