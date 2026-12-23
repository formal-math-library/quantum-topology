/-
Moving symmetries of the boundary into a collar.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereTrack
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkPieces

/-!
# The ends of pictures may be turned by symmetries

A symmetry of the diagram on the boundary of a flat picture extends to a homeomorphism of space
that keeps the marks, is the identity inside the collar and is the symmetry on the boundary. So
a bordism pictured with an end turned by a symmetry is pictured with the end itself.

## Main results

* `DefectTQFT.exists_endPush`.
* `DefectTQFT.Prebordism.IsPictured.of_symmetry`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The depth is attained at some face. -/
theorem exists_cubeDepth_eq (q : Fin 3 → ℝ) :
    ∃ (i : Fin 3) (c : Bool), cubeDepth q = if c then 1 - q i else q i := by
  have hk : ∀ i, cubeDepth q = endDist (q i) →
      ∃ (i : Fin 3) (c : Bool), cubeDepth q = if c then 1 - q i else q i := fun i h => by
    rcases min_choice (q i) (1 - q i) with e | e
    · exact ⟨i, false, h.trans e⟩
    · exact ⟨i, true, h.trans e⟩
  rcases min_choice (min (endDist (q 0)) (endDist (q 1))) (endDist (q 2)) with e | e
  · rcases min_choice (endDist (q 0)) (endDist (q 1)) with e' | e'
    exacts [hk 0 (e.trans e'), hk 1 (e.trans e')]
  · exact hk 2 e

variable {L : Fin 4 → Type u} {δ : ℝ} {q : Fin 3 → ℝ} {i : Fin 3} {c : Bool}

/-- Where the depth is attained at a face, the point of the boundary underneath is on that face. -/
theorem shellPoint_mem_facet (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) (hq : ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (he : cubeDepth q = if c then 1 - q i else q i) (hd : cubeDepth q ≤ δ) :
    shellPoint δ q ∈ cubeFacet (i, c) := by
  obtain ⟨⟨hp, hpd⟩, hs⟩ := shellPoint_mem h0 h1 hq hd
  refine ⟨⟨fun j => (hp j).1, fun j => (hp j).2⟩, ?_⟩
  set p := shellPoint δ q
  set s := shellHeight δ q
  have hpush : shellPush δ s = cubeDepth q := by
    rw [← cubeDepth_shellMap h0.le h1 hp hpd s, shellMap_shellPoint]
  have hqi : q i = shellCoord (cubeDepth q) (p i) := by
    rw [← hpush]
    exact (congrFun (shellMap_shellPoint δ q) i).symm
  have h4 := hd.trans h1
  have hnn : 0 ≤ cubeDepth q := hpush ▸ (shellPush_mem h0.le s).1
  show p i = if c then 1 else 0
  refine (strictMono_shellCoord (cubeDepth q)).injective ?_
  rw [← hqi]
  cases c
  · rw [if_neg Bool.false_ne_true] at he ⊢
    rw [shellCoord_zero hnn]
    exact he.symm
  · rw [if_pos rfl] at he ⊢
    rw [shellCoord_one hnn h4]
    linarith

variable {μ : (Fin 3 → ℝ) → Mark L}

/-- Near a face the picture is the one on the face. -/
theorem IsSphereDiagram.eq_update (hμ : IsSphereDiagram δ μ) (hq : ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (he : cubeDepth q = if c then 1 - q i else q i) (hd : cubeDepth q ≤ δ) :
    μ q = μ (Function.update q i (if c then 1 else 0)) := by
  have hi := hq i
  refine hμ.flat.eq_of_flatPoint_eq hq (fun j => ?_) (funext fun j => ?_)
  · by_cases hj : j = i
    · subst hj; cases c <;> simp
    · simpa [hj] using hq j
  · by_cases hj : j = i
    · subst hj
      have hnn : 0 ≤ cubeDepth q := le_cubeDepth fun l => le_min (hq l).1 (sub_nonneg.2 (hq l).2)
      cases c <;> simp [flatPoint] at he ⊢ <;> grind
    · simp [flatPoint, hj]

/-- Near a marked face lines lie at the levels of its diagram. -/
theorem IsSphereDiagram.exists_lineLevels (hμ : IsSphereDiagram δ μ) (k : Fin 2 × Bool) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ δ →
      (cubeDepth q = if k.2 then 1 - q k.1.succ else q k.1.succ) → (μ q).stratum.1 = 1 →
        q (levelCoord k) ∈ S := by
  obtain ⟨m, s, N, p, hs, -⟩ := hμ.strips k
  refine ⟨s '' Iic m, (finite_Iic m).image s, fun q hq hd he hl => ?_⟩
  have ht := hq (levelCoord k)
  set q' := Function.update q k.1.succ (if k.2 then 1 else 0) with hq'
  have hm : q' ∈ cubeFacet (k.1.succ, k.2) := by
    have hm : ∀ l, q' l ∈ Icc (0 : ℝ) 1 := fun l => by
      by_cases hl : l = k.1.succ
      · simp only [q', hl, Function.update_self]; split <;> simp
      · simpa [q', hl] using hq l
    exact ⟨⟨fun l => (hm l).1, fun l => (hm l).2⟩, by simp [q']⟩
  have hne : levelCoord k ≠ k.1.succ := fun h => (levelCoord_ne k).2.2 (congrArg Fin.castSucc h)
  have hd' : (μ (cubeClamp (facePoint k (q' 0) (q (levelCoord k))))).stratum.1 = 1 := by
    rw [show q (levelCoord k) = q' (levelCoord k) by simp [q', hne],
      facePoint_self hm, cubeClamp_of_mem hm.1, ← hμ.eq_update hq he hd]
    exact hl
  rcases hs.exists_level_or_mem ht m le_rfl (ht.2.trans hs.level_last.ge) with
    ⟨l, hl', e⟩ | ⟨l, hl', e⟩
  · exact ⟨l, hl', e.symm⟩
  · exact absurd hd' (hs.no_line l hl' _ e _)

/-- A symmetry of the diagram on the boundary of a flat picture is the boundary value of a
homeomorphism that keeps the marks and is the identity inside the collar. -/
theorem exists_endPush (hμ : IsSphereDiagram δ μ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ} (hs : IsSphereSymmetry e e')
    (hkeep : ∀ p ∈ cubeFrontier (Fin 3), (μ (e p)).stratum = (μ p).stratum)
    {X : Set (Fin 3 → ℝ)} (hXQ : ∀ q ∈ X, ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (hXs : ∀ q, (∀ j, q j ∈ Icc (0 : ℝ) 1) → cubeDepth q < δ → q ∈ X)
    (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => [])) :
    ∃ h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), KeepsMarks h X μ μ ∧ h '' X = X ∧
      (∀ q, (∀ j, q j ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q → h q = q) ∧
      ∀ p ∈ cubeFrontier (Fin 3), h p = e p := by
  classical
  obtain ⟨T, T', hT, hT', hTp⟩ := exists_sphereTrack hμ hs hkeep
  have hT'0 : ∀ p : Fin 3 → ℝ, (∀ j, p j ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
      T' (p, 0) = (p, 0) := fun p hp hd => by
    have := ((hTp p hp hd).2.2.1 0 (left_mem_Icc.2 zero_le_one)).2.1
    rwa [(hTp p hp hd).1] at this
  have inner : ∀ S : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
      (∀ p : Fin 3 → ℝ, (∀ j, p j ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 → S (p, 0) = (p, 0)) →
      IsInner δ S id := fun S hS =>
    ⟨IsPiecewiseAffine.id, fun q hq hd => ⟨hq, hd⟩, fun p hp hd => by rw [hS p hp hd]; rfl⟩
  obtain ⟨h, hh, hh', hc, hc', hin, hsh, -⟩ := exists_shellPush hT hT'
    (inner T fun p hp hd => (hTp p hp hd).1) (inner T' hT'0) h0 h1
    (fun p hp hd s hs => ⟨((hTp p hp hd).2.2.1 s hs).1, ((hTp p hp hd).2.2.1 s hs).2.1⟩)
    fun _ _ _ => ⟨rfl, rfl⟩
  simp only [id_eq] at hin
  have cube : ∀ {g : (Fin 3 → ℝ) → Fin 3 → ℝ}, IsCubeMap g → ∀ {q : Fin 3 → ℝ},
      (∀ j, q j ∈ Icc (0 : ℝ) 1) → ∀ j, g q j ∈ Icc (0 : ℝ) 1 := fun {g} hg {q} hq j =>
    ⟨(hg.mapsTo ⟨fun i => (hq i).1, fun i => (hq i).2⟩).1 j,
      (hg.mapsTo ⟨fun i => (hq i).1, fun i => (hq i).2⟩).2 j⟩
  have keep : ∀ g : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCubeMap g →
      (∀ q, (∀ j, q j ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q → g q = q) → MapsTo g X X := by
    intro g hg hfix q hq
    by_cases hd : cubeDepth (g q) < δ
    · exact hXs _ (cube hg (hXQ q hq)) hd
    · rwa [g.injective (hfix _ (cube hg (hXQ q hq)) (not_lt.1 hd))]
  have hfix' : ∀ q, (∀ j, q j ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q → h.symm q = q := fun q hq hd =>
    h.symm_apply_eq.2 (hin q hq hd).symm
  have himage : h '' X = X := subset_antisymm (image_subset_iff.2 (keep h hc hin))
    fun q hq => ⟨h.symm q, keep h.symm hc' hfix' hq, h.apply_symm_apply q⟩
  have mark : ∀ q ∈ X, μ (h q) = μ q := fun q hq => by
    by_cases hd : cubeDepth q ≤ δ
    · obtain ⟨p, s, hp, hpd, hs', rfl⟩ := exists_eq_shellMap h0 h1 (hXQ q hq) hd
      rw [hsh p hp hpd s hs', hμ.flat.shellMap_eq h0.le h1 hp,
        hμ.flat.shellMap_eq h0.le h1 fun j => ((hT.mem p hp hpd s hs').1 j).1]
      exact ((hTp p hp hpd).2.2.1 s hs').2.2
    · rw [hin q (hXQ q hq) (not_le.1 hd).le]
  refine ⟨h, keepsMarks_of_pieces hh hh' (keep h hc hin) (fun q hq => by rw [mark q hq]) hvol
    (U := univ.pi fun _ : Fin 3 => Ioo δ (1 - δ)) (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    ⟨fun _ => 1 / 2, fun _ _ => ⟨by linarith, by linarith⟩⟩
    (fun q hq => hin q (fun j => ⟨h0.le.trans (hq j trivial).1.le,
      (hq j trivial).2.le.trans (by linarith)⟩) (le_cubeDepth fun j =>
        le_min (hq j trivial).1.le (by linarith [(hq j trivial).2])))
    (g := fun (a : Option (Fin 3 × Bool)) q => a.elim (max 0 (δ - cubeDepth q)) 
      fun ic : Fin 3 × Bool =>
      max 0 ((if ic.2 then 1 - q ic.1 else q ic.1) - cubeDepth q) + max 0 (cubeDepth q - δ))
    (fun a => ?_) (fun q _ => ?_) ?_, himage, hin, fun p hp => ?_⟩
  · obtain _ | ⟨i, c⟩ := a
    · exact (IsPiecewiseAffine.const 0).max
        ((IsPiecewiseAffine.const δ).sub isPiecewiseAffine_cubeDepth)
    · refine ((IsPiecewiseAffine.const 0).max (IsPiecewiseAffine.sub ?_
        isPiecewiseAffine_cubeDepth)).add ((IsPiecewiseAffine.const 0).max
          (isPiecewiseAffine_cubeDepth.sub (IsPiecewiseAffine.const δ)))
      cases c
      · exact IsPiecewiseAffine.id.apply i
      · exact (IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.id.apply i)
  · by_cases hd : δ ≤ cubeDepth q
    · exact ⟨none, by simp [hd]⟩
    · obtain ⟨i, c, e⟩ := exists_cubeDepth_eq q
      exact ⟨some (i, c), by simp [← e, (not_le.1 hd).le]⟩
  · intro a σ k y hσ hy hne
    rcases k with _ | k
    · simp [markVolume] at hne
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have himg : markVolume μ (fun _ => []) (k + 1) (fun b => h (y b)) =
        (μ (∑ b, ((k : ℝ) + 1)⁻¹ • y b)).orientValue
          (List.ofFn fun b : Fin k => h (y b.succ) - h (y 0)) := by
      simp only [markVolume, List.append_nil]
      rw [← (hy _ he).2.2.2, mark _ (hy _ he).1]
    have hval : markVolume μ (fun _ => []) (k + 1) y =
        (μ (∑ b, ((k : ℝ) + 1)⁻¹ • y b)).orientValue
          (List.ofFn fun b : Fin k => y b.succ - y 0) := by
      simp only [markVolume, List.append_nil]
    obtain _ | ⟨i, c⟩ := a
    · -- inside the collar nothing moves
      have hfix : ∀ b, h (y b) = y b := fun b => by
        obtain ⟨hX, hg, -, -⟩ := hy _ (single_mem_stdSimplex ℝ b)
        rw [Finset.sum_eq_single b (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
          (fun hh => absurd (Finset.mem_univ b) hh)] at hX hg
        simp only [Pi.single_eq_same, one_smul] at hX hg
        exact hin _ (hXQ _ hX) (by simpa using hg)
      simp only [hfix]
      exact mul_self_pos.2 hne
    have sector : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
        (∀ j, (∑ b, w b • y b) j ∈ Icc (0 : ℝ) 1) ∧ cubeDepth (∑ b, w b • y b) ≤ δ ∧
        cubeDepth (∑ b, w b • y b) =
          if c then 1 - (∑ b, w b • y b) i else (∑ b, w b • y b) i := fun w hw => by
      obtain ⟨hX, hg, -, -⟩ := hy w hw
      simp only [Option.elim] at hg
      obtain ⟨g1, g2⟩ := (add_eq_zero_iff_of_nonneg (le_max_left 0 _) (le_max_left 0 _)).1 hg
      refine ⟨hXQ _ hX, sub_nonpos.1 (max_eq_left_iff.1 g2), le_antisymm ?_
        (sub_nonpos.1 (max_eq_left_iff.1 g1))⟩
      refine (cubeDepth_le _ i).trans ?_
      cases c
      exacts [min_le_left _ _, min_le_right _ _]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨hQ, hd, hdi⟩ := sector _ he
      refine absurd ?_ hσ
      rw [← (hy _ he).2.2.1, hμ.eq_update hQ hdi hd]
      have hm : ∀ l, Function.update (∑ b, ((k : ℝ) + 1)⁻¹ • y b) 0 (if c then (1 : ℝ) else 0) l ∈
          Icc (0 : ℝ) 1 := fun l => by
        by_cases hl : l = 0
        · subst hl; cases c <;> simp
        · simpa [hl] using hQ l
      exact hμ.bulk c _ ⟨⟨fun l => (hm l).1, fun l => (hm l).2⟩, by simp⟩
    | succ i =>
      set f : Fin 2 × Bool := (i, c)
      set j := levelCoord f
      -- the face coordinate is kept, the level moves increasingly
      have move : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
          h (∑ b, w b • y b) i.succ = (∑ b, w b • y b) i.succ := fun w hw => by
        obtain ⟨hQ, hd, hdi⟩ := sector w hw
        set v := ∑ b, w b • y b
        have hm := shellPoint_mem_facet h0 h1 hQ hdi hd
        obtain ⟨⟨hp, hpd⟩, hs'⟩ := shellPoint_mem h0 h1 hQ hd
        obtain ⟨b, -, -, -, -, hb⟩ := (hTp _ hp hpd).2.2.2 f hm
        rw [← shellMap_shellPoint δ v, hsh _ hp hpd _ hs']
        simp only [shellMap, (hb _ hs').1]
        have := ((hT.mem _ hp hpd _ hs').1 i.succ)
        have hp' : shellPoint δ v i.succ = if c then 1 else 0 := hm.2
        cases c
        · rw [this.2.1 (by simpa using hp'), show shellPoint δ v i.succ = 0 by simpa using hp']
        · rw [this.2.2 (by simpa using hp'), show shellPoint δ v i.succ = 1 by simpa using hp']
      obtain ⟨b, hb, hbe⟩ : ∃ b : ℝ → ℝ, StrictMono b ∧
          ∀ v, (∀ l, v l ∈ Icc (0 : ℝ) 1) → cubeDepth v ≤ δ →
            (cubeDepth v = if c then 1 - v i.succ else v i.succ) →
            h v j = shellCoord (shellPush δ (shellHeight δ v))
              (levelBlend b ![shellPoint δ v j, shellHeight δ v]) := by
        obtain ⟨b₁, hb₁, hbe₁⟩ := hs.exists_level f
        refine ⟨fun t => if t ∈ Icc (0 : ℝ) 1 then b₁ t else t, ?_, fun v hQ hd hdi => ?_⟩
        · have hend : ∀ t : ℝ, (t = 0 ∨ t = 1) → b₁ t = t := fun t ht => by
            have hm : facePoint f 0 t ∈ cubeFacet (f.1.succ, f.2) := facePoint_mem
              (left_mem_Icc.2 zero_le_one) (by rcases ht with rfl | rfl <;> simp)
            have := hbe₁ _ hm
            rw [facePoint_level] at this
            rw [← this]
            rcases ht with rfl | rfl
            · exact ((hs.facetPair _).map_mem (j, false) ⟨hm, hm.1, facePoint_level ..⟩).2
            · exact ((hs.facetPair _).map_mem (j, true) ⟨hm, hm.1, facePoint_level ..⟩).2
          have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → b₁ t ∈ Icc (0 : ℝ) 1 := fun ht =>
            ⟨(hend 0 (.inl rfl)).symm.le.trans (hb₁.monotone ht.1),
              (hb₁.monotone ht.2).trans (hend 1 (.inr rfl)).le⟩
          intro t u htu
          simp only
          split_ifs with ht hu hu
          · exact hb₁ htu
          · have : 1 < u := not_le.1 fun h' => hu ⟨ht.1.trans htu.le, h'⟩
            exact (hI ht).2.trans_lt this
          · have : t < 0 := not_le.1 fun h' => ht ⟨h', htu.le.trans hu.2⟩
            exact this.trans_le (hI hu).1
          · exact htu
        · have hm := shellPoint_mem_facet h0 h1 hQ hdi hd
          obtain ⟨⟨hp, hpd⟩, hs'⟩ := shellPoint_mem h0 h1 hQ hd
          obtain ⟨b₂, -, -, -, hb₂e, hb₂⟩ := (hTp _ hp hpd).2.2.2 f hm
          conv_lhs => rw [← shellMap_shellPoint δ v, hsh _ hp hpd _ hs']
          simp only [shellMap, (hb₂ _ hs').1]
          rw [(hb₂ _ hs').2]
          simp only [levelBlend, Matrix.cons_val_zero, Matrix.cons_val_one]
          simp only [show shellPoint δ v j ∈ Icc (0 : ℝ) 1 from hp j, if_true]
          rw [← hbe₁ _ hm, hb₂e _ hm]
      set G : ℝ → ℝ → ℝ := fun t x =>
        shellCoord (shellPush δ (1 - δ⁻¹ * if c then 1 - x else x))
          (levelBlend b ![fibreInverse (fun z : ℝ × ℝ => shellCoord z.2 z.1)
            (t, shellPush δ (1 - δ⁻¹ * if c then 1 - x else x)),
            1 - δ⁻¹ * if c then 1 - x else x]) with hG
      have hGm : ∀ x, StrictMono fun t => G t x := fun x t t' htt => by
        refine strictMono_shellCoord _ ((strictMono_levelBlend hb _) ?_)
        refine (strictMono_shellCoord
          (shellPush δ (1 - δ⁻¹ * if c then 1 - x else x))).lt_iff_lt.1 ?_
        have hsurj : ∀ c : ℝ, Function.Surjective fun t => shellCoord c t := surjective_shellCoord
        rw [apply_fibreInverse (f := fun z : ℝ × ℝ => shellCoord z.2 z.1) hsurj,
          apply_fibreInverse (f := fun z : ℝ × ℝ => shellCoord z.2 z.1) hsurj]
        exact htt
      have hGe : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
          h (∑ b, w b • y b) j = G ((∑ b, w b • y b) j) ((∑ b, w b • y b) i.succ) := fun w hw => by
        obtain ⟨hQ, hd, hdi⟩ := sector w hw
        rw [hbe _ hQ hd hdi]
        simp only [G, ← hdi]
        rfl
      have haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
          G (∑ b, w b * y b j) (∑ b, w b * y b i.succ) = ∑ b, w b * h (y b) j := fun w hw => by
        have := hGe w hw
        rw [(hy w hw).2.2.2] at this
        simpa [Finset.sum_apply] using this.symm
      have hkeep' : ∀ b, h (y b) i.succ = y b i.succ := fun b => by
        have := move _ (single_mem_stdSimplex ℝ b)
        rwa [Finset.sum_eq_single b (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
          (fun hh => absurd (Finset.mem_univ b) hh), Pi.single_eq_same, one_smul] at this
      rw [himg]
      rw [hval] at hne ⊢
      rcases k with _ | _ | _ | k
      · cases hm : μ (∑ b, ((0 : ℕ) + 1 : ℝ)⁻¹ • y b) <;> rw [hm] at hne <;>
          simp [Mark.orientValue] at hne ⊢
      · -- lines
        cases hm : μ (∑ b, (((1 : ℕ) : ℝ) + 1)⁻¹ • y b) with
        | line x s =>
          rw [hm] at hne
          simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Pi.sub_apply,
            show (Fin.succ 0 : Fin 2) = 1 from rfl] at hne ⊢
          fin_cases i
          · -- near a side lines stay at their level
            refine absurd ?_ hne
            obtain ⟨S, hS, hl⟩ := hμ.exists_lineLevels f
            refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
            by_contra hz
            have hσ1 : σ.1 = 1 := by
              rw [← (hy _ he).2.2.1]; exact congrArg (fun m => (Mark.stratum m).1) hm
            refine (hS.preimage (f := fun t : ℝ => (1 - t) * y 0 2 + t * y 1 2) ?_).not_infinite
              ((Icc_infinite zero_lt_one).mono fun t ht => ?_)
            · intro t _ t' _ htt
              simp only at htt
              by_contra hne'
              exact hz (mul_left_cancel₀ (sub_ne_zero.2 hne') (by linarith))
            · have hw : (![1 - t, t] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
                ⟨fun l => by fin_cases l <;> simp [ht.1, ht.2], by simp [Fin.sum_univ_two]⟩
              obtain ⟨hQ, hd, hdi⟩ := sector _ hw
              have := hl _ hQ hd hdi (by rw [(hy _ hw).2.2.1, hσ1])
              simpa [Fin.sum_univ_two, f, levelCoord] using this
          · have e2 : ∀ b, h (y b) 2 = y b 2 := hkeep'
            rw [e2, e2]
            exact mul_self_pos.2 hne
        | _ => rw [hm] at hne; simp [Mark.orientValue, List.ofFn_succ] at hne
      · -- surfaces
        cases hm : μ (∑ b, (((2 : ℕ) : ℝ) + 1)⁻¹ • y b) with
        | surface x =>
          rw [hm] at hne
          simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Pi.sub_apply] at hne ⊢
          have h1' : (Fin.succ 0 : Fin 3) = 1 := rfl
          have h2' : (Fin.succ 0 : Fin 2).succ = (2 : Fin 3) := rfl
          simp only [h1', h2'] at hne ⊢
          have key := fun β => mul_pos_of_monotone_coord (β := β) (hGm _) haff
          have hsum : ∀ (β : Fin 3 → ℝ) (F : Fin 3 → ℝ),
              ∑ a, β a * F a = β 0 * F 0 + β 1 * F 1 + β 2 * F 2 := fun β F => Fin.sum_univ_three _
          have hx2 := right_ne_zero_of_mul hne
          have hxx : (((x.2 : ℤ) : ℝ)) * ((x.2 : ℤ) : ℝ) = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
          fin_cases i
          · have e1 : ∀ b, h (y b) 1 = y b 1 := hkeep'
            have := key (![-(y 2 1 - y 0 1) + (y 1 1 - y 0 1), y 2 1 - y 0 1, -(y 1 1 - y 0 1)])
              (by simp [Fin.sum_univ_three])
              (by simp only [hsum]; simp; ring)
              (by simp only [hsum]; simp [j, f, levelCoord]; intro h'; exact hx2 (by linarith))
            simp only [hsum] at this
            simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, j, f, levelCoord,
              Fin.mk_zero, Fin.rev_zero, show (Fin.last 1).succ = (2 : Fin 3) from rfl]
              at this
            simp only [e1]
            nlinarith
          · have e2 : ∀ b, h (y b) 2 = y b 2 := hkeep'
            have := key (![(y 2 2 - y 0 2) - (y 1 2 - y 0 2), -(y 2 2 - y 0 2), y 1 2 - y 0 2])
              (by simp [Fin.sum_univ_three])
              (by simp only [hsum]; simp; ring)
              (by simp only [hsum]; simp [j, f, levelCoord]; intro h'; exact hx2 (by linarith))
            simp only [hsum] at this
            simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, j, f, levelCoord,
              Fin.mk_one, show (Fin.rev (1 : Fin 2)).succ = (1 : Fin 3) from rfl]
              at this
            simp only [e2]
            nlinarith
        | _ => rw [hm] at hne; simp [Mark.orientValue, List.ofFn_succ] at hne
      · cases hm : μ (∑ b, (((k + 3 : ℕ) : ℝ) + 1)⁻¹ • y b) with
        | bulk u =>
          refine absurd ?_ hσ
          rw [← (hy _ he).2.2.1]
          exact congrArg (fun m => (Mark.stratum m).1) hm
        | _ => rw [hm] at hne; simp [Mark.orientValue, List.ofFn_succ] at hne
  · obtain ⟨hp', hd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1 hp)
    refine (congrArg h (shellMap_one (δ := δ) hp').symm).trans ?_
    rw [hsh p hp' hd 1 (right_mem_Icc.2 zero_le_one), (hTp p hp' hd).2.1]
    refine shellMap_one fun j => ?_
    have := ((hT.mem p hp' hd 1 (right_mem_Icc.2 zero_le_one)).1 j).1
    rwa [(hTp p hp' hd).2.1] at this

variable {D : DefectData.{u} 3} {M N : DefectObj D} {W : Prebordism M N}
  {ν : (Fin 3 → ℝ) → Mark D.Label}

/-- A bordism pictured in a flat picture with its outgoing end turned by a symmetry of the
boundary is pictured with the end itself. -/
theorem Prebordism.IsPictured.of_symmetry {X : Set (Fin 3 → ℝ)}
    {ρ : M.complex.Space → Fin 3 → ℝ} {σ : N.complex.Space → Fin 3 → ℝ}
    {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ} (hW : W.IsPictured X ν ρ fun x => e (σ x))
    (hν : IsSphereDiagram δ ν) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) (hs : IsSphereSymmetry e e')
    (hkeep : ∀ p ∈ cubeFrontier (Fin 3), (ν (e p)).stratum = (ν p).stratum)
    (hXQ : ∀ q ∈ X, ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (hXs : ∀ q, (∀ j, q j ∈ Icc (0 : ℝ) 1) → cubeDepth q < δ → q ∈ X)
    (hvol : IsVolume X (markLabel ν) (markVolume ν fun _ => []))
    (hσ : ∀ x, σ x ∈ cubeFrontier (Fin 3))
    (hρ : ∀ x, (∀ j, ρ x j ∈ Icc (0 : ℝ) 1) ∧ δ ≤ cubeDepth (ρ x)) :
    W.IsPictured X ν ρ σ := by
  have into : ∀ p ∈ cubeFrontier (Fin 3),
      e' p ∈ cubeFrontier (Fin 3) ∧ e (e' p) = p ∧ e' (e p) = p := fun p hp => by
    obtain ⟨π, hπ⟩ := mem_iUnion.1 hp
    exact ⟨mem_iUnion.2 ⟨π, (hs.facetPair π).inv_mem π ⟨hπ, hπ⟩⟩,
      (hs.facetPair π).map_inv p hπ, (hs.facetPair π).inv_map p hπ⟩
  obtain ⟨h, hk, hX, hin, he⟩ := exists_endPush hν h0 h1 hs.symm
    (fun p hp => by
      have := hkeep _ (into p hp).1
      rw [(into p hp).2.1] at this
      exact this.symm) hXQ hXs hvol
  refine (hW.push hk hX hvol).congr_places (fun x => hin _ (hρ x).1 (hρ x).2) fun x => ?_
  obtain ⟨π, hπ⟩ := mem_iUnion.1 (hσ x)
  rw [he _ (mem_iUnion.2 ⟨π, (hs.facetPair π).map_mem π ⟨hπ, hπ⟩⟩), (into _ (hσ x)).2.2]

end DefectTQFT
