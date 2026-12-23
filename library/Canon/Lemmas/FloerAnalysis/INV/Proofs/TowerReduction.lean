/-
An admissible diagram with several basepoints is joined to a free tower over a diagram with one.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint
import Canon.Lemmas.FloerAnalysis.INV.SlidFamilies
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartTwo
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SeparatingSlides
import Canon.Lemmas.FloerAnalysis.INV.SpherePair
import Canon.Lemmas.FloerAnalysis.INV.SubDiagram

/-!
# Reduction to free towers

In genus `g > 0` the slides to small circles round the basepoints leave `g` circles of each
family with connected complement, which make a singly pointed diagram of the same manifold; the
diagram is joined to a free tower over it if that is admissible.  On the sphere the base of the
tower is one pair of small circles round one basepoint, with one more basepoint.

## Main results

* `FloerAnalysis.INV.exists_freeTower`, `FloerAnalysis.INV.exists_freeTower_genus_zero`.
* `FloerAnalysis.INV.towerReduction`, `FloerAnalysis.INV.towerReductionGenusZero`: the
  reductions as the count of several basepoints uses them.
-/

open Set Function Metric Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- One side of the reduction: slides, then isotopies into given discs round the basepoints, end
in `g` of the old circles and circles of radius one about points `c` in these discs. -/
theorem exists_side {D : PointedDiagram} {m : ℕ} (hk : D.k = m + 1)
    {a : Fin D.d → Circle → D.Surface} (ha : IsPointedFamily D.w a)
    {U : Fin D.k → Set D.Surface} (hUo : ∀ l, IsOpen (U l) ∧ D.w l ∈ U l)
    (hUd : Pairwise fun i j => Disjoint (U i) (U j)) (hUw : ∀ l l', D.w l' ∈ U l → l' = l)
    (hUa : ∀ l i, Disjoint (range (a i)) (U l)) {ψ : Fin D.k → ℂ → D.Surface}
    {O : Fin D.k → Set ℂ}
    (hψ : ∀ l, BP.IsDisc (ψ l) (O l) ∧ closedBall (0 : ℂ) 2 ⊆ O l ∧ ψ l 0 = D.w l ∧
      ψ l '' closedBall 0 2 ⊆ U l) {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ (sel : Fin D.genus → Fin D.d) (a' a'' : Fin D.d → Circle → D.Surface), Injective sel ∧
      IsPreconnected (⋃ i, range (a (sel i)))ᶜ ∧
      Relation.ReflTransGen (IsFamilyStep D.w) a a' ∧
      IsSmoothCircleIsotopy (range D.w) a' a'' ∧
      range (range ∘ a'') = (range fun i => range (a (sel i))) ∪
        range fun j : Fin m => range (BP.discCircle (ψ (Fin.cast hk.symm j.succ)) c) := by
  set σ : Fin (m + 1) ≃ Fin D.k := finCongr hk.symm with hσ
  have hd : D.d = D.genus + m := by
    have := D.d_add_one
    omega
  obtain ⟨a', e, hsteps, hkeep, hpre, hχ⟩ := exists_slides_to_small_circles
    D.isOfType hd (w := D.w ∘ σ) (D.w_injective.comp σ.injective) (ha.comp_equiv σ)
    (U := U ∘ σ) fun i => (hUo (σ i)).1.mem_nhds (hUo (σ i)).2
  have hst := steps_of_equiv σ hsteps
  have hf : Injective fun j : Fin m => σ j.succ := σ.injective.comp (Fin.succ_injective m)
  obtain ⟨a'', hiso, hr⟩ := exists_isotopy_to_discs (f := fun j : Fin m => σ j.succ)
    (a := a) (ha.of_steps hst) hkeep (U := fun j => U (σ j.succ))
    (fun i j hij => hUd (hf.ne hij)) (fun j l => hUw (σ j.succ) l)
    (fun i j => hUa _ _) (ψ := fun j => ψ (σ j.succ)) (O := fun j => O (σ j.succ))
    (fun j => hψ _) hχ hc
  exact ⟨fun i => e (.inl i), a', a'', e.injective.comp Sum.inl_injective, hpre, hst, hiso, hr⟩

/-- **Reduction to a tower over a singly pointed diagram.** -/
theorem exists_freeTower.{u} (D : PointedDiagram) (hD : D.IsAdmissible) (hg : 0 < D.genus) :
    ∃ D₁ : PointedDiagram, D₁.k = 1 ∧ D₁.genus = D.genus ∧
      (∀ {M : Type u} [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M), D.IsDiagramOf o → D₁.IsDiagramOf o) ∧
      (D₁.IsAdmissible →
        ∃ F, IsFreeTower D₁ F ∧ F.k = D.k ∧ D.AreJoinedByAdmissibleMoves ∅ F ∅) := by
  have hpos := DomainDetermines.one_le_k D
  obtain ⟨m, hm⟩ : ∃ m, D.k = m + 1 := ⟨D.k - 1, by omega⟩
  obtain ⟨U, ψ, O, hUo, hUd, hUw, hUc, hψ⟩ := exists_separated_discs D
  obtain ⟨eA, a', a'', hA, hAc, ha, ha'', hal⟩ := exists_side hm (isPointedFamily_lower D) hUo hUd
    hUw (fun l i => (hUc l i).1) hψ (c := -(1 / 2)) (by norm_num)
  obtain ⟨eB, b', b'', hB, hBc, hb, hb'', hbu⟩ := exists_side hm (isPointedFamily_upper D) hUo hUd
    hUw (fun l i => (hUc l i).2) hψ (c := 1 / 2) (by norm_num)
  set m₀ : Fin D.k := Fin.cast hm.symm 0
  have hsel : IsSelection D eA eB := ⟨hg, hA, hB, hAc, hBc⟩
  refine ⟨subDiagram hsel m₀, rfl, rfl, fun o h => isDiagramOf_subDiagram hsel m₀ h, fun hE => ?_⟩
  set f : Fin m → Fin D.k := fun j => Fin.cast hm.symm j.succ with hf
  have hf0 : ∀ j, f j ≠ m₀ := fun j h => Fin.succ_ne_zero j (Fin.cast_injective _ h)
  refine exists_tower_joined hD (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) hE (W := {D.w m₀})
    (L := range fun i => range (D.lower (eA i))) (U := range fun i => range (D.upper (eB i)))
    (by simp) ?_ ?_ (ψ := fun j => ψ (f j)) (O := fun j => O (f j)) Finset.univ
    (fun j _ => ⟨(hψ _).1, (hψ _).2.1⟩)
    (fun i _ j _ hij => (hUd ((Fin.cast_injective _).ne
      ((Fin.succ_injective m).ne hij))).mono (hψ _).2.2.2 (hψ _).2.2.2)
    (fun j _ => ?_) ?_ ha hb ha'' hb'' ?_ ?_
  · simp only [Diffeomorph.coe_refl, image_id', image_id]
    rfl
  · simp only [Diffeomorph.coe_refl, image_id', image_id]
    rfl
  · refine (disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩).mono_left (hψ _).2.2.2
    · rw [disjoint_singleton_right]
      exact fun h => hf0 j (hUw _ _ h).symm
    · rw [sUnion_range, disjoint_iUnion_right]
      exact fun i => (hUc _ _).1.symm
    · rw [sUnion_range, disjoint_iUnion_right]
      exact fun i => (hUc _ _).2.symm
  · ext x
    simp only [Finset.coe_univ, image_univ, singleton_union, mem_insert_iff, mem_range]
    constructor
    · rintro ⟨l, rfl⟩
      rcases Fin.eq_zero_or_eq_succ (Fin.cast hm l) with h | ⟨j, h⟩
      · exact Or.inl (congrArg D.w (Fin.cast_injective hm (by simpa [m₀] using h)))
      · exact Or.inr ⟨j, by rw [(hψ _).2.2.1, hf]; simp [← h]⟩
    · rintro (rfl | ⟨j, rfl⟩)
      exacts [⟨m₀, rfl⟩, ⟨f j, (hψ _).2.2.1.symm⟩]
  · rw [Finset.coe_univ, image_univ, hal]
  · rw [Finset.coe_univ, image_univ, hbu]

/-- **Reduction to a tower over a sphere pair.** -/
theorem exists_freeTower_genus_zero (D : PointedDiagram)
    (hD : D.IsAdmissible) (hg : D.genus = 0) :
    ∃ D₁ : PointedDiagram, IsSpherePair D₁ ∧ (D₁.IsAdmissible →
      ∃ F, IsFreeTower D₁ F ∧ F.k = D.k ∧ D.AreJoinedByAdmissibleMoves ∅ F ∅) := by
  obtain ⟨m, hm⟩ : ∃ m, D.k = m + 2 := ⟨D.k - 2, by
    have := D.d_add_one
    have := D.d_pos
    omega⟩
  obtain ⟨U, ψ, O, hUo, hUd, hUw, hUc, hψ⟩ := exists_separated_discs D
  obtain ⟨eA, a', a'', -, -, ha, ha'', hal⟩ := exists_side hm (isPointedFamily_lower D) hUo hUd
    hUw (fun l i => (hUc l i).1) hψ (c := -(1 / 2)) (by norm_num)
  obtain ⟨eB, b', b'', -, -, hb, hb'', hbu⟩ := exists_side hm (isPointedFamily_upper D) hUo hUd
    hUw (fun l i => (hUc l i).2) hψ (c := 1 / 2) (by norm_num)
  have : IsEmpty (Fin D.genus) := by rw [hg]; infer_instance
  rw [range_eq_empty (fun i => range (D.lower (eA i))), empty_union] at hal
  rw [range_eq_empty (fun i => range (D.upper (eB i))), empty_union] at hbu
  set f : Fin (m + 1) → Fin D.k := fun j => Fin.cast hm.symm j.succ with hf
  set m₀ : Fin D.k := Fin.cast hm.symm 0
  have hfi : Injective f := (Fin.cast_injective _).comp (Fin.succ_injective _)
  have hne : f 0 ≠ m₀ := fun h => Fin.succ_ne_zero 0 (Fin.cast_injective _ h)
  obtain ⟨hψd, hψO, hψ0, hψU⟩ := hψ (f 0)
  have hq : D.w m₀ ∉ ψ (f 0) '' closedBall 0 2 := fun h => hne (hUw _ _ (hψU h)).symm
  have hin : ∀ {c : ℂ}, ‖c‖ = 1 / 2 → ψ (f 0) 0 ∉ range (BP.discCircle (ψ (f 0)) c) ∧
      D.w m₀ ∉ range (BP.discCircle (ψ (f 0)) c) := fun {c} hc => by
    rw [BP.range_discCircle]
    refine ⟨?_, fun h => hq (image_mono (BP.ball_half_subset hc).2.1 h)⟩
    rintro ⟨z, hz, he⟩
    obtain rfl := hψd.injOn (hψO ((BP.ball_half_subset hc).2.1 hz))
      (hψO (mem_closedBall_self zero_le_two)) he
    rw [mem_sphere, dist_comm, dist_zero_right, hc] at hz
    norm_num at hz
  have hcomp : ∀ {c : ℂ}, ‖c‖ = 1 / 2 →
      ∀ p ∉ ⋃ _ : Fin 1, range (BP.discCircle (ψ (f 0)) c),
        ∃! l, (Fin.cons (ψ (f 0) 0) ![D.w m₀] : Fin 2 → D.Surface) l ∈
          connectedComponentIn (⋃ _ : Fin 1, range (BP.discCircle (ψ (f 0)) c))ᶜ p := fun {c} hc => by
    obtain ⟨hb, -, hcb⟩ := BP.ball_half_subset hc
    rw [iUnion_const]
    simpa using BP.existsUnique_mem_component_disc hψd (by norm_num : (1 : ℝ) < 7 / 5)
      (hb.trans hψO) (disjoint_empty _) (w := ![D.w m₀])
      (fun l h => hq (image_mono hcb (by simpa [Fin.fin_one_eq_zero l] using h)))
      ⟨0, by rw [mem_ball, dist_comm, dist_zero_right, hc]; norm_num, rfl⟩
      (fun q _ => ⟨0, by simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ],
        fun l _ => Subsingleton.elim _ _⟩)
  let D₁ : PointedDiagram :=
    { genus := D.genus
      k := 2
      d := 1
      d_add_one := by rw [hg]
      d_pos := one_pos
      Surface := D.Surface
      isOfType := D.isOfType
      lower := fun _ => BP.discCircle (ψ (f 0)) (-(1 / 2))
      upper := fun _ => BP.discCircle (ψ (f 0)) (1 / 2)
      w := Fin.cons (ψ (f 0) 0) ![D.w m₀]
      lower_isSmoothEmbedding := fun _ => hψd.isSmoothEmbedding_discCircle
        ((BP.ball_half_subset (by simp)).2.1.trans hψO)
      upper_isSmoothEmbedding := fun _ => hψd.isSmoothEmbedding_discCircle
        ((BP.ball_half_subset (by simp)).2.1.trans hψO)
      lower_disjoint := Subsingleton.pairwise
      upper_disjoint := Subsingleton.pairwise
      transverse := fun _ _ s t h => hψd.transverse_discCircle
        ((BP.ball_half_subset (by simp)).2.1.trans hψO)
        ((BP.ball_half_subset (by simp)).2.1.trans hψO) (by norm_num) h
      w_injective := by
        refine Fin.cons_injective_iff.2 ⟨?_, injective_of_subsingleton _⟩
        rintro ⟨l, hl⟩
        rw [Fin.fin_one_eq_zero l, Matrix.cons_val_zero, hψ0] at hl
        exact hne (D.w_injective hl).symm
      w_notMem := fun l => by
        rw [iUnion_const, iUnion_const]
        fin_cases l
        · exact fun h => h.elim (hin (by simp)).1 (hin (by simp)).1
        · exact fun h => h.elim (hin (by simp)).2 (hin (by simp)).2
      lower_component := hcomp (by simp)
      upper_component := hcomp (by simp) }
  have hw1 : range D₁.w = {ψ (f 0) 0, D.w m₀} := by
    simp [D₁, Matrix.range_cons, Matrix.range_empty, pair_comm]
  refine ⟨D₁, ⟨hg, rfl, ψ (f 0), O (f 0), D.w m₀, hψd, hψO, fun _ => rfl, fun _ => rfl, hw1, hq⟩,
    fun hE => ?_⟩
  refine exists_tower_joined hD (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) hE
    (W := {D.w m₀, ψ (f 0) 0}) (L := {range (BP.discCircle (ψ (f 0)) (-(1 / 2)))})
    (U := {range (BP.discCircle (ψ (f 0)) (1 / 2))}) ?_ ?_ ?_
    (ψ := fun j => ψ (f j)) (O := fun j => O (f j)) (Finset.univ.erase 0)
    (fun j _ => ⟨(hψ _).1, (hψ _).2.1⟩)
    (fun i _ j _ hij => (hUd (hfi.ne hij)).mono (hψ _).2.2.2 (hψ _).2.2.2)
    (fun j hj => ?_) ?_ ha hb ha'' hb'' ?_ ?_
  · rw [Diffeomorph.coe_refl, image_id, hw1, pair_comm]
  · simp only [Diffeomorph.coe_refl, image_id', image_id]
    exact range_eq_singleton_iff.2 fun _ => rfl
  · simp only [Diffeomorph.coe_refl, image_id', image_id]
    exact range_eq_singleton_iff.2 fun _ => rfl
  · have hj0 : f j ≠ f 0 := hfi.ne (Finset.ne_of_mem_erase hj)
    have hdis : Disjoint (ψ (f j) '' closedBall 0 2) (ψ (f 0) '' closedBall 0 2) :=
      (hUd hj0).mono (hψ _).2.2.2 hψU
    simp only [sUnion_singleton, BP.range_discCircle]
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      rcases hx' with rfl | rfl
      · exact Fin.succ_ne_zero j (Fin.cast_injective _ (hUw _ _ ((hψ _).2.2.2 hx)).symm)
      · exact disjoint_left.1 hdis hx (mem_image_of_mem _ (mem_closedBall_self zero_le_two))
    · exact hdis.mono_right (image_mono (BP.ball_half_subset (by simp)).2.1)
    · exact hdis.mono_right (image_mono (BP.ball_half_subset (by simp)).2.1)
  · rw [insert_union, singleton_union, ← image_insert_eq (f := fun j => ψ (f j) 0),
      ← Finset.coe_insert, Finset.insert_erase (Finset.mem_univ _), Finset.coe_univ, image_univ]
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      rcases Fin.eq_zero_or_eq_succ (Fin.cast hm l) with h | ⟨j, h⟩
      · exact Or.inl (congrArg D.w (Fin.cast_injective hm (by simpa [m₀] using h)))
      · exact Or.inr ⟨j, by show ψ (f j) 0 = D.w l; rw [(hψ _).2.2.1, hf]; simp [← h]⟩
    · rintro (rfl | ⟨j, rfl⟩)
      exacts [⟨m₀, rfl⟩, ⟨f j, (hψ _).2.2.1.symm⟩]
  · rw [singleton_union, ← image_insert_eq (f := fun j =>
      range (BP.discCircle (ψ (f j)) (-(1 / 2)))), ← Finset.coe_insert,
      Finset.insert_erase (Finset.mem_univ _), Finset.coe_univ, image_univ, hal]
  · rw [singleton_union, ← image_insert_eq (f := fun j =>
      range (BP.discCircle (ψ (f j)) (1 / 2))), ← Finset.coe_insert,
      Finset.insert_erase (Finset.mem_univ _), Finset.coe_univ, image_univ, hbu]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Joined diagrams are equivalent for all data. -/
theorem areEquivalentForAllData_of_joined (I : BP.MoveInputs) {D F : PointedDiagram}
    (h : D.AreJoinedByAdmissibleMoves ∅ F ∅) : BP.AreEquivalentForAllData ⟨D, ∅⟩ ⟨F, ∅⟩ :=
  (BP.areEquivalentForAllData_of_joined I (isFiltered_empty h.1)
    (reflTransGen_filteredStep ⟨D, ∅⟩ rfl h.2).2).2

/-- **The reduction in positive genus.** -/
theorem towerReduction (I : BP.MoveInputs)
    (o : Manifold.Orientation (𝓡 3) M) : TowerReduction o := fun D hD hg hDo => by
  obtain ⟨D₁, h1, -, ho, h⟩ := exists_freeTower D hD hg
  refine ⟨D₁, h1, ho o hDo, fun hE => ?_⟩
  obtain ⟨F, hF, hk, hj⟩ := h hE
  exact ⟨F, hF, hk, areEquivalentForAllData_of_joined I hj⟩

/-- **The reduction in genus zero.** -/
theorem towerReductionGenusZero (I : BP.MoveInputs)
    (hbase : ∀ D₁ : PointedDiagram, IsSpherePair D₁ → D₁.IsAdmissible ∧
      Manifold3.IsNiceDiagram univ D₁.lower D₁.upper (range D₁.w) ∧
      ∀ B : AnalyticData D₁, B.HoldsForGenericPath fun J => Nonempty
        (hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J ≃ₗ[ZMod 2]
          ((Fin 1 → Bool) → ZMod 2))) : TowerReductionGenusZero := fun D hD hg => by
  obtain ⟨D₁, hS, h⟩ := exists_freeTower_genus_zero D hD hg
  obtain ⟨hA, hn, hB⟩ := hbase D₁ hS
  obtain ⟨F, hF, hk, hj⟩ := h hA
  exact ⟨D₁, F, hS.k_eq, hA, hn, hB, hF, hk, areEquivalentForAllData_of_joined I hj⟩

end FloerAnalysis.INV

end
