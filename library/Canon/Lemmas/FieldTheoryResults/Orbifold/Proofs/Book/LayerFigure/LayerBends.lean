/-
A system bent straight at the faces outside a core.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.DisjointMoves

/-!
# A system bent at its faces

Part of the tetrahedra of a system are its core; the others are smooth on their insides and kinked
at the centres of their faces.  When at each of these centres off the core a move with small
support removes the kink, one homeomorphism makes the system smooth at all of them, fixing the
boundary and a closed set that holds the core.  Off small neighbourhoods of the centres it is the
identity.

## Main results

* `FieldTheoryResults.Orbifold.faceMap_notMem_range`: a centre is off the other tetrahedra.
* `FieldTheoryResults.Orbifold.exists_bentSystem`: the homeomorphism.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.TetraSystem (faceMap faceDiffeo_mem_openStar eq_of_chart_eq_chart)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type} [TopologicalSpace M] {B : Set M} (T : TetraSystem M B)

/-- The centre of a face is off the tetrahedra other than the two at it. -/
theorem faceMap_notMem_range {a : Fin T.card × Fin 4} {t : Fin T.card} (ht : t ≠ a.1)
    (hm : ∀ b, T.mate a = some b → t ≠ b.1) : T.faceMap a 0 ∉ range (T.cell t) := by
  rintro ⟨y, hy⟩
  obtain ⟨p, hp⟩ : ∃ p, DualModel.bary p = y :=
    ⟨_, DualModel.bary_combination _ (stdSimplex.sum_eq_one y)⟩
  have hp' : DualModel.bary p ∈ stdSimplex ℝ (Fin 4) := hp ▸ y.2
  have h : T.chart a.1 (TetraSystem.faceDiffeo a.2 0) = T.chart t p := by
    rw [T.chart_of_mem hp']
    exact hy.symm.trans (congrArg (T.cell t) (Subtype.ext hp.symm))
  rcases T.eq_of_chart_eq_chart (faceDiffeo_mem_openStar a.2 (Metric.mem_ball_self (by norm_num))
    le_rfl) hp' h with ⟨e, -⟩ | ⟨j, j', hmate, hj, -, -⟩
  · exact ht e.symm
  · obtain ⟨rfl, -⟩ := TetraSystem.eq_of_bary_faceDiffeo_eq_zero
      (Metric.mem_ball_self (by norm_num)) hj
    exact hm _ hmate rfl

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **A system bent at its faces.**  The tetrahedra off `core` are smooth on their open insides;
`R` is closed and holds no centre of a face between two of them and of no free face.  Near each
such centre some move with small support, fixed on the boundary and smooth on the insides, makes
the sewn chart or the free face smooth in the sense `End`, with the property `Extra`.  One
homeomorphism, fixed on the boundary and near `R`, does this at every centre and keeps the
insides smooth; off given neighbourhoods of the centres it is the identity. -/
theorem exists_bentSystem (core : Set (Fin T.card))
    (hopen : ∀ t ∉ core, ∀ p ∈ DualModel.openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    {R : Set M} (hR : IsClosed R)
    (hRout : ∀ a, a.1 ∉ core → (∀ b, T.mate a = some b → b.1 ∉ core) → T.faceMap a 0 ∉ R)
    {U : Fin T.card × Fin 4 → Set M}
    (hU : ∀ a, U a ∈ 𝓝 (T.faceMap a 0))
    (End : Fin T.card × Fin 4 → (ℝ × ℝ × ℝ → M) → Prop)
    (hEnd : ∀ a f g, f =ᶠ[𝓝[{w | 0 ≤ w.2.2}] 0] g → End a g → End a f)
    (Extra : Fin T.card × Fin 4 → (M ≃ₜ M) → Prop)
    (hglued : ∀ a b, T.mate a = some b → a.1 ∉ core → b.1 ∉ core → T.outgoing a = true →
      ∀ V ∈ 𝓝 (T.sew a b 0), ∃ (Θ : M ≃ₜ M) (C : Set M)
        (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M))),
        IsCompact C ∧ C ⊆ V ∧ (∀ t y, y ∉ C ∨ y ∈ B → G (t, y) = y) ∧
        (∀ y, (y ∉ C ∨ ∃ t ∉ core, y ∈ T.chart t '' DualModel.openTetrahedron) →
          IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (Θ ∘ T.sew a b) 0 ∧ Extra a Θ)
    (hfree : ∀ a, T.mate a = none → a.1 ∉ core →
      ∀ V ∈ 𝓝 (T.faceMap a 0), ∃ (Θ : M ≃ₜ M) (C : Set M)
        (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M))),
        IsCompact C ∧ C ⊆ V ∧ (∀ t y, y ∉ C ∨ y ∈ B → G (t, y) = y) ∧
        (∀ y, (y ∉ C ∨ ∃ t ∉ core, y ∈ T.chart t '' DualModel.openTetrahedron) →
          IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
        End a (Θ ∘ T.faceMap a) ∧ Extra a Θ) :
    ∃ (k : M ≃ₜ M) (G : (ContinuousMap.id M).Homotopy (k : C(M, M))),
      (∀ t, ∀ y ∈ B, G (t, y) = y) ∧ (∀ᶠ y in 𝓝ˢ R, ∀ t, G (t, y) = y) ∧
      (∀ y ∈ B, k y = y) ∧ (∀ᶠ y in 𝓝ˢ R, k y = y) ∧
      (∀ t ∉ core, ∀ p ∈ DualModel.openTetrahedron,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ T.chart t) p) ∧
      (∀ a b, T.mate a = some b → a.1 ∉ core → b.1 ∉ core →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ T.sew a b) 0) ∧
      (∀ a, T.mate a = none → a.1 ∉ core → End a (k ∘ T.faceMap a)) ∧
      (∀ a, a.1 ∉ core → (∀ b, T.mate a = some b → b.1 ∉ core ∧ T.outgoing a = true) →
        ∃ Θ, Extra a Θ ∧ (∀ᶠ y in 𝓝 (T.faceMap a 0), k y = Θ y) ∧
          ∀ y, (∀ a', a'.1 ∉ core → (∀ b, T.mate a' = some b → b.1 ∉ core ∧ T.outgoing a' = true) →
            a' ≠ a → y ∉ U a') → k y = Θ y) ∧
      ∀ y, (∀ a, a.1 ∉ core → (∀ b, T.mate a = some b → b.1 ∉ core ∧ T.outgoing a = true) →
        y ∉ U a) → k y = y := by
  classical
  let ι := {a : Fin T.card × Fin 4 //
    a.1 ∉ core ∧ ∀ b, T.mate a = some b → b.1 ∉ core ∧ T.outgoing a = true}
  have hsew0 : ∀ a b, T.sew a b 0 = T.faceMap a 0 := fun a b => by
    rw [T.sew_of_le a b (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
    simp [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]
  have hp : Injective fun a : ι => T.faceMap a.1 0 := fun a a' h => by
    rcases T.eq_of_faceMap_eq (Metric.mem_ball_self (by norm_num)) le_rfl
      (Metric.mem_ball_self (by norm_num)) le_rfl h with ⟨e₁, e₂⟩ | ⟨hm, -, -⟩
    · have := congrArg (fun p => DualModel.bary p a'.1.2) e₂
      rw [TetraSystem.bary_faceDiffeo_self] at this
      exact Subtype.ext (Prod.ext e₁ (TetraSystem.eq_of_bary_faceDiffeo_eq_zero
        (Metric.mem_ball_self (by norm_num)) (this.trans (by simp))).1.symm)
    · have h₁ := (a.2.2 _ hm).2
      have h₂ := (a'.2.2 _ (T.mate_symm _ _ hm)).2
      have h₃ := T.outgoing_mate hm
      rw [h₁, h₂] at h₃
      exact absurd h₃ (by decide)
  let Move : ι → Set M → (M ≃ₜ M) → Prop := fun a C Θ =>
    (∀ y, (y ∉ C ∨ ∃ t ∉ core, y ∈ T.chart t '' DualModel.openTetrahedron) →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
    (∀ b, T.mate a.1 = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (Θ ∘ T.sew a.1 b) 0) ∧
    (T.mate a.1 = none → End a.1 (Θ ∘ T.faceMap a.1)) ∧ Extra a.1 Θ
  obtain ⟨Θ, C, W, k, G, hC, hCW, hW, hpW, hWU, -, hΘout, hmove, hk, hkout, hG⟩ :=
    exists_disjointMoves hp (B := B) (Move := Move)
      (U := fun a : ι => U a.1 ∩ Rᶜ)
      (fun a => inter_mem (hU a.1) (hR.isOpen_compl.mem_nhds
        (hRout a.1 a.2.1 fun b hb => (a.2.2 b hb).1)))
      (fun a V hV => by
        rcases hm : T.mate a.1 with _ | b
        · obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hfree a.1 hm a.2.1 V hV
          exact ⟨Θ, C, G, h₁, h₂, h₃, h₄, fun b hb => by simp [hm] at hb, fun _ => h₅, h₆⟩
        · obtain ⟨hb, ho⟩ := a.2.2 b hm
          obtain ⟨Θ, C, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
            hglued a.1 b hm a.2.1 hb ho V ((hsew0 a.1 b).symm ▸ hV)
          refine ⟨Θ, C, G, h₁, h₂, h₃, h₄, fun b' hb' => ?_, fun h => by simp [hm] at h, h₆⟩
          obtain rfl : b = b' := Option.some.inj (hm.symm.trans hb')
          exact h₅)
  -- near the set kept the homeomorphism is the identity
  have hout : ∀ {y}, y ∈ R → ∀ a : ι, y ∉ C a := fun hy a h => ((hWU a) (hCW a h)).2 hy
  have hkeep : ∀ᶠ y in 𝓝ˢ R, ∀ a : ι, y ∉ C a := by
    refine eventually_nhdsSet_iff_forall.2 fun y hy => eventually_all.2 fun a => ?_
    exact (hC a).isClosed.isOpen_compl.mem_nhds (hout hy a)
  have hfix : ∀ y ∈ B, k y = y := fun y hy => (G.apply_one y).symm.trans (hG 1 y (.inr hy))
  have hkW : ∀ a : ι, ∀ᶠ y in 𝓝 (T.faceMap a.1 0), k y = Θ a y := fun a =>
    mem_of_superset ((hW a).mem_nhds (hpW a)) (hk a)
  have hkey : ∀ a b, T.mate a = some b → a.1 ∉ core → b.1 ∉ core → T.outgoing a = true →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ T.sew a b) 0 := fun a b hab ha hb ho => by
    let i : ι := ⟨a, ha, fun b' hb' => by
      obtain rfl : b = b' := Option.some.inj (hab.symm.trans hb')
      exact ⟨hb, ho⟩⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hmove i).2.1 b hab) ?_
    have hc : ContinuousAt (T.sew a b) 0 :=
      (TetraSystem.continuousOn_sew hab).continuousAt (Metric.ball_mem_nhds 0 (by norm_num))
    filter_upwards [hc.tendsto.eventually ((hsew0 a b).symm ▸ hkW i)] with w hw
    exact hw.symm
  refine ⟨k, G, fun t y hy => hG t y (.inr hy),
    hkeep.mono fun y hy t => hG t y (.inl hy), hfix, hkeep.mono fun y hy => hkout y hy,
    fun t ht p hp => ?_, fun a b hab ha hb => ?_, fun a hm ha => ?_, fun a ha h => ?_,
    fun y hy => hkout y fun a h => hy a.1 a.2.1 a.2.2 (hWU a (hCW a h)).1⟩
  · -- the insides
    refine (hopen t ht p hp).comp _ _ ?_
    by_cases hin : ∃ a : ι, T.chart t p ∈ W a
    · obtain ⟨a, ha⟩ := hin
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hmove a).1 _ (.inr ⟨t, ht, p, hp, rfl⟩)) ?_
      filter_upwards [(hW a).mem_nhds ha] with y hy
      exact (hk a y hy).symm
    · push Not at hin
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 3) M ∞).isLocalDiffeomorph _) ?_
      have hev : ∀ᶠ y in 𝓝 (T.chart t p), ∀ a : ι, y ∉ C a := eventually_all.2 fun a =>
        ((hC a).isClosed.isOpen_compl).mem_nhds fun h => hin a (hCW a h)
      filter_upwards [hev] with y hy
      exact (hkout y hy).symm
  · rcases ho : T.outgoing a with _ | _
    · have hba := T.mate_symm a b hab
      have hflip : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, -z.2.2)) 0 :=
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ))).toDiffeomorph.isLocalDiffeomorph
            (0 : ℝ × ℝ × ℝ)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hflip.comp _ _ (by
          simpa [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using hkey b a hba hb ha
            (by simpa [ho] using T.outgoing_mate hab))) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)]
        with z hz
      simp only [comp_apply]
      rw [TetraSystem.sew_symm hab hz]
    · exact hkey a b hab ha hb ho
  · let i : ι := ⟨a, ha, fun b hb => by simp [hm] at hb⟩
    refine hEnd a _ _ ?_ ((hmove i).2.2.1 hm)
    have hc : ContinuousWithinAt (T.faceMap a) {w | 0 ≤ w.2.2} 0 := by
      have h := T.continuousOn_faceMap a 0 ⟨Metric.mem_ball_self (by norm_num), le_refl (0 : ℝ)⟩
      rwa [inter_comm, continuousWithinAt_inter (Metric.ball_mem_nhds 0 (by norm_num))] at h
    filter_upwards [hc.tendsto.eventually (hkW i)] with w hw
    exact hw
  · refine ⟨Θ ⟨a, ha, h⟩, (hmove ⟨a, ha, h⟩).2.2.2, hkW ⟨a, ha, h⟩, fun y hy => ?_⟩
    by_cases hyW : y ∈ W ⟨a, ha, h⟩
    · exact hk _ y hyW
    rw [hΘout _ y fun hC => hyW (hCW _ hC)]
    refine hkout y fun i hC => ?_
    rcases eq_or_ne i ⟨a, ha, h⟩ with rfl | hi
    · exact hyW (hCW _ hC)
    · exact hy i.1 i.2.1 i.2.2 (fun e => hi (Subtype.ext e)) (hWU i (hCW i hC)).1

end FieldTheoryResults.Orbifold
