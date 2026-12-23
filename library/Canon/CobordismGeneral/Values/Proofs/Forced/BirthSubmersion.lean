import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap

/-!
# Members of models of births away from their axis

Where the times of a profile model have surjective differentials from a direction on, the members
surject onto these times.  So where the axis of a model of a birth, as a graph over the time before
the last, misses the box, the times from that time on are submersive at every point of the members:
they have no turns there, and so are idle as edges.

## Main results

* `CobordismGeneral.Values.surjectsOntoTimesFrom_of_profileDeriv`
* `CobordismGeneral.Values.surjectsOntoTimesFrom_of_axis_missed`
-/

open CategoryTheory Set Matrix Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

/-- **Members surject onto the times from a direction on** where the differentials of the times of
the model do. -/
theorem surjectsOntoTimesFrom_of_profileDeriv {d m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
    {k : Fin (d + 1) → ℕ} {D : MovingGrid P k} {L : Rows P d} {μ : (Fin d → ℝ) × P → ℝ}
    {B : Forms P d} {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}
    {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
    (hm : IsProfileModel D L μ B F o) (hμ : IsSmoothAlongFibres μ univ)
    (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2})
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) {r : Fin (d + 1)}
    (h : o.isSome → ∀ u s, profileTimes L μ B (u, g s) ∈ D.span (g s) → ∀ w : Coord (d + 1),
      ∃ v, ∀ r', r ≤ r' → profileDeriv L μ B (u, g s) v r' = w r')
    (p : Point (d + 1) a.len) (hp : p ∈ (hm.family ha g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (hm.family ha g).family.total p) r := by
  obtain ⟨i, -, -, -⟩ := (hm.isPlaced.mem_total_family_iff g p).1 hp
  have hsome : o.isSome := by
    cases o
    · exact i.elim0
    · rfl
  have hP := Sites.isPatchOf_labelled hm.isPlaced (tag := fun _ ↦ tag) (fun _ ↦ ha) g i
    fun i' ↦ (Sites.subsingleton_toList o).elim i' i
  obtain ⟨q, hq, rfl⟩ : p ∈ _ '' _ := hP.image_eq.ge ⟨trivial, hp⟩
  intro w
  obtain ⟨v, hv⟩ := h hsome q.1 q.2 hq w
  have hφ := hasFDerivAt_profileParam (L := L) (μ := μ) (B := B) hμ (q.1, g q.2)
  refine ⟨_, (hP.verticalTangent_eq hq).symm ▸
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v), fun r' hr ↦ ?_⟩
  refine Eq.trans ?_ (hv r' hr)
  exact congrArg (fun L : Coord (d + 1) →L[ℝ] (Fin (d + 1 + 1) → ℝ) × Coord (d + 1) ↦ (L v).2 r')
    hφ.fderiv

variable {j kk m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (j + 2) → ℕ}
  {D : MovingGrid P k} {μ : ℝ × P → ℝ} {o : Option (Fin m)} {B : C(P, FramingSpace kk (j + 2))}
  {F : Coord (j + 2) × P → Fin (j + 2) → Coord (j + 2)}
  {tag : Coord (j + 2) × P → Fin (j + 2) → Coord (j + 2)}

omit [T2Space P] in
/-- Away from the axis some vector moves the time before the last and the last one
independently. -/
theorem exists_profileDeriv_eq_from_axisTime (hμ : IsSmoothAlongFibres μ univ) (h1 : 1 ≤ kk)
    {q : Coord (j + 2) × P}
    (hq : profileTimes (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) q ∈ D.span q.2)
    (hmiss : ∀ X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 q.2)
        (D.hi (Fin.last j).castSucc (Fin.last _) q.2) →
      μ (X, q.2) ∉ Ioo (D.lo (Fin.last (j + 1)) 0 q.2)
        (D.hi (Fin.last (j + 1)) (Fin.last _) q.2))
    (w : Coord (j + 2)) :
    ∃ v, ∀ r', (Fin.last j).castSucc ≤ r' →
      profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) q v r' = w r' := by
  let z : Fin kk := ⟨kk - 1, by omega⟩
  have hz : ∀ u : Coord (j + 2), timedRow (B q.2).1 u (Fin.last j) = (B q.2).1 z ⬝ᵥ u := fun u ↦
    timedRow_apply_row (B q.2).1 u (by simp [z]; omega)
  have hlast : ∀ i : Fin (j + 1), (Fin.last j).castSucc ≤ i.castSucc → i = Fin.last j :=
    fun i hi ↦ le_antisymm (Fin.le_last i) (Fin.castSucc_le_castSucc_iff.1 hi)
  rcases exists_moving_vector hμ B h1 q z with ⟨v, hv0, hv⟩ | ⟨hw, hl⟩
  · refine exists_profileDeriv_eq (fun w' ↦ ?_) (fun i hi ↦ ?_) hv w
    · obtain ⟨v', -, hv'⟩ := exists_framing_values (B q.2) fun _ : Fin kk ↦ w' (Fin.last j)
      refine ⟨v', fun i hi ↦ ?_⟩
      obtain rfl := hlast i hi
      rw [timedRows_apply, hz, hv']
    · obtain rfl := hlast i hi
      rw [timedRows_apply, hz]
      exact hv0 z le_rfl
  · exfalso
    have hX := hq (Fin.last j).castSucc
    rw [profileTimes_castSucc, timedRows_apply, hz] at hX
    refine hmiss _ hX ?_
    have hT := hq (Fin.last (j + 1))
    rw [profileTimes_last_of_fixed B h1 hw, Finset.sum_eq_zero, sub_zero] at hT
    · exact hT
    intro a _
    split_ifs with ha
    · rw [hl a ha ha, zero_pow two_ne_zero]
    · rfl

/-- **Away from the axis a model of a birth has no turns of the time before the last.** -/
theorem surjectsOntoTimesFrom_of_axis_missed
    (hm : IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) F o)
    (hμ : IsSmoothAlongFibres μ univ) (h1 : 1 ≤ kk)
    (ha : ContinuousOn tag
      {q | profileTimes (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) q ∈ D.span q.2})
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (hmiss : o.isSome → ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∉ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)))
    (p : Point (j + 2) a.len) (hp : p ∈ (hm.family ha g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (hm.family ha g).family.total p)
      (Fin.last j).castSucc :=
  surjectsOntoTimesFrom_of_profileDeriv hm (isSmoothAlongFibres_foldProfile hμ) ha g
    (fun ho u s hu ↦ exists_profileDeriv_eq_from_axisTime hμ h1 (q := (u, g s)) hu (hmiss ho s))
    p hp

end CobordismGeneral.Values

end
