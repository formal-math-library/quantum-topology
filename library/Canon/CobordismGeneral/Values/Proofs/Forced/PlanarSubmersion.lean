import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarModel
import Canon.CobordismGeneral.Values.Proofs.Forced.BirthSubmersion

/-!
# Planar members away from their axis

A planar model is critical for the times from the second of the plane on only where it lies in the
plane of times and the function is critical along the first.  Where the values of the function
there leave the span, the members surject onto these times, and so are idle as edges.

## Main results

* `CobordismGeneral.Values.surjectsOntoTimesFrom_of_plane_missed`
-/

open CategoryTheory Set Matrix Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

variable {j c m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 3) → ℕ}
  {D : MovingGrid P k} {q : Coord 2 × P → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- Away from that curve some vector moves the second time of the plane and the last one
independently. -/
theorem exists_profileDeriv_eq_from_planeTime (hq : IsSmoothAlongFibres q univ)
    {x : Coord (j + 3) × P}
    (hx : profileTimes (timedRows B) (planeProfile q) (modelForm B c) x ∈ D.span x.2)
    (hmiss : ∀ z ∈ planeSpan D x.2, fibreDeriv q (z, x.2) (Pi.single 0 1) = 0 →
      q (z, x.2) ∉ lastSpan D x.2) (w : Coord (j + 3)) :
    ∃ v, ∀ r', (planeDir j 1).castSucc ≤ r' →
      profileDeriv (timedRows B) (planeProfile q) (modelForm B c) x v r' = w r' := by
  have hdir : ∀ i : Fin (j + 2), (planeDir j 1).castSucc ≤ i.castSucc → i = planeDir j 1 :=
    fun i hi ↦ le_antisymm (Fin.le_def.2 (by simp; omega)) (Fin.castSucc_le_castSucc_iff.1 hi)
  have hrow : ∀ v, timedRows B x.2 v (planeDir j 1) = (B x.2).1 (Fin.natAdd c 1) ⬝ᵥ v := fun v ↦
    plane_timedRow (B x.2).1 v 1
  obtain ⟨v, hv0, hv⟩ : ∃ v, plane j (timedRows B x.2 v) 1 = 0 ∧
      profileDeriv (timedRows B) (planeProfile q) (modelForm B c) x v (Fin.last (j + 2)) ≠ 0 := by
    by_contra hne
    push Not at hne
    simp only [profileDeriv_planeProfile_last hq] at hne
    have hproj : frameProjection (B x.2).1 x.1 = x.1 := by
      have hrows : framingRows (B x.2).1 (x.1 - frameProjection (B x.2).1 x.1) = 0 := by
        rw [framingRows, mulVec_sub]
        exact sub_eq_zero.2 (framingRows_frameProjection (B x.2).2 x.1).symm
      have hpl : plane j (timedRows B x.2 (x.1 - frameProjection (B x.2).1 x.1)) = 0 :=
        funext fun s ↦ (plane_timedRow _ _ s).trans (congrFun hrows _)
      have h' := hne _ (congrFun hpl 1)
      rw [hpl, map_zero, zero_add, modelBilin_of_rows _ hrows, mul_eq_zero] at h'
      exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h'.resolve_left two_ne_zero))).symm
    have hlow : ∀ l : Fin (c + 2), (l : ℕ) < c → (B x.2).1 l ⬝ᵥ x.1 = 0 := fun l hl ↦ by
      obtain ⟨v, hv, hv'⟩ := exists_framingRows_eq (B x.2).2 (Pi.single l 1)
      have hpl : plane j (timedRows B x.2 v) = 0 := funext fun s ↦ by
        rw [timedRows_apply, plane_timedRow, ← framingRows_apply, hv']
        simp [Fin.ext_iff, show c + (s : ℕ) ≠ l by omega]
      have h' := hne v (congrFun hpl 1)
      rw [hpl, map_zero, zero_add, modelBilin_of_single _ hv hv', if_pos hl] at h'
      simpa using h'
    have hd : fibreDeriv q (plane j (timedRows B x.2 x.1), x.2) (Pi.single 0 1) = 0 := by
      obtain ⟨v, hv, hv'⟩ := exists_framingRows_eq (B x.2).2 (Pi.single (Fin.natAdd c 0) 1)
      have hpl : plane j (timedRows B x.2 v) = Pi.single 0 1 := funext fun t ↦ by
        rw [timedRows_apply, plane_timedRow, ← framingRows_apply, hv']
        simp only [Pi.single_apply, Fin.natAdd_inj]
      have h' := hne v ((congrFun hpl 1).trans (Pi.single_eq_of_ne (by decide) 1))
      rw [hpl, modelBilin_of_single _ hv hv', if_neg (by simp)] at h'
      simpa using h'
    refine hmiss _ (fun s ↦ ?_) hd ?_
    · have h := hx (planeDir j s).castSucc
      rwa [profileTimes_castSucc] at h
    · have h := hx (Fin.last (j + 2))
      rw [profileTimes_last, modelForm_apply, modelBilin_apply, hproj, sub_self,
        zero_dotProduct, zero_sub, Finset.sum_eq_zero fun l _ ↦ ?_, neg_zero, add_zero] at h
      · exact h
      split_ifs with hl
      · rw [hlow l hl, zero_mul]
      · rfl
  refine exists_profileDeriv_eq (fun w' ↦ ?_) (fun i hi ↦ ?_) hv w
  · obtain ⟨v', -, hv'⟩ := exists_framingRows_eq (B x.2).2 fun _ ↦ w' (planeDir j 1)
    refine ⟨v', fun i hi ↦ ?_⟩
    obtain rfl := hdir i hi
    rw [hrow, ← framingRows_apply, hv']
  · obtain rfl := hdir i hi
    exact hv0

variable [T2Space P] {o : Option (Fin m)} {F : Coord (j + 3) × P → Fin (j + 3) → Coord (j + 3)}
  {tag : Coord (j + 3) × P → Fin (j + 3) → Coord (j + 3)}

/-- **Away from that curve a planar member has no turns of the second time of the plane.** -/
theorem surjectsOntoTimesFrom_of_plane_missed
    (hm : IsProfileModel D (timedRows B) (planeProfile q) (modelForm B c) F o)
    (hq : IsSmoothAlongFibres q univ)
    (ha : ContinuousOn tag
      {x | profileTimes (timedRows B) (planeProfile q) (modelForm B c) x ∈ D.span x.2})
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (hmiss : o.isSome → ∀ s, ∀ z ∈ planeSpan D (g s),
      fibreDeriv q (z, g s) (Pi.single 0 1) = 0 → q (z, g s) ∉ lastSpan D (g s))
    (p : Point (j + 3) a.len) (hp : p ∈ (hm.family ha g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (hm.family ha g).family.total p)
      (planeDir j 1).castSucc :=
  surjectsOntoTimesFrom_of_profileDeriv hm (isSmoothAlongFibres_planeProfile hq) ha g
    (fun ho u s hu ↦ exists_profileDeriv_eq_from_planeTime hq (x := (u, g s)) hu (hmiss ho s))
    p hp

end CobordismGeneral.Values

end
