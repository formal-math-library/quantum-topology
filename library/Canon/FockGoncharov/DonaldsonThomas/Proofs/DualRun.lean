import Canon.FockGoncharov.DonaldsonThomas.Proofs.GroupAction
import Canon.Lemmas.FockGoncharov.GaugeSystem
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.DualCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.TriangleMonomials
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Face
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Surface

/-!
# The involution by a run of mutations

The run of the involution of a triangle, made in every face, carries the coordinates of a framed
local system to those of its dual; on a boundary interval it exchanges the positions `a` and
`m - a`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isTrackedRun_dual`: the involution is a run.
-/

open Cluster FockGoncharov Surface Finset Matrix HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

open Involution

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*} [Fintype F] {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- The factor of a triangle at a side for frames of the same flags in other coordinates. -/
theorem sideChange_eq_of_smul {K : Type*} [Field K] {g g' : Fin 3 → GL (Fin m) K} (C : PGL(m, K))
    (h : ∀ i, (g' i : Flag K m) = C • (g i : Flag K m)) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    sideChange g' a = sideChange g a := by
  obtain ⟨c, rfl⟩ := ProjGenLinGroup.mk_surjective C
  have hu : ∀ i, (c * g i)⁻¹ * g' i ∈ borelUpper m K := fun i =>
    QuotientGroup.eq.1 (show ((c * g i : GL (Fin m) K) : Flag K m) = g' i from (h i).symm)
  conv_lhs => rw [show g' = fun i => c * g i * ((c * g i)⁻¹ * g' i) from funext fun i => by group]
  exact sideChange_mul c g _ hu ha ham

omit [CompactSpace M] [T2Space M] [Fintype F] in
/-- The reflection of the faces exchanges the positions `a` and `m - a` on every boundary
interval. -/
theorem isBoundaryTracked_vertexReflect :
    IsBoundaryTracked T T (fun key => (key.1, m - key.2)) (vertexReflect (m := m) T) := by
  rintro _ key ⟨f, k, p, hb, rfl, hk, hpos, hset⟩
  obtain ⟨h0, -, h1⟩ := faceWeight_reflectVertex hk
  have hsum := sum_faceWeight p k
  exact ⟨f, k, reflectVertex p, hb, rfl, h0, show _ = m - key.2 by omega, hset⟩

/-- **The involution is a run of mutations** at a triangulation without self-folded faces: the
runs inside the faces carry the coordinates of a framed local system to those of its dual. -/
theorem isTrackedRun_dual (hm : 2 ≤ m) (hT : ∀ f, Function.Injective (T.side f)) :
    IsTrackedRun T T (fun key => (key.1, m - key.2))
      fun _ _ (L L' : FramedLocalSystem _ m P) => IsDualSystem L L' := by
  classical
  refine isSystemRunWith_of_isRegularRun
    (ks := surfaceRun T (involutionRun hm) (faceWeight_ne_zero_of_mem hm))
    (e := innerReflect T) (isSeedRun_surfaceRun hT (foldl_involutionRun hm)
      isBoundaryTracked_vertexReflect)
    fun K _ _ x L hx hL hreg =>
      ⟨⟨dualSystem L, isDualSystem_dualSystem L⟩, fun L' hL' => ?_⟩
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  choose g hg using fun f i => QuotientGroup.mk_surjective (G f i)
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hL
  have hgen : ∀ f, IsGenericTriple fun i => (g f i : Flag K m) := fun f => by
    simpa only [hg] using (hv f).1
  set y : F → TriangleVertex m → K := fun f =>
    monomialPoint (innerArrows m) (triangleMinor fun i => (g f i).val) with hy
  have hy0 : ∀ f p, y f p ≠ 0 := fun f p => prod_ne_zero_iff.2 fun j _ =>
    zpow_ne_zero _ (triangleMinor_ne_zero ((isGenericFrames_iff (g f)).2 (hgen f)) j)
  have hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1 := by
    rintro ⟨p, f⟩ hp
    have hsum : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
    have hmem : faceWeight p ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      refine mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hp⟩
      rwa [Fin.sum_univ_three]
    rw [← faceValues_eq (x := x) (v := interiorVertex T (p, f) hp) (f := f) (p := p)
      (w := ⟨_, hmem⟩) rfl rfl, (hv f).2, hy]
    show _ = monomialPoint (innerArrows m) _ p
    rw [monomialPoint_triangleMinor_inner ((isGenericFrames_iff (g f)).2 (hgen f)) hp,
      ← vertexCoordinate_eq_frameVertexRatio (g f) _ hsum hp]
    simp only [hg]
  choose hdgen hdface hdside using fun f =>
    face_involutionRun hm (g f) (hgen f) (isRegularRun_face hT hy0 hint hreg f)
  refine (hasInnerCoordinates_dual_iff hL' hG).2 ⟨fun f S hS => ?_, fun q q' hq Q hQ a ha ham => ?_⟩
  · obtain rfl : S = fun i => (dualFrame (g f i) : Flag K m) := funext fun i =>
      (hS i).unique (hg f i ▸ isDualFlag_dualFrame (g f i))
    refine ⟨hdgen f, fun w => ?_⟩
    have hw := (mem_filter.1 w.2)
    have hsum := Finset.Nat.mem_antidiagonalTuple.1 hw.1
    rw [Fin.sum_univ_three] at hsum
    obtain ⟨p, hp⟩ : ∃ p : TriangleVertex m, faceWeight p = w.1 :=
      ⟨weightVertex w.1 hsum fun i => by
        have := hw.2 0; have := hw.2 1; have := hw.2 2; fin_cases i <;> simp <;> omega, by simp⟩
    rw [faceValues_surfaceRun hT hy0 hint hp, hdface f w p hp]
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = j := ⟨j - 2, sub_add_cancel _ _⟩
    have := (faceWeight_reflectVertex hj).1
    rw [reflectVertex_reflectVertex, hp] at this
    exact hw.2 _ this
  · have hb : a + (m - a) = m ∧ a < m ∧ m - a < m := by omega
    have hba : (m - a) + a = m ∧ m - a < m ∧ a < m := by omega
    obtain ⟨f, k⟩ := q
    obtain ⟨f', l⟩ := q'
    obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_surjective (centreCrossing T L (f, k) (f', l))
    let qf : Fin 4 → GL (Fin m) K := ![g f k, c⁻¹ * g f' (l + 2), g f (k + 1), g f (k + 2)]
    have hqf : (fun i => (qf i : Flag K m)) = sideQuad (T := T) L G (f, k) (f', l) := by
      funext i
      fin_cases i
      · simp [qf, sideTriple, hg]
      · show ((c⁻¹ * g f' (l + 2) : GL (Fin m) K) : Flag K m) = _
        rw [show ((c⁻¹ * g f' (l + 2) : GL (Fin m) K) : Flag K m) =
          ProjGenLinGroup.mk c⁻¹ • (g f' (l + 2) : Flag K m) from rfl, map_inv, hc, hg]
        simp [sideTriple]
      · simp [qf, sideTriple, hg]
      · simp [qf, sideTriple, hg]
    obtain rfl : Q = fun i => (dualFrame (qf i) : Flag K m) := funext fun i =>
      (hQ i).unique ((congrFun hqf i) ▸ isDualFlag_dualFrame (qf i))
    obtain ⟨e0, e1⟩ := centreCrossing_smul_ends hG hq
    have hC : ∀ i, (g f' (l + i) : Flag K m) =
        centreCrossing T L (f, k) (f', l) • (![qf 2, qf 0, qf 1] i : Flag K m) := fun i => by
      fin_cases i
      · simpa [qf, sideTriple, hg] using e1.symm
      · simpa [qf, sideTriple, hg] using e0.symm
      · rw [← hc]
        show (g f' (l + 2) : Flag K m) = ((c * (c⁻¹ * g f' (l + 2)) : GL (Fin m) K) : Flag K m)
        rw [mul_inv_cancel_left]
    have h1 : IsGenericTriple fun i => (![qf 0, qf 2, qf 3] i : Flag K m) := by
      convert (hgen f).rotate k using 1
      funext i
      fin_cases i <;> simp [qf]
    have h2 : IsGenericTriple fun i => (![qf 2, qf 0, qf 1] i : Flag K m) := by
      convert isGenericTriple_smul ((hgen f').rotate l)
        (centreCrossing T L (f, k) (f', l))⁻¹ using 1
      funext i
      rw [show ((g f' (l + i) : GL (Fin m) K) : Flag K m) = _ from hC i, inv_smul_smul]
    rw [sideValues_surfaceRun hT hy0 hint hq hb, hdside f k _ _ hba, hdside f' l _ _ hb,
      he _ _ hq _ (by omega) (by omega), ← hqf,
      edgeCoordinate_dualFrame qf h1 h2 (a := m - a) (b := a) (by omega) ha (by omega),
      sideChange_eq_of_smul _ hC ha ham,
      show ![qf 0, qf 2, qf 3] = fun i => g f (k + i) from funext fun i => by
        fin_cases i <;> simp [qf]]
    field_simp [hy0]
    simp only [hy]
    ring

end GarsideBaxter.DonaldsonThomas
