import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.CobordismGeneral.Values.Proofs.StepPath.Corner
import Canon.CobordismGeneral.Values.Proofs.StepPath.SaddleModel

/-!
# The upper box of a mirrored pair with the triangle below it

The upper right box of the mirrored configuration of a cancelling pair, with the cut of its lower
side, is the part on which a handle carries a counit.  In `j + 3` directions a function on the
plane of the two times before the last, with intervals on this part times the cube, gives saddle
models on its faces: the cut is taken only over the lower level, where the function has no
critical value along it.

## Main definitions

* `CobordismGeneral.Values.handleShape`: the part.

## Main results

* `CobordismGeneral.Values.handleShape_le_mirrorRegion`
* `CobordismGeneral.Values.isSaddleModel_handle`: **the criterion.**
-/

open CategoryTheory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (pairIndex vertexMap)

noncomputable section

namespace CobordismGeneral.Values

/-- The upper right box of the mirrored configuration and the triangle on its lower side. -/
def handleShape : LowerSet (Local.Face 1 pairIndex) :=
  Local.within ({1, 2, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) ⊓
    Local.avoiding (k := pairIndex) ({2} : Finset (Fin 4)) ({2} : Finset (Fin 3))

/-- It is part of the mirrored configuration. -/
theorem handleShape_le_mirrorRegion : handleShape ≤ mirrorRegion := by
  rintro G ⟨⟨-, h₁⟩, hav⟩
  have h0 : (0 : Fin 3) ∉ G.1 1 := fun h ↦
    (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) (h₁ h)
  exact ⟨⟨⟨fun h ↦ h0 (h.2.2 (Finset.mem_insert_self (0 : Fin 3) {1})),
      fun h ↦ h0 (h.2.2 (Finset.mem_insert_self (0 : Fin 3) {2}))⟩,
    fun h ↦ hav ⟨h.1, h.2.1, Finset.singleton_subset_iff.2
      (h.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3))))⟩⟩,
    fun h ↦ h0 (h.2.2 (Finset.mem_insert_self (0 : Fin 3) {2}))⟩

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {D : MovingGrid P fun r ↦ (pairIndex r).len}

/-- The vertices of a labelled face of the part in the last two directions, and the intervals
there. -/
theorem exists_handle_vertices (X A : MovingGrid P fun _ : Fin 1 ↦ 1) {d : Local.Index (j + 3)}
    (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeFaces (j + 1) handleShape) (hl : (0 : Fin 1) ∈ (Local.face z).2) :
    ∃ (u : Fin ((d.2.unop (planeDir j 1).castSucc).len + 1) → Fin 4)
      (v : Fin ((d.2.unop (Fin.last (j + 2))).len + 1) → Fin 3),
      (∀ i s, (faceGrid (saddleGrid D X A j) z).lo (planeDir j 1).castSucc i s = D.lo 0 (u i) s ∧
        (faceGrid (saddleGrid D X A j) z).hi (planeDir j 1).castSucc i s = D.hi 0 (u i) s) ∧
      (∀ l s, (faceGrid (saddleGrid D X A j) z).lo (Fin.last (j + 2)) l s = D.lo 1 (v l) s ∧
        (faceGrid (saddleGrid D X A j) z).hi (Fin.last (j + 2)) l s = D.hi 1 (v l) s) ∧
      (∀ i, u i ≠ 0) ∧ (∀ l, v l ≠ 0) ∧ ∀ i l, u i = 2 → v l = 1 := by
  obtain ⟨φ₀, h₀, g₀⟩ :=
    exists_lastVertices (l := 1) D (j + 1) (planeDir j 1).castSucc 0 (by simp)
  obtain ⟨φ₁, h₁, g₁⟩ :=
    exists_lastVertices (l := 1) D (j + 1) (Fin.last (j + 2)) 1 (by simp)
  have hG : lastFace (j + 1) (Local.face z) ∈ handleShape := hz
  have hl' : (0 : Fin 1) ∈ (lastFace (j + 1) (Local.face z)).2 := by rwa [lastFace_snd]
  have m₀ : ∀ i, φ₀ (vertexMap z _ i) ∈ (lastFace (j + 1) (Local.face z)).1 0 := fun i ↦
    g₀ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have m₁ : ∀ i, φ₁ (vertexMap z _ i) ∈ (lastFace (j + 1) (Local.face z)).1 1 := fun i ↦
    g₁ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨fun i ↦ φ₀ (vertexMap z _ i), fun i ↦ φ₁ (vertexMap z _ i), fun i s ↦ ?_,
    fun i s ↦ ?_, fun i e ↦ ?_, fun i e ↦ ?_, fun i l e ↦ ?_⟩
  · simp only [MovingGrid.reindex, saddleGrid]
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).1, congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).2⟩
  · simp only [MovingGrid.reindex, saddleGrid]
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).1, congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).2⟩
  · exact (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (e ▸ hG.1.1 (m₀ i))
  · exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) (e ▸ hG.1.2 (m₁ i))
  · rcases (by decide : ∀ y : Fin 3, y ∈ ({1, 2} : Finset (Fin 3)) → y = 1 ∨ y = 2) _
      (hG.1.2 (m₁ l)) with h | h
    · exact h
    · exact absurd ⟨hl', Finset.singleton_subset_iff.2 (e ▸ m₀ i),
        Finset.singleton_subset_iff.2 (h ▸ m₁ l)⟩ hG.2

variable {X A : MovingGrid P fun _ : Fin 1 ↦ 1} {q : Coord 2 × P → ℝ} {w : C(P, Coord 2)}
  {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **The criterion.** A function high over the intervals of the first time of the plane, with
critical values along it low at the outer cuts and high at the middle one, whose critical points
avoid the two levels and are saddles, gives saddle models on the part. -/
theorem isSaddleModel_handle (hq : IsSmoothAlongFibres q univ) (hc : c ≤ j + 1)
    (houtside : ∀ x p, (0 : ℝ) ∉ Icc (X.lo 0 x p) (X.hi 0 x p))
    (hfar : ∀ x p, ∀ t ∈ Icc (X.lo 0 x p) (X.hi 0 x p), ∀ z ∈ cornerPlane D A p,
      q (z, p) - t ^ 2 ≤ D.lo 1 (1 : Fin 3) p)
    (hside : ∀ x p, ∀ z ∈ cornerPlane D A p, z 0 ∈ Icc (A.lo 0 x p) (A.hi 0 x p) →
      D.hi 1 (2 : Fin 3) p ≤ q (z, p))
    (houter : ∀ v : Fin 4, v = 1 ∨ v = 3 → ∀ p, ∀ z ∈ cornerPlane D A p,
      z 1 ∈ Icc (D.lo 0 v p) (D.hi 0 v p) → fibreDeriv q (z, p) (Pi.single 0 1) = 0 →
        q (z, p) ≤ D.lo 1 (1 : Fin 3) p)
    (hcut : ∀ p, ∀ z ∈ cornerPlane D A p, z 1 ∈ Icc (D.lo 0 (2 : Fin 4) p) (D.hi 0 (2 : Fin 4) p) →
      fibreDeriv q (z, p) (Pi.single 0 1) = 0 → D.hi 1 (1 : Fin 3) p ≤ q (z, p))
    (hcrit : ∀ p, ∀ z ∈ cornerPlane D A p, fibreDeriv q (z, p) = 0 →
      (∀ y : Fin 3, y ≠ 0 → q (z, p) ∉ Icc (D.lo 1 y p) (D.hi 1 y p)) ∧
      fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 0 1) (Pi.single 0 1) *
          fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 1 1) (Pi.single 1 1) <
        fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 0 1) (Pi.single 1 1) ^ 2 ∧
      ∃ v, 0 < fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z v v ∧ w p ⬝ᵥ v = 0)
    (hw : ∀ p, w p ≠ 0) :
    IsSaddleModel (cubeFaces (j + 1) handleShape) (saddleGrid D X A j) q w B := by
  have key : ∀ {d : Local.Index (j + 3)} (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d),
      Local.face z ∈ cubeFaces (j + 1) handleShape → (colour z).isSome → ∀ p,
      ∀ t ∈ planeSpan (faceGrid (saddleGrid D X A j) z) p, t ∈ cornerPlane D A p ∧
        lastSpan (faceGrid (saddleGrid D X A j) z) p ⊆
          Ioo (D.lo 1 (1 : Fin 3) p) (D.hi 1 (2 : Fin 3) p) := by
    intro d z hz ho p t ht
    obtain ⟨u, v, hu, hv, hu0, hv0, -⟩ :=
      exists_handle_vertices (D := D) X A z hz ((isSome_colour_iff z).1 ho)
    have h₁ : t 1 ∈ Ioo _ _ := ht 1
    rw [(hu _ p).1, (hu _ p).2] at h₁
    have h₀ : t 0 ∈ Ioo _ _ := ht 0
    simp only [MovingGrid.reindex, saddleGrid, planeDir, Fin.castSucc_mk, Fin.val_zero,
      Nat.add_zero, lt_irrefl, ↓reduceIte] at h₀
    refine ⟨⟨⟨(A.monotone_lo 0 p (Fin.zero_le _)).trans_lt h₀.1,
      h₀.2.trans_le (A.monotone_hi 0 p (Fin.le_last _))⟩,
      ⟨(D.monotone_lo 0 p ?_).trans_lt h₁.1,
        h₁.2.trans_le (D.monotone_hi 0 p (Fin.le_last _))⟩⟩, fun x hx ↦ ?_⟩
    · exact (by decide : ∀ y : Fin 4, y ≠ 0 → (1 : Fin 4) ≤ y) _ (hu0 0)
    · rw [lastSpan, (hv _ p).1, (hv _ p).2] at hx
      exact ⟨(D.monotone_lo 1 p ((by decide : ∀ y : Fin 3, y ≠ 0 → 1 ≤ y) _ (hv0 _))).trans_lt hx.1,
        hx.2.trans_le (D.monotone_hi 1 p (Fin.le_last _))⟩
  refine ⟨hq, hc, fun z hz ho ↦ ?_, hw, fun z hz ho p t ht hd ↦
    (hcrit p t (key z hz ho p t ht).1 hd).2⟩
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ :=
    exists_handle_vertices (D := D) X A z hz ((isSome_colour_iff z).1 ho)
  refine ⟨hq, hc, fun i hi y p ↦ ?_, fun i hi _ y p t ht x hx ↦ ?_, fun y p t ht hy hI ↦ ?_,
    fun y p t ht hy hd hI ↦ ?_, fun y p t ht hd hI ↦ ?_⟩
  · simpa [MovingGrid.reindex, saddleGrid, show (i : ℕ) < j by omega] using houtside _ p
  · refine (hfar _ p x (by simpa [MovingGrid.reindex, saddleGrid, hi] using hx) t
      (key z hz ho p t ht).1).trans ?_
    rw [(hv 0 p).1]
    exact D.monotone_lo 1 p ((by decide : ∀ y : Fin 3, y ≠ 0 → 1 ≤ y) _ (hv0 _))
  · obtain ⟨hmem, hsub⟩ := key z hz ho p t ht
    exact (hsub hI).2.not_ge (hside _ p t hmem
      (by simpa [MovingGrid.reindex, saddleGrid, planeDir] using hy))
  · obtain ⟨hmem, hsub⟩ := key z hz ho p t ht
    rw [(hu y p).1, (hu y p).2] at hy
    by_cases e : u y = 2
    · rw [e] at hy
      refine hI.2.not_ge ?_
      rw [(hv _ p).2, huv y _ e]
      exact hcut p t hmem hy hd
    · exact (hsub hI).1.not_ge (houter _ ((by decide : ∀ a : Fin 4, a ≠ 0 → a ≠ 2 →
        a = 1 ∨ a = 3) _ (hu0 y) e) p t hmem hy hd)
  · rw [(hv y p).1, (hv y p).2] at hI
    exact (hcrit p t (key z hz ho p t ht).1 hd).1 _ (hv0 y) hI

end CobordismGeneral.Values
