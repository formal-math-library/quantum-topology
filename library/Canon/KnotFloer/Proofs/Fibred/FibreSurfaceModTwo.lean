/-
A top group of rank one modulo two makes every least Seifert surface a fibre surface.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceRank
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.DisjointSets
import Canon.Lemmas.FloerApplications.KnotFibred.TopModTwo

/-!
# Rank one at the top makes fibre surfaces

Hat homology modulo two vanishes above the genus, so if it has one class at the genus, it has rank
at most one from the genus on, and every least Seifert surface has a page function, so it is a fibre
surface.

## Main results

* `FarFloer.FibredDetection.levelRank_genus_le_one`
* `FarFloer.FibredDetection.exists_isPageFunction_of_top_modTwo`
* `FarFloer.FibredDetection.isFibreSurface_of_top_modTwo`
* `FarFloer.FibredDetection.isFibreSurface_of_finrank_top_eq_one`
-/

noncomputable section

open GridConcordance FloerAnalysis.Grid
open _root_.Grid (Diagram)
open scoped Manifold DirectSum

namespace FarFloer.FibredDetection

variable {K : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Rank one at the genus.** If the hat grid homology modulo two at the genus has one class that
is not zero, in one degree, the top level of the hat knot complexes has rank at most one. -/
theorem levelRank_genus_le_one {n : ℕ} {G : Diagram n} (hG : G.Presents K) (i : Fin n)
    (hone : ∀ d d',
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d'
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) → d = d')
    (huniq : ∀ d (u v : G.gridHomology (ZMod 2) (fun _ => 1) {i} d
      fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)), u ≠ 0 → v ≠ 0 → u = v)
    {C : GridConcordance.FilteredComplex} (hC : IsHatKnotComplex K C) :
    levelRank C (_root_.Knot.genus K) ≤ 1 := by
  have hcast : (fun _ : G.Component => (((_root_.Knot.genus K : ℕ) : ℤ) : ℚ)) =
      fun _ => ((_root_.Knot.genus K : ℕ) : ℚ) := funext fun _ => Int.cast_natCast _
  have key := fun e => nonempty_gradedPieceHomology_equiv_gridHomology hC hG i e
    (_root_.Knot.genus K : ℤ)
  rw [hcast] at key
  refine levelRank_le_one_iff.2 ⟨fun e e' he he' => ?_, fun e u v hu hv => ?_⟩
  · exact hone e e' ((key e).some.toEquiv.nontrivial_congr.1 he)
      ((key e').some.toEquiv.nontrivial_congr.1 he')
  · obtain ⟨φ⟩ := key e
    exact φ.injective (huniq e _ _ (φ.map_ne_zero_iff.2 hu) (φ.map_ne_zero_iff.2 hv))

/-- **Page functions from rank one.** If the hat grid homology modulo two at the genus has one
class that is not zero, in one degree, every Seifert surface of least genus has a page function. -/
theorem exists_isPageFunction_of_top_modTwo {n : ℕ} (G : Diagram n) (hG : G.Presents K) (i : Fin n)
    (hone : ∀ d d',
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d'
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) → d = d')
    (huniq : ∀ d (u v : G.gridHomology (ZMod 2) (fun _ => 1) {i} d
      fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)), u ≠ 0 → v ≠ 0 → u = v)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (hg : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0) :
    ∃ f, IsPageFunction K S f := by
  obtain ⟨C, hC⟩ := exists_isHatKnotComplex hG
  refine exists_isPageFunction_of_levelRank_le_one hC (fun a ha => ?_) hS hg
  rcases ha.eq_or_lt with rfl | ha
  · exact levelRank_genus_le_one hG i hone huniq hC
  · rw [Function.notMem_support.1 fun h =>
      ha.not_ge (le_genus_of_mem_levelSupport hC (support_levelRank_subset C h))]
    exact Nat.zero_le _

/-- **Fibre surfaces from rank one.** If the hat grid homology modulo two at the genus has one
class that is not zero, in one degree, every Seifert surface of least genus is a fibre surface. -/
theorem isFibreSurface_of_top_modTwo {n : ℕ} (G : Diagram n) (hG : G.Presents K) (i : Fin n)
    (hone : ∀ d d',
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} d'
        fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) → d = d')
    (huniq : ∀ d (u v : G.gridHomology (ZMod 2) (fun _ => 1) {i} d
      fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)), u ≠ 0 → v ≠ 0 → u = v)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (hg : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0) :
    _root_.Knot.IsFibreSurface K S := by
  obtain ⟨f, hf⟩ := exists_isPageFunction_of_top_modTwo G hG i hone huniq hS hg
  exact hf.isFibreSurface hg

/-- Rank one modulo two at the genus, as a dimension. -/
theorem isFibreSurface_of_finrank_top_eq_one {n : ℕ} (G : Diagram n) (hG : G.Presents K)
    (S : _root_.Grid.SignAssignment n) (i : Fin n)
    (h : Module.finrank (ZMod 2) (⨁ d : ℤ, G.gridHomology (ZMod 2) S.sign {i} d
      fun _ => ((_root_.Knot.genus K : ℕ) : ℚ)) = 1)
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : _root_.Knot.IsSeifertSurface K F)
    (hg : _root_.Surface.IsOfType F (_root_.Knot.genus K) 1 0) :
    _root_.Knot.IsFibreSurface K F :=
  isFibreSurface_of_top_modTwo G hG i (G.zmod_two_of_finrank_eq_one S {i} _ h).1
    (G.zmod_two_of_finrank_eq_one S {i} _ h).2 hF hg

end FarFloer.FibredDetection

end
