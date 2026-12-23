/-
Matched bands from matched classes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.AnnulusMap
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCollarRims
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandClasses
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandProduct
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandSide

/-!
# Bands from matched classes

Matched classes of two triangulated levels have annuli with collars that the map of the frontiers
carries to each other at the rims, and a map of the annuli with boundedly many pieces makes them
matched bands.

## Main results

* `LowDimensionalTopology.Tower.exists_bands_of_classes`: the stage `hbands` of `exists_seifert_bands`.
* `LowDimensionalTopology.Tower.exists_matched_bands`: matched levels have matched bands.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy NormalSurfaces.Knottedness Canon.Chartwise
open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An annulus meets a set that contains just its ends in these ends. -/
private theorem inter_eq_rims {E : Type*} [TopologicalSpace E] {A F : Set E}
    (e : Circle × unitInterval ≃ₜ A) {γ γ' : Circle → E} (h₀ : ∀ w, (e (w, 0) : E) = γ w)
    (h₁ : ∀ w, (e (w, 1) : E) = γ' w) (hF : ∀ p, (e p : E) ∈ F ↔ p.2 = 0 ∨ p.2 = 1) :
    A ∩ F = range γ ∪ range γ' := by
  ext q
  constructor
  · rintro ⟨hq, hfr⟩
    obtain ⟨⟨w, v⟩, hwv⟩ := e.surjective ⟨q, hq⟩
    have hq' : (e (w, v) : E) = q := congrArg Subtype.val hwv
    rcases (hF (w, v)).1 (hq'.symm ▸ hfr) with hv | hv <;> simp only at hv <;> subst hv
    · exact .inl ⟨w, (h₀ w).symm.trans hq'⟩
    · exact .inr ⟨w, (h₁ w).symm.trans hq'⟩
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact h₀ w ▸ ⟨(e (w, 0)).2, (hF _).2 (.inl rfl)⟩
    · exact h₁ w ▸ ⟨(e (w, 1)).2, (hF _).2 (.inr rfl)⟩

section Bands

variable {cT : ℕ}
  (hcomp : ∀ (d : ℕ × List (List ℕ)), IsTetrahedronList d →
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) →
    Manifold3.IsIrreducible (tetrahedraSpace d) →
    (∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
    DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) →
    ∀ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (h : IsStageData V),
    (∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a)) →
    ∀ (c : ℕ) (Q : h.simplicialComplex.Pattern)
      (t : PatternedComplex.Point Q.count → Bool), Q.IsCoorientation t → Q.complexity ≤ c →
    (∀ e (i j : Fin (Q.count e)), Q.SameCurve ⟨e, i⟩ ⟨e, j⟩ → i = j) →
    (∀ x, CarriesPattern x Q → DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) ∨
      ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool),
        PatternedComplex.Pattern.IsCompressor D t b ∧ D.IsDisc ∧
        ¬ PatternedComplex.Pattern.IsRimNull D ∧
        Fintype.card (PatternedComplex.Point D.count) ≤
          (h.simplicialComplex.size + 3 * Fintype.card (PatternedComplex.Point Q.count)) *
            (2 * (iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10) *
              (Fintype.card (PatternedComplex.Point Q.count) + 2) ^
                iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10))))
include hcomp

/-- **Matched classes have matched bands**, as long as numbers into which discs do not retreat
leave a bounded compressor. -/
theorem exists_bands_of_classes (t B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (d d' : ℕ × List (List ℕ))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Fin (d.1 + 1) → Fin (d'.1 + 1)) (z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ)
    (z' : Fin (d'.1 + 1) → Fin (d'.1 + 1) → ℤ) (ρ : Fin 2 → Circle → EuclideanSpace ℝ (Fin 3))
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t X' h') (hm : IsSeifertMatched X h X' h' g)
    (hT : IsBandTriangulation B X d P) (hT' : IsBandTriangulation B X' d' P')
    (hσ : IsFrontierRelabelling X g P P' σ) (hz : IsBandClass B X h d P z ρ)
    (hz' : IsBandClass B X' h' d' P' z' (fun i => g ∘ ρ i))
    (hzz : ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
      ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b) :
    let B' := iteratedExp (cT + 170) (B + 10)
    ∃ (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertBand X h β ∧ IsSeifertBand X' h' β' ∧
      (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
      (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
      IsPolyhedronWith B' (seifertCut X β) ∧ IsPolyhedronWith B' (seifertCut X' β') ∧
      HasPiecesOn B' G (β '' seifertBandBox 1) := by
  intro B'
  set x := B + 10 with hx
  obtain ⟨V, y, ν, A, e, hV, hy, hν, hsum, hgaps, hAsub, hA, hρ, hc, he0, he1, heiff⟩ :=
    exists_band_side hcomp hX hT hz
  obtain ⟨V', y', ν', A', e', hV', hy', hν', hsum', hgaps', hAsub', hA', hρ', hc', he0', he1',
    heiff'⟩ := exists_band_side hcomp hX' hT' hz'
  have hAfr : A ∩ frontier X = range (ρ 0) ∪ range (ρ 1) := inter_eq_rims e he0 he1 heiff
  have hAfr' : A' ∩ frontier X' = range (g ∘ ρ 0) ∪ range (g ∘ ρ 1) :=
    inter_eq_rims e' he0' he1' heiff'
  have hperm : ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (π a) :=
    fun t => ⟨1, fun a => (hV t a).symm⟩
  have hperm' : ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ a,
      (V' t a : ℕ) = cornerLabel (tetraList d') (t : Fin (tetraList d').length) (π a) :=
    fun t => ⟨1, fun a => (hV' t a).symm⟩
  have hrimc : ∀ q ∈ A, q ∈ frontier X → ∀ s ∈ Icc (-2 : ℝ) 2,
      g (bandCollar P V y ν (q, s)) = bandCollar P' V' y' ν' (g q, s) := fun q hq hfr s hs =>
    map_bandCollar hT hT' hσ hm.bijOn.mapsTo hz.abs_frontier_le hzz hperm hperm' hy hy' hν hν'
      hsum hsum' hgaps hgaps' (hAsub hq) hfr
      (Icc_subset_Icc (by norm_num) (by norm_num) hs)
  -- the map of the annuli
  have hset : ∀ v, Subtype.val '' {q : A | (e.symm q).2 = v} =
      range fun w => (e (w, v) : EuclideanSpace ℝ (Fin 3)) := fun v => by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(e.symm q).1, ?_⟩
      show (e ((e.symm q).1, v) : EuclideanSpace ℝ (Fin 3)) = q
      rw [← show (e.symm q).2 = v from hq, Prod.mk.eta, e.apply_symm_apply]
    · rintro ⟨w, rfl⟩
      exact ⟨e (w, v), by simp, rfl⟩
  have hends : Subtype.val '' {q : A | (e.symm q).2 = 0 ∨ (e.symm q).2 = 1} = A ∩ frontier X := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, by simpa using (heiff (e.symm q)).2 hq⟩
    · rintro ⟨hq, hfr⟩
      exact ⟨⟨q, hq⟩, (heiff _).1 (by simpa using hfr), rfl⟩
  have hgN : HasPiecesOn B g (frontier X) := IsFrontierRelabelling.hasPiecesOn hT hV hσ
  obtain ⟨φ, hφ, hφc, hφb, hφg⟩ := exists_annulusMap (N := B) hA hA' e.symm
    (by rw [hset]; simpa only [he0] using hρ 0) (by rw [hset]; simpa only [he1] using hρ 1)
    (e.symm.trans e') (hgN.mono_set (by rw [hends]; exact inter_subset_right)) fun q hq => by
      obtain ⟨⟨w, v⟩, rfl⟩ := e.surjective q
      simp only [Homeomorph.symm_apply_apply, Homeomorph.trans_apply] at hq ⊢
      rcases hq with rfl | rfl
      · rw [he0, he0' w]; rfl
      · rw [he1, he1' w]; rfl
  rw [hends] at hφg
  obtain ⟨β, β', G, hb, hb', h2, h1, hcut, hcut', hG⟩ :=
    exists_bands_of_collars hX hX' hm.continuousOn hm.bijOn hc hc' hrimc e
      (fun p => (heiff p).trans (or_congr Subtype.ext_iff Subtype.ext_iff))
      (by
        show connectedComponentIn _ (e (1, 0) : EuclideanSpace ℝ (Fin 3)) ≠
          connectedComponentIn _ (e (1, 1) : EuclideanSpace ℝ (Fin 3))
        rw [he0, he1]
        exact hz.components_ne)
      (fun q hq => by
        obtain ⟨l, hl, hlc⟩ := hz.core 0 q (hq.trans (he0 1))
        exact ⟨l, fun s => (hl s).trans (he0 _).symm, hlc⟩)
      (fun q hq => by
        obtain ⟨l, hl, hlc⟩ := hz'.core 0 q (hq.trans (congrArg g (he0 1)))
        exact ⟨l, fun s => (hl s).trans (congrArg g (he0 _).symm), hlc⟩)
      hφ hφc hφb hφg (by rw [hAfr, hAfr', image_union, ← range_comp, ← range_comp])
  -- sizes
  have up : ∀ {a j k : ℕ}, a ≤ iteratedExp j x → j ≤ k → a ≤ iteratedExp k x := fun h hjk =>
    h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have hK : iteratedExp (cT + 76) x ≤ B' := up le_rfl (by omega)
  refine ⟨β, β', G, hb, hb', h2, h1, hcut.mono hK, hcut'.mono hK, hG.mono ?_⟩
  have hN : iteratedExp 100 (iteratedExp (cT + 58) x + B + 10) ≤ iteratedExp (cT + 162) x := by
    rw [show cT + 162 = 100 + (cT + 62) by omega, iteratedExp_add 100 (cT + 62)]
    refine iteratedExp_mono_right 100 ?_
    have h0 : x ≤ iteratedExp (cT + 58) x := self_le_iteratedExp _ _
    have := two_mul_iteratedExp_le (cT + 58) (show 0 < x by omega)
    have := up (le_refl (iteratedExp (cT + 58 + 1) x)) (show cT + 58 + 1 ≤ cT + 62 by omega)
    omega
  exact up (iteratedExp_mul_le (k := cT + 164) (by omega) (up le_rfl (by omega))
    (iteratedExp_mul_le (k := cT + 162) (by omega) hN (up le_rfl (by omega)))) (by omega)

/-- **Matched levels with more than one torus have matched bands**, with a fibre chosen again, as
long as numbers into which discs do not retreat leave a bounded compressor. -/
theorem exists_matched_bands (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t X' h')
    (hN : HasPiecesOn N g (frontier X)) (hm : IsSeifertMatched X h X' h' g)
    (hnc : ¬ IsConnected (frontier X)) :
    let B := iteratedExp (cT + 331) (t + N + 10)
    ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
      (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
      IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
      (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
      (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
      IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
      HasPiecesOn B G (β '' seifertBandBox 1) :=
  exists_seifert_bands exists_seifert_classes (exists_bands_of_classes hcomp) t N X h X' h' g hX
    hX' hN hm hnc

end Bands

end LowDimensionalTopology.Tower
