/-
Comparison of the ranks of hat homology and of its associated graded.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HS.LevelTransfer
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Ranks in a pair of opposite handleslides

The triangle map of a handleslide shows that homology and, for points that filter, associated
graded homology grow no smaller, and is an equivalence as soon as they grow no larger.  As the
reverse of a handleslide is a handleslide, the second condition follows from the first.

## Main results

* `FloerAnalysis.HS.RankLE`: the comparison; it is transitive and holds for equivalent complexes.
* `FloerAnalysis.HS.areEquivalentForGenericPaths_of_rankLE`: equivalence from both directions.
-/

noncomputable section

open scoped Manifold
open HeegaardFloer

namespace FloerAnalysis.HS

variable {D D' D'' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
    TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface} {z'' : Finset D''.Surface}

/-- Homology, and associated graded homology for every choice of levels, have no greater rank for
the first hat complex than for the second, and both diagrams are filtered or neither. -/
def RankLE (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (D' : PointedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) : Prop :=
  Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ)) (fun _ => 0)
      (D.hatDifferential J))) ≤
    Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ)) (fun _ => 0)
      (D'.hatDifferential J'))) ∧
  (D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z') ∧
  (D.VanishesOnPeriodic z → ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ),
    D.IsLevel z B → D'.IsLevel z' B' →
      Module.finrank (ZMod 2) (differentialHomology (sameLevel B B (D.hatDifferential J))) ≤
        Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B' (D'.hatDifferential J'))))

/-- The comparison is transitive. -/
theorem RankLE.trans (h : RankLE D J z D' J' z') (h' : RankLE D' J' z' D'' J'' z'') :
    RankLE D J z D'' J'' z'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun hv B B'' hB hB'' => by
    obtain ⟨B', hB'⟩ := PointedDiagram.exists_isLevel (h.2.1.1 hv) (Γ := ℤ)
    exact (h.2.2 hv B B' hB hB').trans (h'.2.2 (h.2.1.1 hv) B' B'' hB' hB'')⟩

/-- All choices of levels have the same associated graded differential. -/
theorem sameLevel_eq_of_isLevel (hv : D.VanishesOnPeriodic z) {B C : D.Generator → ℤ}
    (hB : D.IsLevel z B) (hC : D.IsLevel z C) :
    sameLevel B B (D.hatDifferential J) = sameLevel C C (D.hatDifferential J) := by
  refine projEntries_congr fun x y hy => ?_
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have h := PointedDiagram.IsLevel.sub_eq_sub hB hC (x := x) (y := y) ⟨φ, 0, f,
    fun i => (hw i 0).2 rfl, fun p hp => (hf p (hv.mem_offCurves hp) _).2 rfl⟩
  omega

/-- Equivalent hat complexes compare both ways. -/
theorem rankLE_of_areEquivalent (h : AreHatEquivalent D J z D' J' z') :
    RankLE D J z D' J' z' ∧ RankLE D' J' z' D J z := by
  have hv : D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z' :=
    ⟨fun hz => (h.2.1 hz).1, fun hz => (h.2.2 hz).1⟩
  obtain ⟨e₀⟩ := nonempty_sameLevelHomologyEquiv h.1
  have key : D.VanishesOnPeriodic z → ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ),
      D.IsLevel z B → D'.IsLevel z' B' →
      Module.finrank (ZMod 2) (differentialHomology (sameLevel B B (D.hatDifferential J))) =
        Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B' (D'.hatDifferential J'))) :=
    fun hz B B' hB hB' => by
      obtain ⟨C, hC, e⟩ := (h.2.1 hz).2.2 B hB
      obtain ⟨e⟩ := nonempty_sameLevelHomologyEquiv e
      rw [e.finrank_eq, sameLevel_eq_of_isLevel (hv.1 hz) hC hB']
  exact ⟨⟨e₀.finrank_eq.le, hv, fun hz B B' hB hB' => (key hz B B' hB hB').le⟩,
    ⟨e₀.finrank_eq.ge, hv.symm,
      fun hz B' B hB' hB => (key (hv.2 hz) B B' hB hB').ge⟩⟩

/-- A comparison that gives equivalence when it can be reversed passes along equivalences on both
sides. -/
theorem conditional_of_areEquivalent {E E' : PointedDiagram}
    {I : ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x}
    {I' : ℝ → ∀ x : SymmetricProductSpace E'.Surface E'.d,
      TangentSpace 𝓘(ℝ, Fin E'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E'.d → ℂ) x}
    {u : Finset E.Surface} {u' : Finset E'.Surface} (hle : RankLE E I u E' I' u')
    (hequiv : RankLE E' I' u' E I u → AreHatEquivalent E I u E' I' u')
    (h : AreHatEquivalent D J z E I u) (h' : AreHatEquivalent D' J' z' E' I' u') :
    RankLE D J z D' J' z' ∧ (RankLE D' J' z' D J z → AreHatEquivalent D J z D' J' z') := by
  obtain ⟨h₁, h₂⟩ := rankLE_of_areEquivalent h
  obtain ⟨k₁, k₂⟩ := rankLE_of_areEquivalent h'
  exact ⟨(h₁.trans hle).trans k₂, fun hrev =>
    (h.trans (hequiv ((k₂.trans hrev).trans h₁))).trans h'.symm⟩

/-- **Two opposite comparisons give equivalence for generic paths.** -/
theorem areEquivalentForGenericPaths_of_rankLE {data : AnalyticData D} {data' : AnalyticData D'}
    (h : ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → RankLE D J z D' J' z' ∧
        (RankLE D' J' z' D J z → AreHatEquivalent D J z D' J' z'))
    (h' : ∃ Q' Q, data'.HoldsForGenericPath Q' ∧ data.HoldsForGenericPath Q ∧
      ∀ J' J, Q' J' → Q J → RankLE D' J' z' D J z) :
    AreHatEquivalentForGenericPaths data z data' z' := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  obtain ⟨Q', Q, hQ', hQ, he'⟩ := h'
  refine ⟨_, _, data.holdsForGenericPath_forall (P := fun b : Bool => cond b P Q)
      (Bool.forall_bool.2 ⟨hQ, hP⟩),
    data'.holdsForGenericPath_forall (P := fun b : Bool => cond b P' Q')
      (Bool.forall_bool.2 ⟨hQ', hP'⟩), fun J J' hJ hJ' => ?_⟩
  exact (he J J' (hJ true) (hJ' true)).2 (he' J' J (hJ' false) (hJ false))

end FloerAnalysis.HS
