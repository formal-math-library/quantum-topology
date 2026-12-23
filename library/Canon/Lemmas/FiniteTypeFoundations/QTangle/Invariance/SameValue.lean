import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.JoinMaps

/-!
# Diagrams with one value

Two q-tangle diagrams with the same boundary words have the same value when a bijection of their
components keeps circles and the two ends of every arc and carries the integral of one to that of
the other. The pictures of the levels of a diagram, read upwards, are its word of slabs.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.SameValue`: the same value up to naming the components.
* `FiniteTypeFoundations.QTangleDecomposition.slabWord`: the word of slabs of a diagram.
* `FiniteTypeFoundations.WordsAgree`: all diagrams of two words have the same value.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open Autonomous.WordCat (Slab)

variable {X Y Z : Type}

/-- The signs of a bracketed word as slabs read them, `true` for downwards. -/
def boundarySigns (w : NonAssocWord Bool) : List Bool := (Kontsevich.Level.signList w).map not

namespace QTangleDecomposition

/-- The boundary place at which a component enters the picture: whether on the top line, and the
number of the point. -/
def entryPlace (D : QTangleDecomposition X) (x : X) : Bool × ℕ :=
  (!D.isUp ((D.walk x).headD (0, 0)), ((D.walk x).headD (0, 0)).2)

/-- The boundary place at which a component leaves the picture. -/
def exitPlace (D : QTangleDecomposition X) (x : X) : Bool × ℕ :=
  (D.isUp ((D.walk x).getLastD (0, 0)), ((D.walk x).getLastD (0, 0)).2)

/-- A bijection of components that keeps circles and the ends of arcs. -/
structure IsMatching (D : QTangleDecomposition X) (D' : QTangleDecomposition Y) (π : Y ≃ X) : Prop where
  /-- Circles correspond to circles. -/
  closed : ∀ y, D.closed (π y) = D'.closed y
  /-- An arc enters where its partner does. -/
  entry : ∀ y, D'.closed y = false → D.entryPlace (π y) = D'.entryPlace y
  /-- An arc leaves where its partner does. -/
  exit : ∀ y, D'.closed y = false → D.exitPlace (π y) = D'.exitPlace y

variable {D : QTangleDecomposition X} {D' : QTangleDecomposition Y} {D'' : QTangleDecomposition Z}

theorem IsMatching.refl (D : QTangleDecomposition X) : D.IsMatching D (Equiv.refl X) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsMatching.symm {π : Y ≃ X} (h : D.IsMatching D' π) : D'.IsMatching D π.symm := by
  have e : ∀ x, D'.closed (π.symm x) = D.closed x := fun x => by
    rw [← h.closed, π.apply_symm_apply]
  refine ⟨e, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← h.entry _ ((e x).trans hx), π.apply_symm_apply]
  · rw [← h.exit _ ((e x).trans hx), π.apply_symm_apply]

theorem IsMatching.trans {π : Y ≃ X} {ρ : Z ≃ Y} (h : D.IsMatching D' π)
    (h' : D'.IsMatching D'' ρ) : D.IsMatching D'' (ρ.trans π) :=
  ⟨fun z => (h.closed _).trans (h'.closed z),
    fun z hz => (h.entry _ ((h'.closed z).trans hz)).trans (h'.entry z hz),
    fun z hz => (h.exit _ ((h'.closed z).trans hz)).trans (h'.exit z hz)⟩

/-- A matching renames the components of the skeleton. -/
theorem IsMatching.isJoining {π : Y ≃ X} (h : D.IsMatching D' π) :
    IsJoining (skeletonKinds D.closed) (skeletonKinds D'.closed) fun y => [π y] :=
  isJoining_equiv π (fun y => by simp only [skeletonKinds, h.closed])
    (skeletonKinds_interval_or_circle D'.closed)

variable {R : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq X] [Fintype X] [DecidableEq Y]
  [Fintype Y] [DecidableEq Z] [Fintype Z]

/-- Two diagrams **have the same value** when they share their boundary words and some matching
of the components carries the integral of the first to that of the second. -/
structure SameValue (Φ : CompletedChordAlgebra R (Fin 3)) (D : QTangleDecomposition X)
    (D' : QTangleDecomposition Y) : Prop where
  /-- The top words agree. -/
  top : D.top = D'.top
  /-- The bottom words agree. -/
  bottom : D.bottom = D'.bottom
  /-- A matching carries one integral to the other. -/
  exists_matching : ∃ (π : Y ≃ X) (h : D.IsMatching D' π), ∀ d,
    (D'.integral Φ).1 d = TangleSpace.join R _ _ _ h.isJoining ((D.integral Φ).1 d)

variable {Φ : CompletedChordAlgebra R (Fin 3)}

theorem SameValue.refl (D : QTangleDecomposition X) : SameValue Φ D D :=
  ⟨rfl, rfl, Equiv.refl X, IsMatching.refl D, fun _ => (TangleSpace.join_refl R _ _).symm⟩

theorem SameValue.symm (h : SameValue Φ D D') : SameValue Φ D' D := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  refine ⟨h.top.symm, h.bottom.symm, π.symm, hπ.symm, fun d => ?_⟩
  rw [e d, TangleSpace.join_join R hπ.isJoining hπ.symm.isJoining
    (IsMatching.refl D).isJoining fun x => by simp]
  exact (TangleSpace.join_refl R _ _).symm

theorem SameValue.trans (h : SameValue Φ D D') (h' : SameValue Φ D' D'') :
    SameValue Φ D D'' := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  obtain ⟨ρ, hρ, e'⟩ := h'.exists_matching
  refine ⟨h.top.trans h'.top, h.bottom.trans h'.bottom, ρ.trans π, hπ.trans hρ, fun d => ?_⟩
  rw [e' d, e d, TangleSpace.join_join R hπ.isJoining hρ.isJoining (hπ.trans hρ).isJoining
    fun x => by simp]

omit [DecidableEq X] [Fintype X] in
/-- The word of slabs of a diagram, read upwards; moves of brackets leave none. -/
def slabWord (D : QTangleDecomposition X) : List (Slab TangleB.RibbonCat.sig) :=
  (D.levels.map fun l => (levelSlab l).toList).reverse.flatten

end QTangleDecomposition

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- All diagrams of the words of slabs `W` and `W'` with common boundary words have the same
value. -/
def WordsAgree (Φ : CompletedChordAlgebra R (Fin 3))
    (W W' : List (Slab TangleB.RibbonCat.sig)) : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (D : QTangleDecomposition X) (D' : QTangleDecomposition Y),
    D.slabWord = W → D'.slabWord = W' → D.top = D'.top → D.bottom = D'.bottom →
      QTangleDecomposition.SameValue Φ D D'

theorem WordsAgree.symm {Φ : CompletedChordAlgebra R (Fin 3)}
    {W W' : List (Slab TangleB.RibbonCat.sig)} (h : WordsAgree Φ W W') : WordsAgree Φ W' W :=
  fun X Y _ _ _ _ D D' hD hD' ht hb => (h Y X D' D hD' hD ht.symm hb.symm).symm

end FiniteTypeFoundations

end
