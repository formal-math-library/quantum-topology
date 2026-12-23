/-
Paths of strings, drawn with a numbered family of curves.
-/
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# Numbered families of curves

Each curve of a family on the boundary of the thickened one-skeleton starts at a point of its own,
and there are finitely many points. So the curves can be numbered, and every path that is drawn with
the help of the family is one that is drawn with the help of the numbered family. Its string
operators stay the same, as they depend on the points and the chords alone. If the family contains
the curves of the two-cells, then so does the numbered family.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_fin`: every path is one for a numbered family.
-/

open CombinatorialMapB LatticeConjectures

universe u

variable {M D : Type u} {V E F P Q : Type*}

/-- The curves of a family, listed by another set. -/
def LatticeConjectures.PlaquetteCurves.reindex [Finite D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {Q' : Type*} (K : PlaquetteCurves Γ Q) (e : Q' ≃ Q) :
    PlaquetteCurves Γ Q' where
  __ := K
  start p := K.start (e p)
  start_mid p := K.start_mid (e p)
  cover x := (e.existsUnique_congr fun _ => Iff.rfl).2 (K.cover x)

/-- **Every path is one for a numbered family of curves**, with the same ends and the same string
operators. The numbered family contains the curves `L`, as the given one does. -/
theorem FurtherNotions.BoundaryStrings.StringPath.exists_fin [Fintype M] [DecidableEq M] [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}
    (C : StringPath K) (hK : ∃ f, IsSubsystem i L K f) :
    ∃ (n : ℕ) (K' : PlaquetteCurves Γ (Fin n)) (i' : P → Fin n) (C' : StringPath K'),
      (∃ f, IsSubsystem i' L K' f) ∧ C'.source = C.source ∧ C'.target = C.target ∧
      (C'.stop = C'.start ↔ C.stop = C.start) ∧
      ∀ {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M},
        C'.op T B b s = C.op T B b s := by
  have : Finite Q := Finite.of_injective K.start fun p q h =>
    (K.cover (K.start p)).unique ⟨0, .inl rfl⟩ ⟨0, .inl h.symm⟩
  obtain ⟨f, hchord, hjoin, hstart⟩ := hK
  let e := Finite.equivFin Q
  exact ⟨_, K.reindex e.symm, e ∘ i, { C with }, ⟨f, hchord, hjoin, fun p => (hstart p).trans
    (congrArg K.start (e.symm_apply_apply (i p)).symm)⟩, rfl, rfl, Iff.rfl, rfl⟩
