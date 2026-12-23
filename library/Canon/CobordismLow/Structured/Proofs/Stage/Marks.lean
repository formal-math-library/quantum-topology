import Canon.CobordismLow.Structured.Proofs.Stage.Points
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Simplex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexCover

/-!
# Marked simplices and the locally marked subdiagram

The simplices of a diagram together with chains of marks form a diagram, isomorphic to the
diagonal of the marked points.  When simplices can be pulled back along continuous maps of
parameters, the simplices which are marked near each parameter form a subdiagram, and the
diagram with chains of marks maps to it by a levelwise weak equivalence as soon as the marks
valid on each simplex have a contractible nerve.

## Main definitions

* `CobordismLow.Local.Pullbacks X`: pullbacks of simplices along continuous maps of parameters.
* `CobordismLow.Local.markDiagram V`: the simplices with chains of marks.
* `CobordismLow.Local.locallyMarked pl V`: the simplices marked near each parameter.
* `CobordismLow.Local.subMarking Y`: a subdiagram as a condition not depending on the mark.

## Main results

* `CobordismLow.Local.isWeakEquivalence_markToLocally`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set HigherCat
open CartesianMonoidalCategory (fst snd)

namespace CobordismLow.Local

variable {N : ℕ}

/-- Pullbacks of the simplices of a diagram along continuous maps of topological simplices,
extending the simplicial maps and commuting with the maps of the diagram. -/
structure Pullbacks (X : Diagram N) where
  /-- The pullback. -/
  pull : ∀ {d : Index N} {a b : ℕ}, C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b) →
    (X.obj d) _⦋b⦌ → (X.obj d) _⦋a⦌
  pull_map : ∀ {d : Index N} {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (σ : (X.obj d) _⦋b⦌),
    pull (Canon.TopologicalSimplex.map α) σ = (X.obj d).map α.op σ
  pull_pull : ∀ {d : Index N} {a b c : ℕ}
    (v : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (u : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex c)) (σ : (X.obj d) _⦋c⦌),
    pull v (pull u σ) = pull (u.comp v) σ
  map_pull : ∀ {d d' : Index N} (f : d ⟶ d') {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b)) (σ : (X.obj d) _⦋b⦌),
    (X.map f).app (op ⦋a⦌) (pull u σ) = pull u ((X.map f).app (op ⦋b⦌) σ)

variable {X : Diagram N} {P : Type}

/-- A subdiagram as a condition on marked simplices which does not depend on the mark. -/
def subMarking (Y : Sub X) : StableMarking X P where
  Holds y _ := Y.Mem y
  pull f _ _ h := Y.mem_map f h
  map u _ _ _ h := Y.mem_app u h

/-- A subdiagram and one mark, as a condition on marked simplices. -/
def topMarking (Y : Sub X) (top : P) : StableMarking X P where
  Holds y S := Y.Mem y ∧ S = top
  pull f _ _ h := ⟨Y.mem_map f h.1, h.2⟩
  map u _ _ _ h := ⟨Y.mem_app u h.1, h.2⟩

variable [PartialOrder P] (V : StableMarking X P)

/-- The simplices on which a mark is valid. -/
def markPart (d : Index N) (S : P) : (X.obj d).Subcomplex where
  obj _ := {σ | V.Holds σ S}
  map f _ h := V.pull f h

/-- The valid parts indexed by the vertices of the nerve of the marks. -/
abbrev markFamily (d : Index N) : (nerve P) _⦋0⦌ → (X.obj d).Subcomplex :=
  fun t ↦ markPart V d (t.obj 0)

/-- The simplices with chains of marks all valid on them. -/
def markSub : Sub (X ⋙ tensorLeft (nerve P)) where
  set d := SSet.mappingSimplex (markFamily V d)
  map_mem u _ _ h i := V.map u (h i)

/-- The simplices with chains of valid marks, as a diagram. -/
abbrev markDiagram : Diagram N := (markSub V).toDiagram

/-- Forgetting the marks. -/
def markProjection : markDiagram V ⟶ X :=
  (markSub V).ι ≫ { app := fun d ↦ snd (nerve P) (X.obj d)
                    naturality := fun _ _ _ ↦ CartesianMonoidalCategory.whiskerLeft_snd _ _ }

/-- The diagonal of the marked points as chains of marks with a simplex. -/
noncomputable def pointsToMarks : diagonal.obj (pointDiagram V) ⟶ markDiagram V :=
  Sub.lift (pointsToChains V) (markSub V) fun {d L} z ↦
    (exists_pointsToChains_iff (V := V) (d := d) (n := L.unop.len) _).1 ⟨z, rfl⟩

/-- The diagonal of the marked points is the diagram of simplices with chains of valid marks. -/
instance isIso_pointsToMarks : IsIso (pointsToMarks V) := by
  refine isIso_of_bijective _ fun d L ↦ ⟨fun z z' e ↦ ?_, ?_⟩
  · exact injective_pointsToChains d L (congrArg Subtype.val e)
  · rintro ⟨p, hp⟩
    obtain ⟨z, hz⟩ := (exists_pointsToChains_iff (V := V) (d := d) (n := L.unop.len) p).2 hp
    exact ⟨z, Subtype.ext hz⟩

variable (pl : Pullbacks X)

/-- A simplex is marked near each parameter: some mark is valid on its pullbacks into some
neighbourhood. -/
def IsLocallyMarked {d : Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌) : Prop :=
  ∀ x : Canon.TopologicalSimplex n, ∃ (S : P) (O : Set (Canon.TopologicalSimplex n)),
    IsOpen O ∧ x ∈ O ∧ ∀ {m : ℕ} (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)),
      range u ⊆ O → V.Holds (pl.pull u σ) S

omit [PartialOrder P] in
/-- Being marked near each parameter is kept by pullbacks. -/
theorem IsLocallyMarked.pull {d : Index N} {m n : ℕ} {σ : (X.obj d) _⦋n⦌}
    (h : IsLocallyMarked V pl σ)
    (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)) :
    IsLocallyMarked V pl (pl.pull u σ) := fun x ↦ by
  obtain ⟨S, O, hO, hx, hS⟩ := h (u x)
  refine ⟨S, u ⁻¹' O, hO.preimage u.continuous, hx, fun v hv ↦ ?_⟩
  rw [pl.pull_pull]
  refine hS _ ?_
  rintro _ ⟨y, rfl⟩
  exact hv ⟨y, rfl⟩

omit [PartialOrder P] in
/-- Being marked near each parameter is kept by maps of indices. -/
theorem IsLocallyMarked.map {d d' : Index N} (f : d ⟶ d') {n : ℕ} {σ : (X.obj d) _⦋n⦌}
    (h : IsLocallyMarked V pl σ) :
    IsLocallyMarked V pl ((X.map f).app (op ⦋n⦌) σ) := fun x ↦ by
  obtain ⟨S, O, hO, hx, hS⟩ := h x
  refine ⟨S, O, hO, hx, fun u hu ↦ ?_⟩
  rw [← pl.map_pull]
  exact V.map f (hS u hu)

/-- The simplices marked near each parameter. -/
def locallyMarked : Sub X :=
  Sub.ofMem (fun {_ L} σ ↦ IsLocallyMarked V pl (n := L.unop.len) σ)
    (fun {d L L'} f σ h ↦ by
      rw [show (X.obj d).map f σ =
        pl.pull (Canon.TopologicalSimplex.map (a := L'.unop) (b := L.unop) f.unop) σ from
          (pl.pull_map (a := L'.unop.len) (b := L.unop.len) f.unop σ).symm]
      exact h.pull V pl _)
    fun f _ _ h ↦ h.map V pl f

omit [PartialOrder P] in
/-- A valid simplex is marked near each parameter when validity is kept by pullbacks. -/
theorem le_locallyMarked (hpull : ∀ {d : Index N} {m n : ℕ}
      (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)) {σ : (X.obj d) _⦋n⦌} {S : P},
      V.Holds σ S → V.Holds (pl.pull u σ) S)
    {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P} (h : V.Holds σ S) :
    (locallyMarked V pl).Mem σ :=
  fun _ ↦ ⟨S, univ, isOpen_univ, mem_univ _, fun u _ ↦ hpull (n := L.unop.len) u h⟩

/-- The nerve of the marks valid on a simplex is the part of the index at that simplex. -/
def validNerveIso {d : Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌) :
    nerve {S : P // V.Holds σ S} ≅ (SSet.indexPart (markFamily V d) σ : SSet.{0}) :=
  { hom :=
      { app := fun L ↦ ↾fun x ↦
          ⟨(nerveMap (Monotone.functor (f := Subtype.val) fun (_ _ : {S : P // V.Holds σ S}) h ↦
            h)).app L x, fun i ↦ (x.obj i).2⟩
        naturality := fun _ _ _ ↦ rfl }
    inv :=
      { app := fun L ↦ ↾fun x ↦
          { obj := fun i ↦ (⟨x.1.obj i, x.2 i⟩ : {S : P // V.Holds σ S})
            map := fun f ↦ homOfLE (leOfHom (x.1.map f)) }
        naturality := fun _ _ _ ↦ rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

variable (hpull : ∀ {d : Index N} {m n : ℕ}
  (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)) {σ : (X.obj d) _⦋n⦌} {S : P},
  V.Holds σ S → V.Holds (pl.pull u σ) S)

/-- Forgetting the marks, into the simplices marked near each parameter. -/
def markToLocally : markDiagram V ⟶ (locallyMarked V pl).toDiagram :=
  Sub.lift (markProjection V) (locallyMarked V pl) fun z ↦ le_locallyMarked V pl hpull (z.2 0)

/-- When the marks valid on each simplex have a contractible nerve, forgetting the marks is a
weak equivalence at each index. -/
theorem isWeakEquivalence_markToLocally (hcontr : ∀ {d : Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌)
      (S : P), V.Holds σ S → Canon.IsContractibleSSet (nerve {S : P // V.Holds σ S}))
    (d : Index N) : Canon.IsWeakEquivalence ((markToLocally V pl hpull).app d) := by
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {l n} u σ ↦ pl.pull u σ) (fun α σ ↦ pl.pull_map α σ)
    (fun v u σ ↦ pl.pull_pull v u σ) (markFamily V d) ((locallyMarked V pl).set d)
    (fun t ↦ fun L σ hσ ↦ le_locallyMarked V pl hpull hσ)
    (fun u σ h ↦ IsLocallyMarked.pull V pl h u) (fun t {l n} u σ h ↦ hpull u h)
    (fun {n} σ hσ x ↦ ?_) fun {n} σ t ht ↦ ?_
  · obtain ⟨S, O, hO, hx, hS⟩ := hσ x
    exact ⟨ComposableArrows.mk₀ S, O, hO, hx, fun {l} u hu ↦ hS u hu⟩
  · have h := hcontr σ (t.obj 0) ht
    have h' : Canon.IsWeakEquivalence (terminal.from (nerve {S : P // V.Holds σ S})) := by
      have := h.comp (Canon.IsWeakEquivalence.of_isIso
        (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
      rwa [terminalIsTerminal.hom_ext (_ ≫ _) (terminal.from _)] at this
    have := (Canon.IsWeakEquivalence.of_isIso (validNerveIso V σ).inv).comp h'
    rwa [terminal.comp_from] at this

end CobordismLow.Local
