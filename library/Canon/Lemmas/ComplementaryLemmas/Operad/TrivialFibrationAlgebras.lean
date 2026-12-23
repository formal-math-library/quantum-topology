import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.Lemmas.ComplementaryLemmas.Operad.TrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.Links3.InfinityCat.OverMaps
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Algebras in a trivial fibration over an infinity-operad

All functors over the base to the source of a trivial fibration keep inert edges, and any two are
the ends of an edge. So every functor over the base is an algebra, every algebra is trivial, and any
two algebras are the ends of an augmentation.

## Main results

* `ComplementaryLemmas.OverTrivialFibration.edgePreservingFunctors_eq_top`: functors keep inert edges.
* `ComplementaryLemmas.OverTrivialFibration.exists_augmentation`: any two algebras are the ends of an
  augmentation.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.OverTrivialFibration

variable {A C O : SSet.{u}} {q : C ⟶ O} {pO : O ⟶ finPointedNerve.{u}} {f : A ⟶ O}

/-- An edge of the source of a trivial fibration is inert when its image is. -/
theorem isInertOver_of_trivialFibrations (hq : trivialFibrations q) {e : C _⦋1⦌}
    (he : IsInertOver pO (q.app _ e)) : IsInertOver (q ≫ pO) e :=
  ⟨he.1, (isCocartesianEdge_comp_iff hq pO e).2 he.2⟩

/-- The functor of a vertex of the simplicial set of functors over the base lies over the base. -/
theorem toHom_comp (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom v ≫ q = f := by
  rw [Published3.OverMaps.toHom_eq, Category.assoc, Published3.OverMaps.toMap_comp, lift_fst_assoc,
    Category.id_comp]

/-- The values of functors over the base lie over the base. -/
theorem fst_comp_evalAt_comp (f : A ⟶ O) (q : C ⟶ O) (a : A _⦋0⦌) :
    ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _) ≫ evalAt C a) ≫ q =
      SSet.const (f.app _ a) := by
  have h : relativeFunctorSpace.eval f q a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ evalAt C a :=
    pullback.lift_fst _ _ _
  rw [← h, Category.assoc, pullback.condition, comp_const, comp_const]

/-- Every functor over the base to the source of a trivial fibration keeps inert edges. -/
theorem edgePreservingFunctors_eq_top (hq : trivialFibrations q) {IA : A _⦋1⦌ → Prop}
    (h : ∀ e, IA e → IsInertOver pO (f.app _ e)) :
    edgePreservingFunctors f q IA (IsInertOver (q ≫ pO)) = ⊤ :=
  top_le_iff.1 (le_sSup fun v _ e he => isInertOver_of_trivialFibrations hq
    ((congrArg (fun φ => IsInertOver pO (φ.app (op ⦋1⦌) e)) (toHom_comp v)).mpr (h e he)))

/-- The vertex of a functor over the base. -/
def functorVertex (F : A ⟶ C) (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  (Published3.OverMaps.equiv f q ⦋0⦌).symm ⟨fst _ _ ≫ F, by rw [Category.assoc, hF]⟩

/-- The functor of that vertex. -/
theorem toHom_functorVertex (F : A ⟶ C) (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (functorVertex F hF) = F := by
  rw [Published3.OverMaps.toHom_eq]
  refine (congrArg (_ ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply
    (Published3.OverMaps.equiv f q ⦋0⦌) ⟨fst _ _ ≫ F, by rw [Category.assoc, hF]⟩))).trans ?_
  exact (lift_fst_assoc _ _ _).trans (Category.id_comp F)

/-- Two functors over the base to the source of a trivial fibration are the ends of an edge. -/
theorem exists_edge_relativeFunctorSpace (hq : trivialFibrations q)
    (v w : (relativeFunctorSpace f q) _⦋0⦌) : ∃ e : (relativeFunctorSpace f q) _⦋1⦌,
      (relativeFunctorSpace f q).δ 1 e = v ∧ (relativeFunctorSpace f q).δ 0 e = w := by
  have h : trivialFibrations (pullback.snd _ _ : relativeFunctorSpace f q ⟶ Δ[0]) :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _)
      (trivialFibrations_ihom_map hq A)
  obtain ⟨e, h₁, h₀, -⟩ := exists_edge_of_trivialFibrations h
    (g := (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) (x := v) (y := w)
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  exact ⟨e, h₁, h₀⟩

/-- Every functor over the base to the source of a trivial fibration is an algebra. -/
theorem algebraObjects_eq_top (hq : trivialFibrations q) : algebraObjects q pO = ⊤ :=
  edgePreservingFunctors_eq_top hq fun _ he => he

/-- The algebra of a functor over the base. -/
def algebraOf (hq : trivialFibrations q) (F : O ⟶ C) (hF : F ≫ q = 𝟙 O) :
    (algebraObjects q pO : SSet.{u}) _⦋0⦌ :=
  ⟨functorVertex F hF, by
    rw [algebraObjects_eq_top hq]
    trivial⟩

/-- The functor of that algebra. -/
theorem toHom_algebraOf (hq : trivialFibrations q) (F : O ⟶ C) (hF : F ≫ q = 𝟙 O) :
    relativeFunctorSpace.toHom ((algebraObjects q pO).ι.app _ (algebraOf hq F hF)) = F :=
  toHom_functorVertex F hF

/-- Any two algebras in the source of a trivial fibration are the ends of an augmentation. -/
theorem exists_augmentation (hq : trivialFibrations q)
    (a b : (algebraObjects q pO : SSet.{u}) _⦋0⦌) :
    ∃ f : (augmentedAlgebras q pO : SSet.{u}) _⦋0⦌,
      (evalArrow _ 0).app _ ((augmentedAlgebras q pO).ι.app _ f) = a ∧
        (evalArrow _ 1).app _ ((augmentedAlgebras q pO).ι.app _ f) = b := by
  obtain ⟨e, h₁, h₀⟩ := exists_edge_relativeFunctorSpace hq a.1 b.1
  have he : e ∈ (algebraObjects q pO).obj _ := by
    rw [algebraObjects_eq_top hq]
    trivial
  exact ⟨⟨ArrowVertex.ofEdge ⟨e, he⟩, fun _ _ _ => isCocartesianEdge_of_trivialFibrations hq _⟩,
    (ArrowVertex.evalAt_zero_app _).trans ((congrArg ((algebraObjects q pO : SSet.{u}).δ 1)
      (ArrowVertex.edgeOfArrowVertex_ofEdge _)).trans (Subtype.ext h₁)),
    (ArrowVertex.evalAt_one_app _).trans ((congrArg ((algebraObjects q pO : SSet.{u}).δ 0)
      (ArrowVertex.edgeOfArrowVertex_ofEdge _)).trans (Subtype.ext h₀))⟩

end ComplementaryLemmas.OverTrivialFibration
