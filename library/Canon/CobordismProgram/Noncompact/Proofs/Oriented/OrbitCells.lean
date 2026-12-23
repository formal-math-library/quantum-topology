import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Orbits of cells with a space of parameters

A simplicial group acts freely on `P` and acts on a space of parameters `Q` all of whose
boundaries have fillers.  For a diagram `A` with no action, the orbits of `A × Q` paired with `P`
are `A` times the orbits of `P`, up to levelwise weak equivalence, by an equivariant map from `P`
to `Q`.  So cells with parameters `Q` become, in the orbits, cells with parameters the orbits of
`P`.

## Main definitions

* `CobordismProgram.Oriented.paramModObj`: the action through the parameters.
* `CobordismProgram.Oriented.cellOrbits`: the comparison.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_cellOrbits_app`: it is a levelwise equivalence.
* `CobordismProgram.Oriented.cellOrbits_natural`: it is natural in the diagram.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Diagram Index)

noncomputable section

namespace CobordismProgram.Oriented

variable {N : ℕ} {G P Q : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Q]

/-- The action of a simplicial group on a product through the second factor. -/
@[instance_reducible]
def paramModObj (A : Diagram N) (d : Index N) : ModObj G ((A ⋙ tensorRight Q).obj d) where
  smul :=
    { app := fun L ↦ ↾fun z ↦ (z.2.1, smulApp G Q z.1 z.2.2)
      naturality := fun L L' f ↦ by
        ext ⟨g, a, q⟩
        exact Prod.ext rfl (map_smulApp G Q f g q).symm }
  one_smul := by
    ext L ⟨u, a, q⟩
    exact Prod.ext rfl (oneApp_smulApp G Q q)
  mul_smul := by
    ext L ⟨⟨g, h⟩, a, q⟩
    exact Prod.ext rfl (mulApp_smulApp G Q g h q)

attribute [local instance] paramModObj

/-- The maps of a diagram times the parameters are equivariant. -/
theorem isModHom_param_map (A : Diagram N) {d d' : Index N} (f : d ⟶ d') :
    IsModHom G ((A ⋙ tensorRight Q).map f) :=
  (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ ↦ rfl

attribute [local instance] isModHom_param_map

/-- A map of diagrams times the parameters is equivariant. -/
theorem isModHom_param_whiskerRight {A B : Diagram N} (t : A ⟶ B) (d : Index N) :
    IsModHom G ((Functor.whiskerRight t (tensorRight Q)).app d) :=
  (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ ↦ rfl

attribute [local instance] isModHom_param_whiskerRight

variable (h : P ⟶ Q) [IsModHom G h]

/-- A cell with a parameter in the orbits of `P`, as an orbit of a cell with a parameter in `Q`
paired with a simplex of `P`. -/
def cellOrbits (A : Diagram N) :
    A ⋙ tensorRight (orbitSSet G P) ⟶ CobordismLow.PairOrbit.diagram G (A ⋙ tensorRight Q) P where
  app d :=
    { app := fun L ↦ ↾fun z ↦ Quot.lift
        (fun p ↦ Quot.mk (CobordismLow.PairOrbit.Rel G (A ⋙ tensorRight Q) P d L)
          (((z.1, h.app L p) : ((A ⋙ tensorRight Q).obj d).obj L), p))
        (fun p _ ⟨g, hg⟩ ↦ Quot.sound ⟨g, by
          subst hg
          exact Prod.ext (Prod.ext rfl (CobordismLow.app_smulApp h g p)) rfl⟩) z.2
      naturality := fun L L' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        obtain ⟨a, u⟩ := z
        induction u using Quot.ind with
        | _ p =>
          exact congrArg (Quot.mk _)
            (Prod.ext (Prod.ext rfl (NatTrans.naturality_apply h f p)) rfl) }
  naturality d d' f := by
    ext L ⟨a, u⟩
    induction u using Quot.ind with
    | _ p => rfl

/-- The comparison is natural in the diagram. -/
theorem cellOrbits_natural {A B : Diagram N} (t : A ⟶ B) [IsModHom G (𝟙 P)] :
    Functor.whiskerRight t (tensorRight (orbitSSet G P)) ≫ cellOrbits h B =
      cellOrbits h A ≫ CobordismLow.PairOrbit.map (G := G)
        (Functor.whiskerRight t (tensorRight Q)) (𝟙 P) := by
  ext d L ⟨a, u⟩
  induction u using Quot.ind with
  | _ p => rfl

/-- The orbits of a product with the parameters as a product with orbits of pairs. -/
def prodOrbits (A : Diagram N) (d : Index N) :
    A.obj d ⊗ orbitProd G P Q ⟶
      (CobordismLow.PairOrbit.diagram G (A ⋙ tensorRight Q) P).obj d :=
  letI := tensorModObj G P Q
  { app := fun L ↦ ↾fun z ↦ Quot.lift
      (fun w : (P ⊗ Q).obj L ↦ Quot.mk (CobordismLow.PairOrbit.Rel G (A ⋙ tensorRight Q) P d L)
        (((z.1, w.2) : ((A ⋙ tensorRight Q).obj d).obj L), w.1))
      (fun w _ ⟨g, hg⟩ ↦ Quot.sound ⟨g, by
        subst hg
        rfl⟩) z.2
    naturality := fun L L' f ↦ by
      ext ⟨a, u⟩
      induction u using Quot.ind with
      | _ p => rfl }

/-- The orbits of a product with the parameters are the product with the orbits of pairs. -/
theorem isIso_prodOrbits (A : Diagram N) (d : Index N) :
    IsIso (prodOrbits (G := G) (P := P) (Q := Q) A d) := by
  let _ := tensorModObj G P Q
  have : ∀ L, IsIso ((prodOrbits (G := G) (P := P) (Q := Q) A d).app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun ⟨a, u⟩ ⟨a', u'⟩ e ↦ ?_, fun z ↦ ?_⟩
    · induction u using Quot.ind with
      | _ w =>
        induction u' using Quot.ind with
        | _ w' =>
          have key : ∀ v v', Quot.mk (CobordismLow.PairOrbit.Rel G (A ⋙ tensorRight Q) P d L) v =
              Quot.mk (CobordismLow.PairOrbit.Rel G (A ⋙ tensorRight Q) P d L) v' →
                ((v.1.1, Quot.mk (orbitRel G (P ⊗ Q) L) (v.2, v.1.2)) :
                  (A.obj d ⊗ orbitProd G P Q).obj L) =
                    (v'.1.1, Quot.mk (orbitRel G (P ⊗ Q) L) (v'.2, v'.1.2)) := fun v v' hv ↦
            congrArg (Quot.lift (fun v ↦ ((v.1.1, Quot.mk (orbitRel G (P ⊗ Q) L) (v.2, v.1.2)) :
              (A.obj d ⊗ orbitProd G P Q).obj L)) (by
                rintro ⟨⟨b, q⟩, p⟩ _ ⟨g, rfl⟩
                exact Prod.ext rfl (Quot.sound ⟨g, rfl⟩))) hv
          exact key ((a, w.2), w.1) ((a', w'.2), w'.1) e
    · induction z using Quot.ind with
      | _ v => exact ⟨(v.1.1, Quot.mk _ (v.2, v.1.2)), rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- **Cells with parameters become cells with parameters the orbits**: the comparison is a weak
equivalence in every index, when the action on `P` is free and boundaries in `Q` have fillers. -/
theorem isWeakEquivalence_cellOrbits_app
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G P g p)
    (hQ : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ Q), ∃ g : Δ[n] ⟶ Q, ∂Δ[n].ι ≫ g = f)
    (A : Diagram N) (d : Index N) :
    IsWeakEquivalence ((cellOrbits (G := G) h A).app d) := by
  let _ := tensorModObj G P Q
  let σ : orbitSSet G P ⟶ orbitProd G P Q :=
    { app := fun L ↦ ↾Quot.lift (fun p ↦ orbitPair G P Q p (h.app L p))
        (fun p _ ⟨g, hg⟩ ↦ by
          subst hg
          rw [CobordismLow.app_smulApp (G := G) h, orbitPair_smul])
      naturality := fun L L' f ↦ by
        ext u
        induction u using Quot.ind with
        | _ p => exact congrArg (orbitPair G P Q _) (NatTrans.naturality_apply h f p) }
  have hσ : σ ≫ orbitFst G P Q = 𝟙 _ := by
    ext L u
    induction u using Quot.ind with
    | _ p => rfl
  have hfst : IsWeakEquivalence (orbitFst G P Q) := CobordismLow.isWeakEquivalence_of_rlp
    fun i _ ↦ rlp_monomorphisms_orbitFst hfree hQ i
      (MorphismProperty.monomorphisms.infer_property i)
  have hσw : IsWeakEquivalence σ := hfst.of_comp_right (hσ ▸ isWeakEquivalence_of_isIso _)
  have e : (cellOrbits h A).app d = A.obj d ◁ σ ≫ prodOrbits A d := by
    ext L ⟨a, u⟩
    induction u using Quot.ind with
    | _ p => rfl
  rw [e]
  have := isIso_prodOrbits (G := G) (P := P) (Q := Q) A d
  exact (hσw.tensor_left _).comp (isWeakEquivalence_of_isIso _)

end CobordismProgram.Oriented
