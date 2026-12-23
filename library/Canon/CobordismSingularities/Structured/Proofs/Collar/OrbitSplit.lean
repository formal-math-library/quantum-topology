import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Orbits over a base split into clopen parts

A family of equivariant maps which is bijective from the disjoint union in every degree splits the
orbits of pairs.  A simplicial set with an invariant map to the simplices of a space `B` splits so
along a locally constant function on `B`, as extended simplices are connected.

## Main definitions

* `CobordismSingularities.Collar.orbitSigma F ι`: from the disjoint union of the orbit diagrams of
  the summands to the orbit diagram.
* `CobordismSingularities.Collar.basePart p κ j`: the simplices over the part `j` of the base.

## Main results

* `CobordismSingularities.Collar.isIso_orbitSigma`: it is an isomorphism.
* `CobordismSingularities.Collar.basePart_bijective`: the parts form a splitting.
* `CobordismSingularities.Collar.isIso_orbitSigma_basePart`: so orbits split along it.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord
open CobordismLow
open CobordismLow.Local (Diagram sigmaDiagram sigmaDesc)

noncomputable section

namespace CobordismSingularities.Collar

section Sigma

variable {N : ℕ} {G : SSet.{0}} [GrpObj G] {F : Diagram N}
  [∀ d, ModObj G (F.obj d)] [∀ d d' (f : d ⟶ d'), IsModHom G (F.map f)]
  {J : Type} {S : SSet.{0}} [ModObj G S] {T : J → SSet.{0}} [∀ j, ModObj G (T j)]

omit [∀ d d' (f : d ⟶ d'), IsModHom G (F.map f)] in
/-- The identity of a diagram with actions is equivariant. -/
theorem isModHom_id_app (d : Local.Index N) : IsModHom G ((𝟙 F : F ⟶ F).app d) :=
  CobordismLow.isModHom_id

attribute [local instance] isModHom_id_app

variable (F) in
/-- The disjoint union of the orbit diagrams of the summands, mapped to the orbit diagram. -/
def orbitSigma (ι : ∀ j, T j ⟶ S) [∀ j, IsModHom G (ι j)] :
    sigmaDiagram (fun j ↦ PairOrbit.diagram G F (T j)) ⟶ PairOrbit.diagram G F S :=
  sigmaDesc fun j ↦ PairOrbit.map (𝟙 F) (ι j)

/-- **Orbits of pairs split along a splitting of the space.** -/
theorem isIso_orbitSigma (ι : ∀ j, T j ⟶ S) [∀ j, IsModHom G (ι j)]
    (h : ∀ c, Function.Bijective fun z : Σ j, (T j).obj c ↦ (ι z.1).app c z.2) :
    IsIso (orbitSigma (G := G) F ι) := by
  have : ∀ d, IsIso ((orbitSigma (G := G) F ι).app d) := fun d ↦ by
    have : ∀ c, IsIso (((orbitSigma (G := G) F ι).app d).app c) := fun c ↦ by
      refine (isIso_iff_bijective _).2 ?_
      let e := Equiv.ofBijective _ (h c)
      have he : ∀ (j : J) (s : (T j).obj c) (g : G.obj c),
          e.symm (smulApp G S g ((ι j).app c s)) = ⟨j, smulApp G (T j) g s⟩ := fun j s g ↦
        e.symm_apply_eq.2 (CobordismLow.app_smulApp (ι j) g s).symm
      let inv : Quot (PairOrbit.Rel G F S d c) →
          Σ j, Quot (PairOrbit.Rel G F (T j) d c) :=
        Quot.lift (fun z ↦ ⟨(e.symm z.2).1, Quot.mk _ (z.1, (e.symm z.2).2)⟩) (by
          rintro ⟨x, s⟩ _ ⟨g, rfl⟩
          obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective s
          dsimp only
          rw [e.symm_apply_apply, show e ⟨j, s⟩ = (ι j).app c s from rfl, he]
          exact congrArg (Sigma.mk j) (Quot.sound ⟨g, rfl⟩))
      refine Function.bijective_iff_has_inverse.2 ⟨inv, fun ⟨j, z⟩ ↦ ?_, fun z ↦ ?_⟩
      · induction z using Quot.ind with
        | _ z =>
          have hz : e.symm ((ι j).app c z.2) = ⟨j, z.2⟩ := e.symm_apply_eq.2 rfl
          exact congrArg (fun y : Σ i, (T i).obj c ↦
            (⟨y.1, Quot.mk _ (z.1, y.2)⟩ : Σ i, Quot (PairOrbit.Rel G F (T i) d c))) hz
      · induction z using Quot.ind with
        | _ z => exact congrArg (fun y ↦ Quot.mk _ (z.1, y)) (e.apply_symm_apply z.2)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end Sigma

section Base

variable {B J : Type} [TopologicalSpace B] [TopologicalSpace J] [DiscreteTopology J]
  {S : SSet.{0}} (p : S ⟶ extComplex B) (κ : C(B, J))

/-- The simplices over the part `j` of the base. -/
def basePart (j : J) : S.Subcomplex where
  obj c := {s | ∀ x : ExtSimplex c.unop.len,
    κ ((show C(ExtSimplex c.unop.len, B) from p.app c s) x) = j}
  map {c c'} θ s hs x := by
    rw [show p.app c' (S.map θ s) = (extComplex B).map θ (p.app c s) from
      NatTrans.naturality_apply p θ s]
    exact hs _

/-- The parts of the base split the simplices, as extended simplices are connected. -/
theorem basePart_bijective (c : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : Σ j, (basePart p κ j : SSet.{0}).obj c ↦
      (basePart p κ z.1).ι.app c z.2 := by
  have := ExtSimplex.preconnectedSpace c.unop.len
  refine ⟨?_, fun s ↦ ?_⟩
  · rintro ⟨i, s, hs⟩ ⟨j, s', hs'⟩ (e : s = s')
    subst e
    obtain rfl : i = j :=
      (hs (ExtSimplex.vertex 0)).symm.trans (hs' (ExtSimplex.vertex 0))
    rfl
  · let f : C(ExtSimplex c.unop.len, J) :=
      κ.comp (show C(ExtSimplex c.unop.len, B) from p.app c s)
    exact ⟨⟨f (ExtSimplex.vertex 0), s, fun x ↦
      PreconnectedSpace.constant inferInstance f.continuous⟩, rfl⟩

variable {G : SSet.{0}} [GrpObj G] [ModObj G S]

omit [DiscreteTopology J] in
/-- The parts of the base are stable when the map to it is invariant. -/
theorem isStable_basePart (hp : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (s : S.obj c),
    p.app c (smulApp G S g s) = p.app c s) (j : J) : IsStable G (basePart p κ j) :=
  fun c g s hs x ↦ by rw [hp c g s]; exact hs x

/-- **Orbits of pairs split over the clopen parts of the base.** -/
theorem isIso_orbitSigma_basePart {N : ℕ} (F : Diagram N) [∀ d, ModObj G (F.obj d)]
    [∀ d d' (f : d ⟶ d'), IsModHom G (F.map f)]
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (s : S.obj c),
      p.app c (smulApp G S g s) = p.app c s) :
    letI := fun j ↦ (isStable_basePart p κ hp j).modObj
    haveI := fun j ↦ (isStable_basePart p κ hp j).isModHom_ι
    IsIso (orbitSigma (G := G) F fun j ↦ (basePart p κ j).ι) :=
  letI := fun j ↦ (isStable_basePart p κ hp j).modObj
  haveI := fun j ↦ (isStable_basePart p κ hp j).isModHom_ι
  isIso_orbitSigma _ (basePart_bijective p κ)

end Base

end CobordismSingularities.Collar

end
