import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal


universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

def IsNUpleSegalSpace (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  ∀ (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ), SimplicialObject.IsSegalSpace
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X ⋙
      DeltaGenerated.deltaGeneratedToTop)

variable (n) in
abbrev NUpleSegalSpace := ObjectProperty.FullSubcategory (IsNUpleSegalSpace.{u} (n := n))

abbrev globSlice (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ)
    (X : NFoldSimplicialObject n DeltaGenerated.{u}) : NFoldSimplicialObject n DeltaGenerated.{u} :=
  Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
    (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙ X

def SatisfiesCSS (p : Fin n) (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  ∀ k : Fin n → SimplexCategoryᵒᵖ, SimplicialObject.IsCompleteSegalSpace
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj
      (if j < p then k j else op ⦋0⦌)) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop)

def SatisfiesSC (p : Fin n) (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  ∀ k : Fin n → SimplexCategoryᵒᵖ, (∀ ⦃a b : Fin n → SimplexCategoryᵒᵖ⦄ (φ : a ⟶ b),
    IsIso ((globSlice p k X).map φ)) ∧ ∀ a, DiscreteTopology ((globSlice p k X).obj a)

def IsHybrid (m : ℕ) (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  IsSegalSpace X ∧ (∀ p : Fin n, m ≤ p.val → SatisfiesCSS p X) ∧
    ∀ p : Fin n, p.val < m → SatisfiesSC p X

def IsSegalNCategory (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  IsSegalSpace X ∧ ∀ p : Fin n, SatisfiesSC p X

/-- The restriction `X_{k_1,…,k_m,•,…,•}` of an (m+r)-fold simplicial space to its last `r`
indices, the first `m` being fixed at `k`. -/
abbrev lastIndices {m r : ℕ} (k : Fin m → SimplexCategoryᵒᵖ)
    (X : NFoldSimplicialObject (m + r) DeltaGenerated.{u}) :
    NFoldSimplicialObject r DeltaGenerated.{u} :=
  Functor.pi' (fun j => Fin.addCases (fun i => (Functor.const _).obj (k i))
    (fun i => Pi.eval (fun _ => SimplexCategoryᵒᵖ) i) j) ⋙ X

/-- An `m`-hybrid completion `X̂^m` of an n-fold Segal space `X` satisfying (SC_j) for `j ≤ m`,
`n = m + r`: an `m`-hybrid n-fold Segal space with a map from `X` which completes `X` in the last
`r = n - m` indices only, that is, for all values `k_1, …, k_m` of the first `m` indices the map
`X_{k_1,…,k_m,•,…,•} → X̂^m_{k_1,…,k_m,•,…,•}` is a completion of r-fold simplicial spaces.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: calaque-scheimbauer-infinity-n-cobordisms p.16
Convention: completion in the last indices is given, as in `Completion`, by its universal property in `Ho`; spaces are Delta-generated; the notion is stated for every (m+r)-fold simplicial space `X`, wider than the source, whose hypotheses on `X` are needed only for existence. -/
structure HybridCompletion (m : ℕ) {r : ℕ}
    (X : NFoldSimplicialObject (m + r) DeltaGenerated.{u}) where
  /-- The m-hybrid completion `X̂^m`. -/
  obj : NFoldSimplicialObject (m + r) DeltaGenerated.{u}
  /-- `X̂^m` is an m-hybrid n-fold Segal space. -/
  isHybrid : IsHybrid m obj
  /-- The completion map `X → X̂^m`. -/
  map : X ⟶ obj
  /-- At every value `k` of the first `m` indices the map is universal in `Ho` among the maps to
  complete r-fold Segal spaces: it completes the last `r` indices. -/
  bijective : ∀ (k : Fin m → SimplexCategoryᵒᵖ) (D : InftyNCategory.{u} r), Function.Bijective
    fun g : (levelwiseWeakEquivalences r).Q.obj (lastIndices k obj) ⟶
        (levelwiseWeakEquivalences r).Q.obj D.obj =>
      (levelwiseWeakEquivalences r).Q.map (Functor.whiskerLeft _ map) ≫ g

structure SegalCoreflection (X : NFoldSimplicialObject n DeltaGenerated.{u}) where
  obj : NFoldSimplicialObject n DeltaGenerated.{u}
  isSegalSpace : IsSegalSpace obj
  map : obj ⟶ X
  bijective : ∀ Y : NFoldSimplicialObject n DeltaGenerated.{u}, IsSegalSpace Y →
    Function.Bijective fun g : (levelwiseWeakEquivalences n).Q.obj Y ⟶
        (levelwiseWeakEquivalences n).Q.obj obj => g ≫ (levelwiseWeakEquivalences n).Q.map map

def segalLocalWeakEquivalences (P : ObjectProperty (NFoldSimplicialObject n DeltaGenerated.{0})) :
    MorphismProperty ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}) := fun _ _ f =>
  ∀ Z, SimplicialPresheaf.injectiveFibrations _ (terminal.from Z) →
    P (Z ⋙ SSet.toTop ⋙ TopCat.toDeltaGenerated) →
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f Z)

def segalModelStructure (cof : MorphismProperty ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}))
    (P : ObjectProperty (NFoldSimplicialObject n DeltaGenerated.{0})) :
    HomotopicalAlgebra.ModelStructureClasses ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}) :=
  ⟨segalLocalWeakEquivalences P, cof, (cof ⊓ segalLocalWeakEquivalences P).rlp⟩

inductive SSpaceCof
  | c
  | f

inductive SSpaceLocal
  | cse
  | se
  | seUple

variable (n) in
def sSpace (s : SSpaceLocal) (t : SSpaceCof) :
    HomotopicalAlgebra.ModelStructureClasses ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}) :=
  segalModelStructure
    (match t with
      | .c => SimplicialPresheaf.injectiveCofibrations _
      | .f => SimplicialPresheaf.projectiveCofibrations _)
    (match s with
      | .cse => IsCompleteSegalSpace
      | .se => IsSegalSpace
      | .seUple => IsNUpleSegalSpace)

end CategoryTheory.NFoldSimplicialObject
