/-
The lower bound on the space of a connected surface from the pairing on the models.
-/
import Canon.Bridge.Proofs.CGP.SlicedInverse
import Canon.Homfly.GraphBasis.Proofs.Pairing.Independence
import Canon.Homfly.GraphBasis.Proofs.Pairing.RowsRead
import Canon.Homfly.GraphBasis.Proofs.Pairing.Surface
import Canon.Homfly.GraphBasis.Proofs.Pairing.Transport
import Canon.Lemmas.Bordism.IntersectionFormEnds

/-!
# The count for connected surfaces

A connected surface with marked points coloured from a list of the simple objects is a model
surface with the marks of the pairing.  When fillings and closings pair on every model as the
pairing drawing does, its space has at least the dimension of the weight of its marks in its
genus.  The weight of a composite of a filling and a closing does not see their graphs, so the
factor of the pairing is one for all colours.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.IsPaired`: fillings and closings of a surface pair as the
  pairing drawing does.

## Main results

* `SkeinStructure.GraphBasis.Pairing.weight_eq_of_isGluing`
* `SkeinStructure.GraphBasis.Pairing.exists_genusWeight_le_finrank`
-/

noncomputable section

open CategoryTheory MonoidalCategory DGGPR Module RibbonGraphB Set
open RibbonDiagramB.OtherBridge (nest)
open scoped ContDiff

universe w v u

namespace SkeinStructure.GraphBasis.Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- A model with the marks of a list given by a family. -/
theorem pairingSurface_ofFn (G : ℕ) (l : Model.Lagrangian G) {n : ℕ} (f : Fin n → C × Bool) :
    pairingSurface G l (List.ofFn f) =
      Model.markedSurface G l (markSite G n) (injective_markSite G n) markVector f := by
  have h : ∀ (m : ℕ) (e : m = n) (g : Fin m → C × Bool), (∀ i, g i = f (i.cast e)) →
      Model.markedSurface G l (markSite G m) (injective_markSite G m) markVector g =
        Model.markedSurface G l (markSite G n) (injective_markSite G n) markVector f := by
    rintro m rfl g hg
    obtain rfl : g = f := funext hg
    rfl
  exact h _ (List.length_ofFn ..) _ fun i => List.get_ofFn f i

omit [Preadditive C] [BraidedCategory C] in
/-- **The weight of a composite of a filling and a closing** depends only on the two manifolds
and their weights. -/
theorem weight_eq_of_isGluing {S : DecoratedSurface C}
    {A A' : DecoratedCobordism DecoratedSurface.empty S}
    {B B' : DecoratedCobordism S DecoratedSurface.empty} {X X'} (hA : A.toBordismB = A'.toBordismB)
    (hB : B.toBordismB = B'.toBordismB) (wA : A.weight = A'.weight) (wB : B.weight = B'.weight)
    (h : A.IsGluing B X) (h' : A'.IsGluing B' X') : X.weight = X'.weight := by
  obtain ⟨_, _, _, _, _, _, β, hβ, e⟩ := h
  obtain ⟨_, _, _, _, _, _, β', hβ', e'⟩ := h'
  obtain rfl : β = β' := BordismB.ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ'
  rw [e, e', hA, hB, wA, wB]

variable {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- Some fillings and closings of `S` glue to a fixed non-zero multiple of the value of the pairing
drawing with the row `R` and `G` holes with loops coloured from `V`. -/
def IsPaired (θ : 𝟭 C ≅ 𝟭 C)
    (value : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty → k)
    {ι : Type*} (V : ι → C) (S : DecoratedSurface C) (R : FreeMonoidalCategory (C × Bool))
    (G : ℕ) : Prop :=
  ∃ (A : ∀ a : Fin G → ι, (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)) →
      DecoratedCobordism DecoratedSurface.empty S)
    (B : ∀ b : Fin G → ι, (RibbonDiagramB.obj R ⊗ upperLoops G (fun i => V (b i)) ⟶ 𝟙_ C) →
      DecoratedCobordism S DecoratedSurface.empty) (c : k), c ≠ 0 ∧
    ∀ a φ b ψ, ∃ X, (A a φ).IsGluing (B b ψ) X ∧
      value X • 𝟙 (𝟙_ C) = c • RibbonDiagramB.eval θ (pairingDiagram R
        (loopPairs G (fun i => V (a i)) fun i => V (b i))
        (φ ≫ RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm)
        (RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _) ≫ ψ))

variable {θ : 𝟭 C ≅ 𝟭 C}
  {value : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty → k}
  {ι : Type*} [Fintype ι] {V : ι → C}

open scoped Manifold in
/-- **The count for a connected surface**: the weight of its marks in its genus is at most the
dimension of its space. -/
theorem exists_genusWeight_le_finrank (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) {dual : ι → ι}
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (hfun : IsGraphFunctor obj map μ u)
    (hfin : ∀ S, Module.Finite k (obj S))
    (hvalue : ∀ X, u.hom ≫ map X ≫ u.inv = value X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    (hpair : ∀ (G : ℕ) (l : Model.Lagrangian G) (r : List (ι × Bool)),
      IsPaired θ value V (pairingSurface G l (r.map fun p => (V p.1, p.2)))
        (nest (r.map fun p => (V p.1, p.2))) G)
    (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (ν : MarkedPoint C S.surface → ι) (hν : ∀ p ∈ S.marks, V (ν p) = p.colour) :
    ∃ G, Nonempty (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Model.surface G).carrier) ∧
      genusWeight dual (fusionWeight k V) G (∑ p ∈ S.finite_marks.toFinset,
        {if p.positive then ν p else dual (ν p)}) ≤ finrank k (obj S) := by
  classical
  obtain ⟨G, n, enum, henum, hmodel⟩ := exists_surfaceIso_markedSurface S
  obtain ⟨l, ⟨g⟩⟩ := hmodel (markSite G n) (injective_markSite G n) markVector
  let r : List (ι × Bool) := List.ofFn fun i => (ν (enum i), (enum i).positive)
  have hr : r.map (fun p => (V p.1, p.2)) =
      List.ofFn fun i => ((enum i).colour, (enum i).positive) := by
    simp only [r, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i =>
      Prod.ext (hν _ (henum ▸ mem_range_self i)) rfl)
  obtain ⟨A, B, c, hc, hglue⟩ := hpair G l r
  have := hfin (pairingSurface G l (r.map fun p => (V p.1, p.2)))
  have hle := genusWeight_le_finrank hmod hS e he hdual hfun hvalue
    (nonempty_obj_nest_iso hdual r) A B hc hglue
  rw [finrank_obj_eq_of_surfaceIso hfun
    (show SurfaceIso (pairingSurface G l (r.map fun p => (V p.1, p.2))) S by
      rw [hr, pairingSurface_ofFn]; exact g)] at hle
  refine ⟨G, ⟨g.toDiffeomorph.symm⟩, ?_⟩
  convert hle using 3
  have hm : S.finite_marks.toFinset = Finset.univ.map enum := by
    ext p
    simp [← henum]
  rw [hm, Finset.sum_map, List.map_ofFn, ← List.sum_ofFn]
  have hsum : ∀ L : List ι, (L.map fun x => ({x} : Multiset ι)).sum = L := fun L => by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  rw [← hsum, List.map_ofFn]
  rfl

end SkeinStructure.GraphBasis.Pairing

end
