/-
The simplices with invertible edges of a complete Segal space.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.InvertibleEdges

/-!
# The simplices with invertible edges of a complete Segal space

Completeness of a Segal space says that its invertible edges are, up to weak equivalence, the
degenerate ones.  The same then holds of the simplices of every dimension all of whose edges are
invertible: they are the totally degenerate ones.

## Main definitions

* `CategoryTheory.SimplicialObject.invertibleSimplices`: the simplices with invertible edges.

## Main statements

* `CategoryTheory.SimplicialObject.isPiBijective_invertibleSimplices`
-/

universe u

open Opposite Simplicial SimplexCategory unitInterval Topology DeltaGeneratedQuillen

namespace CategoryTheory.SimplicialObject

variable {X : SimplicialObject TopCat.{u}}

/-- The chains of invertible edges, the target of each joined by a path to the source of the next
one. -/
def invertibleChains (X : SimplicialObject TopCat.{u}) (m : ℕ) :
    Set {e : (Fin (m + 1) → X _⦋1⦌) × (Fin m → C(I, X _⦋0⦌)) //
      ∀ i : Fin m, e.2 i 0 = X.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = X.δ 1 (e.1 i.succ)} :=
  {e | ∀ i, e.1.1 i ∈ X.invertibles}

/-- The first edge of a chain of invertible edges. -/
def invertibleChains.first (X : SimplicialObject TopCat.{u}) (m : ℕ) :
    C(X.invertibleChains m, X.invertibles) :=
  ⟨fun e => ⟨e.1.1.1 0, e.2 0⟩, by fun_prop⟩

/-- The source of an invertible edge of a complete simplicial space is a weak equivalence. -/
theorem IsComplete.isPiBijective_source (hX : X.IsComplete) :
    IsPiBijective (⟨fun f => X.δ 1 f.1, by fun_prop⟩ : C(X.invertibles, X _⦋0⦌)) := by
  obtain ⟨h, hσ⟩ := hX
  refine isPiBijective_of_precomp ((weakHomotopyEquivalences_toDeltaGenerated_map_iff _).1 hσ) ?_
  have e : (⟨fun f => X.δ 1 f.1, by fun_prop⟩ : C(X.invertibles, X _⦋0⦌)).comp
      ⟨fun x => ⟨X.σ 0 x, h x⟩, by fun_prop⟩ = .id _ :=
    ContinuousMap.ext fun x => ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
  exact e ▸ bijective_of_deformation (.id _) (.id _) (fun _ => rfl) .fst (fun _ => rfl)
      (fun _ => rfl) fun _ _ => rfl

/-- In a complete simplicial space, chains of invertible edges extend along the cubes. -/
theorem IsComplete.hasCubeLifts_first (hX : X.IsComplete) (m : ℕ) :
    HasCubeLifts (invertibleChains.first X m) := by
  intro n f F h
  have hs := hasCubeLifts_endPathsStart hX.isPiBijective_source
  have next : ∀ (i : Fin m) (G : {G : C(I^(Fin n), X.invertibles) //
      ∀ b : Cube.boundary (Fin n), (G b).1 = (f b).1.1.1 i.castSucc}), ∃ L : C(I^(Fin n), EndPaths
      (⟨fun f => X.δ 1 f.1, by fun_prop⟩ : C(X.invertibles, X _⦋0⦌))),
      (∀ b : Cube.boundary (Fin n), (L b).1.1.1 = (f b).1.1.1 i.succ ∧ (L b).1.2 = (f b).1.1.2 i) ∧
        ∀ c, (L c).1.2 0 = X.δ 0 (G.1 c).1 := fun i G => by
    obtain ⟨L, hL, hL'⟩ := hs n ⟨fun b => ⟨(⟨(f b).1.1.1 i.succ, (f b).2 i.succ⟩, (f b).1.1.2 i),
        ((f b).1.2 i).2⟩, by fun_prop⟩ ⟨fun c => X.δ 0 (G.1 c).1, by fun_prop⟩ fun b => by
      change X.δ 0 (G.1 b).1 = (f b).1.1.2 i 0
      rw [G.2 b, ((f b).1.2 i).1]
    exact ⟨L, fun b => ⟨congrArg (fun p => p.1.1.1) (hL b), congrArg (fun p => p.1.2) (hL b)⟩,
      fun c => DFunLike.congr_fun hL' c⟩
  choose L hL hL' using next
  let G : ∀ i : Fin (m + 1), {G : C(I^(Fin n), X.invertibles) //
      ∀ b : Cube.boundary (Fin n), (G b).1 = (f b).1.1.1 i} :=
    Fin.induction ⟨F, fun b => congrArg Subtype.val (h b)⟩
      fun i G => ⟨⟨fun c => (L i G c).1.1, by fun_prop⟩, fun b => (hL i G b).1⟩
  refine ⟨⟨fun c => ⟨⟨(fun i => ((G i).1 c).1, fun i => (L i (G i.castSucc) c).1.2), fun i =>
    ⟨hL' i _ c, ?_⟩⟩, fun i => ((G i).1 c).2⟩, ?_⟩, fun b => ?_, ?_⟩
  · exact (L i (G i.castSucc) c).2
  · fun_prop
  · refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => (G i).2 b)
      (funext fun i => (hL i _ b).2)))
  · rfl

/-- The simplices all of whose edges are invertible. -/
def invertibleSimplices (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    Set (X.obj n) :=
  {s | ∀ α : n ⟶ op ⦋1⦌, X.IsInvertible (X.map α s)}

/-- The edges of the totally degenerate simplices are the degenerate edges. -/
theorem map_map_const (n : SimplexCategoryᵒᵖ) (α : n ⟶ op ⦋1⦌) (x : X _⦋0⦌) :
    X.map α (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x) = X.σ 0 x := by
  have e : (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ α = (SimplexCategory.σ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  have := ConcreteCategory.congr_hom (X.map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op α) x
  rw [e] at this
  exact this.symm

/-- The totally degenerate simplices have invertible edges. -/
theorem map_const_mem_invertibleSimplices (n : SimplexCategoryᵒᵖ) (x : X _⦋0⦌) :
    X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x ∈ X.invertibleSimplices n := fun α => by
  rw [map_map_const]
  exact X.isInvertible_σ x

/-- **The simplices with invertible edges of a complete Segal space.** They form a space weakly
equivalent to the space of points, by the totally degenerate simplices. -/
theorem isPiBijective_invertibleSimplices (hX : X.IsCompleteSegalSpace) (n : SimplexCategoryᵒᵖ) :
    IsPiBijective (⟨fun x => ⟨X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x,
      map_const_mem_invertibleSimplices n x⟩, by fun_prop⟩ :
        C(X _⦋0⦌, X.invertibleSimplices n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = op ⦋m⦌ := ⟨n.unop.len, rfl⟩
  obtain _ | m := m
  · have e : ∀ x, X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := fun x => by
      rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _]
      exact ConcreteCategory.congr_hom (X.map_id _) x
    exact bijective_of_deformation _ ⟨Subtype.val, continuous_subtype_val⟩ e .fst (fun _ => rfl)
      (fun b => Subtype.ext (e b.1).symm) fun _ _ => rfl
  have hseg : IsPiBijective (X.homotopySegalMap m) :=
    (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).1 (hX.1 m)
  have hT : ∀ b ∈ X.invertibleChains m, ∀ b', Joined b b' → b' ∈ X.invertibleChains m :=
    fun b hb b' h i => (hb i).of_joined (h.map (f := fun e => e.1.1 i) (by fun_prop))
  have hP := isPiBijective_restrictPreimage hseg hT
  have hc : ∀ x, X.map (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).op x ∈
      X.homotopySegalMap m ⁻¹' X.invertibleChains m := fun x i =>
    map_const_mem_invertibleSimplices (op ⦋m + 1⦌) x (mkOfSucc i).op
  let c : C(X _⦋0⦌, X.homotopySegalMap m ⁻¹' X.invertibleChains m) :=
    ⟨fun x => ⟨_, hc x⟩, by fun_prop⟩
  have hcp : IsPiBijective c := by
    refine isPiBijective_of_postcomp hP (isPiBijective_of_postcomp
      (isPiBijective_of_hasCubeLifts (hX.2.hasCubeLifts_first m)) ?_)
    obtain ⟨h, hσ⟩ := hX.2
    have hσ' := (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).1 hσ
    convert hσ' using 1
    exact ContinuousMap.ext fun x => Subtype.ext (map_map_const (op ⦋m + 1⦌) _ x)
  have hS : X.homotopySegalMap m ⁻¹' X.invertibleChains m = X.invertibleSimplices (op ⦋m + 1⦌) := by
    ext s
    refine ⟨fun hs α => ?_, fun hs i => hs _⟩
    obtain ⟨z, hz⟩ := hcp.1.2 (ZerothHomotopy.mk ⟨s, hs⟩)
    induction z using ZerothHomotopy.rec with | mk x => ?_
    have hj : Joined (c x) ⟨s, hs⟩ := Quotient.exact hz
    exact (map_const_mem_invertibleSimplices (op ⦋m + 1⦌) x α).of_joined
      (hj.map (f := fun s => X.map α s.1) (by fun_prop))
  have key : ∀ S : Set (X _⦋m + 1⦌), X.homotopySegalMap m ⁻¹' X.invertibleChains m = S →
      ∀ h : ∀ x, X.map (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).op x ∈ S,
        IsPiBijective (⟨fun x => ⟨_, h x⟩, by fun_prop⟩ : C(X _⦋0⦌, S)) := by
    rintro _ rfl h
    exact hcp
  exact key _ hS _

end CategoryTheory.SimplicialObject
