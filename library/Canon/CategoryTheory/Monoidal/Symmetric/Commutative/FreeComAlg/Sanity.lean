import Canon.CategoryTheory.Monoidal.Symmetric.Commutative.FreeComAlg

universe u

namespace SSet.SymmetricMonoidalInfinityCategory.FreeComAlg

open CategoryTheory Limits Simplicial

variable {M : SymmetricMonoidalInfinityCategory.{u}}
  {V : (fiber M.proj (nerveFinStar.vertex 1)) _⦋0⦌}

/-- Existence of the extension: `Sym(V)` maps, under `V`, to every commutative algebra under `V`
(the mapping space `Map((Sym V, ι), (B, f))` has a vertex). -/
theorem nonempty_homSpace (F : M.FreeComAlg V) (w : (M.algebrasUnder V) _⦋0⦌) :
    Nonempty ((homSpace (M.algebrasUnder V) F.unit w) _⦋0⦌) := by
  have h := F.isHomInitial w ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (homSpace (M.algebrasUnder V) F.unit w))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (CartesianMonoidalCategory.toUnit (homSpace (M.algebrasUnder V) F.unit w))
      (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- Two free commutative algebras on `V` map to each other under `V`. -/
theorem nonempty_homSpace_unit (F G : M.FreeComAlg V) :
    Nonempty ((homSpace (M.algebrasUnder V) F.unit G.unit) _⦋0⦌) ∧
      Nonempty ((homSpace (M.algebrasUnder V) G.unit F.unit) _⦋0⦌) :=
  ⟨F.nonempty_homSpace G.unit, G.nonempty_homSpace F.unit⟩

end SSet.SymmetricMonoidalInfinityCategory.FreeComAlg

