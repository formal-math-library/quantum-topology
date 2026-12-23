import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

/-!
# Maps of finite pointed sets

## Main result

* `CategoryTheory.FinPointed.bijective_ofPartial`: a map `⟨m⟩ ⟶ ⟨n⟩` sends the points `1, …, m`
  anywhere, and is given by what it does there.
-/

namespace CategoryTheory.FinPointed

/-- The pointed maps `⟨m⟩ ⟶ ⟨n⟩` are the maps `ofPartial f`, each for exactly one
`f : Fin m → Option (Fin n)`. -/
theorem bijective_ofPartial (m n : ℕ) :
    Function.Bijective (ofPartial : (Fin m → Option (Fin n)) → (of m ⟶ of n)) :=
  ⟨fun _ _ h => funext fun i => congrArg (fun φ => φ.hom.toFun (some i)) h,
    fun φ => ⟨fun i => φ.hom.toFun (some i), InducedCategory.hom_ext <| Pointed.Hom.ext <| funext
      fun
      | none => φ.hom.map_point.symm
      | some _ => rfl⟩⟩

end CategoryTheory.FinPointed
