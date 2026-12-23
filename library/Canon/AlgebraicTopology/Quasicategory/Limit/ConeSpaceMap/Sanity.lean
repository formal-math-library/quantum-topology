import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace ConeSpaceMapSanity

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem hom_ext_tensor {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
noncomputable def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Exponentials of a terminal simplicial set are terminal. -/
noncomputable def isTerminalIhom {X : SSet.{u}} (hX : IsTerminal X) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- Cone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalConeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom (isTerminalIhom hX _) _) hX
    (isTerminalIhom (isTerminalIhom hX _) _) (isTerminalIhom (isTerminalIhom hX _) _)

/-- The vertex `i` of `Δ[1]`, as a map `Δ[0] ⟶ Δ[1]`. -/
noncomputable abbrev pointToVertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i)

end ConeSpaceMapSanity

open ConeSpaceMapSanity

/-- Instance: the identity diagram of the point has a cone (the point is terminal). -/
theorem coneSpace_id_stdSimplex_zero_nonempty :
    Nonempty ((coneSpace (𝟙 (Δ[0] : SSet.{u}))) _⦋0⦌) :=
  ⟨yonedaEquiv ((isTerminalConeSpace stdSimplex.isTerminalObj₀ _).from Δ[0])⟩

/-- Computed value: `coneSpaceMap` along the vertex `1 : Δ[0] ⟶ Δ[1]` sends the apex of every cone
over the identity diagram of the point to the vertex `1` of `Δ[1]`. -/
theorem coneApex_coneSpaceMap_pointToVertex_one (c : (coneSpace (𝟙 (Δ[0] : SSet.{u}))) _⦋0⦌) :
    coneApex ((coneSpaceMap (pointToVertex.{u} 1) (𝟙 _)).app _ c) =
      stdSimplex.obj₀Equiv.symm 1 := by
  rw [coneApex_coneSpaceMap]
  rw [show coneApex c = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) from
    yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)]
  simp only [pointToVertex, yonedaEquiv_symm_app_id]

/-- Non-example: the image apex is not the vertex `0`. -/
theorem coneApex_coneSpaceMap_pointToVertex_one_ne_zero
    (c : (coneSpace (𝟙 (Δ[0] : SSet.{u}))) _⦋0⦌) :
    coneApex ((coneSpaceMap (pointToVertex.{u} 1) (𝟙 _)).app _ c) ≠
      stdSimplex.obj₀Equiv.symm 0 := by
  rw [coneApex_coneSpaceMap_pointToVertex_one]
  intro h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- Characterisation: `SSet.MapsToLimit F c` is the limit property of the image cone under
`coneSpaceMap`, read at the identity of the point. -/
theorem mapsToLimit_id_iff (c : (coneSpace (𝟙 (Δ[0] : SSet.{u}))) _⦋0⦌) :
    MapsToLimit (𝟙 (Δ[0] : SSet.{u})) c ↔
      IsLimitCone ((coneSpaceMap (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)).app _ c) :=
  mapsToLimit_iff_isLimitCone_coneSpaceMap _ c

end SSet
