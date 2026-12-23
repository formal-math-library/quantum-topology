import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Data.Fin.Tuple.Basic

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- Every vertex of a quasi-category is isomorphic to itself.
Catalogue: ht-def-isomorphic-objects-in-a-quasi-category. -/
theorem isIsomorphic_refl {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) : IsIsomorphic x x :=
  ⟨Edge.id x, EdgeEquivalenceSanity.isEquivalence_id x⟩

/-- The two vertices of `J` are isomorphic.
Catalogue: ht-def-isomorphic-objects-in-a-quasi-category. -/
theorem isIsomorphic_coherentIso : IsIsomorphic coherentIso.x₀.{u} coherentIso.x₁ :=
  ⟨coherentIso.hom, EdgeEquivalenceSanity.isEquivalence_of_invStruct coherentIso.invStructHom⟩

/-- Non-instance: in the nerve of the poset `{0 < 1}` the vertices `0` and `1` are not isomorphic,
although there is an edge `0 ⟶ 1`.
Catalogue: ht-def-isomorphic-objects-in-a-quasi-category. -/
theorem not_isIsomorphic_nerve_fin_two :
    ¬ IsIsomorphic (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1) := by
  rintro ⟨e, he⟩
  have h := EdgeEquivalenceSanity.isIso_homEquiv_of_isEquivalence he
  have hle := leOfHom (inv (nerve.homEquiv e))
  exact absurd hle (by decide)

/-- The unique vertex of `Δ⁰`. -/
def vertexΔ0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The vertex `(∗, x₀)` of `Δ⁰ × J` is `j₀(∗)`. -/
theorem lift_const_app_x₀ :
    (lift (const vertexΔ0) (𝟙 coherentIso.{u})).app _ coherentIso.x₀ =
      (coherentIsoCylinder (Δ[0] : SSet.{u})).i₀.app _ vertexΔ0 := by
  refine Prod.ext ?_ ?_
  · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · exact Codiscrete.equivFun.injective (funext fun _ ↦ rfl)

/-- The vertex `(∗, x₁)` of `Δ⁰ × J` is `j₁(∗)`. -/
theorem lift_const_app_x₁ :
    (lift (const vertexΔ0) (𝟙 coherentIso.{u})).app _ coherentIso.x₁ =
      (coherentIsoCylinder (Δ[0] : SSet.{u})).i₁.app _ vertexΔ0 := by
  refine Prod.ext ?_ ?_
  · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · exact Codiscrete.equivFun.injective (funext fun _ ↦ rfl)

/-- The two ends `j₀, j₁ : Δ⁰ ⟶ Δ⁰ × J` of the cylinder on a point are different maps.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_i₀_ne_i₁ :
    (coherentIsoCylinder (Δ[0] : SSet.{u})).i₀ ≠ (coherentIsoCylinder Δ[0]).i₁ := by
  intro h
  have := congrArg (fun φ ↦ (Codiscrete.equivFun ((φ ≫ snd _ _).app _ vertexΔ0) 0).down) h
  exact absurd this (by decide)

/-- The cylinder on a point has an edge from its `j₁`-end back to its `j₀`-end (it would not if
`J` were replaced by `Δ¹`).
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_backward_edge :
    Nonempty (Edge ((coherentIsoCylinder (Δ[0] : SSet.{u})).i₁.app _ vertexΔ0)
      ((coherentIsoCylinder (Δ[0] : SSet.{u})).i₀.app _ vertexΔ0)) :=
  ⟨(coherentIso.inv.map (lift (const vertexΔ0) (𝟙 coherentIso.{u}))).ofEq
    lift_const_app_x₁ lift_const_app_x₀⟩

/-- The two points `x₀, x₁ : Δ⁰ ⟶ J` are `J`-homotopic.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem jHomotopic_coherentIso :
    JHomotopic (const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso) (const coherentIso.x₁) :=
  ⟨snd (Δ[0] : SSet.{u}) coherentIso.{u}, lift_snd _ _, lift_snd _ _⟩

/-- `J`-homotopic points of the nerve of a poset are equal. -/
theorem JHomotopic.nerveEquiv_eq {α : Type} [PartialOrder α]
    {f g : (Δ[0] : SSet.{0}) ⟶ nerve α} (H : JHomotopic f g) :
    nerveEquiv (f.app _ vertexΔ0) = nerveEquiv (g.app _ vertexΔ0) := by
  obtain ⟨h, h0, h1⟩ := H
  have e0 : (lift (const vertexΔ0) (𝟙 coherentIso.{0}) ≫ h).app _ coherentIso.x₀ =
      ((coherentIsoCylinder (Δ[0] : SSet.{0})).i₀ ≫ h).app _ vertexΔ0 :=
    congrArg (h.app _) lift_const_app_x₀
  have e1 : (lift (const vertexΔ0) (𝟙 coherentIso.{0}) ≫ h).app _ coherentIso.x₁ =
      ((coherentIsoCylinder (Δ[0] : SSet.{0})).i₁ ≫ h).app _ vertexΔ0 :=
    congrArg (h.app _) lift_const_app_x₁
  have le1 := leOfHom (nerve.homEquiv
    (coherentIso.hom.map (lift (const vertexΔ0) (𝟙 coherentIso.{0}) ≫ h)))
  have le2 := leOfHom (nerve.homEquiv
    (coherentIso.inv.map (lift (const vertexΔ0) (𝟙 coherentIso.{0}) ≫ h)))
  rw [e0, e1, h0, h1] at le1 le2
  exact le_antisymm le1 le2

/-- Non-instance: the points `0, 1` of the nerve of the poset `{0 < 1}` are not `J`-homotopic
(they are `Δ¹`-homotopic).
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem not_jHomotopic_nerve_fin_two :
    ¬ JHomotopic (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))
      (const (nerveEquiv.symm 1)) :=
  fun ⟨h, h₀, h₁⟩ ↦ absurd (JHomotopic.nerveEquiv_eq ⟨h, h₀, h₁⟩) (by decide)

/-- The two points of `J` give the same class in `[Δ⁰, J]_J`.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem jHomotopyClass_coherentIso :
    (Quot.mk _ (const coherentIso.x₀) : JHomotopyClass (Δ[0] : SSet.{u}) coherentIso) =
      Quot.mk _ (const coherentIso.x₁) :=
  Quot.sound jHomotopic_coherentIso

/-- The points `0, 1` of the nerve of `{0 < 1}` give different classes in `[Δ⁰, N{0 < 1}]_J`.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem jHomotopyClass_nerve_fin_two_ne :
    (Quot.mk _ (const (nerveEquiv.symm (0 : Fin 2))) :
        JHomotopyClass (Δ[0] : SSet.{0}) (nerve (Fin 2))) ≠
      Quot.mk _ (const (nerveEquiv.symm 1)) := by
  intro h
  have := congrArg (Quot.lift
    (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) ↦ nerveEquiv (φ.app _ vertexΔ0))
    (fun _ _ ⟨k, k₀, k₁⟩ ↦ JHomotopic.nerveEquiv_eq ⟨k, k₀, k₁⟩)) h
  exact absurd this (by decide)

/-- Any two vertices of `Δ̃ⁿ` are joined by an edge (in both directions).
Catalogue: ht-con-nerve-of-the-chaotic-indiscrete-groupoid-on-a-finite-set. -/
theorem codiscreteSimplex_edge (n : ℕ) (x y : (codiscreteSimplex.{u}.obj ⦋n⦌) _⦋0⦌) :
    Nonempty (Edge x y) :=
  ⟨nerve.homEquiv.symm (Codiscrete.iso _ _).hom⟩

/-- The 1-simplices of `Δ̃ⁿ` are the ordered pairs of elements of `{0, …, n}`.
Catalogue: ht-con-nerve-of-the-chaotic-indiscrete-groupoid-on-a-finite-set. -/
theorem codiscreteSimplex_one_simplices (n : ℕ) :
    Nonempty ((codiscreteSimplex.{u}.obj ⦋n⦌) _⦋1⦌ ≃ Fin (n + 1) × Fin (n + 1)) :=
  ⟨Codiscrete.equivFun.trans ((piFinTwoEquiv fun _ ↦ ULift.{u} (Fin (n + 1))).trans
    (Equiv.prodCongr Equiv.ulift Equiv.ulift))⟩

/-- The inclusion `Δⁿ ⟶ Δ̃ⁿ` sends the vertex `k` to the object `k`.
Catalogue: ht-con-nerve-of-the-chaotic-indiscrete-groupoid-on-a-finite-set. -/
theorem codiscreteSimplex_incl_vertex (n : ℕ) (k : Fin (n + 1)) :
    nerveEquiv ((codiscreteSimplex.incl.{u} n).app _ (stdSimplex.obj₀Equiv.symm k)) =
      Codiscrete.mk (ULift.up k) :=
  rfl

/-- The `j₀`-end of the cylinder via `J` on a point lies over the vertex `x₀` of `J`: the
projection to `J` sends `j₀(∗)` to `x₀`.
Catalogue: ht-con-cylinder-object-for-simplicial-sets-via-j. -/
theorem coherentIsoCylinder_i₀_vertex :
    ((coherentIsoCylinder (Δ[0] : SSet.{u})).i₀ ≫ snd _ _).app _ (stdSimplex.obj₀Equiv.symm 0) =
      coherentIso.x₀ :=
  Codiscrete.equivFun.injective (funext fun _ ↦ rfl)

end SSet
