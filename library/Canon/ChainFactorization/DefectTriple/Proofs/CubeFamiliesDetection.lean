/-
Algebras over little cubes are detected on one cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps

/-!
# Morphisms of algebras over little cubes are detected on one cube

Every family of unions of cubes projects by coCartesian edges to its members, and each member
receives one from the family of its cubes.  So a morphism of algebras over the little cubes is
invertible as soon as its value at one cube is.

See more: Lurie, *Higher algebra*, Lemma 3.2.2.6.

## Main results

* `FieldTheoryResults.DefectTriple.forall_cubeFamilies`
* `FieldTheoryResults.DefectTriple.isInvertibleEdge_value_cubeFamilies`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory InfinityCat.LocalizationExistence

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- The vertex of a family of unions of cubes given by their numbers. -/
abbrev cubeFamVertex (X : CubeObj.Families d) : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌ :=
  (cubesAsNerve d).inv.app _ (OperadicNerve.vertex X)

/-- The inverse identification of families of unions of cubes with the operadic nerve is
symmetric monoidal. -/
theorem isSymMonFunctor_cubesAsNerve_inv (d : ℕ) :
    IsSymMonFunctor (OperadicNerve.proj (CubeObj.points d) CubeObj.continuous_comp)
      (cubeFamilies.proj d) (cubesAsNerve d).inv :=
  isSymMonFunctor_iso_over (cubesAsNerve d).symm
    ((congrArg ((cubesAsNerve d).inv ≫ ·) (isSymMonFunctor_cubesAsNerve d).1.symm).trans
      (Iso.inv_hom_id_assoc _ _))

/-- Cubes numbered along a map of indices give a coCartesian edge. -/
theorem exists_isCoCartesianEdge_cubeFamVertex (X : CubeObj.Families d) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) (Y : Fin l → CubeObj d)
    (e : ∀ j, (Σ i : {i : Fin X.1 // α i = some j}, Fin (X.2 i).down) ≃ Fin (Y j).down) :
    ∃ φ : Edge (cubeFamVertex X) (cubeFamVertex ⟨l, Y⟩),
      IsCoCartesianEdge (cubeFamilies.proj d) φ.edge ∧
        (cubeFamilies.proj d).app _ φ.edge =
          ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of l) α := by
  have hY := fun j => isDisjointUnion_cubeObj
    (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (e j)
  let φ₀ : Edge (OperadicNerve.vertex X) (OperadicNerve.vertex (⟨l, Y⟩ : CubeObj.Families d)) :=
    Edge.mk (OperadicNerve.edge (OperadicNerve.Fam.pushHom X α Y _ hY))
      (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _)
  refine ⟨φ₀.map (cubesAsNerve d).inv, (isSymMonFunctor_cubesAsNerve_inv d).2 _
    (OperadicNerve.isCoCartesianEdge_edge_pushHom _ α Y _ hY), ?_⟩
  refine (congrArg (fun g => g.app _ φ₀.edge) (isSymMonFunctor_cubesAsNerve_inv d).1).trans ?_
  exact (OperadicNerve.proj_app_edge _).trans
    (congrArg (fun β : FinPtd.of.{1} X.1 ⟶ FinPtd.of l => ComposableArrows.mk₁ β)
      (OperadicNerve.Fam.index_pushHom X α Y _ hY))

/-- The index of a family is the number of its members. -/
theorem proj_cubeFamVertex (X : CubeObj.Families d) :
    (cubeFamilies.proj d).app _ (cubeFamVertex X) = NFin.pt X.1 :=
  (congrArg (fun g => g.app _ (OperadicNerve.vertex X))
    (isSymMonFunctor_cubesAsNerve_inv d).1).trans
    (OperadicNerve.proj_app_vertex X)

/-- **A property of families of unions of cubes that passes along coCartesian edges and from the
members to the family holds everywhere once it holds at one cube.** -/
theorem forall_cubeFamilies {P : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌ → Prop}
    (hb : P (cubeFamVertex ⟨1, fun _ => ⟨1⟩⟩))
    (htarget : ∀ {c c'} (φ : Edge c c'),
      IsCoCartesianEdge (cubeFamilies.proj d) φ.edge → P c → P c')
    (hsegal : ∀ {m : ℕ} {c} (_ : (cubeFamilies.proj d).app _ c = NFin.pt m)
      {a : Fin m → (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌} (φ : ∀ i, Edge c (a i)),
      (∀ i, IsCoCartesianEdge (cubeFamilies.proj d) (φ i).edge) →
      (∀ i, (cubeFamilies.proj d).app _ (φ i).edge = (NFin.rho m i).edge) →
      (∀ i, P (a i)) → P c)
    (v : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌) : P v := by
  have hfam : ∀ {m : ℕ} (X : Fin m → CubeObj d),
      (∀ i, P (cubeFamVertex ⟨1, fun _ => X i⟩)) → P (cubeFamVertex ⟨m, X⟩) := fun {m} X hX => by
    let α : Fin m → Fin m → Option (Fin 1) := fun i c => if c = i then some 0 else none
    have hα : ∀ i c, α i c = some (0 : Fin 1) → c = i := fun i c h => by
      by_contra hc
      simp [α, hc] at h
    choose φ hφ hρ using fun i => exists_isCoCartesianEdge_cubeFamVertex
      (⟨m, X⟩ : CubeObj.Families d) (α i) (fun _ => X i)
      (fun j =>
        { toFun := fun z =>
            Fin.cast (congrArg (fun c => (X c).down)
              (hα i _ (z.1.2.trans (congrArg some (Subsingleton.elim j 0))))) z.2
          invFun := fun c => ⟨⟨i, by simp [α, Subsingleton.elim j 0]⟩, c⟩
          left_inv := fun z => by
            obtain ⟨⟨a, ha⟩, c⟩ := z
            obtain rfl := hα i a (ha.trans (congrArg some (Subsingleton.elim j 0)))
            rfl
          right_inv := fun _ => rfl })
    exact hsegal (proj_cubeFamVertex _) φ hφ hρ hX
  obtain ⟨⟨m, X⟩, rfl⟩ : ∃ X, cubeFamVertex X = v :=
    ⟨OperadicNerve.family ((cubesAsNerve d).hom.app _ v),
      (congrArg ((cubesAsNerve d).inv.app _) (OperadicNerve.vertex_family _)).trans
        ((cubesAsNerve d).hom_inv_id_app_apply _ v)⟩
  refine hfam X fun i => ?_
  obtain ⟨φ, hφ, -⟩ := exists_isCoCartesianEdge_cubeFamVertex
    (⟨(X i).down, fun _ => ⟨1⟩⟩ : CubeObj.Families d) (fun _ => some (0 : Fin 1)) (fun _ => X i)
    (fun j =>
      { toFun := fun z => z.1.1
        invFun := fun c => ⟨⟨c, congrArg some (Subsingleton.elim _ _)⟩, (0 : Fin 1)⟩
        left_inv := fun z => Sigma.ext (Subtype.ext rfl)
          (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
        right_inv := fun _ => rfl })
  exact htarget φ hφ (hfam _ fun _ => hb)

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- **A morphism of algebras over little cubes that is invertible at one cube is invertible at
every family of unions of cubes.** -/
theorem isInvertibleEdge_value_cubeFamilies
    {x y : (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) _⦋0⦌} (ε : Edge x y)
    (hb : V.IsInvertibleEdge (valueEdge ε (cubeFamVertex ⟨1, fun _ => ⟨1⟩⟩)).edge)
    (c : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌) :
    V.IsInvertibleEdge (valueEdge ε c).edge := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact forall_cubeFamilies (P := fun c => V.IsInvertibleEdge (valueEdge ε c).edge) hb
    (fun φ hφ h => isInvertibleEdge_value_target ε φ hφ h)
    (fun hc _ φ hφ hρ h => isInvertibleEdge_value_of_segal ε hc φ hφ hρ h) c

end FieldTheoryResults.DefectTriple
