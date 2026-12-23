import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.InfinityCat.Limits.NerveLegs
import Canon.Lemmas.Quasicategory.CartesianSquare

/-!
# Limit cones in the nerve of a category

The legs of a limit cone in the nerve of a category are a compatible family of morphisms, and two
morphisms to its apex with the same composites are equal.  So an object with at most one morphism to
the two middle corners of a pullback square has at most one morphism to the first corner.

## Main results

* `ComplementaryLemmas.exists_legs_of_isFinalCone`
* `ComplementaryLemmas.subsingleton_of_isCartesianCube`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace ComplementaryLemmas

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}} {p : K ⟶ nerve D}

/-- A limit cone in the nerve of a category is a compatible family of morphisms that separates the
morphisms to its apex. -/
theorem exists_legs_of_isFinalCone {h : K ⊗ Δ[1] ⟶ nerve D} {x : (nerve D) _⦋0⦌}
    (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p) :
    ∃ α : ∀ k : K _⦋0⦌, nerveEquiv x ⟶ nerveEquiv (p.app _ k),
      (∀ {k k' : K _⦋0⦌} (e : SSet.Edge k k'), α k ≫ nerve.homEquiv (e.map p) = α k') ∧
        ∀ (b : D) (f g : b ⟶ nerveEquiv x), (∀ k, f ≫ α k = g ≫ α k) → f = g := by
  have hc := ((isFinalCone_iff_opCylinder h₀).1 hh).comp_iso (nerveOppositeIso D).symm
  have hp : ι₀ ≫ (opCylinder K ≫ opFunctor.map h) ≫ (nerveOppositeIso D).symm.hom =
      opFunctor.map p ≫ (nerveOppositeIso D).inv := by
    rw [Category.assoc, reassoc_of% ι₀_opCylinder, ← Category.assoc, ← Functor.map_comp, h₁]
    rfl
  obtain ⟨a, α, ha, hl, hα⟩ := exists_legs_of_cocone _ hp _ hc.1
  obtain rfl : op (nerveEquiv x) = a := congrArg nerveEquiv ha
  have hu := (isColimitCocone_nerve_iff_of_legs _ hp (hc.1.trans (congrArg _ ha)) hl).1
    (ha ▸ hc)
  refine ⟨fun k ↦ (α (opObjEquiv.symm k)).unop, fun {k k'} e ↦ ?_, fun b f g hfg ↦ ?_⟩
  · exact congrArg Quiver.Hom.unop
      ((congrArg (· ≫ α _) (homEquiv_map_opFunctor_map p (oppositeEdge e)).symm).trans
        (hα (oppositeEdge e)))
  · obtain ⟨m, -, hm⟩ := hu (op b) (fun k ↦ α k ≫ f.op) fun {k k'} e ↦ by
      rw [← Category.assoc, hα e]
    exact Quiver.Hom.op_inj ((hm f.op fun _ ↦ rfl).trans (hm g.op fun k ↦
      congrArg Quiver.Hom.op (hfg (opObjEquiv k)).symm).symm)

open SquareShape in
/-- **The first corner of a pullback square in the nerve of a category.**  An object with at most
one morphism to the two middle corners has at most one to the first corner. -/
theorem subsingleton_of_isCartesianCube {q : cube.{max u v} 2 ⟶ nerve D} (hq : IsCartesianCube q)
    {b : D} (h₀ : Subsingleton (b ⟶ nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨{0}⟩))))
    (h₁ : Subsingleton (b ⟶ nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨{1}⟩)))) :
    Subsingleton (b ⟶ nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩))) := by
  rw [IsCartesianCube, isLimitOver_iff_isFinalCone] at hq
  obtain ⟨α, hα, hu⟩ := exists_legs_of_isFinalCone (p := nerveIncl cospanSet ≫ q) hq
    ((congrArg (· ≫ q) (ι₀_overCone _ _ _)).trans (SSet.const_comp _ _))
    (by rw [← Category.assoc, ι₁_overCone])
  refine ⟨fun f g ↦ hu b f g fun k ↦ ?_⟩
  obtain ⟨⟨⟨U⟩, hU⟩, rfl⟩ := nerveEquiv.symm.surjective k
  rcases (by decide : ∀ U : Finset (Fin 2), U.Nonempty → U = {0} ∨ U = {1} ∨ U = {0, 1}) U hU
    with rfl | rfl | rfl
  · exact h₀.elim _ _
  · exact h₁.elim _ _
  · let V : cospanSet.{max u v} := ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩
    let W : cospanSet.{max u v} := ⟨⟨{0, 1}⟩, hU⟩
    have hVW : V ≤ W := (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})
    have h := hα (nerve.edgeMk (homOfLE hVW))
    exact (congrArg (f ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h₀.elim _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h))))

end ComplementaryLemmas
