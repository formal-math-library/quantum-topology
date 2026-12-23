/-
The operadic nerve is an isofibration over the pointed finite sets.
-/
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# The operadic nerve is an isofibration

An isomorphism of pointed finite sets renumbers the members of a family, so the operadic nerve of a
topological category is an isofibration over the nerve of pointed finite sets.

## Main definitions and results

* `Checks.CubesAndDisks.renumber`: the members of a family in another order.
* `Checks.CubesAndDisks.isIsofibration_proj`: the isofibration.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace Checks.CubesAndDisks

/-- An isomorphism of pointed finite sets is a bijection. -/
theorem exists_equiv_of_isIso {k l : ℕ} (φ : FinPtd.of.{u} k ⟶ FinPtd.of l) [IsIso φ] :
    ∃ e : Fin k ≃ Fin l, ∀ i, φ i = some (e i) := by
  choose f hf hf' using fun i =>
    Option.bind_eq_some_iff.1 (congrFun (IsIso.hom_inv_id φ) i : (φ i).bind (inv φ) = some i)
  choose g hg hg' using fun j =>
    Option.bind_eq_some_iff.1 (congrFun (IsIso.inv_hom_id φ) j : (inv φ j).bind φ = some j)
  exact ⟨⟨f, g, fun i => Option.some.inj ((hg (f i)).symm.trans (hf' i)),
    fun j => Option.some.inj ((hf (g j)).symm.trans (hg' j))⟩, hf⟩

variable {C : Type (u + 1)} [Category.{u} C]

/-- An identity between equal members of a family is the identity of one member. -/
theorem sigma_eq_id {ι : Type*} {Z : ι → C} {i j : ι} (h : j = i) {f : Z i ⟶ Z j}
    (hf : f = eqToHom (congrArg Z h.symm)) : (⟨j, f⟩ : Σ j, Z i ⟶ Z j) = ⟨i, 𝟙 _⟩ := by
  subst h hf
  rfl

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The members of a family in another order. -/
def renumber (X : Fam U hC) {l : ℕ} (e : Fin X.1 ≃ Fin l) : X ≅ ⟨l, fun j => X.2 (e.symm j)⟩ where
  hom := Fam.Hom.ofIndexed e (fun i => eqToHom (congrArg X.2 (e.symm_apply_apply i).symm))
    (fun _ => ((isIso_iff_bijective _).1 inferInstance).1)
    fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst (e.injective.ne h.ne) _ _
  inv := Fam.Hom.ofIndexed e.symm (fun _ => 𝟙 _)
    (fun _ => ((isIso_iff_bijective _).1 inferInstance).1)
    fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst (e.symm.injective.ne h.ne) _ _
  hom_inv_id := Subtype.ext (funext fun i => congrArg Sum.inr
    (sigma_eq_id (Z := X.2) (e.symm_apply_apply i) (Category.comp_id _)))
  inv_hom_id := Subtype.ext (funext fun j => congrArg Sum.inr
    (sigma_eq_id (Z := fun j => X.2 (e.symm j)) (e.apply_symm_apply j) (Category.id_comp _)))

variable (U hC) in
/-- **The operadic nerve is an isofibration over the nerve of pointed finite sets.** -/
theorem isIsofibration_proj : InfinityCat.IsIsofibration (proj U hC) := by
  refine ⟨inferInstance, inferInstanceAs (Quasicategory (nerve FinPtd)),
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _, fun x y f ⟨I⟩ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X, vertex X = x := ⟨_, vertex_family x⟩
  obtain ⟨a, ⟨l⟩, φ, hφ⟩ := ComposableArrows.mk₁_surjective (C := FinPtd.{u + 1}) f.edge
  obtain rfl : a = FinPtd.of X.1 := by
    have h := f.src_eq
    rw [hφ] at h
    exact congrArg (fun s : ComposableArrows FinPtd.{u + 1} 0 => s.obj 0)
      (h.trans (proj_app_vertex X))
  have : IsIso φ := isIso_of_isInvertibleEdge_nerve_mk₁ φ ⟨I.ofEq hφ⟩
  obtain ⟨e, he⟩ := exists_equiv_of_isIso φ
  have : IsIso (renumber X e).hom := Iso.isIso_hom _
  obtain ⟨J⟩ := isInvertibleEdge_nerve_mk₁ (renumber X e).hom
  refine ⟨_, Edge.mk (edge (renumber X e).hom) (δ_one_edge _) rfl,
    ⟨(J.map (CoherentNerve.ofNerve (Fam U hC))).ofEq rfl⟩, ?_⟩
  refine (proj_app_edge _).trans (Eq.trans ?_ hφ.symm)
  exact congrArg ComposableArrows.mk₁ (funext fun i => (he i).symm)

end Checks.CubesAndDisks
