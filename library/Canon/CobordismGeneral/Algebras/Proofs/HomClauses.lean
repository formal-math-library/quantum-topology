import Canon.CobordismGeneral.Algebras.Proofs.FibreBimodules
import Canon.CobordismGeneral.Algebras.Proofs.HomHoCat
import Canon.CobordismGeneral.Algebras.Proofs.Objects
import Canon.CobordismGeneral.Algebras.Proofs.VertexLift

/-!
# The categories of morphisms between algebras in the model

In the model the homotopy category of the space of arrows between the objects of two algebras of
at most countable dimension is the category of their bimodules of at most countable dimension.
Identity arrows go to regular bimodules and composition witnesses to relative tensor products.

## Main results

* `CobordismGeneral.Algebras.modelHomEquiv`: the equivalence.
* `CobordismGeneral.Algebras.nonempty_modelHomEquiv_idHom_iso`
* `CobordismGeneral.Algebras.nonempty_modelHomEquiv_comp_iso`
-/

open CategoryTheory Simplicial Opposite Morita HigherCat HigherCat.NUpleSimplicialSpace
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

/-- Pairs of isomorphisms lift at the ends of families of one step. -/
theorem liftsIsoPairs_familyFunctor {m : SegalGamma} :
    LiftsIsoPairs (vertexPull ((familyFunctor k).obj m) 1 0)
      (vertexPull ((familyFunctor k).obj m) 1 1) := by
  intro e b₁ b₂ β₁ β₂
  obtain ⟨y, ε, h, hε⟩ := Family.exists_lift e (Fin.cases b₁ fun _ => b₂)
    (Fin.cases β₁ fun i => match i with | ⟨0, _⟩ => β₂)
  exact ⟨y, ε, h 0, h 1, hε 0, hε 1⟩

/-- The family of an algebra, as a vertex of the simplicial category of families over one
label. -/
def objVertex (A : Alg2.{0} k) : ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌) :=
  objFamily A

variable (A B D : Alg2.{0} k) (hA : Module.rank k A.carrier ≤ ℵ₀)
  (hB : Module.rank k B.carrier ≤ ℵ₀) (hD : Module.rank k D.carrier ≤ ℵ₀)

/-- The families of one step between the objects of two algebras are their bimodules. -/
def modelFibreEquiv :
    HomFibre ((familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B) ≌
      (countableBimodules A B).FullSubcategory :=
  haveI := isEquivalence_fibreBimodules (objFamilyEquiv A hA) (objFamilyEquiv B hB) hA hB
    fun C => (exists_family_of_chains (m := 1) fun _ => C).imp fun _ h => h 0
  (fibreBimodules (objFamilyEquiv A hA) (objFamilyEquiv B hB)).asEquivalence

/-- The homotopy category of the space of arrows between the objects of two algebras of countable
dimension is the category of their bimodules of countable dimension. -/
def modelHomEquiv :
    hoCat (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).homSpace (algPoint A) (algPoint B)) ≌
      (countableBimodules A B).FullSubcategory :=
  haveI := isEquivalence_fibreToHoCat (liftsIsoPairs_familyFunctor (k := k)) (objVertex A)
    (objVertex B)
  (fibreToHoCat (G := (familyFunctor k).obj (1 : ℕ))
    (objVertex A) (objVertex B)).asEquivalence.symm.trans
    (modelFibreEquiv A B hA hB)

/-- An arrow isomorphic to that of a family of one step goes to the bimodule of that family. -/
theorem nonempty_modelHomEquiv_obj_iso
    (e : HomFibre ((familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B))
    {p : hoCat (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).homSpace (algPoint A)
      (algPoint B))}
    (φ : p ≅ hoCat.mk (chainArrow e.obj e.fst e.snd)) :
    Nonempty (((modelHomEquiv A B hA hB).functor.obj p).obj ≅
      ((fibreBimodules (objFamilyEquiv A hA) (objFamilyEquiv B hB)).obj e).obj) := by
  have := isEquivalence_fibreToHoCat (liftsIsoPairs_familyFunctor (k := k)) (objVertex A)
    (objVertex B)
  let F := fibreToHoCat (G := (familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B)
  exact ⟨(ObjectProperty.ι _).mapIso ((modelFibreEquiv A B hA hB).functor.mapIso
    (F.asEquivalence.inverse.mapIso (φ ≪≫ eqToIso (fibreToHoCat_obj e).symm) ≪≫
      (F.asEquivalence.unitIso.app e).symm))⟩

/-- The identity arrow of the object of an algebra goes to the regular bimodule. -/
theorem nonempty_modelHomEquiv_idHom_iso :
    Nonempty (((modelHomEquiv A A hA hA).functor.obj
      (hoCat.mk (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).idHom (algPoint A)))).obj ≅
        𝟙 A) := by
  let G := (familyFunctor k).obj (1 : ℕ)
  have h : ∀ i : Fin 2, (vertexPull G _ i).obj
      ((chainPull G (SimplexCategory.σ (0 : Fin 1))).obj (objVertex A)) = objVertex A := fun i =>
    congrArg (fun θ : Fin 1 →o Fin 1 => (Family.pull θ id rfl).obj (objFamily A))
      (OrderHom.ext ((SimplexCategory.σ (0 : Fin 1)).toOrderHom.comp
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom) OrderHom.id
        (funext fun _ => Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm))
  let e : HomFibre G (objVertex A) (objVertex A) :=
    ⟨(chainPull G (SimplexCategory.σ (0 : Fin 1))).obj (objVertex A), h 0, h 1⟩
  obtain ⟨φ⟩ := nonempty_modelHomEquiv_obj_iso A A hA hA e
    (eqToIso (congrArg hoCat.mk (idHom_eq_chainArrow (G := G) (objVertex A) (h 0) (h 1))))
  exact ⟨φ ≪≫ fibreBimodulesConstIso (objFamilyEquiv A hA) e
    (congrArg (fun θ : Fin 2 →o Fin 1 => (Family.pull θ id rfl).obj (objFamily A))
      (OrderHom.ext _ _ (funext fun _ => Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)))⟩

/-- The composite side of a composition witness goes to the relative tensor product of the
bimodules of its two other sides. -/
theorem nonempty_modelHomEquiv_comp_iso
    (t : (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compSpace (algPoint A) (algPoint B)
      (algPoint D)).Obj) :
    Nonempty (((modelHomEquiv A D hA hD).functor.obj (hoCat.mk (objMap
        (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compComposite (algPoint A) (algPoint B)
          (algPoint D)) t))).obj ≅
      ((modelHomEquiv A B hA hB).functor.obj (hoCat.mk (objMap
          (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compFirst (algPoint A) (algPoint B)
            (algPoint D)) t))).obj ≫
        ((modelHomEquiv B D hB hD).functor.obj (hoCat.mk (objMap
          (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compSecond (algPoint A) (algPoint B)
            (algPoint D)) t))).obj) := by
  obtain ⟨τ, ha, hb, hc, ⟨φ₁⟩, ⟨φ₂⟩, ⟨φ₃⟩⟩ :=
    exists_chain_sides_of_compSpace (G := (familyFunctor k).obj (1 : ℕ))
      (liftsVertices_familyFunctor k (1 : ℕ) 2) t
  obtain ⟨ψ₁⟩ := nonempty_modelHomEquiv_obj_iso A B hA hB
    ⟨_, (vertex_face τ 2 0).trans ha, (vertex_face τ 2 1).trans hb⟩ φ₁
  obtain ⟨ψ₂⟩ := nonempty_modelHomEquiv_obj_iso B D hB hD
    ⟨_, (vertex_face τ 0 0).trans hb, (vertex_face τ 0 1).trans hc⟩ φ₂
  obtain ⟨ψ₃⟩ := nonempty_modelHomEquiv_obj_iso A D hA hD
    ⟨_, (vertex_face τ 1 0).trans ha, (vertex_face τ 1 1).trans hc⟩ φ₃
  obtain ⟨χ⟩ := nonempty_fibreBimodules_comp_iso (objFamilyEquiv A hA) (objFamilyEquiv B hB)
    (objFamilyEquiv D hD) τ
    ⟨_, (vertex_face τ 2 0).trans ha, (vertex_face τ 2 1).trans hb⟩
    ⟨_, (vertex_face τ 0 0).trans hb, (vertex_face τ 0 1).trans hc⟩
    ⟨_, (vertex_face τ 1 0).trans ha, (vertex_face τ 1 1).trans hc⟩ rfl rfl rfl
  exact ⟨ψ₃ ≪≫ χ ≪≫ Bicategory.whiskerRightIso ψ₁.symm _ ≪≫ Bicategory.whiskerLeftIso _ ψ₂.symm⟩

end CobordismGeneral.Algebras
