import Canon.Lemmas.Checks.TangentialTypes.Classification
import Canon.Lemmas.CobordismProgram.ChangeOfBundle

/-!
# The cobordism categories of isomorphic bundles

Composition of the structures with an isomorphism of bundles is an isomorphism of the cobordism
categories. A vector bundle of rank `d` over a paracompact Hausdorff space is isomorphic to the
bundle `θ^*γ_d` of a map `θ` to `BO(d)`, so that its cobordism category is that of `θ`.

## Main results

* `CobordismProgram.cobordismNerveIso`: isomorphic bundles have isomorphic nerves.
* `CobordismProgram.exists_cobordismNerve_iso`: the nerve for a vector bundle is that of a
  tangential structure.
-/

open Bundle CategoryTheory HigherBord

noncomputable section

namespace CobordismProgram

section Isomorphism

variable {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type} {d : ℕ}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : Continuous Φ)
  (hΦL : ∀ x : X, ∃ (b : X') (L : E x ≃ₗ[ℝ] E' b),
    ∀ v : E x, Φ (TotalSpace.mk' F x v) = TotalSpace.mk' F' b (L v))
  {Ψ : TotalSpace F' E' → TotalSpace F E} (hΨ : Continuous Ψ)
  (hΨL : ∀ x : X', ∃ (b : X) (L : E' x ≃ₗ[ℝ] E b),
    ∀ v : E' x, Ψ (TotalSpace.mk' F' x v) = TotalSpace.mk' F b (L v))

/-- Composition of the structures with an isomorphism of bundles and then with its inverse changes
nothing. -/
theorem cobordismCategoryMap_comp_eq_id (h : Function.LeftInverse Ψ Φ) :
    cobordismCategoryMap (d := d) hΦ hΦL ≫ cobordismCategoryMap hΨ hΨL = 𝟙 _ := by
  have himage (l : ℕ) (G : Set (GraphInf F E 1 l)) :
      changeValue Ψ '' (changeValue Φ '' G) = G := by
    rw [← Set.image_comp, show changeValue Ψ ∘ changeValue Φ = @id (GraphInf F E 1 l) from
      funext fun z ↦ Prod.ext rfl (h z.2), Set.image_id]
  refine NatTrans.ext (funext fun L ↦ ?_)
  have hobj (A : CobObj F E d L.unop.len) :
      (A.changeBundle hΦ hΦL).changeBundle hΨ hΨL = A := CobObj.ext rfl (himage _ A.cylinder)
  refine Cat.Hom.ext (CategoryTheory.Functor.ext hobj fun A B g ↦ CobHom.ext_graph ?_)
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj A) (hobj B).symm _).symm
  cases g with
  | id => rfl
  | bordism W => exact congrArg some (himage _ W.graph)

/-- **Isomorphic bundles have isomorphic nerves** of their cobordism categories, by composition of
the structures with the isomorphism. -/
def cobordismNerveIso (h : Function.LeftInverse Ψ Φ) (h' : Function.LeftInverse Φ Ψ) :
    cobordismNerve F E d ≅ cobordismNerve F' E' d :=
  Functor.isoWhiskerLeft _ ((flipFunctor _ _ _).mapIso (Functor.isoWhiskerRight
    { hom := cobordismCategoryMap hΦ hΦL
      inv := cobordismCategoryMap hΨ hΨL
      hom_inv_id := cobordismCategoryMap_comp_eq_id hΦ hΦL hΨ hΨL h
      inv_hom_id := cobordismCategoryMap_comp_eq_id hΨ hΨL hΦ hΦL h' } nerveFunctor))

end Isomorphism

/-- **The nerve for a vector bundle is that of a tangential structure.** A vector bundle of rank `d`
over a paracompact Hausdorff space is isomorphic to `θ^*γ_d` for a map `θ` to `BO(d)`, and the
isomorphism identifies the nerves of the cobordism categories. -/
theorem exists_cobordismNerve_iso {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {d : ℕ} (ξ : VectorBundleOfRank ℝ X d) : ∃ θ : C(X, TopCat.infiniteGrassmannian d),
      ξ.Isomorphic (Checks.TangentialTypes.ofMap θ) ∧
      Nonempty (cobordismNerve (EuclideanSpace ℝ (Fin d)) ξ.E d ≅
        cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  obtain ⟨θ, ⟨e, he, he'⟩, -⟩ := Checks.TangentialTypes.exists_classifyingMap ξ
  exact ⟨θ, ⟨e, he, he'⟩, ⟨cobordismNerveIso he (fun x ↦ ⟨x, e x, fun _ ↦ rfl⟩) he'
    (fun x ↦ ⟨x, (e x).symm, fun _ ↦ rfl⟩)
    (fun p ↦ congrArg (TotalSpace.mk' _ p.proj) ((e p.proj).symm_apply_apply p.snd))
    fun p ↦ congrArg (TotalSpace.mk' _ p.proj) ((e p.proj).apply_symm_apply p.snd)⟩⟩

end CobordismProgram
