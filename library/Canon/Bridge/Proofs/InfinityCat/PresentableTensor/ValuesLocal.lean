import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.LocalTransfer
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Presentations
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.RestrictionAdjoint
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesComparison
import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# The presheaves of values of functors with left adjoints are local

Let `C` and `D` be local parts of presheaves on `J` and `J'`, for sets of edges `S` and `S'`.  In
each variable the presheaf of values of a functor `Cᵒᵖ ⟶ D` with a left adjoint is a presheaf of
`C`, respectively of `D`.  As restriction is right adjoint to the extension of a map of small
quasicategories to presheaves, the presheaf of values is local for the images of `S` and `S'`
under the extensions of the rows and columns of `J ⊗ J'`.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.IsLocalObject.of_vertexIso`: objects isomorphic to local ones are local.
* `InfinityCat.isLocalObject_valuesPresheaf`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityFoundations (evaluation IsYonedaEmbedding)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

section

variable {X : SSet.{u}} [Quasicategory X]

attribute [local instance] TwoCells.homCategoryQCat in
/-- The identity is left adjoint to itself. -/
theorem isLeftAdjoint_id_self : IsLeftAdjoint (𝟙 X) (𝟙 X) := by
  let X' : QCat.{u} := ⟨X, inferInstance⟩
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory (𝟙 X') (𝟙 X')).2
    ⟨CategoryTheory.Bicategory.Adjunction.id X'⟩
  exact a.isLeftAdjoint

/-- **An object isomorphic to a local object is local.** -/
theorem IsLocalObject.of_vertexIso {S : Set (X _⦋1⦌)} {a b : X _⦋0⦌} (ha : IsLocalObject S a)
    (h : X.VertexIso a b) : IsLocalObject S b := by
  -- a functor equivalent to the identity with value `a` at `b`
  let i : Δ[0] ⟶ X := SSet.const b
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have hab : ((ihom (Δ[0] : SSet.{u})).obj X).VertexIso (diagramVertex i)
      (diagramVertex (SSet.const a : Δ[0] ⟶ X)) :=
    nonempty_hoIso_diagramVertex_const _ ⟨h.some.symm⟩
  obtain ⟨m⟩ := hab
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : ((ihom (Δ[0] : SSet.{u})).obj X).IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  obtain ⟨J⟩ := hinv
  let f : Edge (((pre i).app X).app _ (diagramVertex (𝟙 X)))
      (diagramVertex (SSet.const a : Δ[0] ⟶ X)) :=
    Edge.mk ε.edge (by rw [pre_app_diagramVertex, Category.comp_id]; exact ε.src_eq) ε.tgt_eq
  obtain ⟨g, E, ⟨K⟩, hE⟩ := (isIsofibration_pre (Y := X) i).2.2.2 (diagramVertex (𝟙 X)) _ f
    ⟨J.ofEq rfl⟩
  have hg : i ≫ homOfVertex g = SSet.const a := by
    have e : ((pre i).app X).app _ g = diagramVertex (SSet.const a : Δ[0] ⟶ X) :=
      (E.map ((pre i).app X)).tgt_eq.symm.trans
        ((congrArg (((ihom (Δ[0] : SSet.{u})).obj X).δ 0) hE).trans f.tgt_eq)
    have e' := congrArg homOfVertex e
    rwa [homOfVertex_pre_app_vertex, homOfVertex_diagramVertex_eq] at e'
  have hga : (homOfVertex g).app _ b = a := by
    have h' := congrArg (fun k => k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hg
    simpa [i] using h'
  have hid : NatEquiv (𝟙 X) (homOfVertex g) := by
    rw [natEquiv_iff_vertexIso, diagramVertex_homOfVertex_eq]
    exact nonempty_hoIso_of_edge E
      ⟨K.inv, K.inv, ⟨K.homInvId⟩, ⟨K.invHomId⟩⟩
  have hL := isLeftAdjoint_id_self.of_natEquiv_right hid
  have := hL.isLocalObject_image (S := S) (F := b) (by rw [hga]; exact ha)
  simpa using this

end

variable {C D J J' : SSet.{w + 1}} [Quasicategory C] [Quasicategory D] [Quasicategory J]
  [Quasicategory J'] [∀ n, Small.{w} (J.obj n)] [∀ n, Small.{w} (J'.obj n)]
  [Quasicategory (J ⊗ J')] [∀ n, Small.{w} ((J ⊗ J').obj n)]

omit [Quasicategory C] [Quasicategory D] [Quasicategory J] [∀ n, Small.{w} (J.obj n)]
  [Quasicategory J'] [∀ n, Small.{w} (J'.obj n)] [Quasicategory (J ⊗ J')]
  [∀ n, Small.{w} ((J ⊗ J').obj n)] in
/-- The rows of the presheaf of values are the presheaves of the values. -/
theorem pre_app_valuesPresheaf_row (i : J ⟶ C) (ιD : D ⟶ presheaves.{w} J')
    (h : (rightAdjointFunctors C.op D : SSet.{w + 1}) _⦋0⦌) (c : J _⦋0⦌) :
    ((MonoidalClosed.pre (opFunctor.map (lift (SSet.const c) (𝟙 J')))).app
        kanComplexNerve.{w}).app _ ((valuesPresheaf i ιD).app _ h) =
      ιD.app _ ((homOfVertex h.1).app _ (opObjEquiv.symm (i.app _ c))) := by
  have hh : homOfVertex h.1 =
      lift (𝟙 C.op) (SSet.const h) ≫ uncurry (rightAdjointFunctors C.op D).ι :=
    homOfVertex_app_eq_lift_comp_uncurry (rightAdjointFunctors C.op D).ι h
  set v := (homOfVertex h.1).app _ (opObjEquiv.symm (i.app _ c)) with hv
  rw [← diagramVertex_homOfVertex_eq (ιD.app _ v),
    ← diagramVertex_homOfVertex_eq (((MonoidalClosed.pre (opFunctor.map (lift (SSet.const c)
      (𝟙 J')))).app kanComplexNerve.{w}).app _ _)]
  refine congrArg diagramVertex ?_
  rw [homOfVertex_pre_app_vertex, homOfVertex_app_eq_lift_comp_uncurry,
    homOfVertex_app_eq_lift_comp_uncurry, valuesPresheaf, uncurry_curry, pairValues]
  conv_rhs => rw [uncurry_eq, lift_whiskerLeft_assoc, const_comp]
  simp only [← Category.assoc]
  refine congrArg (· ≫ evaluation J') ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [← Functor.map_comp]
  · have key : lift (opFunctor.map (SSet.const (i.app _ c) : J' ⟶ C)) (SSet.const h) ≫
        uncurry (rightAdjointFunctors C.op D).ι = SSet.const v := by
      rw [hv, ← const_comp (opObjEquiv.symm (i.app _ c)) (homOfVertex h.1), hh, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
        opFunctor_map_const]
    simp [← Functor.map_comp, comp_lift_assoc, reassoc_of% key]

/-- **The presheaves of values of functors with left adjoints are local.** -/
theorem isLocalObject_valuesPresheaf {i : J ⟶ C} {yC : J ⟶ presheaves.{w} J}
    (hyC : IsYonedaEmbedding yC) {LC : presheaves.{w} J ⟶ C} {ιC : C ⟶ presheaves.{w} J}
    (hLC : IsLeftAdjoint LC ιC) (hi : NatEquiv (yC ≫ LC) i)
    {S : Set ((presheaves.{w} J) _⦋1⦌)} (hS : ∀ c, IsLocalObject S (ιC.app _ c))
    {yD : J' ⟶ presheaves.{w} J'} (hyD : IsYonedaEmbedding yD)
    {LD : presheaves.{w} J' ⟶ D} {ιD : D ⟶ presheaves.{w} J'} (hLD : IsLeftAdjoint LD ιD)
    {S' : Set ((presheaves.{w} J') _⦋1⦌)} (hS' : ∀ d, IsLocalObject S' (ιD.app _ d))
    {y₂ : J ⊗ J' ⟶ presheaves.{w} (J ⊗ J')} (hy₂ : IsYonedaEmbedding y₂)
    (Φ : J' _⦋0⦌ → (presheaves.{w} J ⟶ presheaves.{w} (J ⊗ J')))
    (hΦ : ∀ d, SSet.PreservesSmallColimits.{w} (Φ d) ∧
      NatEquiv (yC ≫ Φ d) (lift (𝟙 J) (SSet.const d) ≫ y₂))
    (Ψ : J _⦋0⦌ → (presheaves.{w} J' ⟶ presheaves.{w} (J ⊗ J')))
    (hΨ : ∀ c, SSet.PreservesSmallColimits.{w} (Ψ c) ∧
      NatEquiv (yD ≫ Ψ c) (lift (SSet.const c) (𝟙 J') ≫ y₂))
    {W : Set ((presheaves.{w} (J ⊗ J')) _⦋1⦌)}
    (hW : ∀ e ∈ W, (∃ d s, s ∈ S ∧ (Φ d).app _ s = e) ∨ ∃ c s, s ∈ S' ∧ (Ψ c).app _ s = e)
    (h : (rightAdjointFunctors C.op D : SSet.{w + 1}) _⦋0⦌) :
    IsLocalObject W ((valuesPresheaf i ιD).app _ h) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (presheaves.{w} J) := inferInstance
  have : Quasicategory (presheaves.{w} J') := inferInstance
  have : Quasicategory (presheaves.{w} (J ⊗ J')) := inferInstance
  have hP := isPresentable_presheaves_small J inferInstance
  have hP' := isPresentable_presheaves_small J' inferInstance
  have hP₂ := isPresentable_presheaves_small (J ⊗ J') inferInstance
  rw [isLocalObject_iff_isOrth]
  intro e he
  rcases hW e he with ⟨d, s, hs, rfl⟩ | ⟨c, s, hs, rfl⟩
  · obtain ⟨R, hR⟩ :=
      ((InfinityFoundations.adjointFunctorTheorem_proved.1 _ _ hP hP₂ (Φ d)).1).2 (hΦ d).1
    have hR' := hR.of_natEquiv_right
      (natEquiv_restriction_of_isLeftAdjoint hy₂ hyC hR (hΦ d).2)
    obtain ⟨c, hc⟩ := exists_vertexIso_column hyC hLC hi hyD hLD h d
    exact (isLocalObject_iff_isOrth _ _).1
      (hR'.isLocalObject_image ((hS c).of_vertexIso hc)) _ ⟨s, hs, rfl⟩
  · obtain ⟨R, hR⟩ :=
      ((InfinityFoundations.adjointFunctorTheorem_proved.1 _ _ hP' hP₂ (Ψ c)).1).2 (hΨ c).1
    have hR' := hR.of_natEquiv_right
      (natEquiv_restriction_of_isLeftAdjoint hy₂ hyD hR (hΨ c).2)
    exact (isLocalObject_iff_isOrth _ _).1 (hR'.isLocalObject_image (S := S')
      (by rw [pre_app_valuesPresheaf_row]; exact hS' _)) _ ⟨s, hs, rfl⟩

end InfinityCat
