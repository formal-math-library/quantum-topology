import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOfDescent
import Canon.Lemmas.InfinityCat.PrLDuality.RightMapTerminalArrows
import Canon.Lemmas.InfinityCat.PrLLimits.ProductPresentable

/-!
# The product of presentable infinity-categories as their coproduct

The product `C` of a small family `D` of presentable infinity-categories is its coproduct in `Pr^L`.
The insertions are left adjoint to the projections, and every object of `C` is the coproduct of the
insertions of its components (Lurie, *Higher topos theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).
This is the case of a discrete index category in the description of a colimit by descent.

## Main results

* `ComplementaryLemmas.exists_leftAdjoint_of_isRightMap`: the adjoint functor theorem for left adjoints.
* `ComplementaryLemmas.RestrictionFamily.exists_sections_cone`: the map from a cone to the sections.
* `ComplementaryLemmas.RestrictionFamily.exists_colimit_of_isDiscrete`: the coproduct and its description.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas

open InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **The adjoint functor theorem.** An accessible functor of presentable infinity-categories that
preserves small limits has a left adjoint. -/
theorem exists_leftAdjoint_of_isRightMap {C D : SSet.QCat.{w}}
    (hC : InfinityCat.IsPresentable.{v} C.obj) (hD : InfinityCat.IsPresentable.{v} D.obj)
    {G : D ⟶ C} (hG : IsRightMap.{v} G.hom) :
    ∃ F : C ⟶ D, Nonempty (InfinityCat.Adjunction F G) := by
  have : Quasicategory C.obj.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.obj.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨s, -, a⟩ := exists_section_terminalPart (hasTerminalArrows_op_of_isRightMap hC hD hG)
  let R := s ≫ (terminalPart (opFunctor.map G.hom)).ι ≫ arrowsFrom.base (opFunctor.map G.hom)
  let F : C ⟶ D := ObjectProperty.homMk (opEquivalence.fullyFaithfulFunctor.preimage R)
  have hF : qcatOpMap F = ObjectProperty.homMk R :=
    congrArg ObjectProperty.homMk (opEquivalence.fullyFaithfulFunctor.map_preimage R)
  refine ⟨F, nonempty_adjunction_qcatOpMap_iff.1 ?_⟩
  rw [hF]
  exact a

namespace RestrictionFamily

open InfinityCat.Monadicity LanglandsStatement

variable {I : Type w} [SmallCategory I] {D : I ⥤ SSet.{w}}

/-- Evaluation of a family of Cartesian sections. -/
theorem whiskerRight_cartesianSectionsEval {R S Z : SSet.{w}} {p : R ⟶ S}
    (a : Z ⟶ (cartesianSections p : SSet.{w})) :
    a ▷ S ≫ cartesianSectionsEval p = lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry
      (a ≫ (cartesianSections p).ι ≫ (sectionsWith p (𝟙 S) fun _ => True).ι) := by
  have h : a ▷ S ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ S ◁ a :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [cartesianSectionsEval, reassoc_of% h, ← MonoidalClosed.uncurry_natural_left]

/-- Maps to the Cartesian sections are determined by their evaluations. -/
theorem cartesianSections_hom_ext {R S Z : SSet.{w}} {p : R ⟶ S}
    {a b : Z ⟶ (cartesianSections p : SSet.{w})}
    (h : a ▷ S ≫ cartesianSectionsEval p = b ▷ S ≫ cartesianSectionsEval p) : a = b := by
  rw [whiskerRight_cartesianSectionsEval, whiskerRight_cartesianSectionsEval] at h
  have h' := congrArg (lift (snd S Z) (fst S Z) ≫ ·) h
  have hs : lift (snd S Z) (fst S Z) ≫ lift (snd _ _) (fst _ _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  simp only [reassoc_of% hs] at h'
  exact (cancel_mono (cartesianSections p).ι).1 ((cancel_mono _).1
    (by simpa only [Category.assoc] using MonoidalClosed.uncurry_injective h'))

/-- A cone maps to the Cartesian sections of the family. -/
theorem exists_sections_cone (hD : ∀ i, Quasicategory (D.obj i)) {C : SSet.{w}}
    (hC : Quasicategory C) (β : (Functor.const _).obj C ⟶ D) :
    ∃ κ : C ⟶ cartesianSections (restrictionFamily.proj D),
      κ ▷ _ ≫ cartesianSectionsEval _ = restrictionFamilyCone β := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := restrictionFamily.proj D) (m := 𝟙 _)
    (P := fun _ => True) (lift (snd _ _) (fst _ _) ≫ restrictionFamilyCone β)
    (by rw [Category.assoc, restrictionFamilyCone_proj, lift_snd, Category.comp_id])
    fun _ => trivial
  have hle : Subcomplex.range g ≤ cartesianSections (restrictionFamily.proj D) :=
    range_le_fullSubcomplex g fun v e => by
      change SSet.IsCartesianEdge _ (((homVertexEquiv _ _).symm
        ((g ≫ (sectionsWith _ _ _).ι).app _ v)).app _ e)
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, hg]
      exact (congrArg (fun x => SSet.IsCartesianEdge (restrictionFamily.proj D)
        ((restrictionFamilyCone β).app _ (x, e))) (const_app_one v e)).mpr
          (isCartesianEdge_cone hD hC β v e)
  refine ⟨Subcomplex.lift g hle, ?_⟩
  have hs : lift (snd C (nerve I).op) (fst C (nerve I).op) ≫ lift (snd _ _) (fst _ _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [whiskerRight_cartesianSectionsEval, Subcomplex.lift_ι_assoc, hg, reassoc_of% hs]

/-- Over a discrete index category every simplex of the base is constant. -/
theorem exists_const_app_eq [IsDiscrete I] {n : SimplexCategoryᵒᵖ} (b : (nerve I).op.obj n) :
    ∃ i : I, ∀ {Z : SSet.{w}} (z : Z.obj n),
      (SSet.const (opObjEquiv.symm (objVertex i)) : Z ⟶ (nerve I).op).app n z = b := by
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective b
  let c' : ComposableArrows I n.unop.len := c
  have h : (CategoryTheory.Functor.const _).obj (c'.obj 0) = c' :=
    CategoryTheory.Functor.ext (fun k => IsDiscrete.eq_of_hom (c'.map (homOfLE (Fin.zero_le k))))
      fun _ _ _ => Subsingleton.elim _ _
  exact ⟨c'.obj 0, fun z => congrArg (opObjEquiv (X := nerve I)).symm h⟩

/-- Over a discrete index category a map with a variable in the base is determined by its values at
the indices. -/
theorem hom_ext_of_isDiscrete [IsDiscrete I] {Z R : SSet.{w}} {f g : Z ⊗ (nerve I).op ⟶ R}
    (h : ∀ i, lift (𝟙 Z) (SSet.const (opObjEquiv.symm (objVertex i))) ≫ f =
      lift (𝟙 Z) (SSet.const (opObjEquiv.symm (objVertex i))) ≫ g) : f = g := by
  ext n ⟨z, t⟩
  obtain ⟨i, hi⟩ := exists_const_app_eq t
  rw [← hi z]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) z

/-- Over a discrete index category maps to the Cartesian sections are determined by their values. -/
theorem cartesianSections_hom_ext_of_isDiscrete [IsDiscrete I] {Z : SSet.{w}}
    {a b : Z ⟶ (cartesianSections (restrictionFamily.proj D) : SSet.{w})}
    (h : ∀ i, a ≫ cartesianSectionsValue _ (opObjEquiv.symm (objVertex i)) =
      b ≫ cartesianSectionsValue _ (opObjEquiv.symm (objVertex i))) : a = b := by
  have hv : ∀ (a : Z ⟶ (cartesianSections (restrictionFamily.proj D) : SSet.{w})) s,
      lift (𝟙 Z) (SSet.const s) ≫ a ▷ _ ≫ cartesianSectionsEval _ =
        a ≫ cartesianSectionsValue _ s ≫ (fibre _ s).ι := fun a s => by
    rw [cartesianSectionsValue_ι, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp [comp_const]))
  exact cartesianSections_hom_ext (hom_ext_of_isDiscrete fun i => (hv a _).trans
    ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fibre _ _).ι) (h i))).trans
      (Category.assoc _ _ _)).trans (hv b _).symm))

/-- **Descent for a product.** Over a discrete index category the infinity-category of Cartesian
sections is the product. -/
theorem isIso_of_isLimit [IsDiscrete I] {C : SSet.{w}} {β : (Functor.const _).obj C ⟶ D}
    (hβ : IsLimit (Cone.mk C β)) {κ : C ⟶ cartesianSections (restrictionFamily.proj D)}
    (hκ : κ ▷ _ ≫ cartesianSectionsEval _ = restrictionFamilyCone β) : IsIso κ := by
  choose e he using exists_iso_fibre D
  let v (i : I) := cartesianSectionsValue (restrictionFamily.proj D) (opObjEquiv.symm (objVertex i))
  let s : Cone D := ⟨(cartesianSections (restrictionFamily.proj D) : SSet.{w}),
    { app := fun i => v i ≫ (e i).inv
      naturality := fun i j f => by
        obtain rfl := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp }⟩
  have hv (i) : κ ≫ v i = β.app i ≫ (e i).hom := comp_cartesianSectionsValue hκ i (he i)
  have hμ (i) : hβ.lift s ≫ β.app i = v i ≫ (e i).inv := hβ.fac s i
  refine ⟨hβ.lift s, hβ.hom_ext fun i => ?_, cartesianSections_hom_ext_of_isDiscrete fun i => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) (hμ i)).trans
      (by rw [← Category.assoc, hv]; simp))
  · rw [Category.assoc]
    refine (congrArg (hβ.lift s ≫ ·) (hv i)).trans ?_
    rw [← Category.assoc, hμ]
    simp [v]

attribute [local instance] TwoCells.homCategoryQCat

/-- **The product of presentable infinity-categories is their coproduct in `Pr^L`.**  The cone `β`
with point `C` exhibits `C` as the product of the infinity-categories `D i`.  Then `C` is, by an
equivalence `Ψ`, their coproduct in `Pr^L`; the insertions into it are left adjoint to the
projections `β_i`; and each object `x` of `C` is, naturally in `x`, the coproduct of the insertions
of its components `β_i x`. -/
theorem exists_colimit_of_isDiscrete [IsDiscrete I] [Small.{v} I]
    (hD : ∀ i, Quasicategory (D.obj i)) (hP : ∀ i, InfinityCat.IsPresentable.{v} (D.obj i))
    {C : SSet.QCat.{w}} {β : (Functor.const _).obj C.obj ⟶ D} (hβ : IsLimit (Cone.mk C.obj β)) :
    ∃ (colim : SSet.QCat.{w}) (cocone : restrictionFamily D ⟶ colim.obj) (Φ : colim ⟶ C)
      (Ψ : C ⟶ colim), IsFamilyColimit.{v} (restrictionFamily.proj D) cocone ∧
      (∃ a : Bicategory.Adjunction Φ Ψ, IsIso a.unit ∧ IsIso a.counit) ∧
      (∀ i, Nonempty (Bicategory.Adjunction
        ((ObjectProperty.homMk (value D i ≫ cocone) : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ colim) ≫
          Φ) (ObjectProperty.homMk (β.app i)))) ∧
      ∃ h : (C.obj ⊗ (nerve I).op) ⊗ Δ[1] ⟶ colim.obj,
        ι₀ ≫ h = restrictionFamilyCone β ≫ cocone ∧ ι₁ ≫ h = fst _ _ ≫ Ψ.hom ∧
        ∀ x : C.obj _⦋0⦌,
          IsColimitCocone (lift (SSet.const x) (𝟙 _) ▷ Δ[1] ≫ h) (Ψ.hom.app _ x) := by
  obtain ⟨κ, hκ⟩ := exists_sections_cone hD C.property β
  have := isIso_of_isLimit hβ hκ
  let c : Fan fun i => D.obj i := Fan.mk C.obj β.app
  let g (s : Fan fun i => D.obj i) : Cone D := ⟨s.pt,
    { app := s.proj
      naturality := fun i j f => by
        obtain rfl := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp }⟩
  have hc : IsLimit c := Fan.IsLimit.mk c (fun s => hβ.lift (g s)) (fun s i => hβ.fac (g s) i)
    fun s m hm => hβ.hom_ext fun i => (hm i).trans (hβ.fac (g s) i).symm
  have : Quasicategory c.pt := C.property
  have hCP : InfinityCat.IsPresentable.{v} C.obj := isPresentable_of_isLimit_fan hc hP
  refine exists_colimit_of_descent (fun n => ?_) hD hP (fun {i j} f => ?_) hCP β (fun i => ?_) κ
    (isEquivalence_of_isIso κ) hκ
  · refine small_of_surjective (α := I) (f := fun i => (nerve I).op.map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (opObjEquiv.symm (objVertex i))) fun b => ?_
    obtain ⟨i, hi⟩ := exists_const_app_eq b
    exact ⟨i, hi b⟩
  · obtain rfl := IsDiscrete.eq_of_hom f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨𝟙 _, ⟨Adjunction.ofIso _ _ ((Category.id_comp _).trans (D.map_id i))
      ((Category.comp_id _).trans (D.map_id i))⟩⟩
  · exact exists_leftAdjoint_of_isRightMap (C := ⟨_, hD i⟩) (hP i) hCP
      (isRightMap_proj_of_isLimit_fan hc hP i)

end RestrictionFamily

end ComplementaryLemmas
