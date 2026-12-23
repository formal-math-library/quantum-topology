import Canon.Lemmas.ComplementaryLemmas.RanSpace.RestrictionFamily
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.FamilyColimitFinal
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# The colimit of a diagram of restrictions over an index category with an initial object

Let `D` be a diagram of presentable infinity-categories whose maps, read as restrictions, have left
adjoints, and let its index category have an initial object `t`.  Its colimit in `Pr^L` along these
left adjoints is the value at `t`.  Let `β` be a cone on `D` with point `C` whose component at `t`
is an isomorphism.  Then `C` is the colimit as well, the insertions into it are left adjoint to the
components of `β`, and every object `x` of `C` is the colimit of the insertions of its restrictions
`β_i x`.

## Main results

* `ComplementaryLemmas.RestrictionFamily.isColimitCocone_comp_of_contraction`: a diagram on a simplicial
  set contracted onto a vertex has its value there as colimit.
* `ComplementaryLemmas.RestrictionFamily.exists_colimit_of_isInitial`: the colimit and its description.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas.RestrictionFamily

open InfinityCat InfinityCat.Monadicity LanglandsStatement

/-- A diagram on a simplicial set that is contracted onto a vertex has its value there as
colimit. -/
theorem isColimitCocone_comp_of_contraction {S E : SSet.{w}} [Quasicategory E] {t : S _⦋0⦌}
    {K : S ⊗ Δ[1] ⟶ S} (K₀ : ι₀ ≫ K = 𝟙 S) (K₁ : ι₁ ≫ K = SSet.const t)
    (hK : (SSet.yonedaEquiv.symm t : Δ[0] ⟶ S) ▷ Δ[1] ≫ K = SSet.const t) (g : S ⟶ E) :
    IsColimitCocone (K ≫ g) (g.app _ t) := by
  have ht : (SSet.yonedaEquiv.symm t : Δ[0] ⟶ S) = SSet.const t := SSet.yonedaEquiv_symm_zero t
  have hi : IsCofinal (SSet.yonedaEquiv.symm t : Δ[0] ⟶ S) :=
    isCofinal_of_factorization _ (SSet.yonedaEquiv.symm t) (𝟙 S) (Category.comp_id _)
      (stdSimplex.isTerminalObj₀.from S) (stdSimplex.isTerminalObj₀.hom_ext _ _) K K₀
      (by rw [K₁, ht, comp_const]) (by rw [hK, ht, comp_const]) (𝟙 S) (Category.comp_id _)
      (fst _ _) (by rw [ι₀_fst, Category.comp_id]) (ι₁_fst _) rfl
  have hx : ι₁ ≫ K ≫ g = SSet.const (g.app _ t) := by
    rw [← Category.assoc, K₁, const_comp]
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hi hx).1 ?_
  rw [← Category.assoc, hK, const_comp]
  exact isColimitCocone_const_stdSimplex_zero _

variable {I : Type w} [SmallCategory I] {D : I ⥤ SSet.{w}} {t : I}

/-- The initial index is a strongly final vertex of the base. -/
theorem isStronglyFinal_objVertex (ht : IsInitial t) :
    IsStronglyFinal (opObjEquiv.symm (objVertex t) : (nerve I).op _⦋0⦌) := by
  have hi : IsStronglyInitial (objVertex t : (nerve I) _⦋0⦌) := fun n τ hτ =>
    nerve_boundary_extension_of_isInitial ht n τ hτ
  exact (isStronglyFinal_iff_isStronglyInitial_op _).2
    ((isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.inv.app (nerve I)) _).2 hi)

attribute [local instance] TwoCells.homCategoryQCat

/-- An isomorphism of infinity-categories is an adjoint equivalence of the homotopy 2-category. -/
theorem exists_adjunction_of_iso {C E : SSet.QCat.{w}} (Ψ : C ≅ E) :
    ∃ a : Bicategory.Adjunction Ψ.inv Ψ.hom, IsIso a.unit ∧ IsIso a.counit :=
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso Ψ.inv_hom_id.symm)
    (eqToIso Ψ.hom_inv_id)
  ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩, e.unit.isIso_hom,
    e.counit.isIso_hom⟩

/-- **The left adjoints of a cone with invertible component at `t`.**  They are the transports from
`D i` to `D t`, so every map out of the family that inverts coCartesian edges is compatible with
them. -/
theorem exists_adjunction_cone (ht : IsInitial t) (hD : ∀ i, Quasicategory (D.obj i))
    (hp : IsCoCartesianFibration (restrictionFamily.proj D)) {C : SSet.QCat.{w}}
    (β : (Functor.const _).obj C.obj ⟶ D) [IsIso (β.app t)] (i : I) :
    ∃ F : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ C,
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (β.app i))) ∧
      ∀ {E : SSet.{w}} (c : restrictionFamily D ⟶ E),
        (∀ e, IsCoCartesianEdge (restrictionFamily.proj D) e →
          IsInvertibleEdge (Edge.mk' (c.app _ e))) →
        AreNaturallyEquivalent (value D i ≫ c) (F.hom ≫ β.app t ≫ value D t ≫ c) := by
  have hB : Quasicategory (nerve I).op := SSet.JoyalHorn.quasicategory_op
  have := innerFibration_proj hD
  have := mono_value D i
  have := mono_value D t
  let b : (nerve I).op _⦋1⦌ := opObjEquiv.symm (homEdge (ht.to i))
  have hb₀ : (SSet.yonedaEquiv.symm b : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0) =
      opObjEquiv.symm (objVertex i) := (yonedaEquiv_symm_app_zero b).trans
    ((op_δ _ _ _).trans (congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)))
  have hb₁ : (SSet.yonedaEquiv.symm b : Δ[1] ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 1) =
      opObjEquiv.symm (objVertex t) := (yonedaEquiv_symm_app_one b).trans
    ((op_δ _ _ _).trans (congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)))
  obtain ⟨h, hh, hh₀, hhc⟩ := hp.exists_coCartesian_homotopy (value D i)
    (snd _ _ ≫ SSet.yonedaEquiv.symm b) (by rw [ι₀_snd_assoc, const_comp, hb₀, value_proj])
  obtain ⟨F, hF⟩ := exists_comp_value_eq (i := t) (ι₁ ≫ h) (by
    rw [Category.assoc, hh, ι₁_snd_assoc, const_comp, hb₁])
  have hc₀ : (ι₀ : C.obj ⟶ _) ≫ C.obj ◁ SSet.yonedaEquiv.symm b =
      lift (𝟙 _) (SSet.const (opObjEquiv.symm (objVertex i))) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, const_comp, hb₀, lift_snd])
  have hc₁ : (ι₁ : C.obj ⟶ _) ≫ C.obj ◁ SSet.yonedaEquiv.symm b =
      lift (𝟙 _) (SSet.const (opObjEquiv.symm (objVertex t))) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, const_comp, hb₁, lift_snd])
  refine ⟨ObjectProperty.homMk (F ≫ inv (β.app t)), ?_, fun c hc => ⟨h ≫ c, ?_, ?_, fun x => ?_⟩⟩
  · refine nonempty_adjunction_of_isCartesianEdge (p := restrictionFamily.proj D)
      (C := ⟨D.obj i, hD i⟩) (D := C) (SSet.yonedaEquiv.symm b) (value D i)
      (fun f hf => exists_comp_value_eq f (hf.trans (congrArg SSet.const hb₀)))
      (β.app t ≫ value D t) (by rw [Category.assoc, value_proj, comp_const, hb₁])
      (fun f hf => ?_) (ObjectProperty.homMk (F ≫ inv (β.app t))) h
      ⟨by rw [Equiv.apply_symm_apply]; exact hh, hhc⟩ hh₀ (hF.symm.trans (by simp))
      (ObjectProperty.homMk (β.app i)) (C.obj ◁ SSet.yonedaEquiv.symm b ≫ restrictionFamilyCone β)
      (by rw [Category.assoc, restrictionFamilyCone_proj, whiskerLeft_snd])
      (by rw [reassoc_of% hc₀, cone_value]; rfl) (by rw [reassoc_of% hc₁, cone_value]) fun x => ?_
    · obtain ⟨g, hg⟩ := exists_comp_value_eq f (hf.trans (congrArg SSet.const hb₁))
      exact ⟨g ≫ inv (β.app t), by simp [hg]⟩
    · rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp,
        show SSet.yonedaEquiv (lift (SSet.const x) (SSet.yonedaEquiv.symm b)) =
          ((C.obj.σ 0 x, b) : (C.obj ⊗ (nerve I).op : SSet.{w}) _⦋1⦌) from
          Prod.ext (yonedaEquiv_const_one x) (SSet.yonedaEquiv.apply_symm_apply b)]
      exact isCartesianEdge_cone hD C.property β x b
  · rw [← Category.assoc, hh₀]
  · rw [← Category.assoc, ← hF]
    simp
  · rw [← Category.assoc]
    exact isInvertibleEdge_of_edge_eq (SSet.yonedaEquiv_comp _ _).symm (hc _ (hhc x))

/-- **Every object is the colimit of its restrictions.**  Let `c` map the family to `E`.  For a cone
`β` with point `C` there is a transformation, natural in the object `x` of `C`, from the diagram
`c (β_i x)` to the constant diagram at `c (β_t x)` which for each `x` is a colimit cocone. -/
theorem exists_isColimitCocone_cone (ht : IsInitial t) {C E : SSet.{w}} [Quasicategory E]
    (β : (Functor.const _).obj C ⟶ D) (c : restrictionFamily D ⟶ E) :
    ∃ h : (C ⊗ (nerve I).op) ⊗ Δ[1] ⟶ E, ι₀ ≫ h = restrictionFamilyCone β ≫ c ∧
      ι₁ ≫ h = fst _ _ ≫ β.app t ≫ value D t ≫ c ∧ ∀ x : C _⦋0⦌,
        IsColimitCocone (lift (SSet.const x) (𝟙 _) ▷ Δ[1] ≫ h)
          ((β.app t ≫ value D t ≫ c).app _ x) := by
  obtain ⟨K, K₀, K₁, hK⟩ := (isStronglyFinal_objVertex ht).exists_contraction
  have hι₀ : (ι₀ : C ⊗ (nerve I).op ⟶ _) ≫ (α_ _ _ _).hom = C ◁ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hι₁ : (ι₁ : C ⊗ (nerve I).op ⟶ _) ≫ (α_ _ _ _).hom = C ◁ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hs : ∀ s : (nerve I).op _⦋0⦌, C ◁ (SSet.const s : (nerve I).op ⟶ _) =
      fst _ _ ≫ lift (𝟙 _) (SSet.const s) := fun s =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  refine ⟨(α_ _ _ _).hom ≫ C ◁ K ≫ restrictionFamilyCone β ≫ c, ?_, ?_, fun x => ?_⟩
  · rw [reassoc_of% hι₀, ← MonoidalCategory.whiskerLeft_comp_assoc, K₀,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [reassoc_of% hι₁, ← MonoidalCategory.whiskerLeft_comp_assoc, K₁, hs, Category.assoc,
      reassoc_of% (cone_value β t)]
    rfl
  · have hx : lift (SSet.const x) (𝟙 (nerve I).op) ▷ Δ[1] ≫ (α_ _ _ _).hom =
        lift (SSet.const x) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const])
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    have hx' : lift (SSet.const x) (𝟙 _) ≫ C ◁ K = K ≫ lift (SSet.const x) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
    let s : (nerve I).op _⦋0⦌ := opObjEquiv.symm (objVertex t)
    have hv : (lift (SSet.const x) (𝟙 _) ≫ restrictionFamilyCone β ≫ c).app _ s =
        (β.app t ≫ value D t ≫ c).app _ x :=
      (congrArg (fun y => c.app _ ((restrictionFamilyCone β).app _ y)) (Prod.ext
        (SSet.const_app_vertex x s) (SSet.const_app_vertex s x).symm)).trans
          (congrArg (fun φ => (φ ≫ c).app (op ⦋0⦌) x) (cone_value β t))
    rw [reassoc_of% hx, reassoc_of% hx', ← hv]
    exact isColimitCocone_comp_of_contraction K₀ K₁ hK _

/-- **The colimit of the diagram.**  If the restrictions have left adjoints, `t` is an initial index
and the component at `t` of the cone `β` with point `C` is invertible, then `C` is, by an
isomorphism `Ψ`, the colimit of the diagram in `Pr^L` along these left adjoints; the insertions into
it are left adjoint to the components of `β`; and each object `x` is, naturally in `x`, the colimit
of the insertions of its restrictions `β_i x`. -/
theorem exists_colimit_of_isInitial (ht : IsInitial t) (hD : ∀ i, Quasicategory (D.obj i))
    (hP : ∀ i, InfinityCat.IsPresentable.{v} (D.obj i))
    (hl : ∀ {i j : I} (f : i ⟶ j), ∃ l : (⟨D.obj j, hD j⟩ : SSet.QCat.{w}) ⟶ ⟨D.obj i, hD i⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D.map f))))
    {C : SSet.QCat.{w}} (β : (Functor.const _).obj C.obj ⟶ D) [IsIso (β.app t)] :
    ∃ (colim : SSet.QCat.{w}) (cocone : restrictionFamily D ⟶ colim.obj) (Ψ : C ≅ colim),
      IsFamilyColimit.{v} (restrictionFamily.proj D) cocone ∧
      (∀ i, Nonempty (Bicategory.Adjunction
        ((ObjectProperty.homMk (value D i ≫ cocone) : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ colim) ≫
          Ψ.inv) (ObjectProperty.homMk (β.app i)))) ∧
      ∃ h : (C.obj ⊗ (nerve I).op) ⊗ Δ[1] ⟶ colim.obj,
        ι₀ ≫ h = restrictionFamilyCone β ≫ cocone ∧ ι₁ ≫ h = fst _ _ ≫ Ψ.hom.hom ∧
        ∀ x : C.obj _⦋0⦌,
          IsColimitCocone (lift (SSet.const x) (𝟙 _) ▷ Δ[1] ≫ h) (Ψ.hom.hom.app _ x) := by
  have hB : Quasicategory (nerve I).op := SSet.JoyalHorn.quasicategory_op
  have hCq := C.property
  have hp := isCoCartesianFibration_proj hD hl
  have := innerFibration_proj hD
  have hfq := fun s => quasicategory_fibre (restrictionFamily.proj D) s
  obtain ⟨c, hc, hcol⟩ := exists_isFamilyColimit_of_isStronglyFinal.{v}
    (isStronglyFinal_objVertex ht) hp (fun s => by
      obtain ⟨i, rfl⟩ := exists_eq_objVertex s
      obtain ⟨e, -⟩ := exists_iso_fibre D i
      exact ⟨hfq _, (isEquivalence_of_isIso e.hom).isPresentable_iff.1 (hP i)⟩)
    fun s t f T hT => preservesSmallColimits_transport hD s t f T hT
  obtain ⟨e, he⟩ := exists_iso_fibre D t
  have hec : value D t ≫ c = e.hom := by rw [← he, Category.assoc, hc, Category.comp_id]
  let colim : SSet.QCat.{w} := ⟨_, hfq (opObjEquiv.symm (objVertex t))⟩
  let Ψ : C ≅ colim :=
    { hom := ObjectProperty.homMk (β.app t ≫ e.hom)
      inv := ObjectProperty.homMk (e.inv ≫ inv (β.app t))
      hom_inv_id := ObjectProperty.hom_ext _ (by simp)
      inv_hom_id := ObjectProperty.hom_ext _ (by simp) }
  refine ⟨colim, c, Ψ, hcol, fun i => ?_, ?_⟩
  · obtain ⟨F, a, hF⟩ := exists_adjunction_cone ht hD hp β i
    obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 a
    have h := (hF c hcol.2.2.2.2.1.2).symm.comp_right (e.inv ≫ inv (β.app t))
    rw [hec, show (F.hom ≫ β.app t ≫ e.hom) ≫ e.inv ≫ inv (β.app t) = F.hom by simp] at h
    obtain ⟨m⟩ := nonempty_iso_of_areNaturallyEquivalent (f := F)
      (g := (ObjectProperty.homMk (value D i ≫ c) : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ colim) ≫
          Ψ.inv) h
    exact a.nonempty_of_isoLeft m
  · have h := exists_isColimitCocone_cone ht β c
    rwa [hec] at h

end ComplementaryLemmas.RestrictionFamily
