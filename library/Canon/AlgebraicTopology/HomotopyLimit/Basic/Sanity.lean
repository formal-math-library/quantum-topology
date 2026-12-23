import Canon.AlgebraicTopology.HomotopyLimit.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite Simplicial

namespace TopCat

/-- In each degree, `eq(X⁰ ⇒ X¹) → Tot X` is the constant simplex at the image of `x` under any
vertex `k : [0] → [n]`. -/
theorem equalizerToTotalization_π_eq (X : CosimplicialObject TopCat.{u}) (n : SimplexCategory)
    (k : Fin (n.len + 1)) :
    equalizerToTotalization X ≫ end_.π _ n =
      equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫ X.map (SimplexCategory.const ⦋0⦌ n k) ≫
        ofHom (Y := C(SSet.toTop.obj (SSet.stdSimplex.obj n), X.obj n))
          ⟨ContinuousMap.const _, ContinuousMap.continuous_const'⟩ := by
  have h₀ : SimplexCategory.const ⦋0⦌ n k =
      SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe 0 k (Fin.zero_le k) :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h₁ : SimplexCategory.const ⦋0⦌ n 0 =
      SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe 0 k (Fin.zero_le k) :=
    SimplexCategory.Hom.ext_zero_left _ _
  have key : equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫
      X.map (SimplexCategory.const ⦋0⦌ n k) =
        equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫ X.map (SimplexCategory.const ⦋0⦌ n 0) := by
    rw [h₀, h₁, X.map_comp, X.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (equalizer.condition (X.δ (n := 0) 0) (X.δ (n := 0) 1))
  rw [← Category.assoc, key, Category.assoc]
  exact end_.lift_π _ _ n

/-- In degree `0`, `eq(X⁰ ⇒ X¹) → Tot X` sends `x` to the `0`-simplex at `x` itself. -/
theorem equalizerToTotalization_zero_apply (X : CosimplicialObject TopCat.{u})
    (x : (equalizer (X.δ (n := 0) 0) (X.δ (n := 0) 1) : TopCat.{u}))
    (t : SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌)) :
    (show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌), X.obj ⦋0⦌) from
      (equalizerToTotalization X ≫ end_.π _ ⦋0⦌) x) t =
      equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) x := by
  have hX : X.map (𝟙 ⦋0⦌) = 𝟙 _ := X.map_id _
  rw [equalizerToTotalization_π_eq X ⦋0⦌ 0, SimplexCategory.const_eq_id]
  erw [hX, Category.id_comp]
  rfl

end TopCat

namespace CategoryTheory.Functor

variable {M : Type u₂} [Category.{v₂} M] [HasProducts.{u} M] {I J K : Type u} [SmallCategory I]
  [SmallCategory J] [SmallCategory K]

/-- Over the empty category every level `crep(D)ⁿ` is terminal (there are no chains). -/
theorem cosimplicialReplacement_isTerminal_of_isEmpty [IsEmpty I] (D : I ⥤ M)
    (n : SimplexCategory) : Nonempty (IsTerminal (D.cosimplicialReplacementCobar.obj n)) :=
  ⟨IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun d ↦ isEmptyElim (d.obj 0))
    (fun _ _ ↦ Pi.hom_ext _ _ fun d ↦ isEmptyElim (d.obj 0))⟩

/-- The coface `d¹ : crep(D)⁰ ⟶ crep(D)¹` on the factor of `f : i → j` is `D(f)` applied to the
`i`-th coordinate. -/
theorem cosimplicialReplacement_δ_one_π (D : I ⥤ M) {i j : I} (f : i ⟶ j) :
    D.cosimplicialReplacementCobar.δ (n := 0) 1 ≫ Pi.π _ (ComposableArrows.mk₁ f) =
      Pi.π _ (ComposableArrows.mk₀ i) ≫ D.map f := by
  have h : (SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f = ComposableArrows.mk₀ i := ComposableArrows.ext₀ rfl
  simp only [CosimplicialObject.δ, cosimplicialReplacementCobar, CosimplicialObject.cobar,
    Pi.lift_π]
  rw [← Pi.π_comp_eqToHom _ h.symm, Category.assoc]
  congr 1
  exact (Category.id_comp _).trans ((Category.id_comp _).trans rfl)

/-- The coface `d⁰ : crep(D)⁰ ⟶ crep(D)¹` on the factor of `f : i → j` is the `j`-th
coordinate. -/
theorem cosimplicialReplacement_δ_zero_π (D : I ⥤ M) {i j : I} (f : i ⟶ j) :
    D.cosimplicialReplacementCobar.δ (n := 0) 0 ≫ Pi.π _ (ComposableArrows.mk₁ f) =
      Pi.π _ (ComposableArrows.mk₀ j) := by
  have h : (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f = ComposableArrows.mk₀ j := ComposableArrows.ext₀ rfl
  simp only [CosimplicialObject.δ, cosimplicialReplacementCobar, CosimplicialObject.cobar,
    Pi.lift_π]
  rw [← Pi.π_comp_eqToHom _ h.symm, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  exact (Category.id_comp _).trans ((Category.id_comp _).trans
    (D.map_id _))

/-- `(𝟭 J)* = 𝟙` on cosimplicial replacements. -/
theorem cosimplicialReplacementPrecomp_id (X : J ⥤ M) :
    cosimplicialReplacementPrecomp (𝟭 J) X = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ (Pi.lift_π _ _).trans
    (Category.id_comp _).symm)

/-- `(α ⋙ β)* = β* ≫ α*` on cosimplicial replacements. -/
theorem cosimplicialReplacementPrecomp_comp (α : I ⥤ J) (β : J ⥤ K) (X : K ⥤ M) :
    cosimplicialReplacementPrecomp (α ⋙ β) X =
      cosimplicialReplacementPrecomp β X ≫ cosimplicialReplacementPrecomp α (β ⋙ X) :=
  NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
    change Pi.lift _ ≫ _ =
      (Pi.lift (fun e ↦ Pi.π _ (e ⋙ β)) ≫ Pi.lift (fun e ↦ Pi.π _ (e ⋙ α))) ≫ _
    rw [Category.assoc, Pi.lift_π]
    erw [Pi.lift_π, Pi.lift_π]
    rfl)

end CategoryTheory.Functor

namespace TopCat

/-- `holim` of the empty diagram is a point, like its limit. -/
theorem holim_of_isEmpty {I : Type u} [SmallCategory I] [IsEmpty I] (D : I ⥤ TopCat.{u}) :
    Nonempty (holim D) ∧ Subsingleton (holim D) := by
  have hT := fun n ↦ (D.cosimplicialReplacement_isTerminal_of_isEmpty n).some
  have hfun : ∀ (n : SimplexCategory) (Y : TopCat.{u}) (f g : Y ⟶ D.cosimplicialReplacementCobar.obj n),
      f = g := fun n _ f g ↦ (hT n).hom_ext f g
  have hpt : ∀ (n : SimplexCategory) (a b : D.cosimplicialReplacementCobar.obj n), a = b :=
    fun n a b ↦ ConcreteCategory.congr_hom
      (hfun n (TopCat.of PUnit) (ofHom (ContinuousMap.const _ a)) (ofHom (ContinuousMap.const _ b)))
      PUnit.unit
  have hmap : ∀ (A : TopCat.{u}) (n : SimplexCategory) (Y : TopCat.{u})
      (f g : Y ⟶ TopCat.of C(A, D.cosimplicialReplacementCobar.obj n)), f = g :=
    fun _ n _ _ _ ↦ TopCat.ext fun _ ↦ ContinuousMap.ext fun _ ↦ hpt n _ _
  refine ⟨⟨(end_.lift (X := TopCat.of PUnit.{u + 1})
    (fun n ↦ ofHom (ContinuousMap.const _ (ContinuousMap.const _
      ((hT n).from (TopCat.of PUnit.{u + 1}) PUnit.unit))))
    (fun _ _ _ ↦ hmap _ _ _ _ _)) PUnit.unit⟩, ⟨fun a b ↦ ?_⟩⟩
  exact ConcreteCategory.congr_hom (end_.hom_ext (X := TopCat.of PUnit.{u + 1})
    (f := ofHom (ContinuousMap.const _ a)) (g := ofHom (ContinuousMap.const _ b))
    fun _ ↦ hmap _ _ _ _ _) PUnit.unit

section DiscretePUnit

variable (D : Discrete PUnit.{u + 1} ⥤ TopCat.{u})

private lemma composableArrows_discretePUnit_eq {n : ℕ}
    (d e : ComposableArrows (Discrete PUnit.{u + 1}) n) : d = e :=
  CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Over `Discrete PUnit`, the projection of `crep(D)ⁿ` to the factor of the unique chain. -/
private noncomputable abbrev evChain (n : SimplexCategory) :
    D.cosimplicialReplacementCobar.obj n ⟶ D.obj ⟨⟨⟩⟩ :=
  Pi.π _ ((Functor.const _).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1}))

/-- Over `Discrete PUnit`, the inclusion of `D(∗)` as the factor of the unique chain. -/
private noncomputable abbrev inChain (n : SimplexCategory) :
    D.obj ⟨⟨⟩⟩ ⟶ D.cosimplicialReplacementCobar.obj n :=
  Pi.lift fun _ ↦ 𝟙 _

private lemma evChain_hom_ext {n : SimplexCategory} {Y : TopCat.{u}}
    {f g : Y ⟶ D.cosimplicialReplacementCobar.obj n} (h : f ≫ evChain D n = g ≫ evChain D n) :
    f = g :=
  Pi.hom_ext _ _ fun d ↦ by
    obtain rfl := composableArrows_discretePUnit_eq d ((Functor.const _).obj ⟨⟨⟩⟩)
    exact h

private lemma inChain_evChain (n : SimplexCategory) : inChain D n ≫ evChain D n = 𝟙 _ :=
  Pi.lift_π _ _

private lemma map_evChain {m n : SimplexCategory} (θ : m ⟶ n) :
    D.cosimplicialReplacementCobar.map θ ≫ evChain D n = evChain D m := by
  simp only [evChain, Functor.cosimplicialReplacementCobar, CosimplicialObject.cobar,
    Pi.lift_π]
  refine (congrArg (_ ≫ ·) ((congrArg _ (Prod.ext ?_ ?_)).trans
    (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)
  · exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  · exact Subsingleton.elim _ _

/-- `holim` of a diagram over the one-object discrete category is homeomorphic to its value:
`crep(D)` is constant at `D(∗)`, and a point of `Tot` of a constant cosimplicial space is a
family of constant simplices. -/
theorem holim_discretePUnit : Nonempty (holim D ≃ₜ D.obj ⟨⟨⟩⟩) := by
  let X := D.cosimplicialReplacementCobar
  let g : holim D ⟶ D.obj ⟨⟨⟩⟩ := end_.π _ ⦋0⦌ ≫
    ofHom ⟨fun s : C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌), X.obj ⦋0⦌) ↦ s default,
      continuous_eval_const _⟩ ≫ evChain D ⦋0⦌
  have heq : inChain D ⦋0⦌ ≫ X.δ (n := 0) 0 = inChain D ⦋0⦌ ≫ X.δ (n := 0) 1 :=
    evChain_hom_ext D (by
      simp only [X, CosimplicialObject.δ, Category.assoc, map_evChain])
  let f : D.obj ⟨⟨⟩⟩ ⟶ holim D := equalizer.lift _ heq ≫ equalizerToTotalization X
  have hgf : f ≫ g = 𝟙 _ := by
    ext z
    have h := equalizerToTotalization_zero_apply X (equalizer.lift _ heq z) default
    exact (congrArg (evChain D ⦋0⦌) h).trans (ConcreteCategory.congr_hom
      ((equalizer.lift_ι_assoc _ _ _).trans (inChain_evChain D ⦋0⦌)) z)
  have hinj : ∀ (n : SimplexCategory) (a b : X.obj n), evChain D n a = evChain D n b → a = b := by
    intro n a b hab
    have e : evChain D n ≫ inChain D n = 𝟙 _ := evChain_hom_ext D (by
      rw [Category.assoc, inChain_evChain, Category.comp_id, Category.id_comp])
    exact (ConcreteCategory.congr_hom e a).symm.trans
      ((congrArg (inChain D n) hab).trans (ConcreteCategory.congr_hom e b))
  have hfg : g ≫ f = 𝟙 _ := by
    refine end_.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hπ := ConcreteCategory.congr_hom (equalizerToTotalization_π_eq X n 0)
      (equalizer.lift _ heq (g s))
    refine hπ.trans ?_
    refine ContinuousMap.ext fun p ↦ hinj n _ _ ?_
    have hcond := ConcreteCategory.congr_hom
      (end_.condition (functorCotensorProductDiagram sSetCotensor SSet.stdSimplex X)
        (SimplexCategory.const n ⦋0⦌ 0)) s
    have h1 := ConcreteCategory.congr_hom (map_evChain D (SimplexCategory.const ⦋0⦌ n 0))
      (equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) (equalizer.lift _ heq (g s)))
    have h2 := ConcreteCategory.congr_hom
      ((equalizer.lift_ι_assoc _ heq _).trans (inChain_evChain D ⦋0⦌)) (g s)
    have h3 := ConcreteCategory.congr_hom (map_evChain D (SimplexCategory.const n ⦋0⦌ 0))
      ((show C(SSet.toTop.obj (SSet.stdSimplex.obj n), X.obj n) from
        end_.π (functorCotensorProductDiagram sSetCotensor SSet.stdSimplex X) n s) p)
    refine h1.trans (h2.trans (Eq.trans ?_ h3))
    refine congrArg (evChain D ⦋0⦌) ?_
    have h4 := congrArg (fun φ : C(SSet.toTop.obj (SSet.stdSimplex.obj n), X.obj ⦋0⦌) ↦ φ p) hcond
    refine Eq.trans ?_ h4.symm
    exact congrArg (show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌), X.obj ⦋0⦌) from
      end_.π (functorCotensorProductDiagram sSetCotensor SSet.stdSimplex X) ⦋0⦌ s)
      (Subsingleton.elim (α := SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌)) _ _)
  exact ⟨homeoOfIso ⟨g, f, hfg, hgf⟩⟩

end DiscretePUnit

section

variable {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- Over the empty category `lim D → holim D` is an isomorphism (both are a point). -/
theorem isIso_limitToHolim_of_isEmpty [IsEmpty I] (D : I ⥤ TopCat.{u}) :
    IsIso (limitToHolim D) := by
  have : Subsingleton (holim D) := (holim_of_isEmpty D).2
  refine ⟨limit.lift D ⟨_, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩,
    limit.hom_ext fun i ↦ isEmptyElim i, ?_⟩
  ext x
  exact Subsingleton.elim _ _

/-- In degree `0`, `lim D → holim D` sends `x` to the `0`-simplex at the point of
`crep(D)⁰ = ∏_i D(i)` with coordinates `limit.π D i x`. -/
theorem limitToHolim_zero_apply (D : I ⥤ TopCat.{u}) (x : (limit D : TopCat.{u}))
    (t : SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌)) (d : ComposableArrows I 0) :
    Pi.π (fun d : ComposableArrows I 0 ↦ D.obj (d.obj 0)) d
      ((show C(SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌), D.cosimplicialReplacementCobar.obj ⦋0⦌) from
        (limitToHolim D ≫ end_.π _ ⦋0⦌) x) t) = limit.π D (d.obj 0) x := by
  refine (congrArg (Pi.π (fun d : ComposableArrows I 0 ↦ D.obj (d.obj 0)) d)
    (equalizerToTotalization_zero_apply _ _ t)).trans ?_
  exact ConcreteCategory.congr_hom ((equalizer.lift_ι_assoc _ _ _).trans (Pi.lift_π _ d)) x

/-- `(𝟭 J)* = 𝟙` on homotopy limits. -/
theorem holimMap_id (X : J ⥤ TopCat.{u}) : holimMap (𝟭 J) X = 𝟙 _ := by
  unfold holimMap
  rw [Functor.cosimplicialReplacementPrecomp_id]
  exact end_.map_id

/-- `(α ⋙ β)* = β* ≫ α*` on homotopy limits. -/
theorem holimMap_comp (α : I ⥤ J) (β : J ⥤ K) (X : K ⥤ TopCat.{u}) :
    holimMap (α ⋙ β) X = holimMap β X ≫ holimMap α (β ⋙ X) := by
  unfold holimMap
  rw [Functor.cosimplicialReplacementPrecomp_comp]
  erw [Functor.map_comp, Functor.whiskerLeft_comp]
  exact (end_.map_comp _ _).symm

end

end TopCat

namespace CategoryTheory.Limits.Cone

variable {C : Type u₁} [Category.{v₁} C] {I : Type u₂} [Category.{v₂} I] [HasLimitsOfShape I C]

omit [HasLimitsOfShape I C] in
/-- The objectwise isomorphisms of `C^I` are its isomorphisms. -/
lemma functorCategory_isomorphisms :
    (MorphismProperty.isomorphisms C).functorCategory I =
      MorphismProperty.isomorphisms (I ⥤ C) := by
  ext F G f
  exact ⟨fun h ↦ @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f h, fun h j ↦ inferInstanceAs (IsIso _)⟩

omit [HasLimitsOfShape I C] in
/-- The identity of `C^I` is a localisation at the objectwise isomorphisms. -/
instance : (𝟭 (I ⥤ C)).IsLocalization ((MorphismProperty.isomorphisms C).functorCategory I) := by
  rw [functorCategory_isomorphisms]
  infer_instance

/-- `lim` itself is a right derived functor of `lim` for the isomorphisms. -/
instance : (lim ⋙ 𝟭 C).IsRightDerivedFunctor (lim ⋙ 𝟭 C : (I ⥤ C) ⥤ C).leftUnitor.inv
    ((MorphismProperty.isomorphisms C).functorCategory I) :=
  ⟨inferInstance⟩

/-- For the isomorphisms as weak equivalences (`ho(C) = C`, `R lim = lim`), a cone exhibits its
point as a homotopy limit exactly when it is a limit cone. -/
theorem isHomotopyLimit_isomorphisms_iff {F : I ⥤ C} (c : Cone F) :
    c.IsHomotopyLimit (MorphismProperty.isomorphisms C) (𝟭 C) (𝟭 (I ⥤ C)) (lim ⋙ 𝟭 C)
      (lim ⋙ 𝟭 C : (I ⥤ C) ⥤ C).leftUnitor.inv ↔ Nonempty (IsLimit c) := by
  show IsIso (limit.lift F c ≫ 𝟙 _) ↔ _
  rw [Category.comp_id]
  constructor
  · intro h
    exact ⟨IsLimit.ofPointIso (i := h) (limit.isLimit F)⟩
  · rintro ⟨h⟩
    exact ⟨h.lift (limit.cone F), h.hom_ext fun j ↦ by simp, limit.hom_ext fun j ↦ by simp⟩

/-- The cone over the empty diagram in `Type` with point `Bool` is not a homotopy limit for the
isomorphisms: `Bool` is not terminal. -/
theorem not_isHomotopyLimit_bool :
    ¬ (⟨Bool, ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩⟩ :
      Cone (Functor.empty.{0} (Type))).IsHomotopyLimit (MorphismProperty.isomorphisms (Type))
      (𝟭 _) (𝟭 _) (lim ⋙ 𝟭 _)
      (lim ⋙ 𝟭 (Type) : (Discrete PEmpty.{1} ⥤ Type) ⥤ Type).leftUnitor.inv := by
  rw [isHomotopyLimit_isomorphisms_iff]
  rintro ⟨h⟩
  have := ConcreteCategory.congr_hom (h.hom_ext (W := PUnit) (f := TypeCat.ofHom fun _ ↦ true)
    (f' := TypeCat.ofHom fun _ ↦ false) fun j ↦ j.as.elim) PUnit.unit
  exact Bool.noConfusion this

end CategoryTheory.Limits.Cone
