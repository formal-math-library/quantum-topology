import Canon.Lemmas.ComplementaryLemmas.MixedStratification.LineRepresentations

/-!
# Sheaves on the projective line and on its two strata

The exact functors between the mixed perverse sheaves on the projective line and on its strata, the
affine line and the point at infinity: the restriction `ComplementaryLemmas.openPart` to the affine line
with its adjoints `ComplementaryLemmas.extendShriek` and `ComplementaryLemmas.extendStar`, the extension
`ComplementaryLemmas.extendClosed` from the point, and the space `ComplementaryLemmas.closedPart` at the closed
vertices with its right adjoint `ComplementaryLemmas.injectiveHull`.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits ZeroObject

universe u

variable (k : Type u) [Field k]

/-- The open vertices. -/
def openedIndex : Discrete ℤ ⥤ Paths LineVertex :=
  Discrete.functor fun n => (Paths.of LineVertex).obj (.opened n)

/-- The closed vertices. -/
def closedIndex : Discrete ℤ ⥤ Paths LineVertex :=
  Discrete.functor fun n => (Paths.of LineVertex).obj (.closed n)

/-- There is one open vertex in each degree. -/
theorem openedIndex_injective : Function.Injective openedIndex.obj :=
  fun _ _ h => Discrete.ext (LineVertex.opened.inj h)

/-- There is one closed vertex in each degree. -/
theorem closedIndex_injective : Function.Injective closedIndex.obj :=
  fun _ _ h => Discrete.ext (LineVertex.closed.inj h)

/-- The restriction `j^*` to the affine line. -/
def openPart : LineReps k ⥤ GradedSpaces k := reindex k openedIndex openedIndex_injective bot_le

/-- The graded space at the closed vertices. -/
def closedPart : LineReps k ⥤ GradedSpaces k := reindex k closedIndex closedIndex_injective bot_le

/-- The extension `i_*` from the point at infinity. -/
def extendClosed : GradedSpaces k ⥤ LineReps k :=
  lineFunctor (fun _ => 0) (fun n => degreePart k n) (fun _ => 0) (fun _ => 0)
    (fun _ => zero_comp) finitelySupported_zero
    (finitelySupported_degreePart k Function.injective_id)

/-- The extension `j_!` from the affine line. -/
def extendShriek : GradedSpaces k ⥤ LineReps k :=
  lineFunctor (fun n => degreePart k n) (fun n => degreePart k n) (fun _ => 𝟙 _) (fun _ => 0)
    (fun _ => comp_zero) (finitelySupported_degreePart k Function.injective_id)
    (finitelySupported_degreePart k Function.injective_id)

/-- The extension `j_*` from the affine line. -/
def extendStar : GradedSpaces k ⥤ LineReps k :=
  lineFunctor (fun n => degreePart k n) (fun n => degreePart k (n + 2)) (fun _ => 0) (fun _ => 𝟙 _)
    (fun _ => zero_comp) (finitelySupported_degreePart k Function.injective_id)
    (finitelySupported_degreePart k (add_left_injective 2))

/-- The right adjoint of the graded space at the closed vertices. -/
def injectiveHull : GradedSpaces k ⥤ LineReps k :=
  lineFunctor (fun n => degreePart k n)
    (fun n => prodFunctor (degreePart k n) (degreePart k (n + 2)))
    (fun _ => prodInl _ _) (fun _ => prodSnd _ _) (fun _ => prodInl_comp_prodSnd _ _)
    (finitelySupported_degreePart k Function.injective_id)
    ((finitelySupported_degreePart k Function.injective_id).prod
      (finitelySupported_degreePart k (add_left_injective 2)))

instance : PreservesFiniteLimits (openPart k) := by unfold openPart; infer_instance
instance : PreservesFiniteColimits (openPart k) := by unfold openPart; infer_instance
instance : (openPart k).Additive := by unfold openPart; infer_instance
instance : (openPart k).Linear k := by unfold openPart; infer_instance

instance : PreservesFiniteLimits (closedPart k) := by unfold closedPart; infer_instance
instance : PreservesFiniteColimits (closedPart k) := by unfold closedPart; infer_instance
instance : (closedPart k).Additive := by unfold closedPart; infer_instance

instance {A : Type*} [Category* A] : PreservesFiniteLimits (0 : A ⥤ ModuleCat.{u} k) :=
  ⟨fun _ _ _ => Functor.preservesLimitsOfShape_of_isZero _ (isZero_zero _) _⟩

instance {A : Type*} [Category* A] : PreservesFiniteColimits (0 : A ⥤ ModuleCat.{u} k) :=
  ⟨fun _ _ _ => Functor.preservesColimitsOfShape_of_isZero _ (isZero_zero _) _⟩

instance {A : Type*} [Category* A] [Preadditive A] : (0 : A ⥤ ModuleCat.{u} k).Additive where
  map_add := ((isZero_zero (A ⥤ ModuleCat.{u} k)).obj _).eq_of_src _ _

instance {A : Type*} [Category* A] [Preadditive A] [Linear k A] :
    (0 : A ⥤ ModuleCat.{u} k).Linear k where
  map_smul _ _ := ((isZero_zero (A ⥤ ModuleCat.{u} k)).obj _).eq_of_src _ _

instance (n : ℤ) : (degreePart k n).Linear k where

instance : PreservesFiniteLimits (extendClosed k) := preservesFiniteLimits_lineFunctor _ _ _
instance : PreservesFiniteColimits (extendClosed k) := preservesFiniteColimits_lineFunctor _ _ _
instance : (extendClosed k).Additive := additive_lineFunctor _ _ _
instance : (extendClosed k).Linear k := linear_lineFunctor _ _ _

instance : PreservesFiniteLimits (extendShriek k) := preservesFiniteLimits_lineFunctor _ _ _
instance : PreservesFiniteColimits (extendShriek k) := preservesFiniteColimits_lineFunctor _ _ _
instance : (extendShriek k).Additive := additive_lineFunctor _ _ _
instance : (extendShriek k).Linear k := linear_lineFunctor _ _ _

instance : PreservesFiniteLimits (extendStar k) := preservesFiniteLimits_lineFunctor _ _ _
instance : PreservesFiniteColimits (extendStar k) := preservesFiniteColimits_lineFunctor _ _ _
instance : (extendStar k).Additive := additive_lineFunctor _ _ _
instance : (extendStar k).Linear k := linear_lineFunctor _ _ _

instance : PreservesFiniteLimits (injectiveHull k) :=
  have (n : ℤ) := (preservesFinite_prodFunctor (degreePart k n) (degreePart k (n + 2))).1
  preservesFiniteLimits_lineFunctor _ _ _
instance : PreservesFiniteColimits (injectiveHull k) :=
  have (n : ℤ) := (preservesFinite_prodFunctor (degreePart k n) (degreePart k (n + 2))).2
  preservesFiniteColimits_lineFunctor _ _ _
instance : (injectiveHull k).Additive := additive_lineFunctor _ _ _

/-- A map of graded spaces is given by maps in each degree. -/
def gradedHom {V W : GradedSpaces k} (f : ∀ n : ℤ, V.obj.obj ⟨n⟩ ⟶ W.obj.obj ⟨n⟩) : V ⟶ W :=
  (finiteReps k _).homMk (Discrete.natTrans fun i => f i.as)

/-- Maps of graded spaces that agree in each degree are equal. -/
theorem gradedHom_ext {V W : GradedSpaces k} {f g : V ⟶ W}
    (h : ∀ n : ℤ, f.hom.app ⟨n⟩ = g.hom.app ⟨n⟩) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun i => h i.as

section Arrows

variable {k} (V : GradedSpaces k) (n : ℤ)

/-- The arrows of `j_*` to the closed vertices are zero. -/
theorem extendStar_map_toClosed : ((extendStar k).obj V).obj.map (toClosed n) =
    (0 : V.obj.obj ⟨n⟩ ⟶ V.obj.obj ⟨n + 2⟩) := lineFunctor_obj_map_toClosed _ _ _ V n

/-- The arrows of `j_*` to the open vertices are identities. -/
theorem extendStar_map_toOpened : ((extendStar k).obj V).obj.map (toOpened n rfl) =
    𝟙 (V.obj.obj ⟨n + 2⟩) := lineFunctor_obj_map_toOpened _ _ _ V n

/-- The arrows of `j_!` to the closed vertices are identities. -/
theorem extendShriek_map_toClosed : ((extendShriek k).obj V).obj.map (toClosed n) =
    𝟙 (V.obj.obj ⟨n⟩) := lineFunctor_obj_map_toClosed _ _ _ V n

/-- The arrows of `j_!` to the open vertices are zero. -/
theorem extendShriek_map_toOpened : ((extendShriek k).obj V).obj.map (toOpened n rfl) =
    (0 : V.obj.obj ⟨n⟩ ⟶ V.obj.obj ⟨n + 2⟩) := lineFunctor_obj_map_toOpened _ _ _ V n

end Arrows

/-- The restriction `j^*` is left adjoint to `j_*`. -/
def openPartAdj : openPart k ⊣ extendStar k where
  unit :=
    { app := fun X => lineHom (fun n => 𝟙 (X.obj.obj (LineVertex.opened n)))
        (fun n => X.obj.map (toOpened n rfl))
        (fun n => (map_toClosed_comp_map_toOpened X n).trans
          (((𝟙 _ ≫= extendStar_map_toClosed ((openPart k).obj X) n).trans comp_zero).symm))
        (fun n => X.obj.map (toOpened n rfl) ≫=
          (extendStar_map_toOpened ((openPart k).obj X) n).symm)
      naturality := fun _ _ f => lineHom_ext
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        fun n => (f.hom.naturality (toOpened n rfl)).symm }
  counit :=
    { app := fun V => gradedHom k fun n => 𝟙 (V.obj.obj ⟨n⟩)
      naturality := fun _ _ _ => gradedHom_ext k fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm }
  left_triangle_components _ := gradedHom_ext k fun _ => Category.id_comp _
  right_triangle_components V := lineHom_ext (fun _ => Category.id_comp _) fun n =>
    (extendStar_map_toOpened V n =≫ _).trans (Category.id_comp _)

/-- The restriction `j^*` is right adjoint to `j_!`. -/
def extendShriekAdj : extendShriek k ⊣ openPart k where
  unit :=
    { app := fun V => gradedHom k fun n => 𝟙 (V.obj.obj ⟨n⟩)
      naturality := fun _ _ _ => gradedHom_ext k fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm }
  counit :=
    { app := fun X => lineHom (fun n => 𝟙 (X.obj.obj (LineVertex.opened n)))
        (fun n => X.obj.map (toClosed n))
        (fun n => extendShriek_map_toClosed ((openPart k).obj X) n =≫ _)
        (fun n => ((extendShriek_map_toOpened ((openPart k).obj X) n =≫ _).trans zero_comp).trans
          (map_toClosed_comp_map_toOpened X n).symm)
      naturality := fun _ _ f => lineHom_ext
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        fun n => (f.hom.naturality (toClosed n)).symm }
  left_triangle_components V := lineHom_ext (fun _ => Category.id_comp _) fun n =>
    (_ ≫= extendShriek_map_toClosed V n).trans (Category.id_comp _)
  right_triangle_components _ := gradedHom_ext k fun _ => Category.id_comp _

section Arrows

variable {k} (V : GradedSpaces k) (n : ℤ)

/-- The arrows of the injective hull to the closed vertices are inclusions. -/
theorem injectiveHull_map_toClosed : ((injectiveHull k).obj V).obj.map (toClosed n) =
    (prodInl (degreePart k n) (degreePart k (n + 2))).app V :=
  lineFunctor_obj_map_toClosed _ _ _ V n

/-- The arrows of the injective hull to the open vertices are projections. -/
theorem injectiveHull_map_toOpened : ((injectiveHull k).obj V).obj.map (toOpened n rfl) =
    (prodSnd (degreePart k n) (degreePart k (n + 2))).app V :=
  lineFunctor_obj_map_toOpened _ _ _ V n

end Arrows

/-- The graded space at the closed vertices is left adjoint to the injective hull. -/
def closedPartAdj : closedPart k ⊣ injectiveHull k where
  unit :=
    { app := fun X => lineHom (fun n => X.obj.map (toClosed n))
        (fun n => ModuleCat.ofHom (LinearMap.prod LinearMap.id
          (X.obj.map (toOpened n rfl) ≫ X.obj.map (toClosed (n + 2))).hom))
        (fun n => by
          refine Eq.trans ?_ (_ ≫= (injectiveHull_map_toClosed ((closedPart k).obj X) n).symm)
          refine ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext rfl ?_
          exact (congrArg (X.obj.map (toClosed (n + 2)))
            congr(($(map_toClosed_comp_map_toOpened X n)) x)).trans (map_zero _))
        (fun n => by
          refine Eq.trans ?_ (_ ≫= (injectiveHull_map_toOpened ((closedPart k).obj X) n).symm)
          rfl)
      naturality := fun X Y f => lineHom_ext (fun n => (f.hom.naturality (toClosed n)).symm)
        fun n => ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext rfl <|
          (congrArg (Y.obj.map (toClosed (n + 2)))
            congr(($(f.hom.naturality (toOpened n rfl)) x)).symm).trans
            congr(($(f.hom.naturality (toClosed (n + 2))) (X.obj.map (toOpened n rfl) x))).symm }
  counit :=
    { app := fun V => gradedHom k fun n => (prodFst (degreePart k n) (degreePart k (n + 2))).app V
      naturality := fun _ _ _ => gradedHom_ext k fun _ => rfl }
  left_triangle_components _ := gradedHom_ext k fun _ => rfl
  right_triangle_components V := lineHom_ext
    (fun n => (injectiveHull_map_toClosed V n =≫ _).trans rfl) fun n =>
      ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext rfl <|
        congrArg Prod.fst ((congrArg (((injectiveHull k).obj V).obj.map (toClosed (n + 2)))
          congr(($(injectiveHull_map_toOpened V n)) x)).trans
            congr(($(injectiveHull_map_toClosed V (n + 2))) x.2))

/-- The inclusion of `i_*` in the injective hull. -/
def closedToHull : extendClosed k ⟶ injectiveHull k :=
  lineFunctorMap _ _ _ _ _ _ (fun _ => 0) (fun _ => prodInl _ _)
    (fun _ => zero_comp.trans zero_comp.symm)
    fun _ => zero_comp.trans (prodInl_comp_prodSnd _ _).symm

/-- The quotient map from the injective hull to `j_*`. -/
def hullToStar : injectiveHull k ⟶ extendStar k :=
  lineFunctorMap _ _ _ _ _ _ (fun _ => 𝟙 _) (fun _ => prodSnd _ _)
    (fun _ => (prodInl_comp_prodSnd _ _).trans comp_zero.symm)
    fun _ => rfl

/-- The quotient map is zero on `i_*`. -/
theorem closedToHull_comp_hullToStar (V : GradedSpaces k) :
    (closedToHull k).app V ≫ (hullToStar k).app V = 0 :=
  lineHom_ext (fun _ => rfl) fun _ => rfl

end ComplementaryLemmas
