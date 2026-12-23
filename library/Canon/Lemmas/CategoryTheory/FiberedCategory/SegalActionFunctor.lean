import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionSplit

/-!
# Functors that commute with the action

A functor over `𝒜` between two categories with Segal's condition that preserves cocartesian
arrows induces a functor of the fibres over `o` that commutes with the action of every word,
compatibly with morphisms of words, cuts and empty words.

## Main definitions

* `CategoryTheory.SegalAction.LinearHom`: a functor over `𝒜` preserving cocartesian arrows.
* `CategoryTheory.SegalAction.LinearHom.compIso`: the comparison.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]

/-- A functor over `𝒜`, up to an isomorphism over the identities of the base, that preserves
strongly cocartesian arrows. -/
structure LinearHom (q : 𝒜 ⥤ 𝒟) (r : 𝒳 ⥤ 𝒜) (r' : 𝒩 ⥤ 𝒜) where
  /-- The functor. -/
  toFunctor : 𝒳 ⥤ 𝒩
  /-- It lies over `𝒜`. -/
  overIso : toFunctor ⋙ r' ≅ r
  /-- The comparison over `𝒜` lies over identities. -/
  isHomLift_overIso : ∀ x, q.IsHomLift (𝟙 (q.obj (r.obj x))) (overIso.hom.app x)
  /-- Cocartesian arrows go to cocartesian arrows. -/
  map_cocartesian : ∀ {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y),
    (r ⋙ q).IsStronglyCocartesian f φ → (r' ⋙ q).IsStronglyCocartesian f (toFunctor.map φ)

namespace LinearHom

variable {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} (F : LinearHom q r r')

/-- The image of an arrow under the functor, seen in `𝒜`. -/
theorem map_eq {x y : 𝒳} (φ : x ⟶ y) :
    r'.map (F.toFunctor.map φ) ≫ F.overIso.hom.app y = F.overIso.hom.app x ≫ r.map φ :=
  F.overIso.hom.naturality φ

/-- The comparison over `𝒜` at an object over `S` lies over the identity of `S`. -/
theorem isHomLift_app {S : 𝒟} (x : 𝒳) (hx : (r ⋙ q).obj x = S) :
    q.IsHomLift (𝟙 S) (F.overIso.hom.app x) := by
  subst hx
  exact F.isHomLift_overIso x

/-- The functor preserves lying over an arrow of the base. -/
theorem isHomLift_map {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y)
    [(r ⋙ q).IsHomLift f φ] : (r' ⋙ q).IsHomLift f (F.toFunctor.map φ) := by
  have := SegalAction.isHomLift_map (q := q) (r := r) f φ
  have := F.isHomLift_app x (domain_eq (r ⋙ q) f φ)
  have := F.isHomLift_app y (codomain_eq (r ⋙ q) f φ)
  have hy : q.IsHomLift (𝟙 S) (F.overIso.app y).inv := by
    have : q.IsHomLift (𝟙 S) (F.overIso.app y).hom := ‹_›
    infer_instance
  have e : r'.map (F.toFunctor.map φ) =
      (F.overIso.hom.app x ≫ r.map φ) ≫ (F.overIso.app y).inv := by
    rw [← F.map_eq φ]; simp
  have : q.IsHomLift f (r'.map (F.toFunctor.map φ)) := by
    rw [e, show f = (𝟙 R ≫ f) ≫ 𝟙 S by simp]
    infer_instance
  exact SegalAction.isHomLift_of_map f (F.toFunctor.map φ)

theorem obj_eq {o : 𝒟} (m : (r ⋙ q).Fiber o) :
    (r' ⋙ q).obj (F.toFunctor.obj (Fiber.fiberInclusion.obj m)) = o :=
  haveI := F.isHomLift_map (𝟙 o) (Fiber.fiberInclusion.map (𝟙 m))
  domain_eq (r' ⋙ q) (𝟙 o) (F.toFunctor.map (Fiber.fiberInclusion.map (𝟙 m)))

variable {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- The functor of the fibres over `o`. -/
def fibreFunctor : (r ⋙ q).Fiber o ⥤ (r' ⋙ q).Fiber o where
  obj m := Fiber.mk (F.obj_eq m)
  map g := ⟨F.toFunctor.map (Fiber.fiberInclusion.map g), F.isHomLift_map (𝟙 o) _⟩
  map_id _ := Fiber.hom_ext (F.toFunctor.map_id _)
  map_comp _ _ := Fiber.hom_ext (F.toFunctor.map_comp _ _)

@[simp]
theorem fiberInclusion_map_fibreFunctor {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    Fiber.fiberInclusion.map ((F.fibreFunctor (o := o)).map g) =
      F.toFunctor.map (Fiber.fiberInclusion.map g) :=
  rfl

variable (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (W : Word q o T)
  (m : (r ⋙ q).Fiber o)

theorem isHomLift_word :
    q.IsHomLift (𝟙 (q.obj W.obj)) (F.overIso.hom.app (hr.pair W m) ≫ (hr.wordIso W m).hom) :=
  haveI := F.isHomLift_app (hr.pair W m) (hr.obj_pair W m)
  inferInstance

/-- The image of the projection of a pair, with target in the fibre over `o`. -/
noncomputable def mapProj : F.toFunctor.obj (hr.pair W m) ⟶ Fiber.fiberInclusion.obj (F.fibreFunctor.obj m) :=
  F.toFunctor.map (hr.proj W m)

instance : (r' ⋙ q).IsHomLift (𝟙 (q.obj W.obj) ≫ W.t) (F.mapProj hr W m) := by
  rw [id_comp]; exact F.isHomLift_map W.t (hr.proj W m)

/-- The arrow from the image of a pair to the pair of the image. -/
noncomputable def pairComp :
    F.toFunctor.obj (hr.pair W m) ⟶ hr'.pair W (F.fibreFunctor.obj m) :=
  haveI := F.isHomLift_word hr W m
  hr'.toPair W (F.fibreFunctor.obj m) (𝟙 (q.obj W.obj))
    (F.overIso.hom.app (hr.pair W m) ≫ (hr.wordIso W m).hom) (F.mapProj hr W m)

instance : (r' ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) (F.pairComp hr hr' W m) := by
  have := F.isHomLift_word hr W m
  unfold pairComp; infer_instance

@[reassoc (attr := simp)]
theorem map_pairComp :
    r'.map (F.pairComp hr hr' W m) ≫ (hr'.wordIso W (F.fibreFunctor.obj m)).hom =
      F.overIso.hom.app (hr.pair W m) ≫ (hr.wordIso W m).hom := by
  have := F.isHomLift_word hr W m
  simp [pairComp]

@[reassoc (attr := simp)]
theorem pairComp_proj :
    F.pairComp hr hr' W m ≫ hr'.proj W (F.fibreFunctor.obj m) =
      F.toFunctor.map (hr.proj W m) := by
  have := F.isHomLift_word hr W m
  exact hr'.toPair_proj W (F.fibreFunctor.obj m) (𝟙 (q.obj W.obj))
    (F.overIso.hom.app (hr.pair W m) ≫ (hr.wordIso W m).hom) (F.mapProj hr W m)

theorem isHomLift_pairComp_toValue :
    (r' ⋙ q).IsHomLift W.s (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m)) :=
  inferInstance

theorem isStronglyCocartesian_map_toValue :
    (r' ⋙ q).IsStronglyCocartesian W.s (F.toFunctor.map (hr.toValue W m)) :=
  F.map_cocartesian W.s (hr.toValue W m) inferInstance

/-- The comparison of the image of a value with the value at the image. -/
noncomputable def comp :
    F.fibreFunctor.obj (hr.valueFiber W m) ⟶ hr'.valueFiber W (F.fibreFunctor.obj m) :=
  haveI := F.isStronglyCocartesian_map_toValue hr W m
  let k : F.toFunctor.obj (Fiber.fiberInclusion.obj (hr.valueFiber W m)) ⟶
      Fiber.fiberInclusion.obj (hr'.valueFiber W (F.fibreFunctor.obj m)) :=
    IsStronglyCocartesian.map (r' ⋙ q) W.s (F.toFunctor.map (hr.toValue W m)) (g := 𝟙 o)
      (comp_id W.s).symm (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m))
  ⟨k, IsStronglyCocartesian.map_isHomLift (r' ⋙ q) W.s (F.toFunctor.map (hr.toValue W m))
    (comp_id W.s).symm (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m))⟩

@[reassoc (attr := simp)]
theorem map_toValue_comp :
    F.toFunctor.map (hr.toValue W m) ≫ Fiber.fiberInclusion.map (F.comp hr hr' W m) =
      F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m) :=
  haveI := F.isStronglyCocartesian_map_toValue hr W m
  IsStronglyCocartesian.fac (r' ⋙ q) W.s (F.toFunctor.map (hr.toValue W m)) (comp_id W.s).symm
    (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m))

/-- Morphisms out of the image of a value are determined on the image of the pair. -/
theorem map_value_hom_ext {Z : (r' ⋙ q).Fiber o}
    {f g : F.fibreFunctor.obj (hr.valueFiber W m) ⟶ Z}
    (h : F.toFunctor.map (hr.toValue W m) ≫ Fiber.fiberInclusion.map f =
      F.toFunctor.map (hr.toValue W m) ≫ Fiber.fiberInclusion.map g) : f = g :=
  haveI := F.isStronglyCocartesian_map_toValue hr W m
  haveI : (r' ⋙ q).IsHomLift (a := F.toFunctor.obj (Fiber.fiberInclusion.obj (hr.valueFiber W m)))
      (b := Fiber.fiberInclusion.obj Z) (𝟙 o) (Fiber.fiberInclusion.map f) := f.2
  haveI : (r' ⋙ q).IsHomLift (a := F.toFunctor.obj (Fiber.fiberInclusion.obj (hr.valueFiber W m)))
      (b := Fiber.fiberInclusion.obj Z) (𝟙 o) (Fiber.fiberInclusion.map g) := g.2
  Fiber.hom_ext (IsStronglyCocartesian.ext (r' ⋙ q) W.s (F.toFunctor.map (hr.toValue W m))
    (𝟙 o) h)

instance isIso_comp : IsIso (F.comp hr hr' W m) := by
  have := F.isStronglyCocartesian_map_toValue hr W m
  have hA : q.IsStronglyCocartesian (𝟙 (q.obj W.obj)) (r'.map (F.pairComp hr hr' W m)) := by
    have e : r'.map (F.pairComp hr hr' W m) =
        (F.overIso.hom.app (hr.pair W m) ≫ (hr.wordIso W m).hom) ≫
          (hr'.wordIso W (F.fibreFunctor.obj m)).inv := by
      rw [← map_pairComp F hr hr' W m, assoc, Iso.hom_inv_id, comp_id]
    have := F.isHomLift_word hr W m
    rw [e]
    exact IsStronglyCocartesian.of_isIso q _ _
  have : (r' ⋙ q).IsStronglyCocartesian (𝟙 (q.obj W.obj)) (F.pairComp hr hr' W m) :=
    hr'.isStronglyCocartesian_toPair W (F.fibreFunctor.obj m) _ _ hA (by
      rw [id_comp, pairComp_proj]
      exact F.map_cocartesian W.t (hr.proj W m) inferInstance)
  have : (r' ⋙ q).IsStronglyCocartesian W.s
      (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m)) := by
    rw [← id_comp W.s]; infer_instance
  let k : Fiber.fiberInclusion.obj (hr'.valueFiber W (F.fibreFunctor.obj m)) ⟶
      F.toFunctor.obj (Fiber.fiberInclusion.obj (hr.valueFiber W m)) :=
    IsStronglyCocartesian.map (r' ⋙ q) W.s
      (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m)) (g := 𝟙 o)
      (comp_id W.s).symm (F.toFunctor.map (hr.toValue W m))
  have hk : (r' ⋙ q).IsHomLift (𝟙 o) k :=
    IsStronglyCocartesian.map_isHomLift (r' ⋙ q) W.s
      (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m))
      (comp_id W.s).symm (F.toFunctor.map (hr.toValue W m))
  have hfac : F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m) ≫ k =
      F.toFunctor.map (hr.toValue W m) := by
    rw [← assoc]; exact IsStronglyCocartesian.fac _ _ _ _ _
  refine ⟨⟨k, hk⟩, F.map_value_hom_ext hr W m ?_, Fiber.hom_ext ?_⟩
  · rw [Fiber.fiberInclusion.map_comp]
    exact (assoc _ _ _).symm.trans
      ((congrArg (· ≫ k) (F.map_toValue_comp hr hr' W m)).trans
        ((assoc _ _ _).trans (hfac.trans (comp_id _).symm)))
  · rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_id]
    have : (r' ⋙ q).IsHomLift (𝟙 o)
        (𝟙 (Fiber.fiberInclusion.obj (hr'.valueFiber W (F.fibreFunctor.obj m)))) :=
      IsHomLift.id (hr'.valueFiber W (F.fibreFunctor.obj m)).2
    refine IsStronglyCocartesian.ext (r' ⋙ q) W.s
      (F.pairComp hr hr' W m ≫ hr'.toValue W (F.fibreFunctor.obj m)) (𝟙 o) ?_
    refine Eq.trans ((assoc _ k _).symm.trans ?_) (comp_id _).symm
    exact (congrArg (· ≫ Fiber.fiberInclusion.map (F.comp hr hr' W m))
      ((assoc _ _ _).trans hfac)).trans (F.map_toValue_comp hr hr' W m)

variable {W}

/-- The comparison commutes with morphisms of words and of objects acted on. -/
theorem map_valueMap_comp {V : Word q o T} (h : W ⟶ V) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    F.fibreFunctor.map (valueMap hr h g) ≫ F.comp hr hr' V n =
      F.comp hr hr' W m ≫ valueMap hr' h (F.fibreFunctor.map g) := by
  refine F.map_value_hom_ext hr W m ?_
  have e : F.toFunctor.map (pairMap hr h g) ≫ F.pairComp hr hr' V n =
      F.pairComp hr hr' W m ≫ pairMap hr' h (F.fibreFunctor.map g) :=
    hr'.pair_hom_ext V (F.fibreFunctor.obj n)
      (by
        rw [← cancel_mono (hr'.wordIso V (F.fibreFunctor.obj n)).hom]
        simp only [r'.map_comp, assoc, map_pairComp, map_pairMap, map_pairComp_assoc]
        rw [← assoc, F.map_eq, assoc, map_pairMap])
      (by
        rw [assoc, pairComp_proj, assoc, pairMap_proj]
        refine (F.toFunctor.map_comp _ _).symm.trans ?_
        rw [pairMap_proj, F.toFunctor.map_comp]
        exact ((congrArg (· ≫ _) (F.pairComp_proj hr hr' W m)).symm.trans (assoc _ _ _)))
  rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_comp]
  refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _) ((F.toFunctor.map_comp _ _).symm.trans
    (congrArg F.toFunctor.map (toValue_valueMap hr h g))))).trans ?_
  rw [F.toFunctor.map_comp]
  refine (assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (F.map_toValue_comp hr hr' V n)).trans ?_
  rw [reassoc_of% e]
  refine Eq.trans ?_ ((assoc _ _ _).trans rfl)
  refine Eq.trans ?_ (congrArg (· ≫ _) (F.map_toValue_comp hr hr' W m)).symm
  rw [assoc, toValue_valueMap]

/-- The comparison commutes with cuts. -/
theorem map_split_comp {L R : Word q o T} (c : Cut W L R) (m : (r ⋙ q).Fiber o) :
    F.fibreFunctor.map (split hr c m) ≫ F.comp hr hr' L (hr.valueFiber R m) ≫
        valueMap hr' (𝟙 L) (F.comp hr hr' R m) =
      F.comp hr hr' W m ≫ split hr' c (F.fibreFunctor.obj m) := by
  refine F.map_value_hom_ext hr W m ?_
  have eR : F.toFunctor.map (splitRight hr c m) ≫ F.pairComp hr hr' R m =
      F.pairComp hr hr' W m ≫ splitRight hr' c (F.fibreFunctor.obj m) :=
    hr'.pair_hom_ext R (F.fibreFunctor.obj m)
      (by
        rw [← cancel_mono (hr'.wordIso R (F.fibreFunctor.obj m)).hom]
        simp only [r'.map_comp, assoc, map_pairComp, map_splitRight, map_pairComp_assoc]
        rw [← assoc, F.map_eq, assoc, map_splitRight])
      (by
        rw [assoc, pairComp_proj, assoc, splitRight_proj, pairComp_proj]
        exact (F.toFunctor.map_comp _ _).symm.trans (congrArg _ (splitRight_proj hr c m)))
  have eL : F.toFunctor.map (splitLeft hr c m) ≫ F.pairComp hr hr' L (hr.valueFiber R m) ≫
      pairMap hr' (𝟙 L) (F.comp hr hr' R m) =
      F.pairComp hr hr' W m ≫ splitLeft hr' c (F.fibreFunctor.obj m) :=
    hr'.pair_hom_ext L (hr'.valueFiber R (F.fibreFunctor.obj m))
      (by
        rw [← cancel_mono (hr'.wordIso L (hr'.valueFiber R (F.fibreFunctor.obj m))).hom]
        simp only [r'.map_comp, assoc, map_pairMap, map_pairComp_assoc, map_splitLeft]
        rw [← assoc (r'.map (F.toFunctor.map _)), F.map_eq, assoc, map_splitLeft_assoc]
        exact congrArg _ (congrArg _ (comp_id _)))
      (by
        rw [assoc, assoc, pairMap_proj, assoc, splitLeft_proj, pairComp_proj_assoc]
        refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _) ((F.toFunctor.map_comp _ _).symm.trans
          (congrArg F.toFunctor.map (splitLeft_proj hr c m))))).trans ?_
        rw [F.toFunctor.map_comp]
        refine (assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (F.map_toValue_comp hr hr' R m)).trans ?_
        rw [reassoc_of% eR])
  rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_comp,
    Fiber.fiberInclusion.map_comp]
  refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _) ((F.toFunctor.map_comp _ _).symm.trans
    (congrArg F.toFunctor.map (toValue_split hr c m))))).trans ?_
  rw [F.toFunctor.map_comp]
  refine (assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (F.map_toValue_comp hr hr' L (hr.valueFiber R m))))).trans ?_
  rw [assoc, toValue_valueMap, reassoc_of% eL]
  refine Eq.trans ?_ ((assoc _ _ _).trans rfl)
  refine Eq.trans ?_ (congrArg (· ≫ _) (F.map_toValue_comp hr hr' W m)).symm
  rw [assoc, toValue_split]

/-- The comparison commutes with the unit comparisons. -/
theorem map_unitHom (h : W.s = W.t) (m : (r ⋙ q).Fiber o) :
    F.fibreFunctor.map (unitHom hr h m) =
      F.comp hr hr' W m ≫ unitHom hr' h (F.fibreFunctor.obj m) := by
  refine F.map_value_hom_ext hr W m ?_
  rw [Fiber.fiberInclusion.map_comp]
  refine ((F.toFunctor.map_comp _ _).symm.trans
    (congrArg F.toFunctor.map (toValue_unitHom hr h m))).trans ?_
  refine Eq.trans ?_ ((assoc _ _ _).trans rfl)
  refine Eq.trans ?_ (congrArg (· ≫ _) (F.map_toValue_comp hr hr' W m)).symm
  exact (F.pairComp_proj hr hr' W m).symm.trans
    ((congrArg (_ ≫ ·) (toValue_unitHom hr' h _).symm).trans (assoc _ _ _).symm)

variable (W)

/-- The functor of fibres commutes with the action of a word. -/
noncomputable def compIso : act hr W ⋙ F.fibreFunctor ≅ F.fibreFunctor ⋙ act hr' W :=
  NatIso.ofComponents (fun m => @asIso _ _ _ _ (F.comp hr hr' W m) (F.isIso_comp hr hr' W m))
    fun g => F.map_valueMap_comp hr hr' (𝟙 W) g

end LinearHom

end CategoryTheory.SegalAction
