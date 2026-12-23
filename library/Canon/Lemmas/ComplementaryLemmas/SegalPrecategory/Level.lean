import Canon.AlgebraicTopology.Quasicategory.Model.Covariant
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Fibration

/-!
# Segal categories given by categories

The levelwise discrete simplicial space of a simplicial set `K` is a Segal precategory, an object of
level `1` of Simpson's iteration.

* `isSegalNCategory_levelwiseDiscrete_iff`: it is a Segal `1`-category exactly when `K` is the nerve
  of a category.
* `trivFib_levelwiseDiscrete`: functors that are fully faithful and surjective on objects give
  trivial fibrations of this level.
* `fib_levelwiseDiscrete`: isofibrations give fibrations of this level.
* `fib_of_isTerminal`: the Segal category of every category, for example of a group, is fibrant.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.DiscreteBisimplicial SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

universe v₁ v₂ u₁ u₂ in
/-- A fully faithful functor reflects lifting properties. -/
theorem hasLiftingProperty_of_map {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ]
    (G : 𝒜 ⥤ ℬ) [G.Full] [G.Faithful] {A B X Y : 𝒜} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty (G.map i) (G.map p)) : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have sq' : CommSq (G.map f) (G.map i) (G.map p) (G.map g) :=
      ⟨by rw [← G.map_comp, sq.w, G.map_comp]⟩
    refine ⟨⟨⟨G.preimage sq'.lift, G.map_injective ?_, G.map_injective ?_⟩⟩⟩
    · rw [G.map_comp, G.map_preimage, sq'.fac_left]
    · rw [G.map_comp, G.map_preimage, sq'.fac_right]

/-- The Segal precategories of spaces: the simplicial spaces whose space of objects is discrete. -/
def isPrecategory : ObjectProperty (SimplicialObject SSet.{0}) :=
  segalPrecategories (segalNModel 0)

/-- The category of Segal precategories of spaces, that is level `1` of Simpson's iteration. -/
abbrev Precategory : Type 1 := isPrecategory.FullSubcategory

/-- The Segal precategory of a simplicial set `K`: its space of `m`-simplices is the discrete space
`K_m`. -/
def levelwiseDiscrete : SSet.{0} ⥤ Precategory :=
  ObjectProperty.lift _ ((Functor.whiskeringRight SimplexCategoryᵒᵖ Type SSet.{0}).obj
    (Functor.const SimplexCategoryᵒᵖ)) fun K ↦ ⟨K _⦋0⦌, ⟨Iso.refl _⟩⟩

/-- The map from the point to a simplicial space at a vertex of its space of objects. -/
def pointMap (A : SimplicialObject SSet.{0}) (x : (A.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (SimplicialObject.const SSet.{0}).obj ((SimplicialObject.const Type).obj PUnit) ⟶ A where
  app m :=
    { app l := TypeCat.ofHom fun _ ↦ (A.map (SimplexCategory.isTerminalZero.from m.unop).op).app l
        ((A.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from l.unop).op x)
      naturality l l' g := by
        ext
        refine Eq.trans ?_ (NatTrans.naturality_apply
          (A.map (SimplexCategory.isTerminalZero.from m.unop).op) g _)
        refine congrArg ((A.map (SimplexCategory.isTerminalZero.from m.unop).op).app l') ?_
        rw [← Functor.map_comp_apply]
        exact congrArg (fun k ↦ (A.obj (op ⦋0⦌)).map k x)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  naturality m m' f := by
    refine SSet.hom_ext fun l ↦ ?_
    ext
    have h : (SimplexCategory.isTerminalZero.from m.unop).op ≫ f =
        (SimplexCategory.isTerminalZero.from m'.unop).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact congrArg (fun φ ↦ φ.app l ((A.obj (op ⦋0⦌)).map
      (SimplexCategory.isTerminalZero.from l.unop).op x)) (h ▸ A.map_comp _ _)

/-- The value of the map at a vertex is this vertex. -/
theorem pointMap_app (A : SimplicialObject SSet.{0}) (x : (A.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    ((pointMap A x).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit = x := by
  have h : (SimplexCategory.isTerminalZero.from ⦋0⦌).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine (congrArg (fun φ ↦ (A.map φ).app (op ⦋0⦌) ((A.obj (op ⦋0⦌)).map φ x)) h).trans ?_
  rw [A.map_id, Functor.map_id_apply]
  rfl

/-- The image of a vertex, as a map from the point. -/
theorem pointMap_comp {A B : SimplicialObject SSet.{0}} (i : A ⟶ B)
    (x : (A.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    pointMap A x ≫ i = pointMap B ((i.app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
  refine NatTrans.ext (funext fun m ↦ SSet.hom_ext fun l ↦ ?_)
  ext
  refine (congrArg (fun φ ↦ φ.app l ((A.obj (op ⦋0⦌)).map
    (SimplexCategory.isTerminalZero.from l.unop).op x))
    (i.naturality (SimplexCategory.isTerminalZero.from m.unop).op)).trans ?_
  exact congrArg ((B.map (SimplexCategory.isTerminalZero.from m.unop).op).app l)
    (NatTrans.naturality_apply (i.app (op ⦋0⦌)) _ x)

/-- The point, as a Segal precategory. -/
def point : Precategory :=
  ⟨(SimplicialObject.const SSet.{0}).obj ((SimplicialObject.const Type).obj PUnit),
    PUnit, ⟨Iso.refl _⟩⟩

/-- A monomorphism of Segal precategories is injective on the vertices of the space of objects. -/
theorem injective_of_mono {A B : Precategory} (i : A ⟶ B) [Mono i] :
    Function.Injective ((i.hom.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  intro x y h
  let a (x) : point ⟶ A := ObjectProperty.homMk (pointMap A.obj x)
  have h1 : a x ≫ i = a y ≫ i := ObjectProperty.hom_ext _
    ((pointMap_comp i.hom x).trans ((congrArg (pointMap B.obj) h).trans
      (pointMap_comp i.hom y).symm))
  have h2 : pointMap A.obj x = pointMap A.obj y :=
    congrArg (fun f : point ⟶ A ↦ f.hom) ((cancel_mono i).1 h1)
  rw [← pointMap_app A.obj x, h2, pointMap_app]

/-- For a fully faithful functor that is surjective on objects, the map of levelwise discrete nerves
is a trivial fibration of Segal precategories. -/
theorem trivFib_levelwiseDiscrete {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (hF : Function.Surjective F.obj) :
    (segalNModel 1).trivFib (X := levelwiseDiscrete.obj (nerve C))
      (Y := levelwiseDiscrete.obj (nerve D)) (levelwiseDiscrete.map (nerveMap F)) := by
  intro (A : Precategory) (B : Precategory) (i : A ⟶ B) (hi : Mono i)
  obtain ⟨SA, ⟨eA⟩⟩ := A.property
  obtain ⟨SB, ⟨eB⟩⟩ := B.property
  refine hasLiftingProperty_of_map isPrecategory.ι i _ ?_
  exact hasLiftingProperty_of_fullyFaithful eA eB _ (injective_of_mono i) F hF

/-- The levelwise discrete simplicial space of a simplicial set is a Segal object exactly when all
inner horns have exactly one filler. -/
theorem isSegal_levelwiseDiscrete_iff (K : SSet.{0}) :
    (segalNModel 0).IsSegal (levelwiseDiscrete.obj K).obj ↔
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        Function.Bijective fun φ : (Δ[n + 2] : SSet.{0}) ⟶ K ↦ Λ[n + 2, k].ι ≫ φ := by
  constructor
  · intro h n k h0 hn
    obtain ⟨_, _, hT⟩ := h.2.2 _ (SSet.innerHornInclusions.intro k h0 hn)
    exact (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).1 hT
  · intro h
    have hK : (discreteSimplicial K).IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp
        SSet.trivialFibrations := by
      refine ⟨fun _ _ i _ ↦ ⟨inferInstance, inferInstance, rlp_J_weightedLimFlipObjMap K i⟩, ?_⟩
      rintro _ _ _ ⟨k, h0, hn⟩
      exact ⟨inferInstance, inferInstance,
        (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).2 (h _ k h0 hn)⟩
    exact ⟨(levelwiseDiscrete.obj K).property, hK⟩

/-- The levelwise discrete nerve of a category is a Segal object. -/
theorem isSegal_nerve (C : Type) [SmallCategory C] :
    (segalNModel 0).IsSegal (levelwiseDiscrete.obj (nerve C)).obj :=
  (isSegal_levelwiseDiscrete_iff _).2 fun _ _ h0 hn ↦ bijective_innerHorn_comp_nerve C h0 hn

/-- For an isofibration, the map of levelwise discrete nerves is a fibration of Segal
precategories. -/
theorem fib_levelwiseDiscrete {C D : Type} [SmallCategory C] [SmallCategory D] (p : C ⥤ D)
    (hp : p.IsIsofibration) :
    (segalNModel 1).fib (X := levelwiseDiscrete.obj (nerve C))
      (Y := levelwiseDiscrete.obj (nerve D)) (levelwiseDiscrete.map (nerveMap p)) := by
  intro (A : Precategory) (B : Precategory) (i : A ⟶ B) hi
  have : Mono i := hi.1
  obtain ⟨SA, ⟨eA⟩⟩ := A.property
  obtain ⟨SB, ⟨eB⟩⟩ := B.property
  refine hasLiftingProperty_of_map isPrecategory.ι i _ ?_
  exact hasLiftingProperty_of_isIsofibration eA eB _ (injective_of_mono i)
    (fun C _ ↦ hi.2 _ (isSegal_nerve C)) p hp

open modelCategoryQuillen in
/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_const (S : Type) : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  have hT : IsTerminal ((Functor.const SimplexCategoryᵒᵖ).obj PUnit : SSet.{0}) :=
    IsTerminal.ofUniqueHom (fun _ ↦ { app _ := TypeCat.ofHom fun _ ↦ PUnit.unit })
      fun _ _ ↦ SSet.hom_ext fun _ ↦ rfl
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (C := SSet.{0})
    (constMap fun _ : S ↦ PUnit.unit) hT).2 ((fibration_iff _).2 (rlp_J_constMap _))

/-- The levelwise discrete simplicial space of a simplicial set is a Segal category exactly when all
inner horns have exactly one filler, that is when the simplicial set is the nerve of a category. -/
theorem isSegalNCategory_levelwiseDiscrete_iff (K : SSet.{0}) :
    IsSegalNCategory 1 (levelwiseDiscrete.obj K) ↔
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        Function.Bijective fun φ : (Δ[n + 2] : SSet.{0}) ⟶ K ↦ Λ[n + 2, k].ι ≫ φ :=
  (and_iff_left fun m ↦ kanComplex_const (K.obj m)).trans (isSegal_levelwiseDiscrete_iff K)

/-- The levelwise discrete nerve of the category with one morphism is terminal. -/
def isTerminalNervePoint : IsTerminal (levelwiseDiscrete.obj (nerve (Discrete PUnit.{1}))) :=
  IsTerminal.ofUniqueHom
    (fun B ↦ ObjectProperty.homMk
      { app m := { app l := TypeCat.ofHom fun _ ↦ Functor.star (Fin (m.unop.len + 1)) } })
    fun _ _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
      ext
      exact Functor.punit_ext' _ _))

/-- Every Segal category given by a category, for example by a group, is fibrant: the map from it to
a terminal object is a fibration of Segal precategories. -/
theorem fib_of_isTerminal (C : Type) [SmallCategory C] {Y : Precategory} (hY : IsTerminal Y)
    (f : levelwiseDiscrete.obj (nerve C) ⟶ Y) :
    (segalNModel 1).fib (X := levelwiseDiscrete.obj (nerve C)) (Y := Y) f := by
  intro (A : Precategory) (B : Precategory) (i : A ⟶ B) hi
  have hp : (Functor.star C).IsIsofibration := fun c d θ ↦
    ⟨c, Iso.refl _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have h : HasLiftingProperty i (levelwiseDiscrete.map (nerveMap (Functor.star C))) :=
    fib_levelwiseDiscrete (Functor.star C) hp i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq t i (levelwiseDiscrete.map (nerveMap (Functor.star C)))
    (isTerminalNervePoint.from B) := ⟨isTerminalNervePoint.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift sq'
  exact ⟨⟨⟨l.l, l.fac_left, hY.hom_ext _ _⟩⟩⟩

end ComplementaryLemmas.SegalPrecategory
