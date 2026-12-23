import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements

/-!
# Values of slice sections along chains of arrows

A map to the simplices with slice sections and chains of arrows out of its chains give a map to
the total space, by taking the values of the slice sections at these arrows.

## Main definitions and results

* `InfinityCat.Rectification.arrowValues`, `arrowValues_comp`, `arrowValues_eq_of_idArrow`.
* `InfinityCat.Rectification.isCoCartesianEdge_arrowValues`: it is coCartesian at the degenerate
  edges of the map.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Rectification

variable {I : Type u} [Category.{0} I] {C L : SSet.{u}} {p : C ⟶ nerve I}
  (T : L ⟶ elements p) (c : L ⟶ nerve (Arrow I)) (h : T ≫ elementsBase p = c ≫ srcNerve I)

include h in
theorem base_eq_src {m : SimplexCategoryᵒᵖ} (x : L.obj m) :
    (T.app m x).base = (srcNerve I).app m (c.app m x) :=
  congrArg (fun k : L ⟶ nerve I => k.app m x) h

/-- The values of the slice sections of a map at chains of arrows out of its chains. -/
def arrowValues : L ⟶ C where
  app m := ↾fun x => (T.app m x).sect.app m
    ⟨(genericSimplex m, c.app m x), generic_mem _ (base_eq_src T c h x)⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans ?_ (NatTrans.naturality_apply (T.app m x).sect g
      ⟨(genericSimplex m, c.app m x), generic_mem _ (base_eq_src T c h x)⟩)
    have e : T.app m' (L.map g x) = (elements p).map g (T.app m x) :=
      NatTrans.naturality_apply T g x
    have hb : ((elements p).map g (T.app m x)).base =
        (srcNerve I).app m' (c.app m' (L.map g x)) :=
      (congrArg SectionSimplex.base e).symm.trans (base_eq_src T c h (L.map g x))
    refine (sect_congr e _ _ (generic_mem _ hb)).trans ?_
    refine congrArg ((T.app m x).sect.app m') (Subtype.ext (Prod.ext ?_
      (by exact NatTrans.naturality_apply c g x)))
    exact SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm)

/-- The values lie over the targets of the arrows. -/
theorem arrowValues_comp : arrowValues T c h ≫ p = c ≫ nerveMap Arrow.rightFunc :=
  NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (T.app m x).isSection.1 m)
      ⟨(genericSimplex m, c.app m x), generic_mem _ (base_eq_src T c h x)⟩)

/-- At identities they are the values of the map. -/
theorem arrowValues_eq_of_idArrow (hc : c = T ≫ elementsBase p ≫ nerveMap (idArrow I)) :
    arrowValues T c h = T ≫ elementsToTotal p := by
  subst hc
  rfl

/-- Restriction of the values. -/
theorem comp_arrowValues {L' : SSet.{u}} (f : L' ⟶ L) :
    f ≫ arrowValues T c h = arrowValues (f ≫ T) (f ≫ c) (congrArg (f ≫ ·) h) :=
  rfl

/-- The values at an edge over a degenerate edge of the map are coCartesian. -/
theorem isCoCartesianEdge_arrowValues (x : L _⦋1⦌) {s : (elements p) _⦋0⦌}
    (hs : T.app _ x = (elements p).map (SimplexCategory.σ (0 : Fin 1)).op s) :
    IsCoCartesianEdge p ((arrowValues T c h).app _ x) := by
  have hb : ((elements p).map (SimplexCategory.σ (0 : Fin 1)).op s).base =
      (srcNerve I).app _ (c.app _ x) :=
    (congrArg SectionSimplex.base hs).symm.trans (base_eq_src T c h x)
  show IsCoCartesianEdge p ((T.app _ x).sect.app _ ⟨_, _⟩)
  rw [sect_congr hs _ _ (generic_mem _ hb),
    ← sect_app_eq s (SimplexCategory.σ (0 : Fin 1)).op (c.app _ x) hb]
  exact s.isSection.2 _ ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌),
    SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm⟩

/-- The chain of arrows of a map of chains. -/
def arrowChain {k : ℕ} {A B : ComposableArrows I k} (f : A ⟶ B) :
    ComposableArrows (Arrow I) k where
  obj l := Arrow.mk (f.app l)
  map g := Arrow.homMk (A.map g) (B.map g) (f.naturality g)
  map_id l := Arrow.hom_ext _ _ (A.map_id l) (B.map_id l)
  map_comp g g' := Arrow.hom_ext _ _ (A.map_comp g g') (B.map_comp g g')

omit p in
theorem arrowChain_congr {k : ℕ} {A A' B B' : ComposableArrows I k} (hA : A = A') (hB : B = B')
    (f : A ⟶ B) (f' : A' ⟶ B') (hf : ∀ l, HEq (f.app l) (f'.app l)) :
    arrowChain f = arrowChain f' := by
  subst hA hB
  obtain rfl : f = f' := NatTrans.ext (funext fun l => eq_of_heq (hf l))
  rfl

/-- The map to chains of arrows given by maps of chains at the simplices, compatible with
restriction. -/
def arrowChainMap (a b : L ⟶ nerve I)
    (f : ∀ {m : SimplexCategoryᵒᵖ} (x : L.obj m),
      @Quiver.Hom (ComposableArrows I m.unop.len) _ (a.app m x) (b.app m x))
    (hf : ∀ {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : L.obj m) (l : Fin (m'.unop.len + 1)),
      HEq ((f (L.map g x)).app l) ((f x).app (g.unop.toOrderHom l))) :
    L ⟶ nerve (Arrow I) where
  app _ := ↾fun x => arrowChain (f x)
  naturality m _ g := ConcreteCategory.hom_ext _ _ fun x =>
    arrowChain_congr (B' := (nerve I).map g (b.app m x))
      (NatTrans.naturality_apply a g x) (NatTrans.naturality_apply b g x) (f (L.map g x))
      (Functor.whiskerLeft (SimplexCategory.toCat.map g.unop).toFunctor (f x)) (hf g x)

/-- The sources of the chains of arrows. -/
theorem arrowChainMap_src (a b : L ⟶ nerve I) (f) (hf) :
    arrowChainMap a b f hf ≫ srcNerve I = a :=
  rfl

/-- The targets of the chains of arrows. -/
theorem arrowChainMap_tgt (a b : L ⟶ nerve I) (f) (hf) :
    arrowChainMap a b f hf ≫ nerveMap Arrow.rightFunc = b :=
  rfl

/-- Where the maps of chains are identities the chains of arrows are those of the identities. -/
theorem comp_arrowChainMap_eq_idArrow {L' : SSet.{u}} (i : L' ⟶ L) (a b : L ⟶ nerve I) (f) (hf)
    (hab : i ≫ a = i ≫ b)
    (hid : ∀ {m : SimplexCategoryᵒᵖ} (y : L'.obj m) (l : Fin (m.unop.len + 1)),
      HEq ((f (i.app m y)).app l) (𝟙 ((a.app m (i.app m y)).obj l))) :
    i ≫ arrowChainMap a b f hf = i ≫ a ≫ nerveMap (idArrow I) :=
  NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun y =>
    (arrowChain_congr (A' := a.app m (i.app m y)) (B' := a.app m (i.app m y)) rfl
      (congrArg (fun k : L' ⟶ nerve I => k.app m y) hab).symm (f (i.app m y)) (𝟙 _)
      (hid y)).trans rfl)

end InfinityCat.Rectification
