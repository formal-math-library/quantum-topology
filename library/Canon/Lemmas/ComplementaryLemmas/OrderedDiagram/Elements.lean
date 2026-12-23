import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.ModuleCategory.OrderedStrictAction

/-!
# The elements of a diagram of partial orders

Let `G` be a functor from a category `I` to infinity-categories whose values are, naturally, the
nerves of those of a functor `F` to partial orders.  An element of the diagram of `G` over a chain
of `I` is determined by its values at the constant paths, and these are a chain of ordered elements
of `F`.  So the elements of the diagram are the nerve of the category of ordered elements of `F`.

## Main definitions and results

* `ComplementaryLemmas.OrderedDiagram.toOrdered`: the map from the elements of the diagram of `G` to the
  nerve of the ordered elements of `F`, over the nerve of `I`.
* `ComplementaryLemmas.OrderedDiagram.isIso_toOrdered`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory SimplicialCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.OrderedDiagram

variable {I : Type u} [Category.{0} I] {F : I ⥤ PartOrd.{u}} {G : I ⥤ CatObj.{u}}
  (φ : ∀ i, (G.obj i).carrier ≅ nerve (OrderedElements.Fibre F i))

/-- The chain of `I` under an element of the diagram. -/
abbrev chain {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e) :
    ComposableArrows I e.unop.len :=
  x.1

/-- The stage at a vertex with the constant path. -/
abbrev unitStage {J : Type u} [LinearOrder J] (j : J) : Stage (SimplicialThickening.mk j) :=
  ⟨SimplicialThickening.mk j, 𝟙 _⟩

/-- The element that a simplex of elements has at a stage. -/
def stageValue {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e)
    (j : Fin (e.unop.len + 1)) (a : Stage (SimplicialThickening.mk (ULift.up.{u} j))) :
    F.obj ((chain x).obj j) :=
  (nerveEquiv ((φ ((chain x).obj j)).hom.app (op ⦋0⦌)
    (catValue x ⟨j⟩ (nerveEquiv.symm a)))).val

/-- Later stages have larger elements. -/
theorem stageValue_mono {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e)
    (j : Fin (e.unop.len + 1)) {a b : Stage (SimplicialThickening.mk (ULift.up.{u} j))}
    (h : a ≤ b) : stageValue φ x j a ≤ stageValue φ x j b :=
  (nerve.homEquiv ((nerve.edgeMk (homOfLE h)).map
    ((x.2.diagram ⟨⟨j⟩⟩ : nerve (Stage (SimplicialThickening.mk (ULift.up.{u} j))) ⟶
      (G.obj ((chain x).obj j)).carrier) ≫ (φ ((chain x).obj j)).hom))).down

/-- The element of a simplex of elements at a vertex. -/
def value {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e)
    (j : Fin (e.unop.len + 1)) : F.obj ((chain x).obj j) :=
  stageValue φ x j (unitStage (ULift.up.{u} j))

variable (hφ : ∀ {i j : I} (f : i ⟶ j) (x : (G.obj i).carrier _⦋0⦌),
  (nerveEquiv ((φ j).hom.app _
    ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f).app _ x))).val =
      F.map f (nerveEquiv ((φ i).hom.app _ x)).val)

include hφ in
/-- The element at a stage is the image of the element at its starting vertex. -/
theorem stageValue_eq {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e)
    {i j : Fin (e.unop.len + 1)} (h : i ≤ j)
    (P : SimplicialThickening.mk (ULift.up.{u} i) ⟶ SimplicialThickening.mk (ULift.up.{u} j)) :
    stageValue φ x j ⟨_, P⟩ = F.map ((chain x).map (homOfLE h)) (value φ x i) := by
  let a : Stage (SimplicialThickening.mk (ULift.up.{u} j)) := ⟨_, P⟩
  let v : (StageChains (ULift.up.{u} i)).obj (op ⦋0⦌) :=
    nerveEquiv.symm (unitStage (ULift.up.{u} i))
  let w : (CoherentNerve.Chains (ULift.up.{u} i) (ULift.up.{u} j)).obj (op ⦋0⦌) :=
    nerveEquiv.symm P
  have key := catValue_comp x v w
  have hs : StageChains.comp v w = nerveEquiv.symm a :=
    ComposableArrows.ext₀ (congrArg (fun Q => (⟨_, Q⟩ : Stage _)) (Category.id_comp P))
  rw [hs] at key
  refine (congrArg (fun z => (nerveEquiv ((φ ((chain x).obj j)).hom.app (op ⦋0⦌) z)).val)
    key).trans ?_
  exact hφ ((chain x).map (homOfLE h)) (catValue x _ v)

include hφ in
/-- The elements at the vertices grow. -/
theorem map_value_le {e : SimplexCategoryᵒᵖ} (x : (catElements (strictDiagram G)).obj e)
    {i j : Fin (e.unop.len + 1)} (f : i ⟶ j) :
    F.map ((chain x).map f) (value φ x i) ≤ value φ x j := by
  have h : i ≤ j := leOfHom f
  refine le_of_eq_of_le (stageValue_eq φ hφ x h
    (CoherentNerve.edgePath (ULift.up.{u} i) ⟨j⟩ h)).symm (stageValue_mono φ x j ⟨h, ?_⟩)
  intro t ht ht'
  obtain rfl := le_antisymm (SimplicialThickening.Path.le_right _ t ht) ht'
  exact SimplicialThickening.Path.left _

/-- The elements of a face or degeneracy. -/
theorem value_map {e e' : SimplexCategoryᵒᵖ} (θ : e ⟶ e')
    (x : (catElements (strictDiagram G)).obj e) (j : Fin (e'.unop.len + 1)) :
    value φ ((catElements (strictDiagram G)).map θ x) j = value φ x (θ.unop.toOrderHom j) := by
  let v : (StageChains (ULift.up.{u} j)).obj (op ⦋0⦌) :=
    nerveEquiv.symm (unitStage (ULift.up.{u} j))
  have h := catValue_push θ x (ULift.up.{u} j) v
  have hs : StageChains.push (idxMap θ) v =
      nerveEquiv.symm (unitStage (ULift.up.{u} (θ.unop.toOrderHom j))) :=
    StageChains.ext (fun _ => rfl) fun _ => Set.image_singleton
  rw [hs] at h
  exact congrArg (fun z => (nerveEquiv ((φ ((chain x).obj (θ.unop.toOrderHom j))).hom.app (op ⦋0⦌)
    z)).val) (CatObj.eq_of_sigma_eq (X := G.obj ((chain x).obj (θ.unop.toOrderHom j))) h)

/-- **The elements of the diagram of `G` form chains of ordered elements of `F`.** -/
def toOrdered : catElements (strictDiagram G) ⟶ nerve (OrderedElements F) where
  app e := ↾fun x => OrderedElements.lift F (chain x) (value φ x) (map_value_le φ hφ x)
  naturality e e' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact OrderedElements.functor_ext F rfl fun j =>
      congrArg (OrderedElements.mk _) (value_map φ θ x j)

/-- The chains lie over those of `I`. -/
theorem toOrdered_π : toOrdered φ hφ ≫ nerveMap (OrderedElements.π F) = catElements.proj _ :=
  rfl

/-- Elements with the same chain of ordered elements are equal. -/
theorem injective_toOrdered (e : SimplexCategoryᵒᵖ) :
    Function.Injective ((toOrdered φ hφ).app e) := by
  rintro ⟨b, c⟩ ⟨b', c'⟩ h
  obtain rfl : b = b' := congrArg (fun s : ComposableArrows (OrderedElements F) e.unop.len =>
    s ⋙ OrderedElements.π F) h
  have hv (j) : value φ ⟨b, c⟩ j = value φ ⟨b, c'⟩ j := OrderedElements.val_injective F
    (congrArg (fun s : ComposableArrows (OrderedElements F) e.unop.len => s.obj j) h)
  refine congrArg (Sigma.mk b) (Subtype.ext (funext fun ⟨⟨j⟩⟩ => ?_))
  refine (cancel_mono (φ ((chain ⟨b, c⟩).obj j)).hom).1 ?_
  refine nerve_hom_ext_of_isThin fun v => nerveEquiv.injective (OrderedElements.Fibre.ext ?_)
  obtain ⟨⟨⟨⟨i⟩⟩, P⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have hi : i ≤ j := (SimplicialThickening.Path.le P : ULift.up.{u} i ≤ ULift.up.{u} j)
  exact (stageValue_eq φ hφ ⟨b, c⟩ hi P).trans
    ((congrArg (F.map _) (hv i)).trans (stageValue_eq φ hφ ⟨b, c'⟩ hi P).symm)

include hφ in
/-- The maps of `G` are the nerves of those of `F`. -/
theorem inv_comp_map {i j : I} (f : i ⟶ j) :
    (φ i).inv ≫ (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) =
      nerveMap (OrderedElements.pushFunctor F f) ≫ (φ j).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact nerve_hom_ext_of_isThin fun x =>
    nerveEquiv.injective (OrderedElements.Fibre.ext (hφ f x))

/-- The element over `j` that a chain of ordered elements has at a stage. -/
def pushed {n : ℕ} (s : ComposableArrows (OrderedElements F) n) {i j : Fin (n + 1)} (h : i ≤ j) :
    F.obj (s.obj j).base :=
  F.map (s.map (homOfLE h)).1 (s.obj i).val

/-- Elements can be pushed in steps. -/
theorem map_pushed {n : ℕ} (s : ComposableArrows (OrderedElements F) n) {i j k : Fin (n + 1)}
    (h : i ≤ j) (h' : j ≤ k) :
    F.map (s.map (homOfLE h')).1 (pushed s h) = pushed s (h.trans h') :=
  (OrderedElements.map_map_apply F _ _ _).trans (congrArg (fun f : s.obj i ⟶ s.obj k =>
    F.map f.1 (s.obj i).val) (s.map_comp (homOfLE h) (homOfLE h')).symm)

/-- The elements of a chain of ordered elements at the stages of a vertex. -/
def stageFunctor {n : ℕ} (s : ComposableArrows (OrderedElements F) n) (j : Fin (n + 1)) :
    Stage (SimplicialThickening.mk (ULift.up.{u} j)) ⥤
      OrderedElements.Fibre F (s.obj j).base where
  obj a := ⟨pushed s (SimplicialThickening.Path.le a.path : a.start.as ≤ ULift.up.{u} j)⟩
  map {a b} h := ⟨by
    have hab : a.start.as.down ≤ b.start.as.down := (leOfHom h).1
    have hb : b.start.as ≤ ULift.up.{u} j := SimplicialThickening.Path.le b.path
    exact le_of_eq_of_le (map_pushed s hab hb).symm
      ((F.map _).hom.monotone (s.map (homOfLE hab)).2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The elements of a chain of ordered elements at the chains of stages of a vertex. -/
def stageMap {n : ℕ} (s : ComposableArrows (OrderedElements F) n) (j : Fin (n + 1)) :
    nerve (Stage (SimplicialThickening.mk (ULift.up.{u} j))) ⟶
      nerve (OrderedElements.Fibre F (s.obj j).base) where
  app d := ↾fun v => (v : ComposableArrows _ d.unop.len) ⋙ stageFunctor s j
  naturality _ _ _ := rfl

/-- The diagram on stages of a chain of ordered elements. -/
def stageDiagram {n : ℕ} (s : ComposableArrows (OrderedElements F) n) (j : Fin (n + 1)) :
    nerve (Stage (SimplicialThickening.mk (ULift.up.{u} j))) ⟶ (G.obj (s.obj j).base).carrier :=
  stageMap s j ≫ (φ (s.obj j).base).inv

include hφ in
/-- The diagram is compatible with extension by chains of paths. -/
theorem stageDiagram_comp {n : ℕ} (s : ComposableArrows (OrderedElements F) n) {i j : Fin (n + 1)}
    (h : i ≤ j) {d : SimplexCategoryᵒᵖ} (v : (StageChains (ULift.up.{u} i)).obj d)
    (w : (CoherentNerve.Chains (ULift.up.{u} i) (ULift.up.{u} j)).obj d) :
    (stageDiagram φ s j).app d (StageChains.comp v w) =
      (show (G.obj (s.obj i).base).carrier ⟶ (G.obj (s.obj j).base).carrier from
        G.map (s.map (homOfLE h)).1).app d ((stageDiagram φ s i).app d v) := by
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
    (inv_comp_map φ hφ (s.map (homOfLE h)).1) d) ((stageMap s i).app d v)
  refine Eq.trans ?_ h'.symm
  refine congrArg ((φ (s.obj j).base).inv.app d) ?_
  refine CategoryTheory.Functor.ext (fun k => OrderedElements.Fibre.ext ?_)
    fun _ _ _ => Subsingleton.elim _ _
  exact (map_pushed s _ h).symm

/-- The element of the diagram that a chain of ordered elements gives. -/
def ofOrdered {e : SimplexCategoryᵒᵖ} (s : ComposableArrows (OrderedElements F) e.unop.len) :
    (catElements (strictDiagram G)).obj e :=
  ⟨s ⋙ OrderedElements.π F, ⟨fun j => stageDiagram φ s j.as.down, fun i j => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    let w : (CoherentNerve.Chains i.as j.as).obj d := x.2
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (w.obj 0)
    exact (stageDiagram_comp φ hφ s hij x.1 w).trans
      (act_strictDiagram G (s ⋙ OrderedElements.π F) (c := i.as) (c' := j.as) hij w
        ((stageDiagram φ s i.as.down).app d x.1)).symm⟩⟩

/-- Every chain of ordered elements comes from an element. -/
theorem toOrdered_ofOrdered {e : SimplexCategoryᵒᵖ}
    (s : ComposableArrows (OrderedElements F) e.unop.len) :
    (toOrdered φ hφ).app e (ofOrdered φ hφ s) = s := by
  refine OrderedElements.functor_ext F rfl fun j => congrArg (OrderedElements.mk _) ?_
  refine (congrArg (fun z => (nerveEquiv z).val) (Iso.inv_hom_id_app_apply (φ (s.obj j).base)
    (op ⦋0⦌) ((stageMap s j).app (op ⦋0⦌) (nerveEquiv.symm (unitStage (ULift.up.{u} j)))))).trans ?_
  exact (congrArg (fun f : s.obj j ⟶ s.obj j => F.map f.1 (s.obj j).val) (s.map_id j)).trans
    (ConcreteCategory.congr_hom (F.map_id (s.obj j).base) (s.obj j).val)

/-- **The elements of the diagram of `G` are the chains of ordered elements of `F`.** -/
instance isIso_toOrdered : IsIso (toOrdered φ hφ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun e => (isIso_iff_bijective _).2
    ⟨injective_toOrdered φ hφ e, fun s => ⟨_, toOrdered_ofOrdered φ hφ s⟩⟩

end ComplementaryLemmas.OrderedDiagram

end
