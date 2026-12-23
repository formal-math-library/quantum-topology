import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Basic
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Strings
import Canon.Lemmas.Links3.Proofs.TensorMorita.CollageBicategory

/-!
# Points of a collage and their spines

The spine of a point of a collage on `{0, …, r}` consists of its cells at the pairs of consecutive
indices.  Every family of such cells is the spine of a point, whose other cells are their
composites, and a point is the point with its spine, up to an isomorphism that is natural.  So the
category of points is equivalent to that of the families of cells at the pairs of consecutive
indices.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.spine`: the spine of a point.
* `ComparisonTheorems.TCPresentation.ofSpine`: the point with a given spine, with
  `ComparisonTheorems.TCPresentation.ofSpine_comp_spine`.
* `ComparisonTheorems.TCPresentation.Spine.composeIso`: the composites of the cells of a spine are the
  cells of the point.
* `ComparisonTheorems.TCPresentation.spineEquivalence`: points are determined by their spines.
-/

universe w v u

open CategoryTheory Bicategory FreeBicategory Canon

noncomputable section

namespace ComparisonTheorems.TCPresentation

section Compare

variable {E : Type u} [Bicategory.{w, v} E] {A B C D : E}

/-- Composing three 1-cells and replacing them by others, in one order and in the other. -/
theorem associator_compare {f f' : A ⟶ B} {g g' : B ⟶ C} {h h' : C ⟶ D} (φ : f ⟶ f') (ψ : g ⟶ g')
    (χ : h ⟶ h') {p : A ⟶ C} {q : B ⟶ D} {s : A ⟶ D} {m : f' ≫ g' ⟶ p} {n : p ≫ h' ⟶ s}
    {m' : g' ≫ h' ⟶ q} {n' : f' ≫ q ⟶ s} (H : m ▷ h' ≫ n = (α_ f' g' h').hom ≫ f' ◁ m' ≫ n') :
    (α_ f g h).hom ≫ φ ▷ (g ≫ h) ≫ f' ◁ (ψ ▷ h ≫ g' ◁ χ ≫ m') ≫ n' =
      (φ ▷ g ≫ f' ◁ ψ ≫ m) ▷ h ≫ p ◁ χ ≫ n := by
  simp only [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc m χ, H]
  simp

/-- Replacing a 1-cell by another and composing with a unit. -/
theorem rightUnitor_compare {f f' : A ⟶ B} (φ : f ⟶ f') {u : B ⟶ B} {ε : 𝟙 B ⟶ u} {m : f' ≫ u ⟶ f'}
    (H : f' ◁ ε ≫ m = (ρ_ f').hom) : (ρ_ f).hom ≫ φ = φ ▷ 𝟙 B ≫ f' ◁ ε ≫ m := by
  rw [H, rightUnitor_naturality]

/-- Replacing a 1-cell by another and composing it with a unit. -/
theorem leftUnitor_compare {f f' : A ⟶ B} (φ : f ⟶ f') {u : A ⟶ A} {ε : 𝟙 A ⟶ u} {m : u ≫ f' ⟶ f'}
    (H : ε ▷ f' ≫ m = (λ_ f').hom) : (λ_ f).hom ≫ φ = ε ▷ f ≫ u ◁ φ ≫ m := by
  rw [← whisker_exchange_assoc, H, leftUnitor_naturality]

/-- Composing squares of 2-cells horizontally. -/
theorem hcomp_compare {f f' l l' : A ⟶ B} {g g' k k' : B ⟶ C} {p p' : A ⟶ C} {φ : f ⟶ f'}
    {κ' : f' ⟶ l'} {κ : f ⟶ l} {φ' : l ⟶ l'} {ψ : g ⟶ g'} {μ' : g' ⟶ k'} {μ : g ⟶ k} {ψ' : k ⟶ k'}
    (e : φ ≫ κ' = κ ≫ φ') (e' : ψ ≫ μ' = μ ≫ ψ') {m : l ≫ k ⟶ p} {m' : l' ≫ k' ⟶ p'} {ω : p ⟶ p'}
    (H : m ≫ ω = (φ' ▷ k ≫ l' ◁ ψ') ≫ m') :
    (φ ▷ g ≫ f' ◁ ψ) ≫ κ' ▷ g' ≫ l' ◁ μ' ≫ m' = (κ ▷ g ≫ l ◁ μ ≫ m) ≫ ω := by
  have h := hcomp_square e e'
  simp only [Category.assoc] at h H ⊢
  rw [H, reassoc_of% h]

end Compare

variable {k : Type w} [Field k] {r : ℕ} (B : Collage k (Fin (r + 1)))

/-- The families of cells of a collage at the pairs of consecutive indices. -/
abbrev Spine : Type w :=
  ∀ t : Fin r, B.Cell t.castSucc t.succ Fin.castSucc_lt_succ.le

/-- The spine of a point: its cells at the pairs of consecutive indices. -/
abbrev spine : CollagePoint B ⥤ Spine B :=
  Functor.pi' fun t => cellFunctor B t.castSucc t.succ Fin.castSucc_lt_succ.le

namespace Spine

/-- The index `i` as an object of the bicategory of a collage. -/
abbrev index (i : Fin (r + 1)) : Published3.Links.CollagePoint B :=
  ⟨i⟩

variable {B} in
/-- A family of cells as a string in the bicategory of the collage. -/
abbrev string (s : Spine B) : Str (index B) :=
  fun t => (⟨Fin.castSucc_lt_succ.le, s t⟩ : Published3.Links.CollagePoint.Hom _ _)

/-- The string of a family of cells is functorial. -/
@[simps]
def stringFunctor : Spine B ⥤ Str (index B) where
  obj := string
  map f := f

/-- The cells of 1-cells of the bicategory of a collage. -/
@[simps]
def toCell (i j : Fin (r + 1)) (h : i ≤ j) : (index B i ⟶ index B j) ⥤ B.Cell i j h where
  obj X := Published3.Links.CollagePoint.Hom.cell X
  map f := f

/-- The index `i` as an object of the free bicategory on the arrows of a string. -/
abbrev node (i : Fin (r + 1)) : FreeBicategory (Chain r) :=
  i

/-- The formal composite of the arrows from an index to a later one. -/
abbrev interval {i j : Fin (r + 1)} (h : i ≤ j) : node i ⟶ node j :=
  Chain.word h

/-- The composite of the composites over two intervals is the one over their union. -/
abbrev joinIso {i j l : Fin (r + 1)} (h : i ≤ j) (h' : j ≤ l) :
    interval h ≫ interval h' ≅ interval (h.trans h') :=
  Chain.isoOfHom _ _

/-- The composite over an interval without arrows is the identity. -/
abbrev emptyIso (i : Fin (r + 1)) : 𝟙 (node i) ≅ interval le_rfl :=
  Chain.isoOfHom _ _

/-- The first index of a formal composite is at most the second. -/
theorem node_le : ∀ {i j : Chain r} (_ : FreeBicategory.Hom i j), (show Fin (r + 1) from i) ≤ j
  | _, _, .of ⟨_, rfl, rfl⟩ => Fin.castSucc_lt_succ.le
  | _, _, .id _ => le_refl _
  | _, _, .comp v v' => (node_le v).trans (node_le v')

variable {B}

/-- An isomorphism of 1-cells of the bicategory of a collage is one of cells. -/
def cellIso {i j : Published3.Links.CollagePoint B} {X Y : i ⟶ j} (φ : X ≅ Y) :
    Published3.Links.CollagePoint.Hom.cell X ≅ Published3.Links.CollagePoint.Hom.cell Y where
  hom := φ.hom
  inv := φ.inv
  hom_inv_id := φ.hom_inv_id
  inv_hom_id := φ.inv_hom_id

/-- The extension of a family of cells to formal composites. -/
abbrev extend (s : Spine B) : FreeBicategory (Chain r) ⥤ᵖ Published3.Links.CollagePoint B :=
  FreeBicategory.lift (string s).toPrefunctor

/-- The point with a given spine: its cells are the composites of those of the spine. -/
def point (s : Spine B) : CollagePoint B where
  cell _ _ h := Published3.Links.CollagePoint.Hom.cell ((extend s).map (interval h))
  compIso h h' := cellIso ((extend s).map₂Iso (joinIso h h'))
  unitIso i := cellIso ((extend s).map₂Iso (emptyIso i))
  compIso_assoc h h' h'' := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      ((joinIso h h').hom ▷ interval h'' ≫ (joinIso (h.trans h') h'').hom)
      ((α_ _ _ _).hom ≫ interval h ◁ (joinIso h' h'').hom ≫ (joinIso h (h'.trans h'')).hom))
    exact (congrArg (· ≫ _) (lift_whiskerRight _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans (e.trans (((extend s).map₂_comp _ _).trans
        (congrArg (_ ≫ ·) (((extend s).map₂_comp _ _).trans
          (congrArg (· ≫ _) (lift_whiskerLeft _ _ _)))))))
  compIso_lu {i _} h := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      ((emptyIso i).hom ▷ interval h ≫ (joinIso le_rfl h).hom) (λ_ _).hom)
    exact (congrArg (· ≫ _) (lift_whiskerRight _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans e)
  compIso_ru {_ j} h := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      (interval h ◁ (emptyIso j).hom ≫ (joinIso h le_rfl).hom) (ρ_ _).hom)
    exact (congrArg (· ≫ _) (lift_whiskerLeft _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans e)

end Spine

open Spine

/-- The points with given spines. -/
def ofSpine : Spine B ⥤ CollagePoint B where
  obj := point
  map f :=
    { app _ _ h := Str.mapHom ((stringFunctor B).map f) (interval h)
      comp_comm h h' := Str.map₂_mapHom ((stringFunctor B).map f) (joinIso h h').hom
      unit_comm i := (Str.map₂_mapHom ((stringFunctor B).map f) (emptyIso i).hom).trans
        (Category.id_comp _) }
  map_id _ := point_hom_ext fun _ _ _ => Str.mapHom_id _ _
  map_comp f g := point_hom_ext fun _ _ h =>
    Str.mapHom_comp ((stringFunctor B).map f) ((stringFunctor B).map g) (interval h)

/-- The spine of the point with a given spine is this spine. -/
theorem ofSpine_comp_spine : ofSpine B ⋙ spine B = 𝟭 (Spine B) :=
  Functor.pi_ext _ _ fun t => congrArg (fun v => stringFunctor B ⋙ Str.compose (index B) v ⋙
    toCell B t.castSucc t.succ Fin.castSucc_lt_succ.le) (Chain.word_step t)

variable {B}

/-- Every family of cells at the pairs of consecutive indices is the spine of a point. -/
theorem exists_spine_eq (s : Spine B) : ∃ e, (spine B).obj e = s :=
  ⟨(ofSpine B).obj s, Functor.congr_obj (ofSpine_comp_spine B) s⟩

namespace Spine

section

variable (e : CollagePoint B)

/-- The cell of a point at a pair of indices as a 1-cell of the bicategory of the collage. -/
abbrev arrow {i j : Fin (r + 1)} (h : i ≤ j) : index B i ⟶ index B j :=
  (⟨h, e.cell i j h⟩ : Published3.Links.CollagePoint.Hom _ _)

/-- The composites of the cells of a point. -/
def arrowComp {i j l : Fin (r + 1)} (h : i ≤ j) (h' : j ≤ l) :
    arrow e h ≫ arrow e h' ≅ arrow e (h.trans h') where
  hom := (e.compIso h h').hom
  inv := (e.compIso h h').inv
  hom_inv_id := (e.compIso h h').hom_inv_id
  inv_hom_id := (e.compIso h h').inv_hom_id

/-- The cells of a point over an index are the units. -/
def arrowUnit (i : Fin (r + 1)) : 𝟙 (index B i) ≅ arrow e (le_refl i) where
  hom := (e.unitIso i).hom
  inv := (e.unitIso i).inv
  hom_inv_id := (e.unitIso i).hom_inv_id
  inv_hom_id := (e.unitIso i).inv_hom_id

/-- The composites of three cells of a point are associative. -/
theorem arrowComp_assoc {i j l p : Fin (r + 1)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) :
    (arrowComp e h h').hom ▷ arrow e h'' ≫ (arrowComp e (h.trans h') h'').hom =
      (α_ _ _ _).hom ≫ arrow e h ◁ (arrowComp e h' h'').hom ≫
        (arrowComp e h (h'.trans h'')).hom :=
  e.compIso_assoc h h' h''

/-- The units are left units for the composites of the cells of a point. -/
theorem arrowComp_lu {i j : Fin (r + 1)} (h : i ≤ j) :
    (arrowUnit e i).hom ▷ arrow e h ≫ (arrowComp e le_rfl h).hom = (λ_ (arrow e h)).hom :=
  e.compIso_lu h

/-- The units are right units for the composites of the cells of a point. -/
theorem arrowComp_ru {i j : Fin (r + 1)} (h : i ≤ j) :
    arrow e h ◁ (arrowUnit e j).hom ≫ (arrowComp e h le_rfl).hom = (ρ_ (arrow e h)).hom :=
  e.compIso_ru h

/-- The composites of the cells of the spine of a point are the cells of the point. -/
def composeIso : ∀ {i j : Chain r} (v : FreeBicategory.Hom i j),
    liftHom (string ((spine B).obj e)).toPrefunctor v ≅ arrow e (node_le v)
  | _, _, .of ⟨_, rfl, rfl⟩ => Iso.refl _
  | _, _, .id i => arrowUnit e i
  | _, _, .comp v v' => whiskerRightIso (composeIso v) _ ≪≫ whiskerLeftIso _ (composeIso v') ≪≫
      arrowComp e (node_le v) (node_le v')

/-- The identification of composites with cells, for a composite of two formal composites. -/
theorem composeIso_mul {i j l : FreeBicategory (Chain r)} (v : i ⟶ j) (v' : j ⟶ l) :
    (composeIso e (v ≫ v')).hom = (composeIso e v).hom ▷ _ ≫
      arrow e (node_le v) ◁ (composeIso e v').hom ≫ (arrowComp e (node_le v) (node_le v')).hom :=
  rfl

/-- The identification of the composites with the cells of a point is natural in the formal
composite. -/
theorem map₂_composeIso {i j : FreeBicategory (Chain r)} {v v' : i ⟶ j} (η : v ⟶ v') :
    (extend ((spine B).obj e)).map₂ η ≫ (composeIso e v').hom = (composeIso e v).hom := by
  rcases η with ⟨η'⟩
  clear η
  change liftHom₂ (string ((spine B).obj e)).toPrefunctor η' ≫ (composeIso e _).hom =
    (composeIso e _).hom
  induction η' with
  | id => exact Category.id_comp _
  | vcomp η θ h h' => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans h)
  | @whisker_left a b c v g g' η h =>
    change liftHom _ v ◁ liftHom₂ _ η ≫ (composeIso e (v ≫ g')).hom = (composeIso e (v ≫ g)).hom
    rw [composeIso_mul, composeIso_mul, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, h]
  | @whisker_right a b c g g' v η h =>
    change liftHom₂ _ η ▷ liftHom _ v ≫ (composeIso e (g' ≫ v)).hom = (composeIso e (g ≫ v)).hom
    rw [composeIso_mul, composeIso_mul, ← comp_whiskerRight_assoc, h]
  | associator f g h => exact associator_compare _ _ _ (arrowComp_assoc e _ _ _)
  | associator_inv f g h =>
    exact (Iso.inv_comp_eq _).2 (associator_compare _ _ _ (arrowComp_assoc e _ _ _)).symm
  | right_unitor f => exact rightUnitor_compare _ (arrowComp_ru e _)
  | right_unitor_inv f =>
    exact (Iso.inv_comp_eq _).2 (rightUnitor_compare _ (arrowComp_ru e _)).symm
  | left_unitor f => exact leftUnitor_compare _ (arrowComp_lu e _)
  | left_unitor_inv f => exact (Iso.inv_comp_eq _).2 (leftUnitor_compare _ (arrowComp_lu e _)).symm

end

/-- A morphism of points as 2-cells between its cells. -/
abbrev arrowHom {e e' : CollagePoint B} (φ : e ⟶ e') {i j : Fin (r + 1)} (h : i ≤ j) :
    arrow e h ⟶ arrow e' h :=
  φ.app i j h

/-- The identification of the composites with the cells of a point is natural in the point. -/
theorem mapHom_composeIso {e e' : CollagePoint B} (φ : e ⟶ e') {i j : Chain r}
    (v : FreeBicategory.Hom i j) :
    Str.mapHom ((stringFunctor B).map ((spine B).map φ)) v ≫ (composeIso e' v).hom =
      (composeIso e v).hom ≫ arrowHom φ (node_le v) := by
  induction v with
  | of a =>
    obtain ⟨t, rfl, rfl⟩ := a
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | id i => exact (Category.id_comp _).trans (φ.unit_comm i).symm
  | comp v v' h h' => exact hcomp_compare h h' (φ.comp_comm (node_le v) (node_le v'))

end Spine

variable (B)

/-- A point is the point with its spine, naturally. -/
def spineIso : spine B ⋙ ofSpine B ≅ 𝟭 (CollagePoint B) :=
  NatIso.ofComponents
    (fun e => pointIso (fun _ _ h => cellIso (composeIso e (interval h)))
      (fun h h' => (map₂_composeIso e (joinIso h h').hom).trans (Category.assoc _ _ _).symm)
      (fun i => map₂_composeIso e (emptyIso i).hom))
    fun φ => point_hom_ext fun _ _ h => mapHom_composeIso φ (interval h)

/-- The points of a collage are determined by their spines. -/
def spineEquivalence : CollagePoint B ≌ Spine B :=
  .mk (spine B) (ofSpine B) (spineIso B).symm (eqToIso (ofSpine_comp_spine B))

instance : (spine B).IsEquivalence :=
  inferInstanceAs (spineEquivalence B).functor.IsEquivalence

end ComparisonTheorems.TCPresentation
