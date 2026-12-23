import Canon.CategoryTheory.Bicategory.Quotient
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The image of a strict functor out of a strict 2-category

Let `Φ : B → D` be a strict functor from a strict 2-category to a bicategory. The 1-cells of `D` that
lift to `B` from every object over their source form a bicategory `Image Φ`, and it is a strict
2-category. If any two objects of `B` over one object of `D` are joined by a 1-cell over its identity,
`Φ` factors through `Image Φ`.

It follows that the quotient of a strict 2-category by the 1-cells of a sub-2-category with all the
objects, in which every 1-cell is invertible, is the same among strict 2-categories and among
bicategories.

## Main statements

* `AdditionalLemmas.StrictImage.strict_image`: the image is a strict 2-category.
* `AdditionalLemmas.StrictImage.isQuotientByOneCells_iff`: the two quotients agree.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace AdditionalLemmas.StrictImage

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictPseudofunctor B D)

/-- A 1-cell `f` of `D` lifts along `Φ` if from every object of `B` over its source there is a 1-cell
of `B` over `f`. -/
def Lifts {x y : D} (f : x ⟶ y) : Prop :=
  ∀ a, Φ.obj a = x → ∃ (b : B) (f' : a ⟶ b), Φ.obj b = y ∧ Φ.map f' ≍ f

/-- The objects of `D` over which there are objects of `B`. -/
structure Image where
  /-- The object of `D`. -/
  obj : D
  /-- There is an object of `B` over it. -/
  exists_obj_eq : ∃ a, Φ.obj a = obj

variable {Φ}

/-- The 1-cells of the image: the 1-cells of `D` that lift to `B`. -/
@[ext]
structure Image.Hom (x y : Image Φ) where
  /-- The 1-cell of `D`. -/
  hom : x.obj ⟶ y.obj
  /-- It lifts to `B`. -/
  lifts : Lifts Φ hom

/-- Identities lift. -/
theorem lifts_id (x : D) : Lifts Φ (𝟙 x) := by
  rintro a rfl
  exact ⟨a, 𝟙 a, rfl, heq_of_eq (Φ.map_id a)⟩

/-- Composites of 1-cells that lift do so too. -/
theorem Lifts.comp {x y z : D} {f : x ⟶ y} {g : y ⟶ z} (hf : Lifts Φ f) (hg : Lifts Φ g) :
    Lifts Φ (f ≫ g) := by
  rintro a rfl
  obtain ⟨b, f', rfl, hf'⟩ := hf a rfl
  obtain ⟨c, g', rfl, hg'⟩ := hg b rfl
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  exact ⟨c, f' ≫ g', rfl, heq_of_eq (Φ.map_comp f' g')⟩

/-- The 2-cells of the image are those of `D`. -/
instance (x y : Image Φ) : Category (Image.Hom x y) where
  Hom f g := f.hom ⟶ g.hom
  id f := 𝟙 f.hom
  comp α β := α ≫ β
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- An invertible 2-cell of `D` between 1-cells of the image is an invertible 2-cell of the image. -/
def Image.isoMk {x y : Image Φ} {f g : Image.Hom x y} (α : f.hom ≅ g.hom) : f ≅ g where
  hom := α.hom
  inv := α.inv
  hom_inv_id := α.hom_inv_id
  inv_hom_id := α.inv_hom_id

/-- The image, with the composition of `D`. -/
instance : Bicategory (Image Φ) where
  Hom := Image.Hom
  id x := ⟨𝟙 x.obj, lifts_id x.obj⟩
  comp f g := ⟨f.hom ≫ g.hom, f.lifts.comp g.lifts⟩
  homCategory := inferInstance
  whiskerLeft f _ _ η := f.hom ◁ η
  whiskerRight η g := η ▷ g.hom
  associator f g h := Image.isoMk (α_ f.hom g.hom h.hom)
  leftUnitor f := Image.isoMk (λ_ f.hom)
  rightUnitor f := Image.isoMk (ρ_ f.hom)
  whiskerLeft_id f g := Bicategory.whiskerLeft_id f.hom g.hom
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp f.hom η θ
  id_whiskerLeft η := Bicategory.id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := Bicategory.comp_whiskerLeft f.hom g.hom η
  id_whiskerRight f g := Bicategory.id_whiskerRight f.hom g.hom
  comp_whiskerRight η θ g := Bicategory.comp_whiskerRight η θ g.hom
  whiskerRight_id η := Bicategory.whiskerRight_id η
  whiskerRight_comp η g h := Bicategory.whiskerRight_comp η g.hom h.hom
  whisker_assoc f _ _ η h := Bicategory.whisker_assoc f.hom η h.hom
  whisker_exchange η θ := Bicategory.whisker_exchange η θ
  pentagon f g h i := Bicategory.pentagon f.hom g.hom h.hom i.hom
  triangle f g := Bicategory.triangle f.hom g.hom


/-- The 2-cell of the image given by an equation is the one of `D`. -/
theorem eqToHom_image {x y : Image Φ} {f g : x ⟶ y} (h : f = g) :
    (eqToHom h : f ⟶ g) = (eqToHom (congrArg Image.Hom.hom h) : f.hom ⟶ g.hom) := by
  subst h
  rfl

section Strict

variable [Strict B]

/-- The left unitors of `D` at 1-cells in the image of `Φ` are equalities. -/
theorem map_leftUnitor {a b : B} (f : a ⟶ b) :
    ∃ h : 𝟙 _ ≫ Φ.map f = Φ.map f, λ_ (Φ.map f) = eqToIso h := by
  have h : 𝟙 _ ≫ Φ.map f = Φ.map f := by
    rw [← Φ.map_id, ← Φ.map_comp, Strict.id_comp]
  refine ⟨h, Iso.ext ?_⟩
  have e := Φ.map₂_left_unitor f
  simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    Φ.mapComp_eq_eqToIso, Φ.mapId_eq_eqToIso, eqToHom_whiskerRight, eqToHom_trans_assoc] at e
  rw [(eqToHom_comp_iff _ _ _).1 e.symm, eqToHom_trans, eqToIso.hom]

/-- The right unitors of `D` at 1-cells in the image of `Φ` are equalities. -/
theorem map_rightUnitor {a b : B} (f : a ⟶ b) :
    ∃ h : Φ.map f ≫ 𝟙 _ = Φ.map f, ρ_ (Φ.map f) = eqToIso h := by
  have h : Φ.map f ≫ 𝟙 _ = Φ.map f := by
    rw [← Φ.map_id, ← Φ.map_comp, Strict.comp_id]
  refine ⟨h, Iso.ext ?_⟩
  have e := Φ.map₂_right_unitor f
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    Φ.mapComp_eq_eqToIso, Φ.mapId_eq_eqToIso, whiskerLeft_eqToHom, eqToHom_trans_assoc] at e
  rw [(eqToHom_comp_iff _ _ _).1 e.symm, eqToHom_trans, eqToIso.hom]

/-- The associators of `D` at 1-cells in the image of `Φ` are equalities. -/
theorem map_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    ∃ h : (Φ.map f ≫ Φ.map g) ≫ Φ.map k = Φ.map f ≫ Φ.map g ≫ Φ.map k,
      α_ (Φ.map f) (Φ.map g) (Φ.map k) = eqToIso h := by
  have h : (Φ.map f ≫ Φ.map g) ≫ Φ.map k = Φ.map f ≫ Φ.map g ≫ Φ.map k := by
    simp only [← Φ.map_comp, Strict.assoc]
  refine ⟨h, Iso.ext ?_⟩
  have e := Φ.map₂_associator f g k
  simp only [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    Φ.mapComp_eq_eqToIso, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc] at e
  have e' := (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 e.symm)
  rw [e', eqToHom_trans, eqToHom_trans, eqToIso.hom]

/-- The left unitors of `D` at 1-cells of the image are equalities. -/
theorem leftUnitor_hom {x y : Image Φ} (f : x ⟶ y) :
    ∃ h : 𝟙 _ ≫ f.hom = f.hom, λ_ f.hom = eqToIso h := by
  obtain ⟨x, a, rfl⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨f, hf⟩ := f
  obtain ⟨b, f', rfl, h⟩ := hf a rfl
  obtain rfl := eq_of_heq h
  exact map_leftUnitor f'

/-- The right unitors of `D` at 1-cells of the image are equalities. -/
theorem rightUnitor_hom {x y : Image Φ} (f : x ⟶ y) :
    ∃ h : f.hom ≫ 𝟙 _ = f.hom, ρ_ f.hom = eqToIso h := by
  obtain ⟨x, a, rfl⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨f, hf⟩ := f
  obtain ⟨b, f', rfl, h⟩ := hf a rfl
  obtain rfl := eq_of_heq h
  exact map_rightUnitor f'

/-- The associators of `D` at 1-cells of the image are equalities. -/
theorem associator_hom {x y z t : Image Φ} (f : x ⟶ y) (g : y ⟶ z) (k : z ⟶ t) :
    ∃ h : (f.hom ≫ g.hom) ≫ k.hom = f.hom ≫ g.hom ≫ k.hom,
      α_ f.hom g.hom k.hom = eqToIso h := by
  obtain ⟨x, a, rfl⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  obtain ⟨t, ht⟩ := t
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain ⟨k, hk⟩ := k
  obtain ⟨b, f', rfl, h⟩ := hf a rfl
  obtain rfl := eq_of_heq h
  obtain ⟨c, g', rfl, h⟩ := hg b rfl
  obtain rfl := eq_of_heq h
  obtain ⟨d, k', rfl, h⟩ := hk c rfl
  obtain rfl := eq_of_heq h
  exact map_associator f' g' k'

omit [Strict B] in
/-- An invertible 2-cell of `D` that is an equality is one in the image. -/
theorem isoMk_eq_eqToIso {x y : Image Φ} {f g : x ⟶ y} {α : f.hom ≅ g.hom} {h : f.hom = g.hom}
    (e : α = eqToIso h) : Image.isoMk α = eqToIso (Image.Hom.ext h) := by
  subst e
  obtain rfl : f = g := Image.Hom.ext h
  rfl

/-- The image of a strict 2-category is a strict 2-category. -/
instance strict_image : Strict (Image Φ) where
  id_comp f := Image.Hom.ext (leftUnitor_hom f).1
  comp_id f := Image.Hom.ext (rightUnitor_hom f).1
  assoc f g k := Image.Hom.ext (associator_hom f g k).1
  leftUnitor_eqToIso f := isoMk_eq_eqToIso (leftUnitor_hom f).2
  rightUnitor_eqToIso f := isoMk_eq_eqToIso (rightUnitor_hom f).2
  associator_eqToIso f g k := isoMk_eq_eqToIso (associator_hom f g k).2

/-- Any two objects of `B` over one object of `D` are joined by a 1-cell over its identity. -/
def JoinsFibres (Φ : StrictPseudofunctor B D) : Prop :=
  ∀ ⦃a b : B⦄ (h : Φ.obj a = Φ.obj b), ∃ w : a ⟶ b, Φ.map w = eqToHom h

/-- If `Φ` joins its fibres, the 1-cells `Φ f` lift. -/
theorem JoinsFibres.lifts_map (hΦ : JoinsFibres Φ) {a b : B} (f : a ⟶ b) :
    Lifts Φ (Φ.map f) := by
  intro c hc
  obtain ⟨w, hw⟩ := hΦ hc
  refine ⟨b, w ≫ f, rfl, ?_⟩
  rw [Φ.map_comp, hw]
  have key : ∀ {x y z : D} (h : x = y) (g : y ⟶ z), 𝟙 y ≫ g = g → eqToHom h ≫ g ≍ g := by
    rintro x _ z rfl g e
    exact heq_of_eq e
  exact key _ _ (map_leftUnitor f).1

/-- The strict functor from `B` to its image. -/
def toImage (hΦ : JoinsFibres Φ) : StrictPseudofunctor B (Image Φ) :=
  StrictPseudofunctor.mk''
    { obj := fun a => ⟨Φ.obj a, a, rfl⟩
      map := fun f => ⟨Φ.map f, hΦ.lifts_map f⟩
      map₂ := fun η => Φ.map₂ η
      map₂_id := fun f => Φ.map₂_id f
      map₂_comp := fun η θ => Φ.map₂_comp η θ
      map_id := fun a => Image.Hom.ext (Φ.map_id a)
      map_comp := fun f g => Image.Hom.ext (Φ.map_comp f g)
      map₂_whisker_left := fun f _ _ η => by
        rw [eqToHom_image, eqToHom_image]
        refine (Φ.map₂_whisker_left f η).trans ?_
        rw [Φ.mapComp_eq_eqToIso, Φ.mapComp_eq_eqToIso]
        rfl
      map₂_whisker_right := fun η g => by
        rw [eqToHom_image, eqToHom_image]
        refine (Φ.map₂_whisker_right η g).trans ?_
        rw [Φ.mapComp_eq_eqToIso, Φ.mapComp_eq_eqToIso]
        rfl }

/-- The strict functor from the image to `D`. -/
def ofImage (Φ : StrictPseudofunctor B D) : StrictPseudofunctor (Image Φ) D :=
  StrictPseudofunctor.mk'
    { obj := fun x => x.obj
      map := fun f => f.hom
      map₂ := fun η => η
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun _ _ _ _ => by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      map₂_whisker_right := fun _ _ => by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      map₂_left_unitor := fun _ => by
        simp only [eqToHom_refl, Category.id_comp]
        rfl
      map₂_right_unitor := fun _ => by
        simp only [eqToHom_refl, Category.id_comp]
        rfl
      map₂_associator := fun _ _ _ => by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl }

/-- A strict functor into the image of which the composite with the inclusion is the identity makes
`D` a strict 2-category. -/
theorem strict_of_section (G : StrictPseudofunctor D (Image Φ))
    (hG : (G.comp (ofImage Φ)).toPrelaxFunctor = (StrictPseudofunctor.id D).toPrelaxFunctor) :
    Strict D := by
  have left : ∀ P : PrelaxFunctor D D, (G.comp (ofImage Φ)).toPrelaxFunctor = P →
      ∀ {x y : D} (f : x ⟶ y), ∃ h : 𝟙 _ ≫ P.map f = P.map f, λ_ (P.map f) = eqToIso h := by
    rintro _ rfl x y f
    exact leftUnitor_hom (G.map f)
  have right : ∀ P : PrelaxFunctor D D, (G.comp (ofImage Φ)).toPrelaxFunctor = P →
      ∀ {x y : D} (f : x ⟶ y), ∃ h : P.map f ≫ 𝟙 _ = P.map f, ρ_ (P.map f) = eqToIso h := by
    rintro _ rfl x y f
    exact rightUnitor_hom (G.map f)
  have assoc : ∀ P : PrelaxFunctor D D, (G.comp (ofImage Φ)).toPrelaxFunctor = P →
      ∀ {x y z t : D} (f : x ⟶ y) (g : y ⟶ z) (k : z ⟶ t),
        ∃ h : (P.map f ≫ P.map g) ≫ P.map k = P.map f ≫ P.map g ≫ P.map k,
          α_ (P.map f) (P.map g) (P.map k) = eqToIso h := by
    rintro _ rfl x y z t f g k
    exact associator_hom (G.map f) (G.map g) (G.map k)
  exact
    { id_comp := fun f => (left _ hG f).1
      comp_id := fun f => (right _ hG f).1
      assoc := fun f g k => (assoc _ hG f g k).1
      leftUnitor_eqToIso := fun f => (left _ hG f).2
      rightUnitor_eqToIso := fun f => (right _ hG f).2
      associator_eqToIso := fun f g k => (assoc _ hG f g k).2 }

end Strict

/-- The propositions, with one 1-cell between any two and one 2-cell between any two 1-cells. -/
structure Chaotic : Type u₂ where
  /-- The proposition. -/
  holds : Prop

/-- The only 1-cell between two propositions. -/
structure Chaotic.Hom : Type v₂ where

/-- Between two such 1-cells there is one 2-cell. -/
instance : Category.{w₂} Chaotic.Hom.{v₂} where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- Any two 1-cells between propositions are isomorphic. -/
def Chaotic.iso (f g : Chaotic.Hom.{v₂}) : Iso.{w₂} f g := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- The strict 2-category of propositions with one 1-cell between any two. -/
instance chaotic : Bicategory.{w₂, v₂} Chaotic.{u₂} where
  Hom _ _ := Chaotic.Hom
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  associator _ _ _ := Chaotic.iso _ _
  leftUnitor _ := Chaotic.iso _ _
  rightUnitor _ := Chaotic.iso _ _

/-- Its unitors and associators are equalities. -/
instance : @Strict Chaotic.{u₂} chaotic.{w₂, v₂} :=
  letI := chaotic.{w₂, v₂, u₂}
  { id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    assoc := fun _ _ _ => rfl
    leftUnitor_eqToIso := fun _ => rfl
    rightUnitor_eqToIso := fun _ => rfl
    associator_eqToIso := fun _ _ _ => rfl }

section Quotient

variable [Strict B] (W : MorphismProperty B)

/-- A set of 1-cells of `B` that contains the identities, is closed under composition, and contains an
inverse of each of its elements: the 1-cells of a sub-2-category with all the objects in which every
1-cell is invertible. -/
structure IsWideGroupoid : Prop where
  /-- The identities belong to it. -/
  id_mem : ∀ a : B, W (𝟙 a)
  /-- It is closed under composition. -/
  comp_mem : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)
  /-- It contains an inverse of each of its elements. -/
  exists_inv : ∀ {a b : B} (f : a ⟶ b), W f → ∃ g : b ⟶ a, W g ∧ f ≫ g = 𝟙 a ∧ g ≫ f = 𝟙 b

variable {W}

/-- The strict functor to the propositions that sends `a` to the proposition that a 1-cell of `W`
leads from `a` to `b`. -/
def toChaotic (W : MorphismProperty B) (b : B) :
    @StrictPseudofunctor B _ Chaotic.{u₂} chaotic.{w₂, v₂} :=
  letI := chaotic.{w₂, v₂, u₂}
  StrictPseudofunctor.mk''
    { obj := fun a => ⟨∃ w : a ⟶ b, W w⟩
      map := fun _ => (⟨⟩ : Chaotic.Hom)
      map₂ := fun _ => PUnit.unit
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun _ _ _ _ => rfl
      map₂_whisker_right := fun _ _ => rfl }

/-- The functors to the propositions send `W` to identities. -/
theorem toChaotic_sendsToIdentities (hW : IsWideGroupoid W) (b : B) :
    letI := chaotic.{w₂, v₂, u₂}
    (toChaotic.{w₁, w₂, v₁, v₂, u₁, u₂} W b).SendsToIdentities₁ W := by
  intro a a' f hf
  refine ⟨?_, rfl⟩
  obtain ⟨g, hg, -, -⟩ := hW.exists_inv f hf
  exact congrArg Chaotic.mk (propext ⟨fun ⟨w, hw⟩ => ⟨g ≫ w, hW.comp_mem g w hg hw⟩,
    fun ⟨w, hw⟩ => ⟨f ≫ w, hW.comp_mem f w hf hw⟩⟩)

variable {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {q : StrictPseudofunctor B B'}

/-- A functor through which the functors to the propositions factor joins its fibres by 1-cells of
`W`. -/
theorem exists_mem_of_obj_eq (hW : IsWideGroupoid W)
    (h : ∀ b, letI := chaotic.{w₂, v₂, u₂}
      ∃ G : StrictPseudofunctor B' Chaotic.{u₂}, (q.comp G).toPrelaxFunctor =
        (toChaotic.{w₁, w₂, v₁, v₂, u₁, u₂} W b).toPrelaxFunctor)
    {a b : B} (e : q.obj a = q.obj b) : ∃ w : a ⟶ b, W w := by
  let := chaotic.{w₂, v₂, u₂}
  obtain ⟨G, hG⟩ := h b
  have key : ∀ c, (G.obj (q.obj c)).holds = ∃ w : c ⟶ b, W w := fun c =>
    congrArg (fun P : PrelaxFunctor B Chaotic.{u₂} => (P.obj c).holds) hG
  rw [← key, e, key]
  exact ⟨𝟙 b, hW.id_mem b⟩

end Quotient

section Product

universe w₃ v₃ u₃

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- A pair of equalities is an equality of pairs, for invertible 2-cells. -/
theorem eqToIso_prod {a b : C × D} {f g : a ⟶ b} (h₁ : f.1 = g.1) (h₂ : f.2 = g.2) :
    Iso.prod (eqToIso h₁) (eqToIso h₂) = (eqToIso (Prod.ext h₁ h₂) : f ≅ g) := by
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨g₁, g₂⟩ := g
  obtain rfl : f₁ = g₁ := h₁
  obtain rfl : f₂ = g₂ := h₂
  rfl

/-- The strict functor `a ↦ (F a, G a)`. -/
def pair (F : StrictPseudofunctor B C) (G : StrictPseudofunctor B D) :
    StrictPseudofunctor B (C × D) where
  obj a := (F.obj a, G.obj a)
  map f := (F.map f, G.map f)
  map₂ η := (F.map₂ η, G.map₂ η)
  map₂_id f := Prod.ext (F.map₂_id f) (G.map₂_id f)
  map₂_comp η θ := Prod.ext (F.map₂_comp η θ) (G.map₂_comp η θ)
  mapId a := Iso.prod (F.mapId a) (G.mapId a)
  mapComp f g := Iso.prod (F.mapComp f g) (G.mapComp f g)
  map₂_whisker_left f _ _ η := Prod.ext (F.map₂_whisker_left f η) (G.map₂_whisker_left f η)
  map₂_whisker_right η g := Prod.ext (F.map₂_whisker_right η g) (G.map₂_whisker_right η g)
  map₂_associator f g h := Prod.ext (F.map₂_associator f g h) (G.map₂_associator f g h)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f) (G.map₂_left_unitor f)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f) (G.map₂_right_unitor f)
  map_id a := Prod.ext (F.map_id a) (G.map_id a)
  mapId_eq_eqToIso a := by
    rw [F.mapId_eq_eqToIso, G.mapId_eq_eqToIso]
    exact eqToIso_prod (a := (F.obj a, G.obj a)) (b := (F.obj a, G.obj a))
      (f := (F.map (𝟙 a), G.map (𝟙 a))) (g := 𝟙 _) (F.map_id a) (G.map_id a)
  map_comp f g := Prod.ext (F.map_comp f g) (G.map_comp f g)
  mapComp_eq_eqToIso {a b c} f g := by
    rw [F.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso]
    exact eqToIso_prod (a := (F.obj a, G.obj a)) (b := (F.obj c, G.obj c))
      (f := (F.map (f ≫ g), G.map (f ≫ g))) (g := (F.map f ≫ F.map g, G.map f ≫ G.map g))
      (F.map_comp f g) (G.map_comp f g)

end Product

section Comparison

/-- The 1-cell of the image given by an equation of objects is the one of `D`. -/
theorem eqToHom_hom {x y : Image Φ} (h : x = y) :
    (eqToHom h : x ⟶ y).hom = eqToHom (congrArg Image.obj h) := by
  subst h
  rfl

variable [Strict B] {W : MorphismProperty B}

/-- If `Φ` sends `W` to identities, so does the functor to its image. -/
theorem toImage_sendsToIdentities (hΦ : JoinsFibres Φ) (h : Φ.SendsToIdentities₁ W) :
    (toImage hΦ).SendsToIdentities₁ W := by
  intro a b f hf
  obtain ⟨e, hf'⟩ := h f hf
  have e' : (toImage hΦ).obj a = (toImage hΦ).obj b := by
    change (⟨Φ.obj a, a, rfl⟩ : Image Φ) = ⟨Φ.obj b, b, rfl⟩
    congr 1
  exact ⟨e', Image.Hom.ext (hf'.trans (eqToHom_hom e').symm)⟩

omit [Strict B] in
/-- If `F` and `F'` send `W` to identities, so does `a ↦ (F a, F' a)`. -/
theorem pair_sendsToIdentities {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F : StrictPseudofunctor B C} {F' : StrictPseudofunctor B D} (h : F.SendsToIdentities₁ W)
    (h' : F'.SendsToIdentities₁ W) : (pair F F').SendsToIdentities₁ W := by
  intro a b f hf
  obtain ⟨e, hf₁⟩ := h f hf
  obtain ⟨e', hf₂⟩ := h' f hf
  have key : ∀ {x y : C × D} (e : x.1 = y.1) (e' : x.2 = y.2),
      ((eqToHom e, eqToHom e') : x ⟶ y) = eqToHom (Prod.ext e e') := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ e e'
    obtain rfl : x = y := e
    obtain rfl : x' = y' := e'
    rfl
  exact ⟨Prod.ext e e', (Prod.ext hf₁ hf₂).trans
    (key (x := (F.obj a, F'.obj a)) (y := (F.obj b, F'.obj b)) e e')⟩

variable {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {q : StrictPseudofunctor B B'}

/-- For the 1-cells `W` of a sub-2-category of `B` with all the objects and with every 1-cell
invertible, the quotient among strict 2-categories is the quotient among bicategories. -/
theorem isQuotientByOneCells_iff (hW : IsWideGroupoid W) :
    q.IsQuotientByOneCells W ↔
      q.IsUniversal fun C (_ : Bicategory C) F => F.SendsToIdentities₁ W := by
  constructor
  · intro hq
    refine ⟨hq.prop.2, fun C _ F hF => ?_, hq.lift_unique⟩
    have hqF := pair_sendsToIdentities hq.prop.2 hF
    have hΦ : JoinsFibres (pair q F) := by
      intro a b h
      obtain ⟨w, hw⟩ := exists_mem_of_obj_eq hW (fun b => by
        let := chaotic.{w₂, v₂, u₂}
        exact hq.exists_lift _ _ ⟨inferInstance, toChaotic_sendsToIdentities hW b⟩)
        (congrArg Prod.fst h)
      exact ⟨w, (hqF w hw).2⟩
    obtain ⟨G, hG⟩ := hq.exists_lift _ (toImage hΦ)
      ⟨inferInstance, toImage_sendsToIdentities hΦ hqF⟩
    refine ⟨(G.comp (ofImage (pair q F))).comp (Bicategory.Prod.snd B' C), ?_⟩
    exact congrArg (fun P : PrelaxFunctor B (Image (pair q F)) =>
      (P.comp (ofImage (pair q F)).toPrelaxFunctor).comp
        (Bicategory.Prod.snd B' C).toPrelaxFunctor) hG
  · intro hq
    have hΦ : JoinsFibres q := by
      intro a b h
      obtain ⟨w, hw⟩ := exists_mem_of_obj_eq hW (fun b => by
        let := chaotic.{w₂, v₂, u₂}
        exact hq.exists_lift _ _ (toChaotic_sendsToIdentities hW b)) h
      exact ⟨w, (hq.prop w hw).2⟩
    obtain ⟨G, hG⟩ := hq.exists_lift _ (toImage hΦ) (toImage_sendsToIdentities hΦ hq.prop)
    have := strict_of_section G (hq.lift_unique _ _ _ (congrArg (fun P : PrelaxFunctor B (Image q) =>
      P.comp (ofImage q).toPrelaxFunctor) hG))
    exact ⟨⟨this, hq.prop⟩, fun C _ F hF => hq.exists_lift C F hF.2, hq.lift_unique⟩

end Comparison

end AdditionalLemmas.StrictImage
