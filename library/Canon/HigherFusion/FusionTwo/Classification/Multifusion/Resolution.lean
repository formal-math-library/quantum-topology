import Canon.HigherFusion.FusionTwo.Classification.Action
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# The standard resolution of a linear Gray category

Strict functors of Gray categories are too few: a weak functor respects tensor products and
composites of 1-morphisms only up to coherent equivalence.  The remedy is a resolution that is free
on objects and on 1-morphisms.  Its objects are words in the objects of the given Gray category `D`,
its 1-morphisms are composites of elementary ones, each given by a 1-morphism of `D` between the
tensor products of two words, and its 2-morphisms are those of `D`.

## Main definitions

* `HigherFusion.LinearGrayCat.equivalences`: the strict functors that are equivalences.
* `HigherFusion.LinearGrayCat.resolution D`: the standard resolution.
* `HigherFusion.LinearGrayCat.counit D`: the equivalence from the resolution to `D`.

## See more

* R. Garner, *Homomorphisms of higher categories*, Adv. Math. 224 (2010).
-/

universe w u

open CategoryTheory Bicategory Quiver

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι)

/-- The set `ι` of objects of `D`, as the objects of a category. -/
def Ob (_ : LinearGrayCat.{w, u} k ι) : Type := ι

/-- The category of the objects of the 2-categories of morphisms, with the tensor product as
composition. -/
instance : Category.{u} D.Ob where
  Hom i j := D.hom i j
  id := D.unit
  comp := D.tensor
  id_comp := D.unit_tensor
  comp_id := D.tensor_unit
  assoc := D.tensor_assoc

/-- A word: an object with a string of objects of which it is the tensor product. -/
def Word (i j : ι) : Type u :=
  Σ a : D.hom i j, {p : Path (V := D.Ob) i j // composePath p = a}

namespace Word

variable {D} {i j l m : ι}

/-- The letters of a word. -/
abbrev letters (x : D.Word i j) : Path (V := D.Ob) i j := x.2.1

/-- Words are equal when their letters are. -/
theorem ext {x y : D.Word i j} (h : x.letters = y.letters) : x = y := by
  obtain ⟨_, p, rfl⟩ := x
  obtain ⟨_, q, rfl⟩ := y
  obtain rfl : p = q := h
  rfl

/-- The empty word. -/
def nil (i : ι) : D.Word i i := ⟨D.unit i, .nil, rfl⟩

/-- The concatenation of words, with the tensor product as value. -/
def append (x : D.Word i j) (y : D.Word j l) : D.Word i l :=
  ⟨D.tensor x.1 y.1, x.letters.comp y.letters,
    (composePath_comp _ _).trans (congrArg₂ D.tensor x.2.2 y.2.2)⟩

theorem nil_append (x : D.Word i j) : (nil i).append x = x := ext (Path.nil_comp _)

theorem append_nil (x : D.Word i j) : x.append (nil j) = x := ext rfl

theorem nil_append_nil (x : D.Word i j) : (nil i).append (x.append (nil j)) = x :=
  (nil_append _).trans (append_nil x)

theorem append_assoc (x : D.Word i j) (y : D.Word j l) (z : D.Word l m) :
    (x.append y).append z = x.append (y.append z) := ext (Path.comp_assoc _ _ _)

end Word

/-- An elementary 1-morphism between words: words on the left and on the right, and a 1-morphism
between the values of two words in the middle. -/
def Step (i m : ι) : Type u :=
  Σ (j l : ι) (_ : D.Word i j) (_ : D.Word l m) (x y : D.Word j l), x.1 ⟶ y.1

namespace Step

variable {D} {i j l m : ι}

/-- The source of an elementary 1-morphism. -/
def dom : D.Step i m → D.Word i m
  | ⟨_, _, v, w, x, _, _⟩ => v.append (x.append w)

/-- The target of an elementary 1-morphism. -/
def cod : D.Step i m → D.Word i m
  | ⟨_, _, v, w, _, y, _⟩ => v.append (y.append w)

/-- The value of an elementary 1-morphism: the tensor product with the words on both sides. -/
def val : (s : D.Step i m) → (s.dom.1 ⟶ s.cod.1)
  | ⟨_, _, v, w, _, _, f⟩ => ((D.left v.1).map _ _).obj (((D.right w.1).map _ _).obj f)

/-- An elementary 1-morphism with a word in front. -/
def lwhisker (u : D.Word l i) : D.Step i m → D.Step l m
  | ⟨_, _, v, w, f⟩ => ⟨_, _, u.append v, w, f⟩

/-- An elementary 1-morphism with a word behind. -/
def rwhisker (u : D.Word m l) : D.Step i m → D.Step i l
  | ⟨_, _, v, w, f⟩ => ⟨_, _, v, w.append u, f⟩

variable (L : List (D.Step i m))

theorem map_lwhisker_nil : L.map (lwhisker (.nil i)) = L :=
  (List.map_congr_left fun ⟨_, _, v, w, f⟩ _ =>
    congrArg (fun v => (⟨_, _, v, w, f⟩ : D.Step i m)) v.nil_append).trans L.map_id

theorem map_rwhisker_nil : L.map (rwhisker (.nil m)) = L :=
  (List.map_congr_left fun ⟨_, _, v, w, f⟩ _ =>
    congrArg (fun w => (⟨_, _, v, w, f⟩ : D.Step i m)) w.append_nil).trans L.map_id

theorem map_lwhisker_lwhisker (u : D.Word j l) (u' : D.Word l i) :
    (L.map (lwhisker u')).map (lwhisker u) = L.map (lwhisker (u.append u')) :=
  List.map_map.trans (List.map_congr_left fun ⟨_, _, v, w, f⟩ _ =>
    congrArg (fun v => (⟨_, _, v, w, f⟩ : D.Step j m)) (u.append_assoc u' v).symm)

theorem map_rwhisker_rwhisker (u : D.Word m l) (u' : D.Word l j) :
    (L.map (rwhisker u)).map (rwhisker u') = L.map (rwhisker (u.append u')) :=
  List.map_map.trans (List.map_congr_left fun ⟨_, _, v, w, f⟩ _ =>
    congrArg (fun w => (⟨_, _, v, w, f⟩ : D.Step i j)) (w.append_assoc u u'))

theorem map_lwhisker_rwhisker (u : D.Word j i) (u' : D.Word m l) :
    (L.map (rwhisker u')).map (lwhisker u) = (L.map (lwhisker u)).map (rwhisker u') :=
  List.map_map.trans ((List.map_congr_left fun ⟨_, _, _, _, _⟩ _ => rfl).trans List.map_map.symm)

end Step

namespace Word

variable {D} {i j l m : ι}

/-- A 1-morphism from the value of `x` to that of `y` is the composite of a list of elementary
1-morphisms that runs from `x` to `y`. -/
def IsComposite : List (D.Step i m) → ∀ x y : D.Word i m, (x.1 ⟶ y.1) → Prop
  | [], x, y, f => ∃ h : x = y, f = eqToHom (congrArg Sigma.fst h)
  | s :: L, x, y, f => ∃ (h : x = s.dom) (g : s.cod.1 ⟶ y.1),
      IsComposite L s.cod y g ∧ f = eqToHom (congrArg Sigma.fst h) ≫ s.val ≫ g

theorem IsComposite.comp {L M : List (D.Step i m)} {x y z : D.Word i m} {f : x.1 ⟶ y.1}
    {g : y.1 ⟶ z.1} (hf : IsComposite L x y f) (hg : IsComposite M y z g) :
    IsComposite (L ++ M) x z (f ≫ g) := by
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    rwa [eqToHom_refl, Category.id_comp]
  | cons s L ih =>
    obtain ⟨rfl, f, hf, rfl⟩ := hf
    exact ⟨rfl, f ≫ g, ih hf, by simp⟩

/-- A list of elementary 1-morphisms has one composite. -/
theorem IsComposite.unique {L : List (D.Step i m)} {x y : D.Word i m} {f g : x.1 ⟶ y.1}
    (hf : IsComposite L x y f) (hg : IsComposite L x y g) : f = g := by
  induction L generalizing x with
  | nil =>
    obtain ⟨h, rfl⟩ := hf
    exact hg.2.symm
  | cons s L ih =>
    obtain ⟨rfl, f, hf, rfl⟩ := hf
    obtain ⟨-, g, hg, rfl⟩ := hg
    rw [ih hf hg]

/-- A 1-morphism between words: a 1-morphism between their values with a list of elementary
1-morphisms of which it is the composite. -/
def Hom (x y : D.Word i m) : Type u :=
  Σ f : x.1 ⟶ y.1, {L : List (D.Step i m) // IsComposite L x y f}

namespace Hom

variable {x y z t : D.Word i m}

/-- 1-morphisms between words are equal when their elementary 1-morphisms are. -/
theorem ext {f g : Hom x y} (h : f.2.1 = g.2.1) : f = g := by
  obtain ⟨f, L, hf⟩ := f
  obtain ⟨g, M, hg⟩ := g
  obtain rfl : L = M := h
  obtain rfl := hf.unique hg
  rfl

instance category (x y : D.Word i m) : Category.{u} (Hom x y) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ

/-- An invertible 2-morphism between the values, as one of 1-morphisms between words. -/
def isoMk {f g : Hom x y} (e : f.1 ≅ g.1) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The identity of a word. -/
def id (x : D.Word i m) : Hom x x := ⟨𝟙 x.1, [], rfl, rfl⟩

/-- The composite of two 1-morphisms between words. -/
def comp (f : Hom x y) (g : Hom y z) : Hom x z := ⟨f.1 ≫ g.1, f.2.1 ++ g.2.1, f.2.2.comp g.2.2⟩

end Hom

/-- The words from `i` to `m` form a 2-category, whose 2-morphisms are those between the values. -/
instance bicategory : Bicategory (D.Word i m) where
  Hom := Hom
  homCategory := Hom.category
  id := Hom.id
  comp := Hom.comp
  whiskerLeft f _ _ θ := whiskerLeft f.1 θ
  whiskerRight θ h := whiskerRight θ h.1
  associator f g h := Hom.isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := Hom.isoMk (λ_ f.1)
  rightUnitor f := Hom.isoMk (ρ_ f.1)
  whiskerLeft_id f g := whiskerLeft_id f.1 g.1
  whiskerLeft_comp f _ _ _ η θ := whiskerLeft_comp f.1 η θ
  id_whiskerLeft _ := id_whiskerLeft _
  comp_whiskerLeft f g _ _ η := comp_whiskerLeft f.1 g.1 η
  id_whiskerRight f g := id_whiskerRight f.1 g.1
  comp_whiskerRight η θ g := comp_whiskerRight η θ g.1
  whiskerRight_id _ := whiskerRight_id _
  whiskerRight_comp η g h := whiskerRight_comp η g.1 h.1
  whisker_assoc f _ _ η h := whisker_assoc f.1 η h.1
  whisker_exchange η θ := whisker_exchange (B := D.hom i m) η θ
  pentagon f g h l := pentagon f.1 g.1 h.1 l.1
  triangle f g := triangle f.1 g.1

/-- An equality of 1-morphisms, as an invertible 2-morphism of values. -/
theorem isoMk_eqToIso {x y : D.Word i m} {f g : x ⟶ y} (h : f = g) :
    Hom.isoMk (eqToIso (congrArg Sigma.fst h)) = eqToIso h := by
  subst h; rfl

instance strict : Bicategory.Strict (D.Word i m) where
  id_comp _ := Hom.ext (List.nil_append _)
  comp_id _ := Hom.ext (List.append_nil _)
  assoc _ _ _ := Hom.ext (List.append_assoc _ _ _)
  leftUnitor_eqToIso _ :=
    (congrArg Hom.isoMk (Bicategory.Strict.leftUnitor_eqToIso _)).trans (isoMk_eqToIso _)
  rightUnitor_eqToIso _ :=
    (congrArg Hom.isoMk (Bicategory.Strict.rightUnitor_eqToIso _)).trans (isoMk_eqToIso _)
  associator_eqToIso _ _ _ :=
    (congrArg Hom.isoMk (Bicategory.Strict.associator_eqToIso _ _ _)).trans (isoMk_eqToIso _)

instance preadditive (x y : D.Word i m) : Preadditive (x ⟶ y) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.1 ⟶ g.1))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add _ _ _ _ _ _

instance linear (x y : D.Word i m) : Linear k (x ⟶ y) where
  homModule f g := inferInstanceAs (Module k (f.1 ⟶ g.1))
  smul_comp _ _ _ _ _ _ := Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := Linear.comp_smul _ _ _ _ _ _

variable (D i m) in
/-- The linear 2-category of words from `i` to `m`. -/
abbrev twoCat : LinearTwoCat.{w, u} k where
  Obj := D.Word i m
  locallyLinear :=
    { homFinite := fun x y => ⟨fun f g =>
        (LocallyLinear.homFinite (k := k) (B := D.hom i m) x.1 y.1).finiteDimensional_hom f.1 g.1⟩
      whiskerLeft_add := fun f _ _ η θ =>
        LocallyLinear.whiskerLeft_add (k := k) (B := D.hom i m) f.1 η θ
      whiskerLeft_smul := fun f _ _ r η =>
        LocallyLinear.whiskerLeft_smul (k := k) (B := D.hom i m) f.1 r η
      add_whiskerRight := fun η θ h =>
        LocallyLinear.add_whiskerRight (k := k) (B := D.hom i m) η θ h.1
      smul_whiskerRight := fun r η h =>
        LocallyLinear.smul_whiskerRight (k := k) (B := D.hom i m) r η h.1 }

theorem IsComposite.of_eq {L : List (D.Step i m)} {x x' y : D.Word i m} {f : x'.1 ⟶ y.1}
    (h : x = x') (hf : IsComposite L x' y f) :
    IsComposite L x y (eqToHom (congrArg Sigma.fst h) ≫ f) := by
  subst h; rwa [eqToHom_refl, Category.id_comp]

open LinearTwoCat (heq_obj map_obj_heq)

/-- A 1-morphism between the values of two words is the composite of one elementary 1-morphism. -/
theorem isComposite_singleton {x y : D.Word i j} (f : x.1 ⟶ y.1) :
    IsComposite [⟨i, j, nil i, nil j, x, y, f⟩] x y f :=
  ⟨(nil_append_nil x).symm, _, ⟨nil_append_nil y, rfl⟩, (conj_eqToHom_iff_heq f _
    (congrArg Sigma.fst (nil_append_nil x)).symm (congrArg Sigma.fst (nil_append_nil y)).symm).2
      ((heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) _).trans
        (heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) f)).symm⟩

/-- Tensoring with a word on the left carries composites to composites. -/
theorem IsComposite.left (w : D.Word i j) {L : List (D.Step j m)} {x y : D.Word j m}
    {f : x.1 ⟶ y.1} (hf : IsComposite L x y f) :
    IsComposite (L.map (Step.lwhisker w)) (w.append x) (w.append y)
      (((D.left w.1).map _ _).obj f) := by
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, (D.left w.1).map_id _⟩
  | cons s L ih =>
    obtain ⟨rfl, g, hg, rfl⟩ := hf
    obtain ⟨_, _, v, u, a, b, p⟩ := s
    refine ⟨(append_assoc _ _ _).symm, _, (ih hg).of_eq (append_assoc _ _ _), ?_⟩
    rw [eqToHom_refl, Category.id_comp, (D.left w.1).map_comp]
    have := (conj_eqToHom_iff_heq _ _ (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm).2
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.left_tensor w.1 v.1 _ _) (((D.right u.1).map _ _).obj p))
    exact (congrArg (· ≫ _) this).trans
      ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)))

/-- Tensoring with a word on the right carries composites to composites. -/
theorem IsComposite.right (w : D.Word m l) {L : List (D.Step i m)} {x y : D.Word i m}
    {f : x.1 ⟶ y.1} (hf : IsComposite L x y f) :
    IsComposite (L.map (Step.rwhisker w)) (x.append w) (y.append w)
      (((D.right w.1).map _ _).obj f) := by
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, (D.right w.1).map_id _⟩
  | cons s L ih =>
    obtain ⟨rfl, g, hg, rfl⟩ := hf
    obtain ⟨_, _, v, u, a, b, p⟩ := s
    have h (x : D.Word _ _) : (v.append (x.append u)).append w = v.append (x.append (u.append w)) :=
      (append_assoc _ _ _).trans (congrArg v.append (append_assoc _ _ _))
    refine ⟨h a, _, (ih hg).of_eq (h b).symm, ?_⟩
    rw [eqToHom_refl, Category.id_comp, (D.right w.1).map_comp]
    have := (conj_eqToHom_iff_heq _ _ (congrArg Sigma.fst (h a)) (congrArg Sigma.fst (h b))).2
      ((heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.left_right v.1 w.1 _ _).symm
        (((D.right u.1).map _ _).obj p)).trans (map_obj_heq (D.left v.1) (D.tensor_assoc _ _ _)
          (D.tensor_assoc _ _ _) (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
            (D.right_tensor u.1 w.1 _ _) p)))
    exact (congrArg (· ≫ _) this).trans
      ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)))

/-- The 2-morphism between values that identifies equal 1-morphisms. -/
theorem eqToHom_eq {x y : D.Word i m} {f g : x ⟶ y} (h : f = g) :
    (eqToHom h : f ⟶ g) = (eqToHom (congrArg Sigma.fst h) : f.1 ⟶ g.1) := by
  subst h; rfl

/-- Tensoring 1-morphisms with a word on the left. -/
def leftMap (w : D.Word i j) (x y : D.Word j m) : (x ⟶ y) ⥤ (w.append x ⟶ w.append y) where
  obj f := ⟨((D.left w.1).map _ _).obj f.1, f.2.1.map (Step.lwhisker w), f.2.2.left w⟩
  map θ := ((D.left w.1).map _ _).map θ
  map_id f := ((D.left w.1).map _ _).map_id f.1
  map_comp η θ := ((D.left w.1).map _ _).map_comp η θ

/-- Tensoring 1-morphisms with a word on the right. -/
def rightMap (w : D.Word m j) (x y : D.Word i m) : (x ⟶ y) ⥤ (x.append w ⟶ y.append w) where
  obj f := ⟨((D.right w.1).map _ _).obj f.1, f.2.1.map (Step.rwhisker w), f.2.2.right w⟩
  map θ := ((D.right w.1).map _ _).map θ
  map_id f := ((D.right w.1).map _ _).map_id f.1
  map_comp η θ := ((D.right w.1).map _ _).map_comp η θ

/-- Tensoring with a word on the left. -/
def left (w : D.Word i j) : LinearTwoFun (twoCat D j m) (twoCat D i m) w.append where
  map := leftMap w
  linear x y := by
    obtain ⟨_, _⟩ := (D.left w.1).linear x.1 y.1
    exact ⟨⟨((D.left w.1).map x.1 y.1).map_add⟩,
      ⟨fun θ r => ((D.left w.1).map x.1 y.1).map_smul r θ⟩⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext List.map_append
  map_whiskerLeft f _ _ θ := by
    rw [eqToHom_eq, eqToHom_eq]
    exact (D.left w.1).map_whiskerLeft f.1 θ
  map_whiskerRight η f := by
    rw [eqToHom_eq, eqToHom_eq]
    exact (D.left w.1).map_whiskerRight η f.1

/-- Tensoring with a word on the right. -/
def right (w : D.Word m j) : LinearTwoFun (twoCat D i m) (twoCat D i j) (fun x => x.append w) where
  map := rightMap w
  linear x y := by
    obtain ⟨_, _⟩ := (D.right w.1).linear x.1 y.1
    exact ⟨⟨((D.right w.1).map x.1 y.1).map_add⟩,
      ⟨fun θ r => ((D.right w.1).map x.1 y.1).map_smul r θ⟩⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext List.map_append
  map_whiskerLeft f _ _ θ := by
    rw [eqToHom_eq, eqToHom_eq]
    exact (D.right w.1).map_whiskerLeft f.1 θ
  map_whiskerRight η f := by
    rw [eqToHom_eq, eqToHom_eq]
    exact (D.right w.1).map_whiskerRight η f.1

/-- The functor of values. -/
def value (x y : D.Word i m) : (x ⟶ y) ⥤ (x.1 ⟶ y.1) where
  obj f := f.1
  map θ := θ

/-- The strict 2-functor of values. -/
def values : LinearTwoFun (twoCat D i m) (D.hom i m) Sigma.fst where
  map := value
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The 2-functor of values is an equivalence: each object is the value of a word with one letter,
and each 1-morphism that of an elementary one. -/
theorem isEquivalence_values : (values : LinearTwoFun (twoCat D i m) _ _).IsEquivalence :=
  ⟨fun x y =>
    { faithful := ⟨fun h => h⟩
      full := ⟨fun θ => ⟨θ, rfl⟩⟩
      essSurj := ⟨fun f => ⟨(⟨f, _, isComposite_singleton f⟩ : Hom x y), ⟨Iso.refl f⟩⟩⟩ },
    fun a => ⟨⟨a, _, composePath_toPath (C := D.Ob) a⟩, ⟨.id a⟩⟩⟩

/-- Functors to 1-morphisms between words are equal when their values are equal and have the same
elementary 1-morphisms. -/
theorem heq_functor {A : Type*} [Category* A] {x y x' y' : D.Word i m} {P : A ⥤ (x ⟶ y)}
    {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : ∀ a, (P.obj a).2.1 = (Q.obj a).2.1)
    (h' : HEq (P ⋙ value x y) (Q ⋙ value x' y')) : HEq P Q := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun a => Hom.ext (h a)) fun a b α => by
    rw [eqToHom_eq, eqToHom_eq]
    exact Functor.congr_hom (eq_of_heq h') α)

/-- 2-morphisms between words are equal when their values are equal and their ends have the same
elementary 1-morphisms. -/
theorem heq_hom {x y x' y' : D.Word i m} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (hx : x = x') (hy : y = y') (hf : f.2.1 = f'.2.1) (hg : g.2.1 = g'.2.1)
    (h : HEq (α := f.1 ⟶ g.1) θ (β := f'.1 ⟶ g'.1) θ') : HEq θ θ' := by
  subst hx hy
  obtain rfl : f = f' := Hom.ext hf
  obtain rfl : g = g' := Hom.ext hg
  exact h

end Word

open LinearTwoCat (heq_precomp)

open Step in
/-- The linear Gray category of words. -/
abbrev words : LinearGrayCat.{w, u} k ι where
  hom i j := Word.twoCat D i j
  unit := Word.nil
  tensor := Word.append
  tensor_assoc := Word.append_assoc
  unit_tensor := Word.nil_append
  tensor_unit := Word.append_nil
  left w := Word.left w
  right w := Word.right w
  left_unit x y := Word.heq_functor (Word.nil_append x) (Word.nil_append y)
    (fun f => map_lwhisker_nil f.2.1)
    (heq_precomp (Word.value x y) (D.unit_tensor _) (D.unit_tensor _) (D.left_unit x.1 y.1))
  right_unit x y := Word.heq_functor (Word.append_nil x) (Word.append_nil y)
    (fun f => map_rwhisker_nil f.2.1)
    (heq_precomp (Word.value x y) (D.tensor_unit _) (D.tensor_unit _) (D.right_unit x.1 y.1))
  left_tensor w v x y := Word.heq_functor (Word.append_assoc _ _ _).symm
    (Word.append_assoc _ _ _).symm (fun f => map_lwhisker_lwhisker f.2.1 w v)
    (heq_precomp (Word.value x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_tensor w.1 v.1 x.1 y.1))
  right_tensor w v x y := Word.heq_functor (Word.append_assoc _ _ _)
    (Word.append_assoc _ _ _) (fun f => map_rwhisker_rwhisker f.2.1 w v)
    (heq_precomp (Word.value x y) (D.tensor_assoc _ _ _)
      (D.tensor_assoc _ _ _) (D.right_tensor w.1 v.1 x.1 y.1))
  left_right w v x y := Word.heq_functor (Word.append_assoc _ _ _).symm
    (Word.append_assoc _ _ _).symm (fun f => map_lwhisker_rwhisker f.2.1 w v)
    (heq_precomp (Word.value x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_right w.1 v.1 x.1 y.1))
  interchange f g := Word.Hom.isoMk (D.interchange f.1 g.1)
  interchange_natural_left η g := D.interchange_natural_left η g.1
  interchange_natural_right f _ _ θ := D.interchange_natural_right f.1 θ
  interchange_comp_left f f' g := by
    rw [Word.eqToHom_eq, Word.eqToHom_eq]
    exact D.interchange_comp_left f.1 f'.1 g.1
  interchange_comp_right f g g' := by
    rw [Word.eqToHom_eq, Word.eqToHom_eq]
    exact D.interchange_comp_right f.1 g.1 g'.1
  left_interchange c _ _ _ _ f g := Word.heq_hom (Word.append_assoc _ _ _).symm
    (Word.append_assoc _ _ _).symm
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_lwhisker_rwhisker f.2.1 _ _)
      (map_lwhisker_lwhisker g.2.1 _ _)))
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_lwhisker_lwhisker g.2.1 _ _)
      (map_lwhisker_rwhisker f.2.1 _ _))) (D.left_interchange c.1 f.1 g.1)
  right_interchange c _ _ _ _ f g := Word.heq_hom (Word.append_assoc _ _ _)
    (Word.append_assoc _ _ _)
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_rwhisker_rwhisker f.2.1 _ _)
      (map_lwhisker_rwhisker g.2.1 _ _).symm))
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_lwhisker_rwhisker g.2.1 _ _).symm
      (map_rwhisker_rwhisker f.2.1 _ _))) (D.right_interchange c.1 f.1 g.1)
  middle_interchange c _ _ _ _ f g := Word.heq_hom (Word.append_assoc _ _ _)
    (Word.append_assoc _ _ _)
    (congrArg₂ (· ++ ·) (map_rwhisker_rwhisker f.2.1 _ _) (map_lwhisker_lwhisker g.2.1 _ _).symm)
    (congrArg₂ (· ++ ·) (map_lwhisker_lwhisker g.2.1 _ _).symm (map_rwhisker_rwhisker f.2.1 _ _))
    (D.middle_interchange c.1 f.1 g.1)

/-- The strict functors that are equivalences on the 2-categories of morphisms. -/
def equivalences : MorphismProperty (LinearGrayCat.{w, u} k ι) := fun _ _ F =>
  ∀ i j, (Functor.fn F i j).IsEquivalence

/-- The *standard resolution* of a linear Gray category `D`: the Gray category that is free on the
objects of `D` and on the 1-morphisms of `D` between the tensor products of words, with the
2-morphisms of `D`, and the equivalence from it to `D` that evaluates words and composites. It is
initial among the trivial fibrations over `D` with chosen lifts
(`HigherFusion.LinearGrayCat.existsUnique_comp_eq_counit`).

See more: standard notion (Garner, Homomorphisms of higher categories, Adv. Math. 224 (2010): the universal cofibrant replacement)
Convention: 2-morphisms are the top cells, on which a trivial fibration is bijective, so they are those of `D` between the values; Gray categories are linear over a field, so that 2-morphisms form vector spaces; a word and a composite of generators carry their values in `D`. -/
def resolution : equivalences.Over ⊤ D :=
  .mk ⊤ (A := D.words)
    { obj := fun _ _ => Sigma.fst
      fn := fun _ _ => Word.values
      obj_unit := fun _ => rfl
      obj_tensor := fun _ _ => rfl
      fn_left := fun _ _ _ => HEq.rfl
      fn_right := fun _ _ _ => HEq.rfl
      fn_interchange := fun _ _ => HEq.rfl } fun _ _ => Word.isEquivalence_values

/-- The equivalence from the resolution to `D`. -/
abbrev counit : D.resolution.left ⟶ D := D.resolution.hom

end HigherFusion.LinearGrayCat
