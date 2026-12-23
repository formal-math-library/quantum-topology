/-
The defect theory of values on marked surfaces.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# Defect theories from values on marked surfaces

A construction of a defect theory often needs auxiliary data on each surface, here called marks,
and gives a space to every marked surface and a linear map to every bordism between marked
surfaces.  The maps multiply under gluing for any marks in the middle.  So the maps of cylinders
are idempotents, and the images of these form a defect theory, in which the marks are forgotten.

## Main definitions

* `DefectTQFT.RTDefect.MarkedValue k D`: spaces of marked surfaces and values of bordisms.
* `DefectTQFT.RTDefect.MarkedValue.theory`: the defect theory on the images of the cylinders.
* `DefectTQFT.RTDefect.MarkedValue.fullIso`: where a cylinder has the identity as its value the
  space of the theory is that of the mark.

## Main results

* `DefectTQFT.RTDefect.MarkedValue.map_fullIso`: the comparison is natural.
* `DefectTQFT.RTDefect.MarkedValue.tensor_fullIso`: it is compatible with disjoint unions.
* `DefectTQFT.RTDefect.MarkedValue.unit_toMark`: it is compatible with the units.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect

open DefectSurface

/-- Spaces of marked defect surfaces and values of defect cobordisms between them, with the laws
that make the images of the values of cylinders a defect theory. -/
structure MarkedValue (k : Type v) [Field k] (D : DefectData.{u} 3) where
  /-- The marks of a surface. -/
  Mark : DefectSurface D → Type w
  /-- A chosen mark. -/
  mark : ∀ S, Mark S
  /-- The space of a marked surface. -/
  space : ∀ S, Mark S → ModuleCat.{v} k
  finite : ∀ S a, Module.Finite k (space S a)
  /-- The value of a cobordism between marked surfaces. -/
  value : ∀ {S T : DefectSurface D}, DefectCobordism S T → ∀ (a : Mark S) (b : Mark T),
    space S a ⟶ space T b
  value_congr : ∀ {S T : DefectSurface D} (M M' : DefectCobordism S T), M.IsEquivalent M' →
    ∀ a b, value M a b = value M' a b
  value_comp : ∀ {S T U : DefectSurface D} (M : DefectCobordism S T) (M' : DefectCobordism T U)
    (X : DefectCobordism S U), DefectCobordism.IsGluing M M' X →
    ∀ a b c, value X a c = value M a b ≫ value M' b c
  /-- A cylinder over each surface. -/
  cylinder : ∀ S, DefectCobordism S S
  cylinder_isRenaming : ∀ S, (cylinder S).IsRenaming id
  value_cylinder_left : ∀ {S T : DefectSurface D} (M : DefectCobordism S T) (a a' : Mark S)
    (b : Mark T), value (cylinder S) a a' ≫ value M a' b = value M a b
  value_cylinder_right : ∀ {S T : DefectSurface D} (M : DefectCobordism S T) (a : Mark S)
    (b b' : Mark T), value M a b ≫ value (cylinder T) b b' = value M a b'
  /-- The mark of a disjoint union. -/
  union : ∀ {S T U : DefectSurface D}, IsSum S T U → Mark S → Mark T → Mark U
  /-- The space of a disjoint union. -/
  tensor : ∀ {S T U : DefectSurface D} (h : IsSum S T U) (a : Mark S) (b : Mark T),
    space S a ⊗ space T b ≅ space U (union h a b)
  /-- The space of an empty surface. -/
  unit : ∀ {U : DefectSurface D}, IsEmptySurface U → ∀ a, 𝟙_ (ModuleCat.{v} k) ≅ space U a
  value_unit : ∀ {U : DefectSurface D}, IsEmptySurface U → ∀ a,
    value (cylinder U) a a = 𝟙 (space U a)
  value_union_cylinder : ∀ {S T U : DefectSurface D} (h : IsSum S T U) (a a' : Mark S)
    (b b' : Mark T), (value (cylinder S) a a' ⊗ₘ value (cylinder T) b b') ≫ (tensor h a' b').hom =
      (tensor h a b).hom ≫ value (cylinder U) (union h a b) (union h a' b')
  value_union : ∀ {S S' T T' U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum S' T' U')
    (M : DefectCobordism S S') (M' : DefectCobordism T T') (X : DefectCobordism U U'),
    DefectCobordism.IsUnion M M' X → ∀ a a' b b',
      (value M a a' ⊗ₘ value M' b b') ≫ (tensor hU' a' b').hom =
        (tensor hU a b).hom ≫ value X (union hU a b) (union hU' a' b')
  value_assoc : ∀ {R S T RS ST L L' : DefectSurface D} (hRS : IsSum R S RS) (hL : IsSum RS T L)
    (hST : IsSum S T ST) (hL' : IsSum R ST L') (A : DefectCobordism L L'),
    A.IsRenaming assocRename → ∀ a b c,
      (tensor hRS a b).hom ▷ space T c ≫ (tensor hL (union hRS a b) c).hom ≫
          value A (union hL (union hRS a b) c) (union hL' a (union hST b c)) =
        ((value (cylinder R) a a ⊗ₘ value (cylinder S) b b) ⊗ₘ value (cylinder T) c c) ≫
          (α_ (space R a) (space S b) (space T c)).hom ≫ space R a ◁ (tensor hST b c).hom ≫
            (tensor hL' a (union hST b c)).hom
  value_leftUnit : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum E S U)
    (A : DefectCobordism U S), A.IsRenaming (fun v => v / 2) → ∀ e a,
      (λ_ (space S a)).hom ≫ value (cylinder S) a a =
        (unit hE e).hom ▷ space S a ≫ (tensor hU e a).hom ≫ value A (union hU e a) a
  value_rightUnit : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum S E U)
    (A : DefectCobordism U S), A.IsRenaming (fun v => v / 2) → ∀ e a,
      (ρ_ (space S a)).hom ≫ value (cylinder S) a a =
        space S a ◁ (unit hE e).hom ≫ (tensor hU a e).hom ≫ value A (union hU a e) a
  value_swap : ∀ {S T U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum T S U')
    (B : DefectCobordism U U'), B.IsRenaming swapRename → ∀ a b,
      (tensor hU a b).hom ≫ value B (union hU a b) (union hU' b a) =
        (value (cylinder S) a a ⊗ₘ value (cylinder T) b b) ≫
          (β_ (space S a) (space T b)).hom ≫ (tensor hU' b a).hom

namespace MarkedValue

attribute [reassoc (attr := simp)] value_cylinder_left value_cylinder_right

variable {k : Type v} [Field k] {D : DefectData.{u} 3} (V : MarkedValue.{w} k D)

/-- The idempotent of a surface: the value of its cylinder at the chosen mark. -/
def idem (S : DefectSurface D) : V.space S (V.mark S) ⟶ V.space S (V.mark S) :=
  V.value (V.cylinder S) (V.mark S) (V.mark S)

/-- The space of a surface: the image of its idempotent. -/
def obj (S : DefectSurface D) : ModuleCat.{v} k :=
  ModuleCat.of k (LinearMap.range (V.idem S).hom)

/-- The inclusion of the space into that of the chosen mark. -/
def incl (S : DefectSurface D) : V.obj S ⟶ V.space S (V.mark S) :=
  ModuleCat.ofHom (LinearMap.range (V.idem S).hom).subtype

/-- The projection onto the space. -/
def proj (S : DefectSurface D) : V.space S (V.mark S) ⟶ V.obj S :=
  ModuleCat.ofHom (V.idem S).hom.rangeRestrict

@[reassoc (attr := simp)]
theorem proj_incl (S : DefectSurface D) : V.proj S ≫ V.incl S = V.idem S := rfl

@[reassoc (attr := simp)]
theorem incl_proj (S : DefectSurface D) : V.incl S ≫ V.proj S = 𝟙 (V.obj S) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  obtain ⟨y, hy⟩ := x.2
  show (V.idem S).hom x.1 = x.1
  rw [← hy]
  exact congrArg (fun f => f.hom y)
    (V.value_cylinder_left (V.cylinder S) (V.mark S) (V.mark S) (V.mark S))

/-- The comparison of the space with that of any mark, to it. -/
def toMark (S : DefectSurface D) (a : V.Mark S) : V.obj S ⟶ V.space S a :=
  V.incl S ≫ V.value (V.cylinder S) (V.mark S) a

/-- The comparison of the space with that of any mark, from it. -/
def ofMark (S : DefectSurface D) (a : V.Mark S) : V.space S a ⟶ V.obj S :=
  V.value (V.cylinder S) a (V.mark S) ≫ V.proj S

@[reassoc (attr := simp)]
theorem toMark_ofMark (S : DefectSurface D) (a : V.Mark S) :
    V.toMark S a ≫ V.ofMark S a = 𝟙 (V.obj S) := by
  rw [toMark, ofMark, Category.assoc, ← Category.assoc (V.value _ _ a) _ (V.proj S),
    V.value_cylinder_left]
  show V.incl S ≫ V.idem S ≫ V.proj S = _
  rw [← proj_incl, Category.assoc, incl_proj, Category.comp_id, incl_proj]

@[reassoc]
theorem ofMark_toMark (S : DefectSurface D) (a b : V.Mark S) :
    V.ofMark S a ≫ V.toMark S b = V.value (V.cylinder S) a b := by
  rw [ofMark, toMark, Category.assoc, ← Category.assoc (V.proj S), proj_incl, idem,
    V.value_cylinder_left, V.value_cylinder_left]

@[reassoc (attr := simp)]
theorem value_ofMark {S T : DefectSurface D} (M : DefectCobordism S T) (a : V.Mark S)
    (b b' : V.Mark T) :
    V.value M a b ≫ V.value (V.cylinder T) b b' ≫ V.ofMark T b' =
      V.value M a b' ≫ V.ofMark T b' := by
  rw [← Category.assoc, V.value_cylinder_right]

@[reassoc]
theorem toMark_value {S T : DefectSurface D} (M : DefectCobordism S T) (a a' : V.Mark S)
    (b : V.Mark T) :
    V.toMark S a ≫ V.value M a b = V.toMark S a' ≫ V.value M a' b := by
  simp only [toMark, Category.assoc, V.value_cylinder_left]

@[reassoc]
theorem value_ofMark_eq {S T : DefectSurface D} (M : DefectCobordism S T) (a : V.Mark S)
    (b b' : V.Mark T) :
    V.value M a b ≫ V.ofMark T b = V.value M a b' ≫ V.ofMark T b' := by
  simp only [ofMark, ← Category.assoc, V.value_cylinder_right]

@[reassoc (attr := simp)]
theorem toMark_cylinder (S : DefectSurface D) (a b : V.Mark S) :
    V.toMark S a ≫ V.value (V.cylinder S) a b = V.toMark S b := by
  simp only [toMark, Category.assoc, V.value_cylinder_left]

@[reassoc (attr := simp)]
theorem cylinder_ofMark (S : DefectSurface D) (a b : V.Mark S) :
    V.value (V.cylinder S) a b ≫ V.ofMark S b = V.ofMark S a := by
  simp only [ofMark, ← Category.assoc, V.value_cylinder_right]

/-- The map of a cobordism. -/
def map {S T : DefectSurface D} (M : DefectCobordism S T) : V.obj S ⟶ V.obj T :=
  V.toMark S (V.mark S) ≫ V.value M (V.mark S) (V.mark T) ≫ V.ofMark T (V.mark T)

/-- The map of a cobordism, read at any marks. -/
theorem map_eq {S T : DefectSurface D} (M : DefectCobordism S T) (a : V.Mark S) (b : V.Mark T) :
    V.map M = V.toMark S a ≫ V.value M a b ≫ V.ofMark T b := by
  rw [map, V.toMark_value_assoc M _ a, V.value_ofMark_eq M a (V.mark T) b]

theorem map_comp {S T U : DefectSurface D} (M : DefectCobordism S T) (M' : DefectCobordism T U)
    (X : DefectCobordism S U) (h : DefectCobordism.IsGluing M M' X) :
    V.map X = V.map M ≫ V.map M' := by
  simp only [map, Category.assoc, V.ofMark_toMark_assoc]
  rw [← Category.assoc (V.value M _ _) (V.value (V.cylinder T) _ _), V.value_cylinder_right,
    V.value_comp M M' X h (V.mark S) (V.mark T) (V.mark U), Category.assoc]

theorem map_cylinder (S : DefectSurface D) : V.map (V.cylinder S) = 𝟙 (V.obj S) := by
  rw [map, ← Category.assoc, ← V.toMark_ofMark S (V.mark S)]
  simp only [toMark, Category.assoc, V.value_cylinder_right]

theorem map_id (S : DefectSurface D) (I : DefectCobordism S S) (h : I.IsRenaming id) :
    V.map I = 𝟙 (V.obj S) := by
  rw [← V.map_cylinder S]
  have hc := V.cylinder_isRenaming S
  simp only [map, V.value_congr I (V.cylinder S) ⟨h.2.trans hc.2.symm, h.1.trans hc.1.symm⟩]

/-- The isomorphism of a disjoint union. -/
def unionIso {S T U : DefectSurface D} (h : IsSum S T U) : V.obj S ⊗ V.obj T ≅ V.obj U where
  hom := (V.toMark S (V.mark S) ⊗ₘ V.toMark T (V.mark T)) ≫ (V.tensor h _ _).hom ≫
    V.ofMark U (V.union h (V.mark S) (V.mark T))
  inv := V.toMark U (V.union h (V.mark S) (V.mark T)) ≫ (V.tensor h _ _).inv ≫
    (V.ofMark S (V.mark S) ⊗ₘ V.ofMark T (V.mark T))
  hom_inv_id := by
    simp only [Category.assoc, V.ofMark_toMark_assoc]
    rw [← Category.assoc (V.tensor h _ _).hom, ← V.value_union_cylinder h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    rw [← V.ofMark_toMark, ← V.ofMark_toMark]
    simp
  inv_hom_id := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, V.ofMark_toMark]
    rw [← Category.assoc (_ ⊗ₘ _), V.value_union_cylinder h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← V.ofMark_toMark_assoc, V.toMark_ofMark_assoc, V.toMark_ofMark]

/-- The isomorphism of a disjoint union, read at any marks. -/
theorem unionIso_hom {S T U : DefectSurface D} (h : IsSum S T U) (a : V.Mark S) (b : V.Mark T) :
    (V.unionIso h).hom = (V.toMark S a ⊗ₘ V.toMark T b) ≫ (V.tensor h a b).hom ≫
      V.ofMark U (V.union h a b) := by
  have e : (V.toMark S (V.mark S) ⊗ₘ V.toMark T (V.mark T)) =
      (V.toMark S a ⊗ₘ V.toMark T b) ≫
        (V.value (V.cylinder S) a (V.mark S) ⊗ₘ V.value (V.cylinder T) b (V.mark T)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, ← V.ofMark_toMark, ← V.ofMark_toMark,
      V.toMark_ofMark_assoc, V.toMark_ofMark_assoc]
  show _ ≫ _ ≫ _ = _
  rw [e, Category.assoc, ← Category.assoc (_ ⊗ₘ _) (V.tensor h _ _).hom, V.value_union_cylinder,
    Category.assoc, ← V.ofMark_toMark_assoc, V.toMark_ofMark, Category.comp_id]

/-- The space of an empty surface. -/
def unitIso {U : DefectSurface D} (h : IsEmptySurface U) :
    𝟙_ (ModuleCat.{v} k) ≅ V.obj U where
  hom := (V.unit h (V.mark U)).hom ≫ V.ofMark U (V.mark U)
  inv := V.toMark U (V.mark U) ≫ (V.unit h (V.mark U)).inv
  hom_inv_id := by
    simp [V.ofMark_toMark_assoc, V.value_unit h]
  inv_hom_id := by simp

/-- **The defect theory of values on marked surfaces.** -/
def theory : DefectTheory k D where
  obj := V.obj
  map := V.map
  μ := V.unionIso
  ε := V.unitIso
  map_comp := V.map_comp
  map_congr M M' h := by simp only [map, V.value_congr M M' h]
  map_id := V.map_id
  μ_natural := by
    intro S S' T T' U U' hU hU' M M' X hX
    rw [V.map_eq X (V.union hU (V.mark S) (V.mark T)) (V.union hU' (V.mark S') (V.mark T')),
      V.unionIso_hom hU (V.mark S) (V.mark T), V.unionIso_hom hU' (V.mark S') (V.mark T')]
    simp only [Category.assoc, V.ofMark_toMark_assoc, map,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rw [← Category.assoc (V.value (V.cylinder U) _ _), V.value_cylinder_left,
      ← Category.assoc (V.tensor hU _ _).hom, ← V.value_union hU hU' M M' X hX,
      Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp [V.ofMark_toMark, V.value_cylinder_right]
  associativity := by
    intro R S T RS ST L L' hRS hL hST hL' A hA
    have e := V.value_assoc hRS hL hST hL' A hA (V.mark R) (V.mark S) (V.mark T)
    rw [V.unionIso_hom hL (V.union hRS (V.mark R) (V.mark S)) (V.mark T),
      V.unionIso_hom hL' (V.mark R) (V.union hST (V.mark S) (V.mark T)),
      V.map_eq A (V.union hL (V.union hRS (V.mark R) (V.mark S)) (V.mark T))
        (V.union hL' (V.mark R) (V.union hST (V.mark S) (V.mark T)))]
    simp only [unionIso, Category.assoc]
    -- the spaces of the partial sums drop out
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Category.id_comp, V.ofMark_toMark, V.ofMark_toMark_assoc,
      V.value_cylinder_left_assoc]
    rw [← V.value_union_cylinder hRS, ← V.value_union_cylinder hST,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc (V.toMark R _)]
    rw [← Category.comp_id (V.toMark T (V.mark T)), ← MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, MonoidalCategory.tensorHom_id, Category.assoc, reassoc_of% e,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, V.toMark_cylinder]
    rw [MonoidalCategory.associator_naturality_assoc, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  left_unitality := by
    intro E S U hE hU A hA
    have e := V.value_leftUnit hE hU A hA (V.mark E) (V.mark S)
    rw [V.unionIso_hom hU (V.mark E) (V.mark S),
      V.map_eq A (V.union hU (V.mark E) (V.mark S)) (V.mark S)]
    simp only [unitIso, Category.assoc, V.ofMark_toMark_assoc, V.value_cylinder_left_assoc]
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.assoc, V.ofMark_toMark, V.value_unit hE, Category.comp_id, Category.id_comp,
      MonoidalCategory.tensorHom_def', Category.assoc, ← reassoc_of% e,
      MonoidalCategory.leftUnitor_naturality_assoc, V.toMark_cylinder_assoc, V.toMark_ofMark,
      Category.comp_id]
  right_unitality := by
    intro E S U hE hU A hA
    have e := V.value_rightUnit hE hU A hA (V.mark E) (V.mark S)
    rw [V.unionIso_hom hU (V.mark S) (V.mark E),
      V.map_eq A (V.union hU (V.mark S) (V.mark E)) (V.mark S)]
    simp only [unitIso, Category.assoc, V.ofMark_toMark_assoc, V.value_cylinder_left_assoc]
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.assoc, V.ofMark_toMark, V.value_unit hE, Category.comp_id, Category.id_comp,
      MonoidalCategory.tensorHom_def, Category.assoc, ← reassoc_of% e,
      MonoidalCategory.rightUnitor_naturality_assoc, V.toMark_cylinder_assoc, V.toMark_ofMark,
      Category.comp_id]
  braided := by
    intro S T U U' hU hU' B hB
    have e := V.value_swap hU hU' B hB (V.mark S) (V.mark T)
    rw [V.unionIso_hom hU (V.mark S) (V.mark T), V.unionIso_hom hU' (V.mark T) (V.mark S),
      V.map_eq B (V.union hU (V.mark S) (V.mark T)) (V.union hU' (V.mark T) (V.mark S))]
    simp only [Category.assoc, V.ofMark_toMark_assoc, V.value_cylinder_left_assoc]
    rw [reassoc_of% e, MonoidalCategory.tensorHom_comp_tensorHom_assoc, V.toMark_cylinder,
      V.toMark_cylinder, BraidedCategory.braiding_naturality_assoc]
  finite S := by
    have := V.finite S (V.mark S)
    exact Module.Finite.range _

/-- Where a cylinder has the identity as its value, the space is that of the mark. -/
def fullIso {S : DefectSurface D} {a : V.Mark S} (h : V.value (V.cylinder S) a a = 𝟙 _) :
    V.theory.obj S ≅ V.space S a where
  hom := V.toMark S a
  inv := V.ofMark S a
  hom_inv_id := V.toMark_ofMark S a
  inv_hom_id := (V.ofMark_toMark S a a).trans h

/-- The map of a cobordism corresponds to its value. -/
@[reassoc]
theorem map_toMark {S T : DefectSurface D} (M : DefectCobordism S T) (a : V.Mark S)
    (b : V.Mark T) : V.theory.map M ≫ V.toMark T b = V.toMark S a ≫ V.value M a b := by
  show V.map M ≫ _ = _
  rw [V.map_eq M a b, Category.assoc, Category.assoc, V.ofMark_toMark, V.value_cylinder_right]

/-- Where the cylinders of both ends have the identity as their values, the comparison is
natural. -/
theorem map_fullIso {S T : DefectSurface D} (M : DefectCobordism S T) {a : V.Mark S}
    {b : V.Mark T} (ha : V.value (V.cylinder S) a a = 𝟙 _)
    (hb : V.value (V.cylinder T) b b = 𝟙 _) :
    V.theory.map M ≫ (V.fullIso hb).hom = (V.fullIso ha).hom ≫ V.value M a b :=
  V.map_toMark M a b

/-- The comparison is compatible with disjoint unions. -/
theorem tensor_fullIso {S T U : DefectSurface D} (h : IsSum S T U) {a : V.Mark S} {b : V.Mark T}
    (ha : V.value (V.cylinder S) a a = 𝟙 _) (hb : V.value (V.cylinder T) b b = 𝟙 _)
    (hc : V.value (V.cylinder U) (V.union h a b) (V.union h a b) = 𝟙 _) :
    (V.theory.μ h).hom ≫ (V.fullIso hc).hom =
      ((V.fullIso ha).hom ⊗ₘ (V.fullIso hb).hom) ≫ (V.tensor h a b).hom := by
  show (V.unionIso h).hom ≫ V.toMark U _ = (V.toMark S a ⊗ₘ V.toMark T b) ≫ _
  rw [V.unionIso_hom h a b, Category.assoc, Category.assoc, V.ofMark_toMark, hc,
    Category.comp_id]

/-- The unit is that of the chosen mark. -/
theorem unit_toMark {U : DefectSurface D} (h : IsEmptySurface U) :
    (V.theory.ε h).hom ≫ V.toMark U (V.mark U) = (V.unit h (V.mark U)).hom := by
  show ((V.unit h _).hom ≫ V.ofMark U _) ≫ _ = _
  rw [Category.assoc, V.ofMark_toMark, V.value_unit h, Category.comp_id]

end MarkedValue

end DefectTQFT.RTDefect

end
