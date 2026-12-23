import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelString

/-!
# Symmetric monoidal categories graded by the subsets of a finite set

A symmetric monoidal category graded by the subsets of `{0, …, n - 1}` has a category for every
subset and a product of objects of disjoint degrees, with the usual constraints.  A *family* of
objects, one of every degree, that is compatible with the products is determined by its members of
degree one: the functor that sends a family to these members is an equivalence.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.ColourTensor`: a graded symmetric monoidal category.
* `ComparisonTheorems.TCPresentation.Points.ColourTensor.Family`: a compatible family of objects.
-/

universe v u

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {n : ℕ}

/-! ### Subsets -/

/-- The subset with the one element `t`. -/
def singleColour (t : Fin n) : Fin n → Bool := fun i => decide (i = t)

/-- The subset without the element `t`. -/
def removeColour (t : Fin n) (S : Fin n → Bool) : Fin n → Bool := fun i => S i && !decide (i = t)

/-- An element does not lie in the subset without it. -/
theorem removeColour_self (t : Fin n) (S : Fin n → Bool) : removeColour t S t = false := by
  simp [removeColour]

/-- A subset is the disjoint union of an element of it and the rest. -/
theorem isColourSum_removeColour {t : Fin n} {S : Fin n → Bool} (h : S t = true) :
    IsColourSum (singleColour t) (removeColour t S) S := fun i => by
  by_cases hi : i = t
  · subst hi
    simp [singleColour, removeColour, h]
  · simp [singleColour, removeColour, hi]

/-- If a subset is a disjoint union, then so is it without an element of the first part. -/
theorem isColourSum_removeColour_left {t : Fin n} {T U W : Fin n → Bool} (s : IsColourSum T U W)
    (h : T t = true) : IsColourSum (removeColour t T) U (removeColour t W) := fun i => by
  have hi := s i
  by_cases h' : i = t
  · subst h'
    simp only [h, Bool.true_and, Bool.true_or] at hi
    simp [removeColour, hi.1]
  · simpa [removeColour, h'] using hi

/-- An element of the first part of a disjoint union does not lie in the second part. -/
theorem isColourSum_apply_right {t : Fin n} {T U W : Fin n → Bool} (s : IsColourSum T U W)
    (h : T t = true) : U t = false := by
  have hi := (s t).1
  rwa [h, Bool.true_and] at hi

/-- An element of the first part of a disjoint union lies in the union. -/
theorem isColourSum_apply {t : Fin n} {T U W : Fin n → Bool} (s : IsColourSum T U W)
    (h : T t = true) : W t = true := by
  rw [(s t).2, h, Bool.true_or]

/-- Of three disjoint subsets the first and the third have a union, disjoint from the second. -/
theorem exists_isColourSum_middle {T U V TU W : Fin n → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V W) : ∃ TV, IsColourSum T V TV ∧ IsColourSum U TV W := by
  refine ⟨fun i => T i || V i, fun i => ?_, fun i => ?_⟩ <;>
  · have ha := a i
    have hb := b i
    cases hT : T i <;> cases hU : U i <;> cases hV : V i <;> simp_all

/-- The subset `S` contains only elements that are less than `b`. -/
def ColourBelow (b : ℕ) (S : Fin n → Bool) : Prop := ∀ t : Fin n, b ≤ t → S t = false

/-- The first part of a disjoint union below a bound is below the bound. -/
theorem ColourBelow.left {b : ℕ} {T U W : Fin n → Bool} (h : ColourBelow b W)
    (s : IsColourSum T U W) : ColourBelow b T := fun t ht => by
  have := (s t).2
  rw [h t ht] at this
  exact (Bool.or_eq_false_iff.1 this.symm).1

/-- The second part of a disjoint union below a bound is below the bound. -/
theorem ColourBelow.right {b : ℕ} {T U W : Fin n → Bool} (h : ColourBelow b W)
    (s : IsColourSum T U W) : ColourBelow b U :=
  h.left s.symm

/-- A subset below the successor of a bound without the bound is below the bound. -/
theorem ColourBelow.of_succ {b : ℕ} {S : Fin n → Bool} (h : ColourBelow (b + 1) S)
    (h' : ∀ t : Fin n, (t : ℕ) = b → S t = false) : ColourBelow b S := fun t ht =>
  ht.eq_or_lt.elim (fun e => h' t e.symm) fun e => h t e

/-- A subset below the successor of a bound, without the bound, is below the bound. -/
theorem ColourBelow.removeColour {t : Fin n} {S : Fin n → Bool} (h : ColourBelow (t + 1) S) :
    ColourBelow t (removeColour t S) :=
  ColourBelow.of_succ (fun i hi => by simp [Points.removeColour, h i hi]) fun i hi => by
    rw [Fin.ext hi]
    exact removeColour_self t S

/-- A subset below zero is empty. -/
theorem ColourBelow.isColourEmpty {S : Fin n → Bool} (h : ColourBelow 0 S) : IsColourEmpty S :=
  fun t => h t t.1.zero_le

/-- Every subset is below the number of all elements. -/
theorem colourBelow (S : Fin n → Bool) : ColourBelow n S := fun t ht => absurd t.2 (not_lt.2 ht)

/-- Empty subsets are equal. -/
theorem IsColourEmpty.eq {E E' : Fin n → Bool} (h : IsColourEmpty E) (h' : IsColourEmpty E') :
    E = E' :=
  funext fun i => (h i).trans (h' i).symm

/-! ### Graded symmetric monoidal categories -/

/-- A symmetric monoidal category graded by the subsets of `{0, …, n - 1}`, with products of objects
of disjoint degrees. -/
structure ColourTensor (C : (Fin n → Bool) → Type u) [∀ S, Category.{v} (C S)] where
  /-- The product of two objects. -/
  obj {T U W : Fin n → Bool} (s : IsColourSum T U W) (X : C T) (Y : C U) : C W
  /-- The product of two morphisms. -/
  map {T U W : Fin n → Bool} (s : IsColourSum T U W) {X X' : C T} {Y Y' : C U} (f : X ⟶ X')
    (g : Y ⟶ Y') : obj s X Y ⟶ obj s X' Y'
  map_id {T U W : Fin n → Bool} (s : IsColourSum T U W) (X : C T) (Y : C U) :
    map s (𝟙 X) (𝟙 Y) = 𝟙 (obj s X Y)
  map_comp {T U W : Fin n → Bool} (s : IsColourSum T U W) {X X' X'' : C T} {Y Y' Y'' : C U}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    map s (f ≫ f') (g ≫ g') = map s f g ≫ map s f' g'
  /-- The unit object. -/
  one {E : Fin n → Bool} (hE : IsColourEmpty E) : C E
  /-- The associativity constraint. -/
  α {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) (X : C T) (Y : C U) (Z : C V) :
    obj b (obj a X Y) Z ≅ obj d X (obj c Y Z)
  /-- The symmetry. -/
  σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) (X : C T) (Y : C U) :
    obj a X Y ≅ obj b Y X
  /-- The left unit constraint. -/
  υ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) (X : C S) :
    obj a (one hE) X ≅ X
  α_naturality {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) {X X' : C T} (f : X ⟶ X') {Y Y' : C U}
    (g : Y ⟶ Y') {Z Z' : C V} (h : Z ⟶ Z') :
    map b (map a f g) h ≫ (α a b c d X' Y' Z').hom =
      (α a b c d X Y Z).hom ≫ map d f (map c g h)
  σ_naturality {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) {X X' : C T}
    (f : X ⟶ X') {Y Y' : C U} (g : Y ⟶ Y') :
    map a f g ≫ (σ a b X' Y').hom = (σ a b X Y).hom ≫ map b g f
  υ_naturality {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) {X X' : C S}
    (f : X ⟶ X') : map a (𝟙 (one hE)) f ≫ (υ hE a X').hom = (υ hE a X).hom ≫ f
  pentagon {T U V R TU UV VR TUV UVR W : Fin n → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V TUV) (c : IsColourSum TUV R W) (d : IsColourSum U V UV)
    (e : IsColourSum T UV TUV) (f : IsColourSum UV R UVR) (g : IsColourSum T UVR W)
    (p : IsColourSum V R VR) (q : IsColourSum U VR UVR) (r : IsColourSum TU VR W)
    (X : C T) (Y : C U) (Z : C V) (O : C R) :
    map c (α a b d e X Y Z).hom (𝟙 O) ≫ (α e c f g X (obj d Y Z) O).hom ≫
        map g (𝟙 X) (α d f p q Y Z O).hom =
      (α b c p r (obj a X Y) Z O).hom ≫ (α a r q g X Y (obj p Z O)).hom
  hexagon {T U V TU UV TV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) (e : IsColourSum UV T W)
    (f : IsColourSum U T TU) (g : IsColourSum T V TV) (p : IsColourSum U TV W)
    (q : IsColourSum V T TV) (X : C T) (Y : C U) (Z : C V) :
    (α a b c d X Y Z).hom ≫ (σ d e X (obj c Y Z)).hom ≫ (α c e q p Y Z X).hom =
      map b (σ a f X Y).hom (𝟙 Z) ≫ (α f b g p Y X Z).hom ≫ map p (𝟙 Y) (σ g q X Z).hom
  σ_σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) (X : C T) (Y : C U) :
    (σ a b X Y).hom ≫ (σ b a Y X).hom = 𝟙 (obj a X Y)
  α_υ {E T U W : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E T T)
    (b : IsColourSum T U W) (c : IsColourSum E W W) (X : C T) (Y : C U) :
    (α a b b c (one hE) X Y).hom ≫ (υ hE c (obj b X Y)).hom = map b (υ hE a X).hom (𝟙 Y)

namespace ColourTensor

attribute [reassoc] map_comp α_naturality σ_naturality υ_naturality pentagon hexagon σ_σ α_υ

variable {C : (Fin n → Bool) → Type u} [∀ S, Category.{v} (C S)] (M : ColourTensor C)

section

variable {T U V W TU UV TV E S : Fin n → Bool}

/-- The product of two isomorphisms. -/
@[simps]
def mapIso (s : IsColourSum T U W) {X X' : C T} {Y Y' : C U} (f : X ≅ X') (g : Y ≅ Y') :
    M.obj s X Y ≅ M.obj s X' Y' where
  hom := M.map s f.hom g.hom
  inv := M.map s f.inv g.inv
  hom_inv_id := by rw [← M.map_comp, f.hom_inv_id, g.hom_inv_id, M.map_id]
  inv_hom_id := by rw [← M.map_comp, f.inv_hom_id, g.inv_hom_id, M.map_id]

instance (s : IsColourSum T U W) {X X' : C T} {Y Y' : C U} (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f]
    [IsIso g] : IsIso (M.map s f g) :=
  (M.mapIso s (asIso f) (asIso g)).isIso_hom

/-- The product of a composite with an identity on the right. -/
@[reassoc]
theorem map_comp_left (s : IsColourSum T U W) {X X' X'' : C T} {Y Y' : C U} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    M.map s (f ≫ f') g = M.map s f g ≫ M.map s f' (𝟙 Y') := by
  rw [← M.map_comp, Category.comp_id]

/-- The product of a composite on the left with a morphism. -/
@[reassoc]
theorem map_comp_left' (s : IsColourSum T U W) {X X' X'' : C T} {Y Y' : C U} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    M.map s (f ≫ f') g = M.map s f (𝟙 Y) ≫ M.map s f' g := by
  rw [← M.map_comp, Category.id_comp]

/-- The product of a composite with an identity on the left. -/
@[reassoc]
theorem map_comp_right (s : IsColourSum T U W) {X X' : C T} {Y Y' Y'' : C U} (f : X ⟶ X')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    M.map s f (g ≫ g') = M.map s f g ≫ M.map s (𝟙 X') g' := by
  rw [← M.map_comp, Category.comp_id]

/-- The product of a composite on the right with a morphism. -/
@[reassoc]
theorem map_comp_right' (s : IsColourSum T U W) {X X' : C T} {Y Y' Y'' : C U} (f : X ⟶ X')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    M.map s f (g ≫ g') = M.map s (𝟙 X) g ≫ M.map s f g' := by
  rw [← M.map_comp, Category.id_comp]

/-- A product of morphisms is the product with the second followed by that with the first. -/
@[reassoc]
theorem id_map_comp_map_id (s : IsColourSum T U W) {X X' : C T} {Y Y' : C U} (f : X ⟶ X')
    (g : Y ⟶ Y') : M.map s (𝟙 X) g ≫ M.map s f (𝟙 Y') = M.map s f g := by
  rw [← M.map_comp, Category.comp_id, Category.id_comp]

/-- A product of morphisms is the product with the first followed by that with the second. -/
@[reassoc]
theorem map_id_comp_id_map (s : IsColourSum T U W) {X X' : C T} {Y Y' : C U} (f : X ⟶ X')
    (g : Y ⟶ Y') : M.map s f (𝟙 Y) ≫ M.map s (𝟙 X') g = M.map s f g := by
  rw [← M.map_comp, Category.comp_id, Category.id_comp]

/-- The associators are natural in the last variable. -/
@[reassoc]
theorem α_naturality_right (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) (X : C T) (Y : C U) {Z Z' : C V}
    (h : Z ⟶ Z') : M.map b (𝟙 (M.obj a X Y)) h ≫ (M.α a b c d X Y Z').hom =
      (M.α a b c d X Y Z).hom ≫ M.map d (𝟙 X) (M.map c (𝟙 Y) h) := by
  rw [← M.map_id, M.α_naturality]

/-- The right unit constraint. -/
def ρ (hE : IsColourEmpty E) (a : IsColourSum S E S) (X : C S) : M.obj a X (M.one hE) ≅ X :=
  M.σ a a.symm X (M.one hE) ≪≫ M.υ hE a.symm X

/-- The right unitors are natural. -/
theorem ρ_naturality (hE : IsColourEmpty E) (a : IsColourSum S E S) {X X' : C S} (f : X ⟶ X') :
    M.map a f (𝟙 (M.one hE)) ≫ (M.ρ hE a X').hom = (M.ρ hE a X).hom ≫ f := by
  simp only [ρ, Iso.trans_hom, Category.assoc]
  rw [← M.υ_naturality, ← Category.assoc, M.σ_naturality a a.symm, Category.assoc]

/-- The triangle: the two unit constraints agree in a triple product with the unit in the middle. -/
theorem triangle (hE : IsColourEmpty E) (a : IsColourSum T E T) (b : IsColourSum T U W)
    (c : IsColourSum E U U) (X : C T) (Y : C U) :
    (M.α a b c b X (M.one hE) Y).hom ≫ M.map b (𝟙 X) (M.υ hE c Y).hom =
      M.map b (M.ρ hE a X).hom (𝟙 Y) := by
  have h := congrArg (fun f => f ≫ (M.υ hE (hE.sum W) (M.obj b.symm Y X)).hom)
    (M.hexagon a b c b b.symm a.symm b (hE.sum W) b.symm X (M.one hE) Y)
  simp only [Category.assoc, M.υ_naturality] at h
  rw [M.α_υ hE c b.symm (hE.sum W) Y X, ← M.σ_naturality b b.symm,
    M.α_υ_assoc hE a.symm b (hE.sum W) X Y, ← M.map_comp_left_assoc, ← Category.assoc,
    cancel_mono] at h
  exact h

/-- The symmetry exchanges the two unitors. -/
theorem σ_ρ (hE : IsColourEmpty E) (a : IsColourSum E S S) (b : IsColourSum S E S) (X : C S) :
    (M.σ a b (M.one hE) X).hom ≫ (M.ρ hE b X).hom = (M.υ hE a X).hom := by
  rw [ρ, Iso.trans_hom, M.σ_σ_assoc]

/-- The right unit constraint of a product is that of its second factor. -/
@[reassoc]
theorem α_ρ (hE : IsColourEmpty E) (a : IsColourSum T U W) (b : IsColourSum W E W)
    (c : IsColourSum U E U) (X : C T) (Y : C U) :
    (M.α a b c a X Y (M.one hE)).hom ≫ M.map a (𝟙 X) (M.ρ hE c Y).hom =
      (M.ρ hE b (M.obj a X Y)).hom := by
  have h := congrArg (fun f => f ≫ M.map a (𝟙 X) (M.ρ hE c Y).hom)
    (M.hexagon (hE.sum T) a a (hE.sum W) b (hE.sum T).symm (hE.sum U) a c (M.one hE) X Y)
  simp only [Category.assoc, ← M.map_comp_right, M.σ_ρ] at h
  rw [M.triangle hE (hE.sum T).symm, ← M.map_comp_left, M.σ_ρ,
    ← M.α_υ hE (hE.sum T) a (hE.sum W), cancel_epi, ← M.σ_ρ hE (hE.sum W) b, cancel_epi] at h
  exact h

/-- The two unit constraints of the unit agree. -/
theorem ρ_one (hE : IsColourEmpty E) (a : IsColourSum E E E) :
    (M.ρ hE a (M.one hE)).hom = (M.υ hE a (M.one hE)).hom := by
  have h : M.map a (𝟙 (M.one hE)) (M.υ hE a (M.one hE)).hom =
      (M.υ hE a (M.obj a (M.one hE) (M.one hE))).hom := by
    rw [← cancel_mono (M.υ hE a (M.one hE)).hom, M.υ_naturality]
  have h' := M.triangle hE a a a (M.one hE) (M.one hE)
  rw [h, M.α_υ] at h'
  rw [← cancel_epi (M.ρ hE a (M.obj a (M.one hE) (M.one hE))).hom, ← M.ρ_naturality, ← h',
    M.ρ_naturality]

end

/-! ### Families -/

/-- A *family* of objects of a graded symmetric monoidal category, one of every degree, with
isomorphisms from the products of its members to its members that respect the constraints. -/
structure Family where
  /-- The member of degree `S`. -/
  obj (S : Fin n → Bool) : C S
  /-- The product of two members is a member. -/
  mulIso {T U W : Fin n → Bool} (s : IsColourSum T U W) : M.obj s (obj T) (obj U) ≅ obj W
  /-- The unit is a member. -/
  oneIso {E : Fin n → Bool} (hE : IsColourEmpty E) : M.one hE ≅ obj E
  mulIso_α {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) :
    M.map b (mulIso a).hom (𝟙 (obj V)) ≫ (mulIso b).hom =
      (M.α a b c d (obj T) (obj U) (obj V)).hom ≫ M.map d (𝟙 (obj T)) (mulIso c).hom ≫
        (mulIso d).hom
  mulIso_σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) :
    (M.σ a b (obj T) (obj U)).hom ≫ (mulIso b).hom = (mulIso a).hom
  mulIso_υ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) :
    M.map a (oneIso hE).hom (𝟙 (obj S)) ≫ (mulIso a).hom = (M.υ hE a (obj S)).hom

namespace Family

attribute [reassoc] mulIso_α mulIso_σ mulIso_υ

variable {M}

/-- A morphism of families. -/
@[ext]
structure Hom (x y : M.Family) where
  /-- The morphism of the members of degree `S`. -/
  app (S : Fin n → Bool) : x.obj S ⟶ y.obj S
  mulIso_comm {T U W : Fin n → Bool} (s : IsColourSum T U W) :
    (x.mulIso s).hom ≫ app W = M.map s (app T) (app U) ≫ (y.mulIso s).hom
  oneIso_comm {E : Fin n → Bool} (hE : IsColourEmpty E) :
    (x.oneIso hE).hom ≫ app E = (y.oneIso hE).hom

attribute [reassoc] Hom.mulIso_comm Hom.oneIso_comm

instance : Category M.Family where
  Hom := Hom
  id x :=
    { app := fun S => 𝟙 (x.obj S)
      mulIso_comm := fun s => by rw [M.map_id, Category.id_comp, Category.comp_id]
      oneIso_comm := fun _ => Category.comp_id _ }
  comp f g :=
    { app := fun S => f.app S ≫ g.app S
      mulIso_comm := fun s => by
        rw [f.mulIso_comm_assoc, g.mulIso_comm, M.map_comp_assoc]
      oneIso_comm := fun hE => by rw [f.oneIso_comm_assoc, g.oneIso_comm] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Morphisms of families are equal if their components are. -/
@[ext]
theorem hom_ext {x y : M.Family} {f g : x ⟶ y} (h : ∀ S, f.app S = g.app S) : f = g :=
  Hom.ext (funext h)

/-- The components of an identity. -/
@[simp]
theorem id_app (x : M.Family) (S : Fin n → Bool) : (𝟙 x : x ⟶ x).app S = 𝟙 (x.obj S) :=
  rfl

/-- The components of a composite. -/
@[simp]
theorem comp_app {x y z : M.Family} (f : x ⟶ y) (g : y ⟶ z) (S : Fin n → Bool) :
    (f ≫ g).app S = f.app S ≫ g.app S :=
  rfl

variable (M) in
/-- The members of degree one of a family. -/
@[simps]
def atoms : M.Family ⥤ ∀ t : Fin n, C (singleColour t) where
  obj x t := x.obj (singleColour t)
  map f t := f.app (singleColour t)

/-- The product of a member with the unit member. -/
@[reassoc]
theorem mulIso_ρ (x : M.Family) {E S : Fin n → Bool} (hE : IsColourEmpty E)
    (a : IsColourSum S E S) :
    M.map a (𝟙 (x.obj S)) (x.oneIso hE).hom ≫ (x.mulIso a).hom = (M.ρ hE a (x.obj S)).hom := by
  rw [← x.mulIso_σ a a.symm, M.σ_naturality_assoc a a.symm, x.mulIso_υ, ρ, Iso.trans_hom]

instance : (atoms M).Faithful where
  map_injective {x y f g} h := by
    have key : ∀ (b : ℕ) (S : Fin n → Bool), ColourBelow b S → f.app S = g.app S := by
      intro b
      induction b with
      | zero =>
        intro S hS
        rw [← cancel_epi (x.oneIso hS.isColourEmpty).hom, f.oneIso_comm, g.oneIso_comm]
      | succ b ih =>
        intro S hS
        by_cases hb : ∃ t : Fin n, (t : ℕ) = b ∧ S t = true
        · obtain ⟨t, rfl, ht⟩ := hb
          rw [← cancel_epi (x.mulIso (isColourSum_removeColour ht)).hom, f.mulIso_comm,
            g.mulIso_comm, ih _ hS.removeColour, show f.app (singleColour t) = _ from congrFun h t]
          rfl
        · exact ih S (hS.of_succ fun t ht => by simpa using fun h => hb ⟨t, ht, h⟩)
    exact hom_ext fun S => key n S (colourBelow S)

/-- The products of the members of a family respect the unit on the right. -/
theorem mulIso_oneIso (x : M.Family) {E : Fin n → Bool} (hE : IsColourEmpty E)
    (a : IsColourSum E E E) :
    M.map a (x.oneIso hE).hom (x.oneIso hE).hom ≫ (x.mulIso a).hom =
      (M.υ hE a (M.one hE)).hom ≫ (x.oneIso hE).hom := by
  rw [← M.id_map_comp_map_id, Category.assoc, x.mulIso_υ, M.υ_naturality]

/-- Morphisms of the members of degree one extend to the members whose degree lies below `b`. -/
theorem exists_extension {x y : M.Family}
    (f : ∀ t, x.obj (singleColour t) ⟶ y.obj (singleColour t)) :
    ∀ b ≤ n, ∃ φ : ∀ S, ColourBelow b S → (x.obj S ⟶ y.obj S),
      (∀ {E : Fin n → Bool} (hE : IsColourEmpty E) (hb : ColourBelow b E),
        (x.oneIso hE).hom ≫ φ E hb = (y.oneIso hE).hom) ∧
      (∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hW : ColourBelow b W),
        (x.mulIso s).hom ≫ φ W hW =
          M.map s (φ T (hW.left s)) (φ U (hW.right s)) ≫ (y.mulIso s).hom) ∧
      ∀ (t : Fin n) (ht : ColourBelow b (singleColour t)), φ (singleColour t) ht = f t := by
  intro b
  induction b with
  | zero =>
    refine fun _ => ⟨fun S hS => (x.oneIso hS.isColourEmpty).inv ≫ (y.oneIso hS.isColourEmpty).hom,
      fun hE hb => Iso.hom_inv_id_assoc _ _, fun {T U W} s hW => ?_, fun t ht => ?_⟩
    · have hE := hW.isColourEmpty
      obtain rfl := IsColourEmpty.eq (hW.left s).isColourEmpty hE
      obtain rfl := IsColourEmpty.eq (hW.right s).isColourEmpty hE
      rw [← cancel_epi (M.map s (x.oneIso hE).hom (x.oneIso hE).hom), ← Category.assoc,
        x.mulIso_oneIso, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← M.map_comp,
        Iso.hom_inv_id_assoc, y.mulIso_oneIso]
    · have h := ht t t.1.zero_le
      simp [singleColour] at h
  | succ b ih =>
    intro hb
    obtain ⟨φ, h₁, h₂, h₃⟩ := ih (Nat.le_of_succ_le hb)
    let t : Fin n := ⟨b, hb⟩
    have hS' : ∀ {S : Fin n → Bool}, ColourBelow (b + 1) S → ¬ S t = true → ColourBelow b S :=
      fun hS h => hS.of_succ fun i hi => by simpa [show i = t from Fin.ext hi] using h
    let φ' : ∀ S, ColourBelow (b + 1) S → (x.obj S ⟶ y.obj S) := fun S hS =>
      if h : S t = true then
        (x.mulIso (isColourSum_removeColour h)).inv ≫
          M.map _ (f t) (φ (removeColour t S) (ColourBelow.removeColour (t := t) hS)) ≫
            (y.mulIso (isColourSum_removeColour h)).hom
      else φ S (hS' hS h)
    have top : ∀ {S : Fin n → Bool} (hS : ColourBelow (b + 1) S) (h : S t = true),
        (x.mulIso (isColourSum_removeColour h)).hom ≫ φ' S hS =
          M.map _ (f t) (φ (removeColour t S) (ColourBelow.removeColour (t := t) hS)) ≫
            (y.mulIso (isColourSum_removeColour h)).hom := fun hS h => by
      simp only [φ', dif_pos h, Iso.hom_inv_id_assoc]
    have old : ∀ {S : Fin n → Bool} (hS : ColourBelow (b + 1) S) (h : ¬ S t = true),
        φ' S hS = φ S (hS' hS h) := fun hS h => dif_neg h
    have first : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hW : ColourBelow (b + 1) W),
        T t = true → (x.mulIso s).hom ≫ φ' W hW =
          M.map s (φ' T (hW.left s)) (φ' U (hW.right s)) ≫ (y.mulIso s).hom := by
      intro T U W s hW hT
      have hU : ¬ U t = true := by simp [isColourSum_apply_right s hT]
      let rT := isColourSum_removeColour hT
      let rW := isColourSum_removeColour (isColourSum_apply s hT)
      let s' := isColourSum_removeColour_left s hT
      rw [← cancel_epi (M.map s (x.mulIso rT).hom (𝟙 (x.obj U))), x.mulIso_α_assoc rT s s' rW,
        top hW (isColourSum_apply s hT), ← M.map_comp_right'_assoc,
        h₂ s' (ColourBelow.removeColour (t := t) hW), M.map_comp_right, Category.assoc,
        ← M.α_naturality_assoc, ← M.map_comp_left'_assoc, top (hW.left s) hT, old (hW.right s) hU,
        M.map_comp_left_assoc, y.mulIso_α rT s s' rW]
    refine ⟨φ', fun {E} hE hb => ?_, fun {T U W} s hW => ?_, fun i hi => ?_⟩
    · rw [old hb (by simp [hE t]), h₁]
    · by_cases hT : T t = true
      · exact first s hW hT
      · by_cases hU : U t = true
        · rw [← x.mulIso_σ s s.symm, Category.assoc, first s.symm hW hU, ← Category.assoc,
            ← M.σ_naturality, Category.assoc, y.mulIso_σ]
        · have hW' : ¬ W t = true := by simp [(s t).2, hT, hU]
          rw [old hW hW', old (hW.left s) hT, old (hW.right s) hU, h₂]
    · by_cases h : i = t
      · subst h
        have ht : singleColour t t = true := by simp [singleColour]
        have hE : IsColourEmpty (removeColour t (singleColour t)) := fun j => by
          simp [removeColour, singleColour]
        rw [← cancel_epi (x.mulIso (isColourSum_removeColour ht)).hom, top hi ht,
          ← cancel_epi (M.map _ (𝟙 _) (x.oneIso hE).hom), ← M.map_comp_right'_assoc, h₁ hE,
          x.mulIso_ρ_assoc, ← M.map_id_comp_id_map, Category.assoc, y.mulIso_ρ, M.ρ_naturality]
      · exact (old hi (by simpa [singleColour] using fun h' => h h'.symm)).trans (h₃ i _)

instance : (atoms M).Full where
  map_surjective {x y} f := by
    obtain ⟨φ, h₁, h₂, h₃⟩ := exists_extension (x := x) (y := y) f n le_rfl
    exact ⟨⟨fun S => φ S (colourBelow S), fun s => h₂ s _, fun hE => h₁ hE _⟩,
      funext fun t => h₃ t _⟩

end Family

/-! ### Existence of families -/

section

variable {T U V TU UV TV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
  (c : IsColourSum U V UV) (d : IsColourSum T UV W) (e : IsColourSum UV T W)
  (f : IsColourSum U T TU) (g : IsColourSum T V TV) (p : IsColourSum U TV W)
  (q : IsColourSum V T TV) {X : C T} {Y : C U} {Z : C V} {XY : C TU} {YZ : C UV} {XZ : C TV}
  {A : C W} {ma : M.obj a X Y ⟶ XY} {mb : M.obj b XY Z ⟶ A} {mc : M.obj c Y Z ⟶ YZ}
  {md : M.obj d X YZ ⟶ A} {me : M.obj e YZ X ⟶ A} {mf : M.obj f Y X ⟶ XY}
  {mg : M.obj g X Z ⟶ XZ} {mp : M.obj p Y XZ ⟶ A} {mq : M.obj q Z X ⟶ XZ}

include M

/-- Associativity of products of three objects, from that of two other orders. -/
theorem assoc_of_hexagon (hf : (M.σ a f X Y).hom ≫ mf = ma) (he : (M.σ d e X YZ).hom ≫ me = md)
    (hq : (M.σ g q X Z).hom ≫ mq = mg)
    (h₁ : M.map e mc (𝟙 X) ≫ me = (M.α c e q p Y Z X).hom ≫ M.map p (𝟙 Y) mq ≫ mp)
    (h₂ : M.map b mf (𝟙 Z) ≫ mb = (M.α f b g p Y X Z).hom ≫ M.map p (𝟙 Y) mg ≫ mp) :
    M.map b ma (𝟙 Z) ≫ mb = (M.α a b c d X Y Z).hom ≫ M.map d (𝟙 X) mc ≫ md := by
  rw [← he, M.σ_naturality_assoc, h₁, M.hexagon_assoc a b c d e f g p q, ← M.map_comp_right_assoc,
    hq, ← h₂, ← M.map_comp_left_assoc, hf]

/-- Associativity of products of three objects, from that of two other orders. -/
theorem assoc_of_hexagon' (hf : (M.σ a f X Y).hom ≫ mf = ma) (he : (M.σ d e X YZ).hom ≫ me = md)
    (hq : (M.σ g q X Z).hom ≫ mq = mg)
    (h₁ : M.map b ma (𝟙 Z) ≫ mb = (M.α a b c d X Y Z).hom ≫ M.map d (𝟙 X) mc ≫ md)
    (h₂ : M.map b mf (𝟙 Z) ≫ mb = (M.α f b g p Y X Z).hom ≫ M.map p (𝟙 Y) mg ≫ mp) :
    M.map e mc (𝟙 X) ≫ me = (M.α c e q p Y Z X).hom ≫ M.map p (𝟙 Y) mq ≫ mp := by
  rw [← cancel_epi (M.σ d e X (M.obj c Y Z)).hom, ← cancel_epi (M.α a b c d X Y Z).hom,
    ← M.σ_naturality_assoc, he, ← h₁, M.hexagon_assoc a b c d e f g p q, ← M.map_comp_right_assoc,
    hq, ← h₂, ← M.map_comp_left_assoc, hf]

end

/-- Objects of degree one have products of all degrees, defined by splitting off the last factor. -/
theorem exists_objects (x : ∀ t : Fin n, C (singleColour t)) :
    ∀ b ≤ n, ∃ e : ∀ S, ColourBelow b S → C S,
      (∀ {E : Fin n → Bool} (hE : IsColourEmpty E) (hb : ColourBelow b E),
        Nonempty (M.one hE ≅ e E hb)) ∧
      ∀ {t : Fin n} {S : Fin n → Bool} (h : S t = true) (hb : ColourBelow b S)
        (_ : ColourBelow (t + 1) S) (hb' : ColourBelow b (removeColour t S)),
        Nonempty
          (M.obj (isColourSum_removeColour h) (x t) (e (removeColour t S) hb') ≅ e S hb) := by
  intro b
  induction b with
  | zero =>
    exact fun _ => ⟨fun _ hS => M.one hS.isColourEmpty, fun _ _ => ⟨Iso.refl _⟩,
      fun {t S} h hb => absurd h (by simp [hb t t.1.zero_le])⟩
  | succ b ih =>
    intro hb
    obtain ⟨e, h₁, h₂⟩ := ih (Nat.le_of_succ_le hb)
    let t : Fin n := ⟨b, hb⟩
    have hS' : ∀ {S : Fin n → Bool}, ColourBelow (b + 1) S → ¬ S t = true → ColourBelow b S :=
      fun hS h => hS.of_succ fun i hi => by simpa [show i = t from Fin.ext hi] using h
    let e' : ∀ S, ColourBelow (b + 1) S → C S := fun S hS =>
      if h : S t = true then
        M.obj (isColourSum_removeColour h) (x t)
          (e (removeColour t S) (ColourBelow.removeColour (t := t) hS))
      else e S (hS' hS h)
    have old : ∀ {S : Fin n → Bool} (hS : ColourBelow (b + 1) S) (h : ¬ S t = true),
        e' S hS = e S (hS' hS h) := fun hS h => dif_neg h
    refine ⟨e', fun {E} hE hb => ?_, fun {i S} h hS hi hb' => ?_⟩
    · rw [old hb (by simp [hE t])]
      exact h₁ hE _
    · by_cases hit : i = t
      · subst hit
        rw [show e' S hS = _ from dif_pos h, old hb' (by simp [removeColour_self])]
        exact ⟨Iso.refl _⟩
      · have ht : ¬ S t = true := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hit) with h' | h'
          · simp [hi t h']
          · exact absurd h (by simp [hS i h'])
        rw [old hS ht, old hb' (by simp [removeColour, ht])]
        exact h₂ h _ hi _

/-- Products of the objects of all degrees that are built from objects of degree one. -/
theorem exists_products {x : ∀ t : Fin n, C (singleColour t)} {e : ∀ S, C S}
    (o : ∀ {E : Fin n → Bool} (hE : IsColourEmpty E), M.one hE ≅ e E)
    (j : ∀ {t : Fin n} {S : Fin n → Bool} (h : S t = true), ColourBelow (t + 1) S →
      (M.obj (isColourSum_removeColour h) (x t) (e (removeColour t S)) ≅ e S)) :
    ∀ b ≤ n, ∃ p : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W), ColourBelow b W →
        (M.obj s (e T) (e U) ≅ e W),
      (∀ {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
        (c : IsColourSum U V UV) (d : IsColourSum T UV W) (hW : ColourBelow _ W),
        M.map b (p a (hW.left b)).hom (𝟙 (e V)) ≫ (p b hW).hom =
          (M.α a b c d (e T) (e U) (e V)).hom ≫ M.map d (𝟙 (e T)) (p c (hW.right d)).hom ≫
            (p d hW).hom) ∧
      (∀ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W)
        (hW : ColourBelow _ W), (M.σ a b (e T) (e U)).hom ≫ (p b hW).hom = (p a hW).hom) ∧
      ∀ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S)
        (hS : ColourBelow _ S),
        M.map a (o hE).hom (𝟙 (e S)) ≫ (p a hS).hom = (M.υ hE a (e S)).hom := by
  intro b
  induction b with
  | zero =>
    intro _
    have eq₀ : ∀ {W : Fin n → Bool}, ColourBelow 0 W → W = fun _ => false :=
      fun h => funext h.isColourEmpty
    let p : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W), ColourBelow 0 W →
        (M.obj s (e T) (e U) ≅ e W) := fun {T U W} s h => by
      have hU := eq₀ (h.right s)
      have hW := eq₀ h
      subst hU hW
      exact M.mapIso s (o (h.left s).isColourEmpty).symm (Iso.refl _) ≪≫ M.υ _ s _
    have hp : ∀ {E : Fin n → Bool} (s : IsColourSum E E E) (hE : IsColourEmpty E)
        (h : ColourBelow 0 E),
        M.map s (o hE).hom (𝟙 (e E)) ≫ (p s h).hom = (M.υ hE s (e E)).hom := by
      intro E s hE h
      have hE' := eq₀ h
      subst hE'
      rw [show p s h = M.mapIso s (o hE).symm (Iso.refl _) ≪≫ M.υ hE s (e _) from rfl,
        Iso.trans_hom, mapIso_hom, Iso.symm_hom, Iso.refl_hom, ← M.map_comp_assoc, Iso.hom_inv_id,
        Category.comp_id, M.map_id, Category.id_comp]
    refine ⟨@p, fun {T U V TU UV W} a b c d hW => ?_, fun {T U W} a b hW => ?_,
      fun {E S} hE a hS => ?_⟩
    · have hE := hW.isColourEmpty
      have e₁ := eq₀ (hW.left d)
      have e₂ := eq₀ (hW.left b)
      have e₃ := eq₀ (hW.right b)
      have e₄ := eq₀ (hW.right d)
      have e₅ := eq₀ ((hW.right d).left c)
      have e₆ := eq₀ hW
      subst e₁ e₂ e₃ e₄ e₅ e₆
      have hp' := hp a hE hW
      rw [← cancel_epi (M.map a (M.map a (o hE).hom (𝟙 (e _))) (𝟙 (e _))), ← M.map_comp_left_assoc,
        hp', M.α_naturality_assoc, M.map_id, M.map_id_comp_id_map_assoc,
        ← M.id_map_comp_map_id_assoc (f := (o hE).hom), hp', M.υ_naturality, M.α_υ_assoc]
    · have hE := hW.isColourEmpty
      have e₁ := eq₀ (hW.left a)
      have e₂ := eq₀ (hW.right a)
      have e₃ := eq₀ hW
      subst e₁ e₂ e₃
      have hp' := hp a hE hW
      rw [← cancel_epi (M.map a (o hE).hom (o hE).hom), M.σ_naturality_assoc,
        ← M.id_map_comp_map_id_assoc, hp', M.υ_naturality, ← Category.assoc]
      exact congrArg (· ≫ (o hE).hom) (M.ρ_one hE a)
    · have e₁ := eq₀ (hS.left a)
      have e₂ := eq₀ hS
      subst e₁ e₂
      exact hp a hE hS
  | succ b ih =>
    intro hb
    obtain ⟨p, h₁, h₂, h₃⟩ := ih (Nat.le_of_succ_le hb)
    let t : Fin n := ⟨b, hb⟩
    have hS' : ∀ {S : Fin n → Bool}, ColourBelow (b + 1) S → ¬ S t = true → ColourBelow b S :=
      fun hS h => hS.of_succ fun i hi => by simpa [show i = t from Fin.ext hi] using h
    have hW' : ∀ {T U W : Fin n → Bool}, IsColourSum T U W → ¬ T t = true → ¬ U t = true →
        ¬ W t = true := fun s hT hU => by simp [(s t).2, hT, hU]
    obtain ⟨first, hfirst⟩ : ∃ first : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W)
        (_ : T t = true) (_ : ColourBelow (b + 1) W), M.obj s (e T) (e U) ≅ e W,
        ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hT : T t = true)
          (hW : ColourBelow (b + 1) W),
          M.map s (j hT (hW.left s)).hom (𝟙 (e U)) ≫ (first s hT hW).hom =
            (M.α (isColourSum_removeColour hT) s (isColourSum_removeColour_left s hT)
              (isColourSum_removeColour (isColourSum_apply s hT)) _ _ _).hom ≫
              M.map _ (𝟙 _) (p (isColourSum_removeColour_left s hT)
                (ColourBelow.removeColour (t := t) hW)).hom ≫
                (j (isColourSum_apply s hT) hW).hom := by
      refine ⟨fun {T U W} s hT hW => M.mapIso s (j hT (hW.left s)).symm (Iso.refl (e U)) ≪≫
        M.α (isColourSum_removeColour hT) s (isColourSum_removeColour_left s hT)
          (isColourSum_removeColour (isColourSum_apply s hT)) _ _ _ ≪≫
          M.mapIso _ (Iso.refl _) (p (isColourSum_removeColour_left s hT)
            (ColourBelow.removeColour (t := t) hW)) ≪≫ j (isColourSum_apply s hT) hW,
        fun {T U W} s hT hW => ?_⟩
      simp only [Iso.trans_hom, mapIso_hom, Iso.symm_hom, Iso.refl_hom]
      rw [← M.map_comp_left_assoc, Iso.hom_inv_id, M.map_id, Category.id_comp]
    obtain ⟨p', hp₁, hp₂, hp₃⟩ : ∃ p' : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W),
        ColourBelow (b + 1) W → (M.obj s (e T) (e U) ≅ e W),
        (∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hT : T t = true)
          (hW : ColourBelow (b + 1) W), p' s hW = first s hT hW) ∧
        (∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hU : U t = true)
          (hW : ColourBelow (b + 1) W), p' s hW = M.σ s s.symm _ _ ≪≫ first s.symm hU hW) ∧
        ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) (hT : ¬ T t = true) (hU : ¬ U t = true)
          (hW : ColourBelow (b + 1) W), p' s hW = p s (hS' hW (hW' s hT hU)) :=
      ⟨fun {T U W} s hW =>
        if hT : T t = true then first s hT hW
        else if hU : U t = true then M.σ s s.symm _ _ ≪≫ first s.symm hU hW
        else p s (hS' hW (hW' s hT hU)),
        fun s hT hW => dif_pos hT,
        fun s hU hW => (dif_neg (by simp [isColourSum_apply_right s.symm hU])).trans (dif_pos hU),
        fun s hT hU hW => (dif_neg hT).trans (dif_neg hU)⟩
    have hσ : ∀ {T U W : Fin n → Bool} (a : IsColourSum T U W) (c : IsColourSum U T W)
        (hW : ColourBelow (b + 1) W),
        (M.σ a c (e T) (e U)).hom ≫ (p' c hW).hom = (p' a hW).hom := by
      intro T U W a c hW
      by_cases hT : T t = true
      · rw [hp₂ c hT hW, hp₁ a hT hW, Iso.trans_hom, M.σ_σ_assoc]
      · by_cases hU : U t = true
        · rw [hp₁ c hU hW, hp₂ a hU hW, Iso.trans_hom]
        · rw [hp₃ c hU hT hW, hp₃ a hT hU hW, h₂]
    have hα₁ : ∀ {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
        (c : IsColourSum U V UV) (d : IsColourSum T UV W) (hW : ColourBelow _ W), T t = true →
        M.map b (p' a (hW.left b)).hom (𝟙 (e V)) ≫ (p' b hW).hom =
          (M.α a b c d (e T) (e U) (e V)).hom ≫ M.map d (𝟙 (e T)) (p' c (hW.right d)).hom ≫
            (p' d hW).hom := by
      intro T U V TU UV W a b c d hW hT
      have hTU := isColourSum_apply a hT
      have hU : ¬ U t = true := by simp [isColourSum_apply_right a hT]
      have hV : ¬ V t = true := by simp [isColourSum_apply_right b hTU]
      let a' := isColourSum_removeColour_left a hT
      let b' := isColourSum_removeColour_left b hTU
      let d' := isColourSum_removeColour_left d hT
      let rT := isColourSum_removeColour hT
      let rTU := isColourSum_removeColour hTU
      let rW := isColourSum_removeColour (isColourSum_apply d hT)
      rw [hp₁ a hT, hp₁ b hTU, hp₃ c hU hV, hp₁ d hT,
        ← cancel_epi (M.map b (M.map a (j hT ((hW.left b).left a)).hom (𝟙 (e U))) (𝟙 (e V))),
        ← M.map_comp_left_assoc, hfirst a hT, M.map_comp_left_assoc, M.map_comp_left_assoc,
        hfirst b hTU, M.α_naturality_assoc, ← M.map_comp_right_assoc, h₁ a' b' c d',
        M.map_comp_right_assoc, M.map_comp_right_assoc, M.α_naturality_assoc, M.map_id,
        M.map_id_comp_id_map_assoc, ← M.id_map_comp_map_id_assoc (f := (j hT _).hom), hfirst d hT,
        M.α_naturality_right_assoc, M.pentagon_assoc]
    have hα₂ : ∀ {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
        (c : IsColourSum U V UV) (d : IsColourSum T UV W) (hW : ColourBelow _ W), U t = true →
        M.map b (p' a (hW.left b)).hom (𝟙 (e V)) ≫ (p' b hW).hom =
          (M.α a b c d (e T) (e U) (e V)).hom ≫ M.map d (𝟙 (e T)) (p' c (hW.right d)).hom ≫
            (p' d hW).hom := by
      intro T U V TU UV W a b c d hW hU
      obtain ⟨TV, g, q⟩ := exists_isColourSum_middle a b
      exact M.assoc_of_hexagon a b c d d.symm a.symm g q g.symm (hσ a a.symm _) (hσ d d.symm _)
        (hσ g g.symm (hW.right q)) (hα₁ c d.symm g.symm q hW hU) (hα₁ a.symm b g q hW hU)
    refine ⟨@p', fun {T U V TU UV W} a b c d hW => ?_, hσ, fun {E S} hE a hS => ?_⟩
    · by_cases hT : T t = true
      · exact hα₁ a b c d hW hT
      by_cases hU : U t = true
      · exact hα₂ a b c d hW hU
      by_cases hV : V t = true
      · obtain ⟨TV, g, q⟩ := exists_isColourSum_middle a b
        exact M.assoc_of_hexagon' g.symm q.symm a b.symm b g c.symm d c (hσ g.symm g _)
          (hσ b.symm b _) (hσ c.symm c _) (hα₁ g.symm q.symm a b.symm hW hV)
          (hα₂ g q.symm c.symm d hW hV)
      · rw [hp₃ a hT hU, hp₃ b (hW' a hT hU) hV, hp₃ c hU hV, hp₃ d hT (hW' c hU hV), h₁]
    · have hEt : ¬ E t = true := by simp [hE t]
      by_cases hSt : S t = true
      · let a' := isColourSum_removeColour_left a.symm hSt
        have hρ : M.map a' (𝟙 (e (removeColour t S))) (o hE).hom ≫
            (p a' (ColourBelow.removeColour (t := t) hS)).hom =
              (M.ρ hE a' (e (removeColour t S))).hom := by
          rw [← h₂ a' a'.symm, M.σ_naturality_assoc a' a'.symm, h₃, ρ, Iso.trans_hom]
        rw [hp₂ a hSt, Iso.trans_hom, M.σ_naturality_assoc, ← M.σ_ρ hE a a.symm, cancel_epi,
          ← cancel_epi (M.map a.symm (j hSt hS).hom (𝟙 (M.one hE))), M.map_id_comp_id_map_assoc,
          ← M.id_map_comp_map_id_assoc, hfirst, M.α_naturality_right_assoc,
          ← M.map_comp_right_assoc, hρ, M.α_ρ_assoc, M.ρ_naturality]
      · rw [hp₃ a hEt hSt, h₃]

instance : (Family.atoms M).EssSurj where
  mem_essImage x := by
    obtain ⟨e, h₁, h₂⟩ := M.exists_objects x n le_rfl
    let o : ∀ {E : Fin n → Bool} (hE : IsColourEmpty E), M.one hE ≅ e E (colourBelow E) :=
      fun hE => (h₁ hE (colourBelow _)).some
    let j : ∀ {t : Fin n} {S : Fin n → Bool} (h : S t = true) (_ : ColourBelow (t + 1) S),
        M.obj (isColourSum_removeColour h) (x t) (e (removeColour t S) (colourBelow _)) ≅
          e S (colourBelow S) := fun h ht => (h₂ h (colourBelow _) ht (colourBelow _)).some
    obtain ⟨p, hα, hσ, hυ⟩ := M.exists_products (e := fun S => e S (colourBelow S)) o j n le_rfl
    let y : M.Family :=
      { obj := fun S => e S (colourBelow S)
        mulIso := fun s => p s (colourBelow _)
        oneIso := o
        mulIso_α := fun a b c d => hα a b c d _
        mulIso_σ := fun a b => hσ a b _
        mulIso_υ := fun hE a => hυ hE a _ }
    have i : ∀ t, y.obj (singleColour t) ≅ x t := fun t =>
      have ht : singleColour t t = true := by simp [singleColour]
      have hE : IsColourEmpty (removeColour t (singleColour t)) := fun j => by
        simp [removeColour, singleColour]
      (j ht fun i hi => by simpa [singleColour] using Fin.ne_of_gt hi).symm ≪≫
        M.mapIso _ (Iso.refl _) (o hE).symm ≪≫ M.ρ hE _ (x t)
    exact ⟨y, ⟨Pi.isoMk i⟩⟩

end ColourTensor

end ComparisonTheorems.TCPresentation.Points
