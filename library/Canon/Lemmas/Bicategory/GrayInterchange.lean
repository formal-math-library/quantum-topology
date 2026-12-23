import Canon.CategoryTheory.Bicategory.Monoidal.Gray

/-!
# The inverse interchange isomorphisms of a Gray monoid

The interchange isomorphism of a Gray monoid at `f` and `g` goes from the composite
`(f ⊗ b) ≫ (a' ⊗ g)` to the composite `(a ⊗ g) ≫ (f ⊗ b')`.  This file proves that it is an
identity when `f` or `g` is an identity 1-morphism, and that the inverse isomorphisms satisfy
the laws of the interchange isomorphisms read in the other direction.

## Main results

* `CategoryTheory.Bicategory.eq_eqToHom_of_pasting_left`, `eq_eqToHom_of_pasting_right`: an
  invertible 2-morphism past an identity 1-morphism that is its own pasting is an identity.
* `CategoryTheory.Bicategory.GrayMonoid.interchange_id_left`, `interchange_id_right`: the
  interchange isomorphism with an identity 1-morphism is an identity.
* `CategoryTheory.Bicategory.GrayMonoid.interchange_inv_comp_left`, `interchange_inv_comp_right`,
  `interchange_inv_naturality_left`, `interchange_inv_naturality_right`,
  `leftTensor_interchange_inv`, `rightTensor_interchange_inv`, `interchange_middle_inv`: the
  laws of the inverse interchange isomorphisms.
-/

namespace CategoryTheory.Bicategory

universe w v u

section Transport

variable {B : Type u} [Bicategory.{w, v} B]

/-- Functors into categories of 1-morphisms which are equal over equalities of objects have
equal values on objects. -/
theorem obj_heq_of_heq {C : Type*} [Category C] {X X' Y Y' : B} (hX : X = X') (hY : Y = Y')
    {F : C ⥤ (X ⟶ Y)} {G : C ⥤ (X' ⟶ Y')} (h : HEq F G) (c : C) : HEq (F.obj c) (G.obj c) := by
  subst hX hY
  rw [eq_of_heq h]

/-- Functors into categories of 1-morphisms which are equal over equalities of objects have
equal values on morphisms. -/
theorem map_heq_of_heq {C : Type*} [Category C] {X X' Y Y' : B} (hX : X = X') (hY : Y = Y')
    {F : C ⥤ (X ⟶ Y)} {G : C ⥤ (X' ⟶ Y')} (h : HEq F G) {c c' : C} (α : c ⟶ c') :
    HEq (F.map α) (G.map α) := by
  subst hX hY
  rw [eq_of_heq h]

/-- Composites of 1-morphisms which are equal over equalities of objects are equal. -/
theorem comp_heq_comp {X X' Y Y' Z Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- 2-isomorphisms whose 2-morphisms are equal over equalities of objects and of 1-morphisms
have equal inverses. -/
theorem inv_heq_of_hom_heq {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') (e : f ≅ g) (e' : f' ≅ g')
    (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl : e = e' := Iso.ext (eq_of_heq h)
  rfl

/-- A 2-isomorphism whose 2-morphism is the identity of an equality of 1-morphisms has the
identity of the inverse equality as its inverse. -/
theorem inv_eq_eqToHom {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (h : f = g)
    (he : e.hom = eqToHom h) : e.inv = eqToHom h.symm := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id, he, eqToHom_trans, eqToHom_refl]

variable [Bicategory.Strict B]

/-- In a strict bicategory let `φ` be an invertible 2-morphism from `u ≫ l` to `l ≫ u'`, where
`u` and `u'` are identity 1-morphisms.  If the 2-morphism from `(u ≫ u) ≫ l` to
`l ≫ (u' ≫ u')` pasted from two copies of `φ` is `φ` again, then `φ` is an identity
2-morphism. -/
theorem eq_eqToHom_of_pasting_left {X Y : B} {u : X ⟶ X} {u' : Y ⟶ Y} {l : X ⟶ Y}
    (hu : u = 𝟙 X) (hu' : u' = 𝟙 Y) (φ : u ≫ l ≅ l ≫ u')
    (h₁ : (u ≫ u) ≫ l = u ≫ l) (h₂ : l ≫ u' = l ≫ u' ≫ u')
    (h : eqToHom h₁ ≫ φ.hom ≫ eqToHom h₂ =
      (α_ u u l).hom ≫ (u ◁ φ.hom) ≫ (α_ u l u').inv ≫ (φ.hom ▷ u') ≫ (α_ l u' u').hom) :
    φ.hom = eqToHom (by rw [hu, hu', Strict.id_comp, Strict.comp_id]) := by
  subst hu hu'
  simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  have h' := congrArg (fun t => eqToHom h₁.symm ≫ t ≫ eqToHom h₂.symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  have h'' := (cancel_epi φ.hom).1 ((Category.comp_id φ.hom).trans h')
  rw [← cancel_epi (eqToHom (show l ≫ 𝟙 Y = 𝟙 X ≫ l by rw [Strict.id_comp, Strict.comp_id])),
    ← h'', eqToHom_trans, eqToHom_refl]

/-- In a strict bicategory let `φ` be an invertible 2-morphism from `r ≫ u'` to `u ≫ r`, where
`u` and `u'` are identity 1-morphisms.  If the 2-morphism from `r ≫ (u' ≫ u')` to
`(u ≫ u) ≫ r` pasted from two copies of `φ` is `φ` again, then `φ` is an identity
2-morphism. -/
theorem eq_eqToHom_of_pasting_right {X Y : B} {u : X ⟶ X} {u' : Y ⟶ Y} {r : X ⟶ Y}
    (hu : u = 𝟙 X) (hu' : u' = 𝟙 Y) (φ : r ≫ u' ≅ u ≫ r)
    (h₁ : r ≫ u' ≫ u' = r ≫ u') (h₂ : u ≫ r = (u ≫ u) ≫ r)
    (h : eqToHom h₁ ≫ φ.hom ≫ eqToHom h₂ =
      (α_ r u' u').inv ≫ (φ.hom ▷ u') ≫ (α_ u r u').hom ≫ (u ◁ φ.hom) ≫ (α_ u u r).inv) :
    φ.hom = eqToHom (by rw [hu, hu', Strict.id_comp, Strict.comp_id]) := by
  subst hu hu'
  simp only [id_whiskerLeft, whiskerRight_id, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  have h' := congrArg (fun t => eqToHom h₁.symm ≫ t ≫ eqToHom h₂.symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  have h'' := (cancel_epi φ.hom).1 ((Category.comp_id φ.hom).trans h')
  rw [← cancel_epi (eqToHom (show 𝟙 X ≫ r = r ≫ 𝟙 Y by rw [Strict.id_comp, Strict.comp_id])),
    ← h'', eqToHom_trans, eqToHom_refl]

end Transport

namespace GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- The interchange isomorphisms of equal 1-morphisms on the left agree. -/
theorem interchange_hom_congr_left {a a' b b' : B} {f f' : a ⟶ a'} (h : f = f') (g : b ⟶ b') :
    (M.interchange f g).hom =
      eqToHom (by rw [h]) ≫ (M.interchange f' g).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The interchange isomorphisms of equal 1-morphisms on the right agree. -/
theorem interchange_hom_congr_right {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'} (h : g = g') :
    (M.interchange f g).hom =
      eqToHom (by rw [h]) ≫ (M.interchange f g').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The interchange isomorphism of an identity 1-morphism with any 1-morphism is an identity
2-morphism. -/
theorem interchange_id_left (a : B) {b b' : B} (g : b ⟶ b') :
    (M.interchange (𝟙 a) g).hom = eqToHom (by
      rw [M.rightTensor_id, M.rightTensor_id, Strict.id_comp, Strict.comp_id]) := by
  have h₁ : ((M.rightTensor b).obj (𝟙 a) ≫ (M.rightTensor b).obj (𝟙 a)) ≫ (M.leftTensor a).obj g =
      (M.rightTensor b).obj (𝟙 a) ≫ (M.leftTensor a).obj g := by
    rw [M.rightTensor_id, Strict.id_comp]
  have h₂ : (M.leftTensor a).obj g ≫ (M.rightTensor b').obj (𝟙 a) =
      (M.leftTensor a).obj g ≫ (M.rightTensor b').obj (𝟙 a) ≫ (M.rightTensor b').obj (𝟙 a) := by
    rw [M.rightTensor_id, Strict.id_comp]
  refine eq_eqToHom_of_pasting_left (M.rightTensor_id b a) (M.rightTensor_id b' a)
    (M.interchange (𝟙 a) g) h₁ h₂ ?_
  have h := M.interchange_comp_left (𝟙 a) (𝟙 a) g
  rw [M.interchange_hom_congr_left (Strict.id_comp (𝟙 a)) g] at h
  have h' := congrArg (fun t => eqToHom (by rw [M.rightTensor_comp]) ≫ t ≫
    eqToHom (by rw [M.rightTensor_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- The interchange isomorphism of any 1-morphism with an identity 1-morphism is an identity
2-morphism. -/
theorem interchange_id_right {a a' : B} (f : a ⟶ a') (b : B) :
    (M.interchange f (𝟙 b)).hom = eqToHom (by
      rw [M.leftTensor_id, M.leftTensor_id, Strict.id_comp, Strict.comp_id]) := by
  have h₁ : (M.rightTensor b).obj f ≫ (M.leftTensor a').obj (𝟙 b) ≫ (M.leftTensor a').obj (𝟙 b) =
      (M.rightTensor b).obj f ≫ (M.leftTensor a').obj (𝟙 b) := by
    rw [M.leftTensor_id, Strict.id_comp]
  have h₂ : (M.leftTensor a).obj (𝟙 b) ≫ (M.rightTensor b).obj f =
      ((M.leftTensor a).obj (𝟙 b) ≫ (M.leftTensor a).obj (𝟙 b)) ≫ (M.rightTensor b).obj f := by
    simp only [M.leftTensor_id, Strict.id_comp]
  refine eq_eqToHom_of_pasting_right (M.leftTensor_id a b) (M.leftTensor_id a' b)
    (M.interchange f (𝟙 b)) h₁ h₂ ?_
  have h := M.interchange_comp_right f (𝟙 b) (𝟙 b)
  rw [M.interchange_hom_congr_right f (Strict.id_comp (𝟙 b))] at h
  have h' := congrArg (fun t => eqToHom (by rw [M.leftTensor_comp]) ≫ t ≫
    eqToHom (by rw [M.leftTensor_comp])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- The inverse of the interchange isomorphism of an identity 1-morphism with any 1-morphism is
an identity 2-morphism. -/
theorem interchange_id_left_inv (a : B) {b b' : B} (g : b ⟶ b') :
    (M.interchange (𝟙 a) g).inv = eqToHom (by
      rw [M.rightTensor_id, M.rightTensor_id, Strict.id_comp, Strict.comp_id]) :=
  inv_eq_eqToHom _ _ (M.interchange_id_left a g)

/-- The inverse of the interchange isomorphism of any 1-morphism with an identity 1-morphism is
an identity 2-morphism. -/
theorem interchange_id_right_inv {a a' : B} (f : a ⟶ a') (b : B) :
    (M.interchange f (𝟙 b)).inv = eqToHom (by
      rw [M.leftTensor_id, M.leftTensor_id, Strict.id_comp, Strict.comp_id]) :=
  inv_eq_eqToHom _ _ (M.interchange_id_right f b)

/-- The inverse interchange isomorphisms are natural in the first 1-morphism. -/
theorem interchange_inv_naturality_left {a a' b b' : B} {f f' : a ⟶ a'} (η : f ⟶ f')
    (g : b ⟶ b') :
    ((M.leftTensor a).obj g ◁ (M.rightTensor b').map η) ≫ (M.interchange f' g).inv =
      (M.interchange f g).inv ≫ ((M.rightTensor b).map η ▷ (M.leftTensor a').obj g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (M.interchange_naturality_left η g).symm

/-- The inverse interchange isomorphisms are natural in the second 1-morphism. -/
theorem interchange_inv_naturality_right {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'}
    (θ : g ⟶ g') :
    ((M.leftTensor a).map θ ▷ (M.rightTensor b').obj f) ≫ (M.interchange f g').inv =
      (M.interchange f g).inv ≫ ((M.rightTensor b).obj f ◁ (M.leftTensor a').map θ) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (M.interchange_naturality_right f θ).symm

/-- The inverse interchange isomorphism of a composite in the first argument. -/
theorem interchange_inv_comp_left {a a' a'' b b' : B} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') :
    (M.interchange (f ≫ f') g).inv = eqToHom (by rw [M.rightTensor_comp]) ≫ (α_ _ _ _).inv ≫
      ((M.interchange f g).inv ▷ (M.rightTensor b').obj f') ≫ (α_ _ _ _).hom ≫
      ((M.rightTensor b).obj f ◁ (M.interchange f' g).inv) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [M.rightTensor_comp]) := by
  rw [← cancel_epi (M.interchange (f ≫ f') g).hom, Iso.hom_inv_id, M.interchange_comp_left]
  simp

/-- The inverse interchange isomorphism of a composite in the second argument. -/
theorem interchange_inv_comp_right {a a' b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') :
    (M.interchange f (g ≫ g')).inv = eqToHom (by rw [M.leftTensor_comp]) ≫ (α_ _ _ _).hom ≫
      ((M.leftTensor a).obj g ◁ (M.interchange f g').inv) ≫ (α_ _ _ _).inv ≫
      ((M.interchange f g).inv ▷ (M.leftTensor a').obj g') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [M.leftTensor_comp]) := by
  rw [← cancel_epi (M.interchange f (g ≫ g')).hom, Iso.hom_inv_id, M.interchange_comp_right]
  simp

/-- Tensoring twice on the left is tensoring with the tensor product, on 1-morphisms. -/
theorem leftTensor_tensor_obj (a b : B) {x y : B} (f : x ⟶ y) :
    HEq ((M.leftTensor a).obj ((M.leftTensor b).obj f))
      ((M.leftTensor (M.tensorObj a b)).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc a b x).symm (M.tensorObj_assoc a b y).symm
    (M.leftTensor_tensor a b x y) f

/-- Tensoring twice on the right is tensoring with the tensor product, on 1-morphisms. -/
theorem rightTensor_tensor_obj (a b : B) {x y : B} (f : x ⟶ y) :
    HEq ((M.rightTensor b).obj ((M.rightTensor a).obj f))
      ((M.rightTensor (M.tensorObj a b)).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc x a b) (M.tensorObj_assoc y a b)
    (M.rightTensor_tensor a b x y) f

/-- Tensoring on the left and on the right commute, on 1-morphisms. -/
theorem leftTensor_rightTensor_obj (a b : B) {x y : B} (f : x ⟶ y) :
    HEq ((M.leftTensor a).obj ((M.rightTensor b).obj f))
      ((M.rightTensor b).obj ((M.leftTensor a).obj f)) :=
  obj_heq_of_heq (M.tensorObj_assoc a x b).symm (M.tensorObj_assoc a y b).symm
    (M.leftTensor_rightTensor a b x y) f

/-- Tensoring on the left takes inverse interchange isomorphisms to inverse interchange
isomorphisms. -/
theorem leftTensor_interchange_inv (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq ((M.leftTensor c).map (M.interchange f g).inv)
      (M.interchange ((M.leftTensor c).obj f) g).inv := by
  refine inv_heq_of_hom_heq (M.tensorObj_assoc c a b).symm (M.tensorObj_assoc c a' b').symm ?_ ?_
    ((M.leftTensor c).mapIso (M.interchange f g)) (M.interchange ((M.leftTensor c).obj f) g)
    (M.leftTensor_interchange c f g)
  · rw [M.leftTensor_comp]
    exact comp_heq_comp (M.tensorObj_assoc c a b).symm (M.tensorObj_assoc c a' b).symm
      (M.tensorObj_assoc c a' b').symm (M.leftTensor_rightTensor_obj c b f)
      (M.leftTensor_tensor_obj c a' g)
  · rw [M.leftTensor_comp]
    exact comp_heq_comp (M.tensorObj_assoc c a b).symm (M.tensorObj_assoc c a b').symm
      (M.tensorObj_assoc c a' b').symm (M.leftTensor_tensor_obj c a g)
      (M.leftTensor_rightTensor_obj c b' f)

/-- Tensoring on the right takes inverse interchange isomorphisms to inverse interchange
isomorphisms. -/
theorem rightTensor_interchange_inv (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq ((M.rightTensor c).map (M.interchange f g).inv)
      (M.interchange f ((M.rightTensor c).obj g)).inv := by
  refine inv_heq_of_hom_heq (M.tensorObj_assoc a b c) (M.tensorObj_assoc a' b' c) ?_ ?_
    ((M.rightTensor c).mapIso (M.interchange f g)) (M.interchange f ((M.rightTensor c).obj g))
    (M.rightTensor_interchange c f g)
  · rw [M.rightTensor_comp]
    exact comp_heq_comp (M.tensorObj_assoc a b c) (M.tensorObj_assoc a' b c)
      (M.tensorObj_assoc a' b' c) (M.rightTensor_tensor_obj b c f)
      (M.leftTensor_rightTensor_obj a' c g).symm
  · rw [M.rightTensor_comp]
    exact comp_heq_comp (M.tensorObj_assoc a b c) (M.tensorObj_assoc a b' c)
      (M.tensorObj_assoc a' b' c) (M.leftTensor_rightTensor_obj a c g).symm
      (M.rightTensor_tensor_obj b' c f)

/-- The inverse interchange isomorphisms of `f ⊗ c` with `g` and of `f` with `c ⊗ g` agree. -/
theorem interchange_middle_inv (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (M.interchange ((M.rightTensor c).obj f) g).inv
      (M.interchange f ((M.leftTensor c).obj g)).inv := by
  refine inv_heq_of_hom_heq (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b') ?_ ?_
    (M.interchange ((M.rightTensor c).obj f) g) (M.interchange f ((M.leftTensor c).obj g))
    (M.interchange_middle c f g)
  · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b)
      (M.tensorObj_assoc a' c b') (M.rightTensor_tensor_obj c b f)
      (M.leftTensor_tensor_obj a' c g).symm
  · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a c b')
      (M.tensorObj_assoc a' c b') (M.leftTensor_tensor_obj a c g).symm
      (M.rightTensor_tensor_obj c b' f)

end GrayMonoid

end CategoryTheory.Bicategory
