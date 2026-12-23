/-
Homotopy pullbacks of differential graded symmetric monoidal categories in characteristic zero.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Gradings
import Canon.Lemmas.CategoryTheory.Twisted.PathCategory

/-!
# Homotopy pullbacks of differential graded symmetric monoidal categories

Let `F : A ⥤ C` and `G : B ⥤ C` be monoidal functors with invertible comparison maps between
differential graded symmetric monoidal categories over a field of characteristic `0`. Pairs of
objects with isomorphic images are the objects of a category whose morphisms are pairs of morphisms
with a polynomial path between their images.

## Main definitions

* `CategoryTheory.PathSpan`: the homotopy pullback of `F` and `G`.
* `CategoryTheory.PathSpan.fst`, `CategoryTheory.PathSpan.snd`: the projections.
-/

universe w v u v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory PathForm

section Lift

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- An object of `A` whose image under `F` is joined with `X` by a closed isomorphism. -/
structure ObjectLift (F : DGSymmetricMonoidalFunctor R A C) (X : C) where
  /-- The object. -/
  obj : A
  /-- The isomorphism. -/
  hom : X ⟶ F.obj obj
  hom_mem : closedDegZero C hom
  isIso_hom : IsIso hom

omit [DGSymmetricMonoidalCategory R C] in
/-- Identities are symmetric comparison maps. -/
theorem id_symmetry (X Y : A) : (braiding X Y).hom ≫ 𝟙 _ = 𝟙 _ ≫ (braiding X Y).hom :=
  (Category.comp_id _).trans (Category.id_comp _).symm

namespace ObjectLift

variable {F : DGSymmetricMonoidalFunctor R A C} {X X' Y Y' Z : C}

/-- A morphism `x` of `A` lies over the morphism `f` of `C`. -/
def Over (a : ObjectLift F X) (b : ObjectLift F Y) (f : X ⟶ Y) (x : a.obj ⟶ b.obj) : Prop :=
  f ≫ b.hom = a.hom ≫ F.map x

theorem over_id (a : ObjectLift F X) : Over a a (𝟙 X) (𝟙 a.obj) := by
  rw [Over, F.map_id, Category.id_comp, Category.comp_id]

theorem Over.comp {a : ObjectLift F X} {b : ObjectLift F Y} {c : ObjectLift F Z} {f : X ⟶ Y}
    {g : Y ⟶ Z} {x : a.obj ⟶ b.obj} {y : b.obj ⟶ c.obj} (hf : Over a b f x) (hg : Over b c g y) :
    Over a c (f ≫ g) (x ≫ y) := by
  rw [Over] at hf hg ⊢
  rw [Category.assoc, hg, ← Category.assoc, hf, F.map_comp, Category.assoc]

theorem Over.d {a : ObjectLift F X} {b : ObjectLift F Y} {f : X ⟶ Y} {x : a.obj ⟶ b.obj}
    (h : Over a b f x) : Over a b (ChainDGCategory.d X Y f) (ChainDGCategory.d _ _ x) := by
  rw [Over] at h ⊢
  rw [← d_comp_of_right _ b.hom_mem, h, d_comp_of_left a.hom_mem, F.map_d]

theorem Over.inv {a : ObjectLift F X} {b : ObjectLift F Y} {e : X ≅ Y} {x : a.obj ≅ b.obj}
    (h : Over a b e.hom x.hom) : Over b a e.inv x.inv := by
  rw [Over] at h ⊢
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, ← F.map_comp, x.hom_inv_id, F.map_id,
    Category.comp_id]

variable [hF : ∀ x y, IsIso (F.μ x y)]

/-- The union of two lifts. -/
@[simps]
def union (a : ObjectLift F X) (b : ObjectLift F Y) : ObjectLift F (tensorObj X Y) where
  obj := tensorObj a.obj b.obj
  hom := tensorHom a.hom b.hom ≫ F.μ a.obj b.obj
  hom_mem := (closedDegZero C).comp_mem _ _ (closedDegZero_tensorHom a.hom_mem b.hom_mem)
    (F.μ_mem _ _)
  isIso_hom :=
    have := a.isIso_hom
    have := b.isIso_hom
    have := isIso_tensorHom a.hom_mem b.hom_mem
    inferInstance

theorem Over.union {a : ObjectLift F X} {a' : ObjectLift F X'} {b : ObjectLift F Y}
    {b' : ObjectLift F Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} {x : a.obj ⟶ a'.obj} {y : b.obj ⟶ b'.obj}
    (hf : Over a a' f x) (hg : Over b b' g y) :
    Over (a.union b) (a'.union b') (tensorHom f g) (tensorHom x y) := by
  rw [Over] at hf hg
  show tensorHom f g ≫ tensorHom a'.hom b'.hom ≫ F.μ _ _ =
    (tensorHom a.hom b.hom ≫ F.μ _ _) ≫ F.map (tensorHom x y)
  rw [← Category.assoc, tensorHom_comp_of_right _ _ _ b'.hom_mem.1, hf, hg,
    ← tensorHom_comp_of_left _ _ _ a.hom_mem.1, Category.assoc, Category.assoc, F.μ_natural]

theorem over_associator (a : ObjectLift F X) (b : ObjectLift F Y) (c : ObjectLift F Z) :
    Over ((a.union b).union c) (a.union (b.union c)) (associator X Y Z).hom
      (associator a.obj b.obj c.obj).hom := by
  have h₁ : tensorHom (tensorHom a.hom b.hom ≫ F.μ a.obj b.obj) c.hom =
      tensorHom (tensorHom a.hom b.hom) c.hom ≫ tensorHom (F.μ a.obj b.obj) (𝟙 _) := by
    rw [tensorHom_comp_of_right _ _ _ (id_mem _), Category.comp_id]
  have h₂ : tensorHom a.hom (tensorHom b.hom c.hom ≫ F.μ b.obj c.obj) =
      tensorHom a.hom (tensorHom b.hom c.hom) ≫ tensorHom (𝟙 _) (F.μ b.obj c.obj) := by
    rw [tensorHom_comp_of_left _ _ _ a.hom_mem.1, Category.comp_id]
  show (associator X Y Z).hom ≫ tensorHom a.hom (tensorHom b.hom c.hom ≫ F.μ _ _) ≫ F.μ _ _ =
    (tensorHom (tensorHom a.hom b.hom ≫ F.μ _ _) c.hom ≫ F.μ _ _) ≫ F.map (associator _ _ _).hom
  rw [h₁, h₂, Category.assoc, Category.assoc, Category.assoc, F.associativity, ← Category.assoc,
    ← associator_naturality, Category.assoc]

theorem over_braiding (a : ObjectLift F X) (b : ObjectLift F Y) :
    Over (a.union b) (b.union a) (braiding X Y).hom (braiding a.obj b.obj).hom := by
  show (braiding X Y).hom ≫ tensorHom b.hom a.hom ≫ F.μ _ _ =
    (tensorHom a.hom b.hom ≫ F.μ _ _) ≫ F.map (braiding _ _).hom
  rw [← Category.assoc, ← tensorHom_comp_braiding a.hom_mem b.hom_mem, Category.assoc, F.symmetry,
    Category.assoc]

end ObjectLift

end Lift

open LeftModule (restrictScalarsMonoidalMap)

variable {K : Type w} [Field K] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear K C] [ChainDGCategory K C]
  [DGSymmetricMonoidalCategory K C]

/-- An object of `A` and an object of `B` whose images in `C` are isomorphic. -/
structure PathSpan (F : DGSymmetricMonoidalFunctor K A C)
    (G : DGSymmetricMonoidalFunctor K B C) where
  /-- An object isomorphic to the two images. -/
  mid : PathCategory K C
  /-- The object of `A`. -/
  left : ObjectLift F mid.obj
  /-- The object of `B`. -/
  right : ObjectLift G mid.obj

namespace PathSpan

variable {F : DGSymmetricMonoidalFunctor K A C} {G : DGSymmetricMonoidalFunctor K B C}

/-- The object given by a closed isomorphism between the images of two objects. -/
@[simps]
def ofIso {a : A} {b : B} (e : F.obj a ≅ G.obj b) (he : closedDegZero C e.hom) : PathSpan F G where
  mid := ⟨F.obj a⟩
  left := ⟨a, 𝟙 _, (closedDegZero C).id_mem _, inferInstance⟩
  right := ⟨b, e.hom, he, inferInstance⟩

/-- The values at `0` and `1` of the path of a triple. -/
def values (P Q : PathSpan F G) :
    (P.mid ⟶ Q.mid) × (P.left.obj ⟶ Q.left.obj) × (P.right.obj ⟶ Q.right.obj) →ₗ[K]
      (P.mid.obj ⟶ F.obj Q.left.obj) × (P.mid.obj ⟶ G.obj Q.right.obj) :=
  ((Linear.rightComp K _ Q.left.hom ∘ₗ value 0).prod
    (Linear.rightComp K _ Q.right.hom ∘ₗ value 1)) ∘ₗ LinearMap.fst K _ _

/-- The images of the morphisms of a triple. -/
def images (P Q : PathSpan F G) :
    (P.mid ⟶ Q.mid) × (P.left.obj ⟶ Q.left.obj) × (P.right.obj ⟶ Q.right.obj) →ₗ[K]
      (P.mid.obj ⟶ F.obj Q.left.obj) × (P.mid.obj ⟶ G.obj Q.right.obj) :=
  LinearMap.prodMap (Linear.leftComp K _ P.left.hom ∘ₗ restrictScalarsMonoidalMap F _ _)
    (Linear.leftComp K _ P.right.hom ∘ₗ restrictScalarsMonoidalMap G _ _) ∘ₗ LinearMap.snd K _ _

/-- The pairs of morphisms with a path between their images. -/
abbrev paths (P Q : PathSpan F G) : Submodule K
    ((P.mid ⟶ Q.mid) × (P.left.obj ⟶ Q.left.obj) × (P.right.obj ⟶ Q.right.obj)) :=
  LinearMap.eqLocus (values P Q) (images P Q)

theorem mem_paths {P Q : PathSpan F G} {γ : P.mid ⟶ Q.mid} {x : P.left.obj ⟶ Q.left.obj}
    {y : P.right.obj ⟶ Q.right.obj} : (γ, x, y) ∈ paths P Q ↔
      ObjectLift.Over P.left Q.left (value 0 γ) x ∧ ObjectLift.Over P.right Q.right (value 1 γ) y :=
  Prod.ext_iff

instance : Category (PathSpan F G) where
  Hom P Q := paths P Q
  id P := ⟨(𝟙 P.mid, 𝟙 P.left.obj, 𝟙 P.right.obj), mem_paths.2 ⟨by
    rw [PathCategory.value_id]
    exact P.left.over_id, by
    rw [PathCategory.value_id]
    exact P.right.over_id⟩⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, f.1.2.1 ≫ g.1.2.1, f.1.2.2 ≫ g.1.2.2), mem_paths.2
    ⟨(mem_paths.1 f.2).1.comp (mem_paths.1 g.2).1, (mem_paths.1 f.2).2.comp (mem_paths.1 g.2).2⟩⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _)
    (Category.id_comp _)))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _)
    (Category.comp_id _)))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Prod.ext (Category.assoc _ _ _)
    (Category.assoc _ _ _)))

instance : Preadditive (PathSpan F G) where
  homGroup P Q := inferInstanceAs (AddCommGroup (paths P Q))
  add_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _)))
  comp_add _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _)))

instance : Linear K (PathSpan F G) where
  homModule P Q := inferInstanceAs (Module K (paths P Q))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.smul_comp _ _ _ _ _ _)
    (Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)))
  comp_smul _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.comp_smul _ _ _ _ _ _)
    (Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)))

/-- The path of a morphism. -/
def midHom (P Q : PathSpan F G) : (P ⟶ Q) →ₗ[K] (P.mid ⟶ Q.mid) :=
  LinearMap.fst K _ _ ∘ₗ (paths P Q).subtype

/-- The morphism of `A` of a morphism. -/
def leftHom (P Q : PathSpan F G) : (P ⟶ Q) →ₗ[K] (P.left.obj ⟶ Q.left.obj) :=
  LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ (paths P Q).subtype

/-- The morphism of `B` of a morphism. -/
def rightHom (P Q : PathSpan F G) : (P ⟶ Q) →ₗ[K] (P.right.obj ⟶ Q.right.obj) :=
  LinearMap.snd K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ (paths P Q).subtype

variable {P Q : PathSpan F G}

theorem hom_ext {f g : P ⟶ Q} (h : midHom P Q f = midHom P Q g) (h₁ : leftHom P Q f = leftHom P Q g)
    (h₂ : rightHom P Q f = rightHom P Q g) : f = g :=
  Subtype.ext (Prod.ext h (Prod.ext h₁ h₂))

theorem over_left (f : P ⟶ Q) :
    ObjectLift.Over P.left Q.left (value 0 (midHom P Q f)) (leftHom P Q f) := (mem_paths.1 f.2).1

theorem over_right (f : P ⟶ Q) :
    ObjectLift.Over P.right Q.right (value 1 (midHom P Q f)) (rightHom P Q f) := (mem_paths.1 f.2).2

/-- The morphism given by a path and morphisms over its ends. -/
def mk' (γ : P.mid ⟶ Q.mid) (x : P.left.obj ⟶ Q.left.obj) (y : P.right.obj ⟶ Q.right.obj)
    (h : ObjectLift.Over P.left Q.left (value 0 γ) x)
    (h' : ObjectLift.Over P.right Q.right (value 1 γ) y) : P ⟶ Q := ⟨(γ, x, y), mem_paths.2 ⟨h, h'⟩⟩

variable [CharZero K]

/-- The morphisms of degree `n`. -/
def degree (P Q : PathSpan F G) (n : ℤ) : Submodule K (P ⟶ Q) :=
  ((homDeg P.mid Q.mid n).prod ((homDeg P.left.obj Q.left.obj n).prod
    (homDeg P.right.obj Q.right.obj n))).comap (paths P Q).subtype

theorem isInternal_degree (P Q : PathSpan F G) : DirectSum.IsInternal (degree P Q) := by
  let _ := (isInternal_prod (homDeg (R := K) P.left.obj Q.left.obj)
    (homDeg P.right.obj Q.right.obj)).chooseDecomposition
  let _ := (isInternal_prod (homDeg (R := K) P.mid Q.mid) fun n =>
    (homDeg P.left.obj Q.left.obj n).prod (homDeg P.right.obj Q.right.obj n)).chooseDecomposition
  let _ := (isInternal_prod (homDeg (R := K) P.mid.obj (F.obj Q.left.obj))
    (homDeg P.mid.obj (G.obj Q.right.obj))).chooseDecomposition
  exact isInternal_eqLocus (𝒩 := fun n => (homDeg P.mid.obj (F.obj Q.left.obj) n).prod
      (homDeg P.mid.obj (G.obj Q.right.obj) n))
    (fun n x hx => ⟨comp_mem_of_right (mem_degree.1 hx.1 0).1 Q.left.hom_mem.1,
      comp_mem_of_right (mem_degree.1 hx.1 1).1 Q.right.hom_mem.1⟩)
    fun n x hx => ⟨comp_mem_of_left P.left.hom_mem.1 (F.map_mem hx.2.1),
      comp_mem_of_left P.right.hom_mem.1 (G.map_mem hx.2.2)⟩

instance : ChainDGCategory K (PathSpan F G) where
  homDeg := degree
  decomposition P Q := (isInternal_degree P Q).chooseDecomposition
  d P Q := ((d P.mid Q.mid ∘ₗ midHom P Q).prod ((d _ _ ∘ₗ leftHom P Q).prod
    (d _ _ ∘ₗ rightHom P Q))).codRestrict (paths P Q) fun f =>
      mem_paths.2 ⟨(over_left f).d, (over_right f).d⟩
  d_mem hf := ⟨d_mem hf.1, d_mem hf.2.1, d_mem hf.2.2⟩
  d_d f := hom_ext (d_d (midHom _ _ f)) (d_d (leftHom _ _ f)) (d_d (rightHom _ _ f))
  id_mem P := ⟨id_mem P.mid, id_mem P.left.obj, id_mem P.right.obj⟩
  comp_mem hf hg := ⟨comp_mem hf.1 hg.1, comp_mem hf.2.1 hg.2.1, comp_mem hf.2.2 hg.2.2⟩
  d_comp f _ hg := hom_ext (d_comp (midHom _ _ f) hg.1) (d_comp (leftHom _ _ f) hg.2.1)
    (d_comp (rightHom _ _ f) hg.2.2)

/-- The morphism given by a constant path and morphisms over it. -/
def constHom (f : P.mid.obj ⟶ Q.mid.obj) (x : P.left.obj ⟶ Q.left.obj)
    (y : P.right.obj ⟶ Q.right.obj) (h : ObjectLift.Over P.left Q.left f x)
    (h' : ObjectLift.Over P.right Q.right f y) : P ⟶ Q :=
  mk' (PathCategory.constHom f) x y ((congrArg (· ≫ _) (value_const 0 f)).trans h)
    ((congrArg (· ≫ _) (value_const 1 f)).trans h')

/-- The isomorphism given by a constant path of isomorphisms and isomorphisms over it. -/
def isoMk (e : P.mid.obj ≅ Q.mid.obj) (x : P.left.obj ≅ Q.left.obj) (y : P.right.obj ≅ Q.right.obj)
    (h : ObjectLift.Over P.left Q.left e.hom x.hom)
    (h' : ObjectLift.Over P.right Q.right e.hom y.hom) : P ≅ Q where
  hom := constHom e.hom x.hom y.hom h h'
  inv := constHom e.inv x.inv y.inv h.inv h'.inv
  hom_inv_id := hom_ext (PathCategory.constIso e).hom_inv_id x.hom_inv_id y.hom_inv_id
  inv_hom_id := hom_ext (PathCategory.constIso e).inv_hom_id x.inv_hom_id y.inv_hom_id

theorem closedDegZero_isoMk {e : P.mid.obj ≅ Q.mid.obj} {x : P.left.obj ≅ Q.left.obj}
    {y : P.right.obj ≅ Q.right.obj} {h : ObjectLift.Over P.left Q.left e.hom x.hom}
    {h' : ObjectLift.Over P.right Q.right e.hom y.hom} (he : closedDegZero C e.hom)
    (hx : closedDegZero A x.hom) (hy : closedDegZero B y.hom) :
    closedDegZero (PathSpan F G) (isoMk e x y h h').hom :=
  have he := PathCategory.closedDegZero_constHom (X := P.mid) (Y := Q.mid) he
  ⟨⟨he.1, hx.1, hy.1⟩, hom_ext he.2 hx.2 hy.2⟩

section Monoidal

variable [∀ x y, IsIso (F.μ x y)] [∀ x y, IsIso (G.μ x y)]

/-- The union of two objects. -/
@[simps]
def union (P Q : PathSpan F G) : PathSpan F G where
  mid := tensorObj P.mid Q.mid
  left := P.left.union Q.left
  right := P.right.union Q.right

instance : DGSymmetricMonoidalCategory K (PathSpan F G) where
  tensorObj := union
  tensorHom {P P' Q Q'} := LinearMap.mk₂ K
    (fun f g => mk' (P := union P Q) (Q := union P' Q') (tensorHom (midHom P P' f) (midHom Q Q' g))
      (tensorHom (leftHom P P' f) (leftHom Q Q' g)) (tensorHom (rightHom P P' f) (rightHom Q Q' g))
      ((over_left f).union (over_left g)) ((over_right f).union (over_right g)))
    (fun f f' _ => hom_ext (LinearMap.map_add₂ tensorHom (midHom P P' f) (midHom P P' f') _)
      (LinearMap.map_add₂ tensorHom _ _ _) (LinearMap.map_add₂ tensorHom _ _ _))
    (fun r f _ => hom_ext (LinearMap.map_smul₂ tensorHom r (midHom P P' f) _)
      (LinearMap.map_smul₂ tensorHom _ _ _) (LinearMap.map_smul₂ tensorHom _ _ _))
    (fun f g g' => hom_ext (map_add (tensorHom (midHom P P' f)) (midHom Q Q' g) (midHom Q Q' g'))
      (map_add (tensorHom _) _ _) (map_add (tensorHom _) _ _))
    (fun r f g => hom_ext (map_smul (tensorHom (midHom P P' f)) r (midHom Q Q' g))
      (map_smul (tensorHom _) _ _) (map_smul (tensorHom _) _ _))
  tensorHom_mem hf hg := ⟨tensorHom_mem hf.1 hg.1, tensorHom_mem hf.2.1 hg.2.1,
    tensorHom_mem hf.2.2 hg.2.2⟩
  d_tensorHom _ hf := hom_ext (d_tensorHom _ hf.1) (d_tensorHom _ hf.2.1) (d_tensorHom _ hf.2.2)
  tensorHom_id P Q := hom_ext (tensorHom_id P.mid Q.mid) (tensorHom_id P.left.obj Q.left.obj)
    (tensorHom_id P.right.obj Q.right.obj)
  tensorHom_comp _ _ _ hf hg' := hom_ext (tensorHom_comp _ _ hf.1 hg'.1)
    (tensorHom_comp _ _ hf.2.1 hg'.2.1) (tensorHom_comp _ _ hf.2.2 hg'.2.2)
  associator P Q S := isoMk (associator _ _ _) (associator _ _ _) (associator _ _ _)
    (P.left.over_associator Q.left S.left) (P.right.over_associator Q.right S.right)
  associator_mem _ _ _ := closedDegZero_isoMk (associator_mem _ _ _) (associator_mem _ _ _)
    (associator_mem _ _ _)
  associator_naturality f g h := hom_ext
    (associator_naturality (midHom _ _ f) (midHom _ _ g) (midHom _ _ h))
    (associator_naturality (leftHom _ _ f) (leftHom _ _ g) (leftHom _ _ h))
    (associator_naturality (rightHom _ _ f) (rightHom _ _ g) (rightHom _ _ h))
  braiding P Q := isoMk (braiding _ _) (braiding _ _) (braiding _ _) (P.left.over_braiding Q.left)
    (P.right.over_braiding Q.right)
  braiding_mem _ _ := closedDegZero_isoMk (braiding_mem _ _) (braiding_mem _ _) (braiding_mem _ _)
  braiding_naturality hf hg := hom_ext (braiding_naturality hf.1 hg.1)
    (braiding_naturality hf.2.1 hg.2.1) (braiding_naturality hf.2.2 hg.2.2)
  pentagon P Q S T := hom_ext (pentagon P.mid Q.mid S.mid T.mid)
    (pentagon P.left.obj Q.left.obj S.left.obj T.left.obj)
    (pentagon P.right.obj Q.right.obj S.right.obj T.right.obj)
  hexagon P Q S := hom_ext (hexagon P.mid Q.mid S.mid) (hexagon P.left.obj Q.left.obj S.left.obj)
    (hexagon P.right.obj Q.right.obj S.right.obj)
  symmetry P Q := hom_ext (symmetry P.mid Q.mid) (symmetry P.left.obj Q.left.obj)
    (symmetry P.right.obj Q.right.obj)

variable (F G)

/-- The projection to `A`, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def fst : DGSymmetricMonoidalFunctor K (PathSpan F G) A where
  obj P := P.left.obj
  map f := leftHom _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.2.1
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero A).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity P Q S := id_associativity P.left.obj Q.left.obj S.left.obj
  symmetry P Q := id_symmetry P.left.obj Q.left.obj

/-- The projection to `B`, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def snd : DGSymmetricMonoidalFunctor K (PathSpan F G) B where
  obj P := P.right.obj
  map f := rightHom _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.2.2
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero B).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity P Q S := id_associativity P.right.obj Q.right.obj S.right.obj
  symmetry P Q := id_symmetry P.right.obj Q.right.obj

instance isIso_μ_fst (P Q : PathSpan F G) : IsIso ((fst F G).μ P Q) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj P.left.obj Q.left.obj)))

instance isIso_μ_snd (P Q : PathSpan F G) : IsIso ((snd F G).μ P Q) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj P.right.obj Q.right.obj)))

end Monoidal

end PathSpan

end CategoryTheory
