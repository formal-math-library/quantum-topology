import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Families
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Sums over the fibres of a map of finite sets

For a map `f : I → J` of finite sets the pull-back of families of objects of a pretriangulated
category has the sum over the fibres of `f` as its left and as its right adjoint. These functors are
triangulated, and the two adjunctions are compatible with composition.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace ComplementaryLemmas.FiniteSets

universe v u

variable {T : Type u} [Category.{v} T] {I J M : Type}

section Fibre

variable [Preadditive T] [HasFiniteBiproducts T] [Finite I] (f : I → J)

/-- The sum of the objects `X i` over the fibre of `f` at `j`. -/
def fibreSum (X : I → T) (j : J) : T := ⨁ fun i : {i // f i = j} => X i

variable {f}

/-- The projection of the sum over a fibre to a member. -/
def fibreπ (X : I → T) {j : J} (i : I) (h : f i = j) : fibreSum f X j ⟶ X i :=
  biproduct.π (fun i : {i // f i = j} => X i) ⟨i, h⟩

/-- The inclusion of a member into the sum over a fibre. -/
def fibreι (X : I → T) {j : J} (i : I) (h : f i = j) : X i ⟶ fibreSum f X j :=
  biproduct.ι (fun i : {i // f i = j} => X i) ⟨i, h⟩

/-- Maps into the sum over a fibre are equal if their components are. -/
theorem fibre_ext {X : I → T} {j : J} {Z : T} {a b : Z ⟶ fibreSum f X j}
    (h : ∀ i h, a ≫ fibreπ X i h = b ≫ fibreπ X i h) : a = b :=
  biproduct.hom_ext _ _ fun i => h i.1 i.2

/-- Maps out of the sum over a fibre are equal if their components are. -/
theorem fibre_ext' {X : I → T} {j : J} {Z : T} {a b : fibreSum f X j ⟶ Z}
    (h : ∀ i h, fibreι X i h ≫ a = fibreι X i h ≫ b) : a = b :=
  biproduct.hom_ext' _ _ fun i => h i.1 i.2

@[reassoc (attr := simp)]
theorem ι_π_self (X : I → T) {j : J} (i : I) (h : f i = j) :
    fibreι X i h ≫ fibreπ X i h = 𝟙 (X i) :=
  biproduct.ι_π_self _ _

theorem ι_π_ne (X : I → T) {j : J} {i i' : I} (h : f i = j) (h' : f i' = j) (hi : i ≠ i') :
    fibreι X i h ≫ fibreπ X i' h' = 0 :=
  biproduct.ι_π_ne _ fun e => hi (congrArg Subtype.val e)

variable (f)

/-- The map of the sums over a fibre given by maps of the members. -/
def fibreMap {X Y : I → T} (a : ∀ i, X i ⟶ Y i) (j : J) : fibreSum f X j ⟶ fibreSum f Y j :=
  biproduct.map fun i => a i

/-- The diagonal map from `L j` to the sum of its copies over the fibre of `f` at `j`. -/
def diagonal (L : J → T) (j : J) : L j ⟶ fibreSum f (fun i => L (f i)) j :=
  biproduct.lift fun i => eqToHom (congrArg L i.2.symm)

/-- The sum of the copies of `L j` over the fibre of `f` at `j`. -/
def codiagonal (L : J → T) (j : J) : fibreSum f (fun i => L (f i)) j ⟶ L j :=
  biproduct.desc fun i => eqToHom (congrArg L i.2)

variable {f}

@[reassoc (attr := simp)]
theorem fibreMap_π {X Y : I → T} (a : ∀ i, X i ⟶ Y i) {j : J} (i : I) (h : f i = j) :
    fibreMap f a j ≫ fibreπ Y i h = fibreπ X i h ≫ a i :=
  biproduct.map_π (fun i : {i // f i = j} => a i) ⟨i, h⟩

@[reassoc (attr := simp)]
theorem ι_fibreMap {X Y : I → T} (a : ∀ i, X i ⟶ Y i) {j : J} (i : I) (h : f i = j) :
    fibreι X i h ≫ fibreMap f a j = a i ≫ fibreι Y i h :=
  biproduct.ι_map (fun i : {i // f i = j} => a i) ⟨i, h⟩

@[reassoc (attr := simp)]
theorem diagonal_π (L : J → T) {j : J} (i : I) (h : f i = j) :
    diagonal f L j ≫ fibreπ (fun i => L (f i)) i h = eqToHom (congrArg L h.symm) :=
  biproduct.lift_π _ _

@[reassoc (attr := simp)]
theorem ι_codiagonal (L : J → T) {j : J} (i : I) (h : f i = j) :
    fibreι (fun i => L (f i)) i h ≫ codiagonal f L j = eqToHom (congrArg L h) :=
  biproduct.ι_desc _ _

theorem diagonal_naturality {K L : J → T} (a : ∀ j, K j ⟶ L j) (j : J) :
    a j ≫ diagonal f L j = diagonal f K j ≫ fibreMap f (fun i => a (f i)) j :=
  fibre_ext fun i h => by subst h; simp

theorem codiagonal_naturality {K L : J → T} (a : ∀ j, K j ⟶ L j) (j : J) :
    fibreMap f (fun i => a (f i)) j ≫ codiagonal f L j = codiagonal f K j ≫ a j :=
  fibre_ext' fun i h => by subst h; simp

theorem diagonal_fibreMap (X : I → T) (j : J) :
    diagonal f (fibreSum f X) j ≫ fibreMap f (fun i => fibreπ X i rfl) j = 𝟙 _ :=
  fibre_ext fun i h => by subst h; simp

theorem fibreMap_codiagonal (X : I → T) (j : J) :
    fibreMap f (fun i => fibreι X i rfl) j ≫ codiagonal f (fibreSum f X) j = 𝟙 _ :=
  fibre_ext' fun i h => by subst h; simp

end Fibre

/-- A composite of five identities. -/
theorem five_ids (X : T) : 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by simp

/-- A composite of three identities. -/
theorem three_ids (X : T) : 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by simp

/-- The pull-back of families along a map of index sets. -/
def pull (T : Type u) [Category.{v} T] (f : I → J) : Family T J ⥤ Family T I where
  obj L := ⟨fun i => L.obj (f i)⟩
  map a := ⟨fun i => a.app (f i)⟩

section Adjunctions

variable [Preadditive T] [HasFiniteBiproducts T] [Finite I] (f : I → J)

/-- The sum of a family over the fibres of a map of finite sets. -/
def sum (T : Type u) [Category.{v} T] [Preadditive T] [HasFiniteBiproducts T] (f : I → J) :
    Family T I ⥤ Family T J where
  obj K := ⟨fibreSum f K.obj⟩
  map a := ⟨fibreMap f a.app⟩
  map_id _ := Family.hom_ext fun _ => fibre_ext fun _ _ => by simp
  map_comp _ _ := Family.hom_ext fun _ => fibre_ext fun _ _ => by simp

/-- The pull-back of families is left adjoint to the sum over the fibres. -/
def pullAdj : pull T f ⊣ sum T f where
  unit :=
    { app L := ⟨diagonal f L.obj⟩
      naturality _ _ a := Family.hom_ext fun j => diagonal_naturality a.app j }
  counit :=
    { app K := ⟨fun i => fibreπ K.obj i rfl⟩
      naturality _ _ a := Family.hom_ext fun i => fibreMap_π a.app i rfl }
  left_triangle_components L := Family.hom_ext fun i => diagonal_π L.obj i rfl
  right_triangle_components K := Family.hom_ext fun j => diagonal_fibreMap K.obj j

/-- The sum over the fibres is left adjoint to the pull-back of families. -/
def sumAdj : sum T f ⊣ pull T f where
  unit :=
    { app K := ⟨fun i => fibreι K.obj i rfl⟩
      naturality _ _ a := Family.hom_ext fun i => (ι_fibreMap a.app i rfl).symm }
  counit :=
    { app L := ⟨codiagonal f L.obj⟩
      naturality _ _ a := Family.hom_ext fun j => codiagonal_naturality a.app j }
  left_triangle_components K := Family.hom_ext fun j => fibreMap_codiagonal K.obj j
  right_triangle_components L := Family.hom_ext fun i => ι_codiagonal L.obj i rfl

end Adjunctions

section Triangulated

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [Finite I] (f : I → J)

/-- The pull-back of families commutes with the shift on the nose. -/
def pullShift (n : ℤ) :
    shiftFunctor (Family T J) n ⋙ pull T f ≅ pull T f ⋙ shiftFunctor (Family T I) n :=
  Iso.refl _

instance pullCommShift : (pull T f).CommShift ℤ where
  commShiftIso := pullShift f
  commShiftIso_zero := by
    ext L i
    rw [Functor.CommShift.isoZero_hom_app, Family.comp_app]
    exact ((congrArg₂ (· ≫ ·) (Family.shiftZero_hom_app L (f i))
      (Family.shiftZero_inv_app ((pull T f).obj L) i)).trans (Iso.hom_inv_id_app _ _)).symm
  commShiftIso_add n m := by
    ext L i
    rw [Functor.CommShift.isoAdd_hom_app]
    simp only [Family.comp_app, Family.shift_map_app, Family.shiftAdd_inv_app]
    have key {A B : T} (e : A ≅ (shiftFunctor T m).obj B) :
        e.hom ≫ 𝟙 _ ≫ (shiftFunctor T m).map (𝟙 B) ≫ e.inv = 𝟙 A := by simp
    exact ((congrArg (· ≫ _) (Family.shiftAdd_hom_app n m L (f i))).trans
      (key ((shiftFunctorAdd T n m).app (L.obj (f i))))).symm

instance : (pull T f).IsTriangulated where
  map_distinguished X hX i := isomorphic_distinguished _ (hX (f i)) _ <|
    Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (_ ≫ ·) ((shiftFunctor T 1).map_id _)).trans ((Category.comp_id _).trans
        ((Category.comp_id (X.mor₃.app (f i))).trans (Category.id_comp _).symm)))

instance sumCommShift : (sum T f).CommShift ℤ := (pullAdj f).rightAdjointCommShift ℤ

instance : (pullAdj (T := T) f).CommShift ℤ := (pullAdj f).commShift_of_leftAdjoint ℤ

instance : (sum T f).IsTriangulated := (pullAdj f).isTriangulated_rightAdjoint

end Triangulated

section Comparison

variable [Preadditive T] [HasFiniteBiproducts T] [Finite I] [Finite J]

omit [Finite J] in
/-- The two identifications of the sum over the fibres of the identity with the family itself are
inverse to each other. -/
theorem codiagonal_diagonal_id (X : I → T) (j : I) :
    𝟙 (fibreSum id X j) = (fibreMap id (fun i => 𝟙 (X i)) j ≫ fibreMap id (fun i => 𝟙 (X i)) j ≫
      codiagonal id X j) ≫ diagonal id X j ≫ fibreMap id (fun i => 𝟙 (X i)) j ≫
        fibreMap id (fun i => 𝟙 (X i)) j :=
  fibre_ext fun i h => fibre_ext' fun i' h' => by
    subst h
    obtain rfl : i' = i := h'
    have h₁ : fibreι X i' rfl ≫ codiagonal id X i' = 𝟙 (X i') := ι_codiagonal (f := id) X i' rfl
    have h₂ : diagonal id X i' ≫ fibreπ X i' rfl = 𝟙 (X i') := diagonal_π (f := id) X i' rfl
    simp [h₁, h₂]

/-- The inclusions and projections of a sum over the fibres of `g` of sums over the fibres of `f`
are those of a sum over the fibres of `g ∘ f`. -/
theorem ι_ι_π_π (f : I → J) (g : J → M) (X : I → T) {m : M} {j j' : J} {i i' : I} (hi : f i = j)
    (hi' : f i' = j') (hj : g j = m) (hj' : g j' = m) :
    fibreι X i hi ≫ fibreι (fibreSum f X) j hj ≫ fibreπ (fibreSum f X) j' hj' ≫ fibreπ X i' hi' =
      fibreι (f := g ∘ f) X i ((congrArg g hi).trans hj) ≫
        fibreπ X i' ((congrArg g hi').trans hj') := by
  by_cases e : i = i'
  · subst e hi
    obtain rfl : f i = j' := hi'
    simp
  · rw [ι_π_ne _ _ _ e]
    by_cases ej : j = j'
    · subst ej
      rw [ι_π_self_assoc, ι_π_ne _ _ _ e]
    · rw [reassoc_of% ι_π_ne (fibreSum f X) hj hj' ej]
      simp

/-- The map from the sum over the fibre of `g ∘ f` to the sum over the fibre of `g` of the sums over
the fibres of `f`, on a member. -/
theorem ι_comp (f : I → J) (g : J → M) (X : I → T) {m : M} (i : I) (h : g (f i) = m) :
    fibreι (f := g ∘ f) X i h ≫
        fibreMap (g ∘ f) (fun i => fibreι X i rfl ≫ fibreι (fibreSum f X) (f i) rfl) m ≫
        fibreMap (g ∘ f) (fun i => 𝟙 (fibreSum g (fibreSum f X) (g (f i)))) m ≫
          codiagonal (g ∘ f) (fibreSum g (fibreSum f X)) m =
      fibreι X i rfl ≫ fibreι (fibreSum f X) (f i) h := by
  subst h
  have h₂ : fibreι (fun i => fibreSum g (fibreSum f X) (g (f i))) i rfl ≫
      codiagonal (g ∘ f) (fibreSum g (fibreSum f X)) (g (f i)) = 𝟙 _ :=
    ι_codiagonal (f := g ∘ f) (fibreSum g (fibreSum f X)) i rfl
  rw [ι_fibreMap_assoc, ι_fibreMap_assoc, h₂, Category.comp_id, Category.comp_id]

/-- The map to the sum over the fibre of `g ∘ f` from the sum over the fibre of `g` of the sums over
the fibres of `f`, projected to a member. -/
theorem comp_π (f : I → J) (g : J → M) (X : I → T) {m : M} (i : I) (h : g (f i) = m) :
    diagonal (g ∘ f) (fibreSum g (fibreSum f X)) m ≫
        fibreMap (g ∘ f) (fun i => 𝟙 (fibreSum g (fibreSum f X) (g (f i)))) m ≫
          fibreMap (g ∘ f) (fun i => fibreπ (fibreSum f X) (f i) rfl ≫ fibreπ X i rfl) m ≫
            fibreπ (f := g ∘ f) X i h =
      fibreπ (fibreSum f X) (f i) h ≫ fibreπ X i rfl := by
  subst h
  have h₃ : diagonal (g ∘ f) (fibreSum g (fibreSum f X)) (g (f i)) ≫
      fibreπ (fun i => fibreSum g (fibreSum f X) (g (f i))) i rfl = 𝟙 _ :=
    diagonal_π (f := g ∘ f) (fibreSum g (fibreSum f X)) i rfl
  rw [fibreMap_π, fibreMap_π_assoc, reassoc_of% h₃, Category.id_comp]

/-- The two identifications of the sum over the fibres of `g ∘ f` with the sum over the fibres of
`g` of the sums over the fibres of `f` are inverse to each other. -/
theorem codiagonal_diagonal_comp (f : I → J) (g : J → M) (X : I → T) (m : M) :
    𝟙 (fibreSum (g ∘ f) X m) =
      (fibreMap (g ∘ f) (fun i => fibreι X i rfl ≫ fibreι (fibreSum f X) (f i) rfl) m ≫
        fibreMap (g ∘ f) (fun i => 𝟙 (fibreSum g (fibreSum f X) (g (f i)))) m ≫
          codiagonal (g ∘ f) (fibreSum g (fibreSum f X)) m) ≫
      (𝟙 _ ≫ fibreMap g (fun j => 𝟙 (fibreSum f X j)) m) ≫
      diagonal (g ∘ f) (fibreSum g (fibreSum f X)) m ≫
        fibreMap (g ∘ f) (fun i => 𝟙 (fibreSum g (fibreSum f X) (g (f i)))) m ≫
          fibreMap (g ∘ f) (fun i => fibreπ (fibreSum f X) (f i) rfl ≫ fibreπ X i rfl) m :=
  fibre_ext fun i h => fibre_ext' fun i' h' => by
    have h₁ : fibreMap g (fun j => 𝟙 (fibreSum f X j)) m = 𝟙 _ :=
      fibre_ext fun _ _ => by simp
    have h₂ := ι_comp f g X i' h'
    have h₃ := comp_π f g X i h
    have h₄ := ι_ι_π_π f g X (m := m) (i := i') (i' := i) rfl rfl h' h
    simp only [h₁, Category.assoc, Category.id_comp, h₃, reassoc_of% h₂, h₄]

end Comparison

end ComplementaryLemmas.FiniteSets
