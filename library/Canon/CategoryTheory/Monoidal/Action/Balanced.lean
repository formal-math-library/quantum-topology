import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory

section Module

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]
  (E : Type u₄) [Category.{v₄} E] [Preadditive E] [Linear k E]

/-- An `A`-balanced functor `M × N → E` of `k`-linear categories: a functor `M ⥤ N ⥤ E` that is
`k`-linear in each variable, with a balancing `ι : F (m ⊙ᵣ a) n ≅ F m (a ⊙ₗ n)` that is natural
and compatible with the associators and unitors of the two actions. The balancing is data, as in
Cooke's Definition 1.13, which refers to `ι^F`. Unlike `Pr.BalancedFunctor`, this requires neither
presentability nor cocontinuity. Not claimed: `A` is not asked to be `k`-linear and the two
actions are not asked to be `k`-linear, so this is wider than Cooke's setting; on Cooke's
`k`-linear module categories the fields are the same. The unit law `balancing_unit` is not in
Cooke's definition, which has the pentagon only.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.12.
Catalogue: qt-def-balanced-functor. -/
structure BalancedFunctor where
  /-- The underlying functor `M ⥤ N ⥤ E`. -/
  functor : M ⥤ N ⥤ E
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [additive_obj (m : M) : (functor.obj m).Additive]
  [linear_obj (m : M) : (functor.obj m).Linear k]
  /-- The balancing `ι_{m,a,n}`. -/
  balancing (m : M) (a : A) (n : N) : (functor.obj (m ⊙ᵣ a)).obj n ≅ (functor.obj m).obj (a ⊙ₗ n)
  naturality_left {m m' : M} (f : m ⟶ m') (a : A) (n : N) :
    (functor.map (f ⊵ᵣ a)).app n ≫ (balancing m' a n).hom =
      (balancing m a n).hom ≫ (functor.map f).app (a ⊙ₗ n)
  naturality_mid (m : M) {a a' : A} (g : a ⟶ a') (n : N) :
    (functor.map (m ⊴ᵣ g)).app n ≫ (balancing m a' n).hom =
      (balancing m a n).hom ≫ (functor.obj m).map (g ⊵ₗ n)
  naturality_right (m : M) (a : A) {n n' : N} (h : n ⟶ n') :
    (functor.obj (m ⊙ᵣ a)).map h ≫ (balancing m a n').hom =
      (balancing m a n).hom ≫ (functor.obj m).map (a ⊴ₗ h)
  balancing_assoc (m : M) (a a' : A) (n : N) :
    (balancing m (a ⊗ a') n).hom ≫ (functor.obj m).map (αₗ a a' n).hom =
      (functor.map (αᵣ m a a').hom).app n ≫ (balancing (m ⊙ᵣ a) a' n).hom ≫
        (balancing m a (a' ⊙ₗ n)).hom
  balancing_unit (m : M) (n : N) :
    (balancing m (𝟙_ A) n).hom ≫ (functor.obj m).map (λₗ n).hom = (functor.map (ρᵣ m).hom).app n

variable {k A M N E}

/-- An `A`-balanced natural transformation `α : F ⟶ G`: a natural transformation of underlying
functors with `ι^F_{m,a,n} ≫ α_{m,a⊙ₗn} = α_{m⊙ᵣa,n} ≫ ι^G_{m,a,n}`. Not claimed: `F` and `G`
are the balanced functors of this module, which are not asked to be right exact. The balanced
functors of Douglas–Schommer-Pries–Snyder are right exact in each variable; their balanced
transformations are these morphisms between such functors.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.13.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.15.
Catalogue: qt-def-balanced-natural-transformation. -/
@[ext]
structure BalancedFunctor.Hom (F G : BalancedFunctor k A M N E) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  comm (m : M) (a : A) (n : N) : (F.balancing m a n).hom ≫ (natTrans.app m).app (a ⊙ₗ n) =
    (natTrans.app (m ⊙ᵣ a)).app n ≫ (G.balancing m a n).hom

/-- `Fun_{A-bal}(M, N; E)`: `A`-balanced functors and `A`-balanced natural transformations.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.14.
Catalogue: qt-def-category-of-a-balanced-functors-fun-a-bal-m-n-c. -/
instance BalancedFunctor.instCategory : Category (BalancedFunctor k A M N E) where
  Hom := BalancedFunctor.Hom
  id F := ⟨𝟙 _, fun _ _ _ => by simp only [NatTrans.id_app, Category.comp_id, Category.id_comp]⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, fun m a n => by
    simp only [NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% α.comm m a n, β.comm]⟩

end Module

namespace MonoidalCategory.BimoduleAction

open MonoidalLeftAction MonoidalRightAction

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction A M] [MonoidalRightAction A M] [BimoduleAction A A M] (E : Type u₄)
  [Category.{v₄} E]

/-- A balanced functor out of an `A`-`A`-bimodule category `M`: a functor `F : M ⥤ E` with a
natural isomorphism `F(m ⊙ᵣ x) ≅ F(x ⊙ₗ m)`, which is data. It is compatible with `⊗` by moving
`y` and then `x` across, using the middle associator, and with the unit. `M` is any category with
a bimodule action (`BimoduleAction`, which `Pr.BimoduleCategory` extends). Not claimed: the
source's bimodule categories and functors live in `Rex_k` or `Pr`. Here `M` and `E` are not asked
to be `k`-linear, and `F` is not asked to be `k`-linear, right exact or cocontinuous, so this
asks less than the source's notion. The source does not state its coherence condition
explicitly (it cites [FSS14]); the laws `balancing_tensor` and `balancing_unit` are this
library's reading of it. No morphisms of balanced functors and no trace of `M` are declared in
this module.
See more: Ben-Zvi–Brochier–Jordan, Quantum character varieties and braided module categories,
§3, unnumbered.
Catalogue: qt-def-balanced-functor-2. -/
structure BalancedFunctor where
  /-- The underlying functor. -/
  functor : M ⥤ E
  /-- The balancing `F(m ⊙ᵣ x) ≅ F(x ⊙ₗ m)`. -/
  balancing (m : M) (x : A) : functor.obj (m ⊙ᵣ x) ≅ functor.obj (x ⊙ₗ m)
  naturality_left {m m' : M} (f : m ⟶ m') (x : A) :
    functor.map (f ⊵ᵣ x) ≫ (balancing m' x).hom = (balancing m x).hom ≫ functor.map (x ⊴ₗ f)
  naturality_right (m : M) {x x' : A} (g : x ⟶ x') :
    functor.map (m ⊴ᵣ g) ≫ (balancing m x').hom = (balancing m x).hom ≫ functor.map (g ⊵ₗ m)
  balancing_tensor (m : M) (x y : A) :
    (balancing m (x ⊗ y)).hom ≫ functor.map (αₗ x y m).hom =
      functor.map (αᵣ m x y).hom ≫ (balancing (m ⊙ᵣ x) y).hom ≫
        functor.map (middleAssoc (B := A) y m x).inv ≫ (balancing (y ⊙ₗ m) x).hom
  balancing_unit (m : M) :
    (balancing m (𝟙_ A)).hom ≫ functor.map (λₗ m).hom = functor.map (ρᵣ m).hom

end MonoidalCategory.BimoduleAction

namespace RelativeTensor

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]

/-- Objects of Tambara's generator quiver: the pairs `(m, n)`. The acting category `A` is a
parameter because the generators `ι_{m,a,n}` depend on it.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
@[nolint unusedArguments]
structure Obj (A : Type u₁) (M : Type u₂) (N : Type u₃) where
  /-- The `M`-component. -/
  fst : M
  /-- The `N`-component. -/
  snd : N

variable {A M N} in
/-- Tambara's generators: pairs `(f, g) : (m, n) → (m', n')`, and `ι_{m,a,n} : (m ⊙ᵣ a, n) →
(m, a ⊙ₗ n)` and `ι⁻¹_{m,a,n}` in the other direction.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
inductive Gen : Obj A M N → Obj A M N → Type (max u₁ u₂ u₃ v₂ v₃)
  | pair {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') : Gen ⟨m, n⟩ ⟨m', n'⟩
  | ι (m : M) (a : A) (n : N) : Gen ⟨m ⊙ᵣ a, n⟩ ⟨m, a ⊙ₗ n⟩
  | ιInv (m : M) (a : A) (n : N) : Gen ⟨m, a ⊙ₗ n⟩ ⟨m ⊙ᵣ a, n⟩

/-- Tambara's generator quiver: vertices the pairs `(m, n)`, arrows the generators `Gen`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
instance : Quiver (Obj A M N) := ⟨Gen⟩

/-- The free `k`-linear category on the paths of Tambara's generator quiver.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
abbrev Pre := Free k (Paths (Obj A M N))

/-- The object `(m, n)` of `Pre k A M N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable abbrev pt (m : M) (n : N) : Pre k A M N :=
  (Free.embedding k _).obj ((Paths.of _).obj ⟨m, n⟩)

variable {k A M N} in
/-- A generator, as a morphism of `Pre k A M N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable abbrev gen {X Y : Obj A M N} (e : Gen X Y) :
    (Free.embedding k (Paths (Obj A M N))).obj ((Paths.of _).obj X) ⟶
      (Free.embedding k (Paths (Obj A M N))).obj ((Paths.of _).obj Y) :=
  (Free.embedding k _).map ((Paths.of _).map e)

/-- Tambara's relations: linearity and functoriality of the pairs, `ι` and `ι⁻¹` inverse,
naturality of `ι`, the pentagon and the triangle.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
inductive Rel : HomRel (Pre k A M N)
  | add_left {m m' : M} {n n' : N} (f f' : m ⟶ m') (g : n ⟶ n') :
      Rel (gen (k := k) (.pair (f + f') g)) (gen (.pair f g) + gen (.pair f' g))
  | add_right {m m' : M} {n n' : N} (f : m ⟶ m') (g g' : n ⟶ n') :
      Rel (gen (k := k) (.pair f (g + g'))) (gen (.pair f g) + gen (.pair f g'))
  | smul_left (c : k) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
      Rel (gen (k := k) (.pair (c • f) g)) (c • gen (.pair f g))
  | smul_right (c : k) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
      Rel (gen (k := k) (.pair f (c • g))) (c • gen (.pair f g))
  | comp {m m' m'' : M} {n n' n'' : N} (f : m ⟶ m') (f' : m' ⟶ m'') (g : n ⟶ n')
      (g' : n' ⟶ n'') :
      Rel (gen (k := k) (.pair (f ≫ f') (g ≫ g'))) (gen (.pair f g) ≫ gen (.pair f' g'))
  | id (m : M) (n : N) : Rel (gen (k := k) (.pair (𝟙 m) (𝟙 n))) (𝟙 _)
  | ι_ιInv (m : M) (a : A) (n : N) :
      Rel (gen (k := k) (.ι m a n) ≫ gen (.ιInv m a n)) (𝟙 _)
  | ιInv_ι (m : M) (a : A) (n : N) :
      Rel (gen (k := k) (.ιInv m a n) ≫ gen (.ι m a n)) (𝟙 _)
  | naturality {m m' : M} {a a' : A} {n n' : N} (f : m ⟶ m') (u : a ⟶ a') (g : n ⟶ n') :
      Rel (gen (k := k) (.pair (f ⊙ᵣₘ u) g) ≫ gen (.ι m' a' n'))
        (gen (.ι m a n) ≫ gen (.pair f (u ⊙ₗₘ g)))
  | pentagon (m : M) (a a' : A) (n : N) :
      Rel (gen (k := k) (.ι m (a ⊗ a') n) ≫ gen (.pair (𝟙 m) (αₗ a a' n).hom))
        (gen (.pair (αᵣ m a a').hom (𝟙 n)) ≫ gen (.ι (m ⊙ᵣ a) a' n) ≫ gen (.ι m a (a' ⊙ₗ n)))
  | triangle (m : M) (n : N) :
      Rel (gen (k := k) (.ι m (𝟙_ A) n) ≫ gen (.pair (𝟙 m) (λₗ n).hom))
        (gen (.pair (ρᵣ m).hom (𝟙 n)))

/-- The `k`-linear congruence generated by Tambara's relations: the smallest equivalence relation
on each hom-module containing `Rel`, stable under composition on either side, under sums and
under scalars.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
inductive Congr : HomRel (Pre k A M N)
  | of {X Y : Pre k A M N} {f g : X ⟶ Y} : Rel k A M N f g → Congr f g
  | refl {X Y : Pre k A M N} (f : X ⟶ Y) : Congr f f
  | symm {X Y : Pre k A M N} {f g : X ⟶ Y} : Congr f g → Congr g f
  | trans {X Y : Pre k A M N} {f g h : X ⟶ Y} : Congr f g → Congr g h → Congr f h
  | comp_left {X Y Z : Pre k A M N} (h : X ⟶ Y) {f g : Y ⟶ Z} :
      Congr f g → Congr (h ≫ f) (h ≫ g)
  | comp_right {X Y Z : Pre k A M N} {f g : X ⟶ Y} (h : Y ⟶ Z) :
      Congr f g → Congr (f ≫ h) (g ≫ h)
  | add {X Y : Pre k A M N} {f₁ f₂ g₁ g₂ : X ⟶ Y} :
      Congr f₁ f₂ → Congr g₁ g₂ → Congr (f₁ + g₁) (f₂ + g₂)
  | smul (c : k) {X Y : Pre k A M N} {f g : X ⟶ Y} : Congr f g → Congr (c • f) (c • g)

/-- `Congr k A M N` is a congruence on `Pre k A M N`, so that the quotient is a category.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
instance : Congruence (Congr k A M N) where
  equivalence := ⟨fun f => Congr.refl f, fun h => Congr.symm h, fun h h' => Congr.trans h h'⟩
  comp_left := @fun _ _ _ h _ _ w => Congr.comp_left h w
  comp_right := @fun _ _ _ _ _ h w => Congr.comp_right h w

end RelativeTensor

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]

/-- Tambara's relative tensor product `M ⊗_A N`: the quotient of the free `k`-linear category on
the paths of the generator quiver (pairs `(m, n)`; generators `(f, g)`, `ι_{m,a,n}`, `ι⁻¹_{m,a,n}`)
by the `k`-linear congruence generated by Tambara's relations. Its objects live in
`Type (max u₂ u₃)` and its morphisms in `Type (max w u₁ u₂ u₃ v₂ v₃)`. Not claimed: `A` is not
asked to be `k`-linear and the actions on `M` and `N` are not asked to be `k`-linear (no relation
uses linearity in `a`), so this is wider than Cooke's setting; on Cooke's `k`-linear module
categories the construction is the same. The universal property of Cooke's Definition 1.15
(precomposition with `RelativeTensor.proj` is an equivalence onto `Fun_{A-bal}(M, N; E)`) is not
proved in this module.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16
[Tam01, Section 1].
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
def RelativeTensor := Quotient (RelativeTensor.Congr k A M N)

namespace RelativeTensor

/-- The category structure of `M ⊗_A N`: the quotient of `Pre k A M N` by `Congr k A M N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable instance : Category (RelativeTensor k A M N) :=
  inferInstanceAs (Category (Quotient (Congr k A M N)))

/-- The preadditive structure of `M ⊗_A N`, induced from `Pre k A M N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable instance : Preadditive (RelativeTensor k A M N) :=
  Quotient.preadditive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add

/-- The quotient functor `Pre k A M N ⥤ M ⊗_A N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable def quotient : Pre k A M N ⥤ RelativeTensor k A M N :=
  Quotient.functor _

/-- The quotient functor `Pre k A M N ⥤ M ⊗_A N` is additive.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
instance : (quotient k A M N).Additive :=
  Quotient.functor_additive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add

/-- The `k`-linear structure of `M ⊗_A N`, induced from `Pre k A M N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable instance : Linear k (RelativeTensor k A M N) :=
  letI := Quotient.preadditive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add
  letI := Quotient.functor_additive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add
  Quotient.linear k (Congr k A M N) fun c _ _ _ _ => Congr.smul c

/-- The quotient functor `Pre k A M N ⥤ M ⊗_A N` is `k`-linear.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
instance : (quotient k A M N).Linear k :=
  letI := Quotient.preadditive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add
  letI := Quotient.functor_additive (Congr k A M N) fun _ _ _ _ _ _ => Congr.add
  Quotient.linear_functor k (Congr k A M N) fun c _ _ _ _ => Congr.smul c

variable {k A M N}

/-- A generator, as a morphism of `M ⊗_A N`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable abbrev genQ {X Y : Obj A M N} (e : Gen X Y) :=
  (quotient k A M N).map (gen (k := k) e)

variable (k A M N)

/-- The underlying functor `M ⥤ N ⥤ M ⊗_A N` of `P`: `(m, n) ↦ (m, n)`, `(f, g) ↦ (f, g)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable def projFunctor : M ⥤ N ⥤ RelativeTensor k A M N where
  obj m :=
    { obj n := (quotient k A M N).obj (pt k A M N m n)
      map g := genQ (.pair (𝟙 m) g)
      map_id n := (Quotient.sound _ (Congr.of (Rel.id (k := k) (A := A) m n))).trans
        (Functor.map_id _ _)
      map_comp g g' := by
        have h := (Quotient.sound _ (Congr.of (Rel.comp (k := k) (A := A) (𝟙 m) (𝟙 m) g g'))).trans
          (Functor.map_comp _ _ _)
        rw [Category.comp_id] at h
        exact h }
  map f :=
    { app n := genQ (.pair f (𝟙 n))
      naturality n n' g := by
        have hc {m m' m'' : M} {n n' n'' : N} (f : m ⟶ m') (f' : m' ⟶ m'') (g : n ⟶ n')
            (g' : n' ⟶ n'') :
            genQ (k := k) (A := A) (.pair (f ≫ f') (g ≫ g')) =
              genQ (.pair f g) ≫ genQ (.pair f' g') :=
          (Quotient.sound _ (Congr.of (Rel.comp f f' g g'))).trans (Functor.map_comp _ _ _)
        refine (hc _ _ _ _).symm.trans (Eq.trans ?_ (hc _ _ _ _))
        simp only [Category.id_comp, Category.comp_id] }
  map_id m := by
    ext n
    exact (Quotient.sound _ (Congr.of (Rel.id (k := k) (A := A) m n))).trans (Functor.map_id _ _)
  map_comp f f' := by
    ext n
    have h := (Quotient.sound _ (Congr.of (Rel.comp (k := k) (A := A) f f' (𝟙 n) (𝟙 n)))).trans
      (Functor.map_comp _ _ _)
    rw [Category.comp_id] at h
    exact h

/-- The balancing of `P`: the generator `ι_{m,a,n}`, with inverse `ι⁻¹_{m,a,n}`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable def projBalancing (m : M) (a : A) (n : N) :
    ((projFunctor k A M N).obj (m ⊙ᵣ a)).obj n ≅ ((projFunctor k A M N).obj m).obj (a ⊙ₗ n) where
  hom := genQ (.ι m a n)
  inv := genQ (.ιInv m a n)
  hom_inv_id := (Functor.map_comp _ _ _).symm.trans
    ((Quotient.sound _ (Congr.of (Rel.ι_ιInv m a n))).trans (Functor.map_id _ _))
  inv_hom_id := (Functor.map_comp _ _ _).symm.trans
    ((Quotient.sound _ (Congr.of (Rel.ιInv_ι m a n))).trans (Functor.map_id _ _))

/-- Tambara's `A`-balanced functor `P : M × N → M ⊗_A N`: `P(m, n) = (m, n)`, `P(f, g) = (f, g)`,
balanced by the generators `ι_{m,a,n}`. Not claimed: that `P` is universal among `A`-balanced
functors (the equivalence of Cooke's Definition 1.15).
See more: Cooke, Excision of skein categories and factorisation homology, Definition 1.16.
Catalogue: qt-def-tambara-s-relative-tensor-product-2. -/
noncomputable def proj : BalancedFunctor k A M N (RelativeTensor k A M N) where
  functor := projFunctor k A M N
  additive := ⟨fun {m m' f f'} => by
    ext n
    exact (Quotient.sound _ (Congr.of (Rel.add_left f f' (𝟙 n)))).trans
      (Functor.map_add (F := quotient k A M N))⟩
  linear := ⟨fun {m m'} f c => by
    ext n
    exact (Quotient.sound _ (Congr.of (Rel.smul_left c f (𝟙 n)))).trans
      (Functor.map_smul (F := quotient k A M N) _ _)⟩
  additive_obj m := ⟨fun {n n' g g'} =>
    (Quotient.sound _ (Congr.of (Rel.add_right (𝟙 m) g g'))).trans
      (Functor.map_add (F := quotient k A M N))⟩
  linear_obj m := ⟨fun {n n'} g c =>
    (Quotient.sound _ (Congr.of (Rel.smul_right c (𝟙 m) g))).trans
      (Functor.map_smul (F := quotient k A M N) _ _)⟩
  balancing := projBalancing k A M N
  naturality_left {m m'} f a n := by
    have h := Quotient.sound _ (Congr.of (Rel.naturality (k := k) f (𝟙 a) (𝟙 n)))
    simp only [Functor.map_comp, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft] at h
    exact h
  naturality_mid m {a a'} g n := by
    have h := Quotient.sound _ (Congr.of (Rel.naturality (k := k) (𝟙 m) g (𝟙 n)))
    simp only [Functor.map_comp, MonoidalRightAction.id_actionHom,
      MonoidalLeftAction.actionHom_id] at h
    exact h
  naturality_right m a {n n'} g := by
    have h := Quotient.sound _ (Congr.of (Rel.naturality (k := k) (𝟙 m) (𝟙 a) g))
    simp only [Functor.map_comp, MonoidalRightAction.id_actionHom,
      MonoidalRightAction.actionHomRight_id, MonoidalLeftAction.id_actionHom] at h
    exact h
  balancing_assoc m a a' n := by
    have h := Quotient.sound _ (Congr.of (Rel.pentagon (k := k) m a a' n))
    simp only [Functor.map_comp] at h
    exact h
  balancing_unit m n := by
    have h := Quotient.sound _ (Congr.of (Rel.triangle (k := k) (A := A) m n))
    simp only [Functor.map_comp] at h
    exact h

end RelativeTensor

end CategoryTheory
