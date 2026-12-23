import Canon.AlgebraicGeometry.DModule.RegularSingularity
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

noncomputable section
universe w w' v u

open CategoryTheory Limits Opposite TensorProduct

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {C : Type u} [SmallCategory C]
  (ι : C ⥤ Over (Spec (CommRingCat.of k)))

def leftKanSheafTheory {𝒞 : Type w} [Category.{v} 𝒞] [HasColimitsOfSize.{u, u} 𝒞]
    (SHV : Cᵒᵖ ⥤ 𝒞) : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ 𝒞 :=
  ι.op.pointwiseLeftKanExtension SHV

def shriekSheaves {𝒞 : Type w} [Category.{v} 𝒞] [HasColimitsOfSize.{u, u} 𝒞]
    (SHV : Cᵒᵖ ⥤ 𝒞) (X : Over (Spec (CommRingCat.of k))) : 𝒞 :=
  colimit (CostructuredArrow.proj ι.op (op X) ⋙ SHV)

def finiteShriekSheaves (SHV : Cᵒᵖ ⥤ Cat.{u, u}) (fin : ∀ c : C, ObjectProperty (SHV.obj (op c)))
    (X : Over (Spec (CommRingCat.of k))) :
    ObjectProperty (colimit (CostructuredArrow.proj ι.op (op X) ⋙ SHV) : Cat.{u, u}) :=
  fun N => ∃ (c : C) (f : X ⟶ ι.obj c) (M : SHV.obj (op c)), fin c M ∧
    Nonempty ((colimit.ι (CostructuredArrow.proj ι.op (op X) ⋙ SHV)
      (CostructuredArrow.mk (S := ι.op) (Y := op c) f.op)).toFunctor.obj M ≅ N)

end AlgebraicGeometry.Scheme

namespace LieAlgebra

variable {k : Type u} [CommRing k] {𝔤 𝔤' : Type u} [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔤']
  [LieAlgebra k 𝔤']

attribute [local instance] LieRing.ofAssociativeRing
def envelopingMap (α : 𝔤' →ₗ⁅k⁆ 𝔤) :
    UniversalEnvelopingAlgebra k 𝔤' →ₐ[k] UniversalEnvelopingAlgebra k 𝔤 :=
  UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp α)

def shriekPullback (α : 𝔤' →ₗ⁅k⁆ 𝔤)
    [HasDerivedCategory.{w} (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤'))] :
    DerivedCategory (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤)) ⥤
      DerivedCategory (ModuleCat.{u} (UniversalEnvelopingAlgebra k 𝔤')) :=
  let F := ModuleCat.restrictScalars.{u} (envelopingMap α).toRingHom
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (F.exact_tfae.out 1 3).mp
    fun S hS => by rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢; exact hS
  have := h.1; have := h.2
  F.mapDerivedCategory

end LieAlgebra

namespace Algebra

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def DModule.oblvLeft : ModuleCat.{u} (diffOp k A) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (mulDiffOp k A).toRingHom

def DModule.oblvRight : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars
    ((mulDiffOp k A).toRingHom.toOpposite fun x y => (Commute.all x y).map _)

def regularHolonomic [IsDedekindDomain B] [Algebra.FiniteType k B] :
    ObjectProperty (ModuleCat.{u} (diffOp k B)) :=
  fun F => IsRegularHolonomicOn F

abbrev DModuleRS [IsDedekindDomain B] [Algebra.FiniteType k B] : Type (u + 1) :=
  (regularHolonomic k B).FullSubcategory

abbrev RelativeDModuleCat (B A : Type u) [CommRing B] [CommRing A] [Algebra B A] : Type (u + 1) :=
  ModuleCat.{u} (diffOp B A)

def DModule.pullbackFromPoint : ModuleCat.{u} k ⥤ ModuleCat.{u} (diffOp k A) where
  obj V := ModuleCat.of (diffOp k A) (A ⊗[k] V)
  map f := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor (diffOp k A) A f.hom)
  map_id V := by ext : 1; simp only [ModuleCat.hom_id, AlgebraTensorModule.lTensor_id]; rfl
  map_comp f g := by
    ext : 1; simp only [ModuleCat.hom_comp, AlgebraTensorModule.lTensor_comp]; rfl

end Algebra

/-- The operations with two and with three inputs of an additive pseudo-tensor structure on a
preadditive category `𝒟`: groups of operations, which can be composed with each other and with the
morphisms of `𝒟`, and whose inputs can be permuted. Composition is additive in each argument and
compatible with morphisms and permutations. For `D`-modules on a curve these are the
`*`-operations. A pseudo-tensor structure has operations with any number of inputs; those with
more than three are left out here, as a Lie algebra does not use them. -/
structure StarPseudoTensor (𝒟 : Type u) [Category.{v} 𝒟] [Preadditive 𝒟] where
  /-- The operations `φ(-, -)` with inputs `a`, `b` and output `c`. -/
  P₂ : 𝒟 → 𝒟 → 𝒟 → Type w
  [addCommGroup₂ : ∀ a b c, AddCommGroup (P₂ a b c)]
  /-- The operations `φ(-, -, -)` with inputs `a`, `b`, `c` and output `d`. -/
  P₃ : 𝒟 → 𝒟 → 𝒟 → 𝒟 → Type w
  [addCommGroup₃ : ∀ a b c d, AddCommGroup (P₃ a b c d)]
  /-- The operation `(x, y) ↦ h(φ(f x, g y))`. -/
  map₂ {a a' b b' c c' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c ⟶ c') : P₂ a b c →+ P₂ a' b' c'
  /-- The operation `(x, y, z) ↦ i(φ(f x, g y, h z))`. -/
  map₃ {a a' b b' c c' d d' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i : d ⟶ d') :
    P₃ a b c d →+ P₃ a' b' c' d'
  /-- The operation `(y, x) ↦ φ(x, y)`. -/
  swap {a b c : 𝒟} : P₂ a b c ≃+ P₂ b a c
  /-- The operation `(y, x, z) ↦ φ(x, y, z)`. -/
  swap₃ {a b c d : 𝒟} : P₃ a b c d ≃+ P₃ b a c d
  /-- The operation `(y, z, x) ↦ φ(x, y, z)`. -/
  cycle {a b c d : 𝒟} : P₃ a b c d ≃+ P₃ b c a d
  /-- The operation `(x, y, z) ↦ φ(ψ(x, y), z)`. -/
  comp {a b c d e : 𝒟} : P₂ e c d → P₂ a b e → P₃ a b c d
  map₂_id {a b c : 𝒟} (φ : P₂ a b c) : map₂ (𝟙 a) (𝟙 b) (𝟙 c) φ = φ
  map₂_comp {a a' a'' b b' b'' c c' c'' : 𝒟} (f : a' ⟶ a) (f' : a'' ⟶ a') (g : b' ⟶ b)
    (g' : b'' ⟶ b') (h : c ⟶ c') (h' : c' ⟶ c'') (φ : P₂ a b c) :
    map₂ (f' ≫ f) (g' ≫ g) (h ≫ h') φ = map₂ f' g' h' (map₂ f g h φ)
  map₂_add_left {a a' b b' c c' : 𝒟} (f f' : a' ⟶ a) (g : b' ⟶ b) (h : c ⟶ c') (φ : P₂ a b c) :
    map₂ (f + f') g h φ = map₂ f g h φ + map₂ f' g h φ
  map₂_add_right {a a' b b' c c' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h h' : c ⟶ c') (φ : P₂ a b c) :
    map₂ f g (h + h') φ = map₂ f g h φ + map₂ f g h' φ
  map₃_id {a b c d : 𝒟} (φ : P₃ a b c d) : map₃ (𝟙 a) (𝟙 b) (𝟙 c) (𝟙 d) φ = φ
  map₃_comp {a a' a'' b b' b'' c c' c'' d d' d'' : 𝒟} (f : a' ⟶ a) (f' : a'' ⟶ a') (g : b' ⟶ b)
    (g' : b'' ⟶ b') (h : c' ⟶ c) (h' : c'' ⟶ c') (i : d ⟶ d') (i' : d' ⟶ d'') (φ : P₃ a b c d) :
    map₃ (f' ≫ f) (g' ≫ g) (h' ≫ h) (i ≫ i') φ = map₃ f' g' h' i' (map₃ f g h i φ)
  map₃_add_left {a a' b b' c c' d d' : 𝒟} (f f' : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i : d ⟶ d')
    (φ : P₃ a b c d) : map₃ (f + f') g h i φ = map₃ f g h i φ + map₃ f' g h i φ
  map₃_add_right {a a' b b' c c' d d' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i i' : d ⟶ d')
    (φ : P₃ a b c d) : map₃ f g h (i + i') φ = map₃ f g h i φ + map₃ f g h i' φ
  swap_swap {a b c : 𝒟} (φ : P₂ a b c) : swap (swap φ) = φ
  swap_map₂ {a a' b b' c c' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c ⟶ c') (φ : P₂ a b c) :
    swap (map₂ f g h φ) = map₂ g f h (swap φ)
  swap₃_swap₃ {a b c d : 𝒟} (φ : P₃ a b c d) : swap₃ (swap₃ φ) = φ
  swap₃_map₃ {a a' b b' c c' d d' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i : d ⟶ d')
    (φ : P₃ a b c d) : swap₃ (map₃ f g h i φ) = map₃ g f h i (swap₃ φ)
  cycle_cycle_cycle {a b c d : 𝒟} (φ : P₃ a b c d) : cycle (cycle (cycle φ)) = φ
  cycle_map₃ {a a' b b' c c' d d' : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i : d ⟶ d')
    (φ : P₃ a b c d) : cycle (map₃ f g h i φ) = map₃ g h f i (cycle φ)
  swap₃_cycle_swap₃_cycle {a b c d : 𝒟} (φ : P₃ a b c d) : swap₃ (cycle (swap₃ (cycle φ))) = φ
  add_comp {a b c d e : 𝒟} (φ φ' : P₂ e c d) (ψ : P₂ a b e) :
    comp (φ + φ') ψ = comp φ ψ + comp φ' ψ
  comp_add {a b c d e : 𝒟} (φ : P₂ e c d) (ψ ψ' : P₂ a b e) :
    comp φ (ψ + ψ') = comp φ ψ + comp φ ψ'
  comp_map₂ {a a' b b' c c' d d' e : 𝒟} (f : a' ⟶ a) (g : b' ⟶ b) (h : c' ⟶ c) (i : d ⟶ d')
    (φ : P₂ e c d) (ψ : P₂ a b e) :
    comp (map₂ (𝟙 e) h i φ) (map₂ f g (𝟙 e) ψ) = map₃ f g h i (comp φ ψ)
  comp_map₂_right {a b c d e e' : 𝒟} (j : e ⟶ e') (φ : P₂ e' c d) (ψ : P₂ a b e) :
    comp φ (map₂ (𝟙 a) (𝟙 b) j ψ) = comp (map₂ j (𝟙 c) (𝟙 d) φ) ψ
  comp_swap {a b c d e : 𝒟} (φ : P₂ e c d) (ψ : P₂ a b e) : comp φ (swap ψ) = swap₃ (comp φ ψ)

attribute [instance] StarPseudoTensor.addCommGroup₂ StarPseudoTensor.addCommGroup₃

/-- A *Lie-\* algebra*: an object with an antisymmetric `*`-operation from two copies of it to
itself, the bracket, that satisfies the Jacobi identity. -/
structure LieStarAlgebra {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟]
    (P : StarPseudoTensor.{w} 𝒟) where
  carrier : 𝒟
  bracket : P.P₂ carrier carrier carrier
  antisymm : P.swap bracket = -bracket
  jacobi : P.comp bracket bracket + P.cycle (P.comp bracket bracket) +
    P.cycle (P.cycle (P.comp bracket bracket)) = 0

namespace LieStarAlgebra

variable {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟] {P : StarPseudoTensor.{w} 𝒟}

@[ext]
structure Hom (L M : LieStarAlgebra P) where
  hom : L.carrier ⟶ M.carrier
  map_bracket : P.map₂ (𝟙 _) (𝟙 _) hom L.bracket = P.map₂ hom hom (𝟙 _) M.bracket

instance instCategory : Category (LieStarAlgebra P) where
  Hom := Hom
  id L := ⟨𝟙 _, rfl⟩
  comp {L M N} f g := ⟨f.hom ≫ g.hom, by
    have h₁ := P.map₂_comp (𝟙 L.carrier) (𝟙 _) (𝟙 L.carrier) (𝟙 _) f.hom g.hom L.bracket
    have h₂ := P.map₂_comp f.hom (𝟙 L.carrier) f.hom (𝟙 L.carrier) (𝟙 M.carrier) g.hom M.bracket
    have h₃ := P.map₂_comp (𝟙 M.carrier) f.hom (𝟙 M.carrier) f.hom g.hom (𝟙 N.carrier) M.bracket
    have h₄ := P.map₂_comp g.hom f.hom g.hom f.hom (𝟙 N.carrier) (𝟙 N.carrier) N.bracket
    simp only [Category.id_comp, Category.comp_id] at h₁ h₂ h₃ h₄
    rw [h₁, f.map_bracket, ← h₂, h₃, g.map_bracket, h₄]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end LieStarAlgebra
