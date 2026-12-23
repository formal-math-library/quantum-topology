import Canon.AlgebraicGeometry.Curve.Pfaffian
import Canon.AlgebraicGeometry.Stack.BunG
import Canon.CategoryTheory.Monoidal.Picard
import Canon.RepresentationTheory.GeometricLanglands.Oper
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

namespace SquareRoot

variable {K : C}

/-- A morphism of square roots of `K`: an isomorphism `f : M ≅ M'` with `(f ⊗ f) ≫ ι' = ι` for
the squaring isomorphisms `ι : M ⊗ M ≅ K`, `ι' : M' ⊗ M' ≅ K`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (190).
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
@[ext]
structure Hom (r s : SquareRoot K) where
  /-- The isomorphism of roots. -/
  iso : r.root ≅ s.root
  comm : (iso.hom ⊗ₘ iso.hom) ≫ s.iso.hom = r.iso.hom

/-- The groupoid `K^{1/2}` of square roots of `K`; for `K = ν` on `Bun_{SO_n}`,
`ν^{1/2}(Bun_{SO_n})`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (190).
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
instance category : Category (SquareRoot K) where
  Hom := Hom
  id r := ⟨Iso.refl _, by
    simp only [Iso.refl_hom, tensorHom_id, id_whiskerRight, Category.id_comp]⟩
  comp f g := ⟨f.iso ≪≫ g.iso, by
    rw [Iso.trans_hom, ← tensorHom_comp_tensorHom, Category.assoc, g.comm, f.comm]⟩
  id_comp f := Hom.ext (Iso.refl_trans f.iso)
  comp_id f := Hom.ext (Iso.trans_refl f.iso)
  assoc f g h := Hom.ext (Iso.trans_assoc f.iso g.iso h.iso)

end SquareRoot

/-- The left-nested tensor power `M^{⊗ n}`: `M^{⊗ 0} = 𝟙`, `M^{⊗ (n+1)} = M^{⊗ n} ⊗ M`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def leftTensorPow (M : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => leftTensorPow M n ⊗ M

/-- The tensor power `f^{⊗ n} : M^{⊗ n} ⟶ M'^{⊗ n}` of a morphism.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def leftTensorPowMap {M M' : C} (f : M ⟶ M') :
    (n : ℕ) → (leftTensorPow M n ⟶ leftTensorPow M' n)
  | 0 => 𝟙 _
  | n + 1 => leftTensorPowMap f n ⊗ₘ f

/-- `M^{⊗ a} ⊗ M^{⊗ b} ≅ M^{⊗ (a + b)}`, by unitors and associators.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def leftTensorPowAdd (M : C) (a : ℕ) :
    (b : ℕ) → (leftTensorPow M a ⊗ leftTensorPow M b ≅ leftTensorPow M (a + b))
  | 0 => ρ_ (leftTensorPow M a)
  | b + 1 => (α_ (leftTensorPow M a) (leftTensorPow M b) M).symm ≪≫
      whiskerRightIso (leftTensorPowAdd M a b) M

/-- An object of `μ∞tors^θ`: `A` with `φ : A^{⊗ 2n} ≅ K^{⊗ n}` for some `n ≥ 1`; for
`K = ω̃_{Bun_G}` in line bundles on `Bun_G`, the objects of `μ∞tors^θ(Bun_G)`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
structure TorsionSquareRoot (K : C) where
  /-- The line bundle `A`. -/
  root : C
  /-- The level `n`. -/
  level : ℕ
  level_pos : 0 < level
  /-- The identification `φ : A^{⊗ 2n} ≅ K^{⊗ n}`. -/
  iso : leftTensorPow root (2 * level) ≅ leftTensorPow K level

namespace TorsionSquareRoot

variable {K : C} (x : TorsionSquareRoot K)

/-- The power `φ^{⊗ k} : A^{⊗ 2nk} ≅ K^{⊗ nk}`, the image of `(A, n, φ)` at level `nk`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def powIso : (k : ℕ) → (leftTensorPow x.root (2 * x.level * k) ≅ leftTensorPow K (x.level * k))
  | 0 => Iso.refl (𝟙_ C)
  | k + 1 => (leftTensorPowAdd x.root (2 * x.level * k) (2 * x.level)).symm ≪≫
      tensorIso (powIso k) x.iso ≪≫ leftTensorPowAdd K (x.level * k) x.level

/-- The identification at a level `N` divisible by `n`: `φ^{⊗ N/n} : A^{⊗ 2N} ≅ K^{⊗ N}`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
def levelIso (N : ℕ) (h : x.level ∣ N) : leftTensorPow x.root (2 * N) ≅ leftTensorPow K N :=
  have hN : x.level * (N / x.level) = N := Nat.mul_div_cancel' h
  eqToIso (congrArg (leftTensorPow x.root)
      (show 2 * N = 2 * x.level * (N / x.level) by rw [Nat.mul_assoc, hN])) ≪≫
    x.powIso (N / x.level) ≪≫ eqToIso (congrArg (leftTensorPow K) hN)

/-- A morphism of `μ∞tors^θ`: an isomorphism `f : A ≅ A'` compatible with the identifications at
every common level `N` of the two objects divisible by some `m > 0`, i.e. at some stage of the
union over `n`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
@[ext]
structure Hom (x y : TorsionSquareRoot K) where
  /-- The isomorphism of line bundles. -/
  iso : x.root ≅ y.root
  compat : ∃ m, 0 < m ∧ ∀ N (hx : x.level ∣ N) (hy : y.level ∣ N), m ∣ N →
    leftTensorPowMap iso.hom (2 * N) ≫ (y.levelIso N hy).hom = (x.levelIso N hx).hom

/-- The groupoid `μ∞tors^θ` of `2n`-th roots of `K^{⊗ n}`.
See more: beilinson-drinfeld-hitchin, §4.0.1, unnumbered.
Catalogue: rt-def-groupoid-∞tors-2n-th-roots-bung-n. -/
instance category : Category (TorsionSquareRoot K) where
  Hom := Hom
  id x := ⟨Iso.refl _, 1, Nat.one_pos, fun N _ _ _ => by
    have h : ∀ n, leftTensorPowMap (𝟙 x.root) n = 𝟙 _ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [leftTensorPowMap, ih, id_tensorHom_id]; rfl
    simp only [Iso.refl_hom, h, Category.id_comp]⟩
  comp := fun {x y z} f g => ⟨f.iso ≪≫ g.iso, by
    obtain ⟨m₁, h₁, hf⟩ := f.compat
    obtain ⟨m₂, h₂, hg⟩ := g.compat
    refine ⟨m₁ * m₂ * y.level, Nat.mul_pos (Nat.mul_pos h₁ h₂) y.level_pos,
      fun N hx hz hN => ?_⟩
    have hc : ∀ n, leftTensorPowMap (f.iso.hom ≫ g.iso.hom) n =
        leftTensorPowMap f.iso.hom n ≫ leftTensorPowMap g.iso.hom n := fun n => by
      induction n with
      | zero => exact (Category.comp_id _).symm
      | succ n ih =>
        show leftTensorPowMap _ n ⊗ₘ _ =
          (leftTensorPowMap _ n ⊗ₘ _) ≫ (leftTensorPowMap _ n ⊗ₘ _)
        rw [ih]; exact (tensorHom_comp_tensorHom _ _ _ _).symm
    have hy : y.level ∣ N := (dvd_mul_left _ _).trans hN
    rw [Iso.trans_hom, hc, Category.assoc,
      hg N hy hz (((dvd_mul_left m₂ m₁).mul_right _).trans hN),
      hf N hx hy (((dvd_mul_right m₁ m₂).mul_right _).trans hN)]⟩
  id_comp f := Hom.ext (Iso.refl_trans f.iso)
  comp_id f := Hom.ext (Iso.trans_refl f.iso)
  assoc f g h := Hom.ext (Iso.trans_assoc f.iso g.iso h.iso)

end TorsionSquareRoot

end CategoryTheory.MonoidalCategory

namespace CategoryTheory

/-- The twisting data of `Z tors^θ`: functors `E ↦ E · α(L₂/L₁)` on a groupoid `B` of `Z`-torsors
for `L₁, L₂ ∈ Θ = ω^{1/2}`, with `α(L₃/L₂) α(L₂/L₁) ≅ α(L₃/L₁)`, `𝟭 ≅ α(L/L)` and their
coherence; that is, a pseudofunctor `LocallyDiscrete (Codiscrete Θ)ᵒᵖ ⥤ᵖ Cat` with constant value
`B`. The twist is a free parameter, not the contracted product with `α_*(L₂/L₁)`, so
`Z tors^θ(X)` is reached only once a `TorsorTwist` instance at `B = Z tors(X)` exists; none is
declared.
See more: beilinson-drinfeld-hitchin, §3.4.3, unnumbered.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
structure TorsorTwist (B : Type*) [Category B] (Θ : Type*) where
  /-- The twist `E ↦ E · α(L₂/L₁)`. -/
  tw : Θ → Θ → B ⥤ B
  /-- `(E · α(L₃/L₂)) · α(L₂/L₁) ≅ E · α(L₃/L₁)`. -/
  mul : ∀ L₁ L₂ L₃, tw L₂ L₃ ⋙ tw L₁ L₂ ≅ tw L₁ L₃
  /-- `E ≅ E · α(L/L)`. -/
  one : ∀ L, 𝟭 B ≅ tw L L
  mul_assoc : ∀ L₁ L₂ L₃ L₄ (E : B), (tw L₁ L₂).map ((mul L₂ L₃ L₄).hom.app E) ≫
    (mul L₁ L₂ L₄).hom.app E =
      (mul L₁ L₂ L₃).hom.app ((tw L₃ L₄).obj E) ≫ (mul L₁ L₃ L₄).hom.app E
  one_mul : ∀ L₁ L₂ (E : B),
    (one L₁).hom.app ((tw L₁ L₂).obj E) ≫ (mul L₁ L₁ L₂).hom.app E = 𝟙 _
  mul_one : ∀ L₁ L₂ (E : B),
    (tw L₁ L₂).map ((one L₂).hom.app E) ≫ (mul L₁ L₂ L₂).hom.app E = 𝟙 _

/-- An object `E.L` of `Z tors^θ`: a `Z`-torsor `E` and `L ∈ Θ`. For `X` (resp. `Spec O`), `Θ`
the theta characteristics `ω^{1/2}(X)` (resp. `ω^{1/2}(O)`): `Z tors^θ(X)` (resp. `Z tors^θ(O)`).
See more: beilinson-drinfeld-hitchin, §3.4.3, unnumbered.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
structure TorsorTwist.Obj {B : Type*} [Category B] {Θ : Type*} (T : TorsorTwist B Θ) where
  /-- The `Z`-torsor `E`. -/
  tors : B
  /-- The square root `L` of `ω`. -/
  theta : Θ

/-- The groupoid `Z tors^θ`: `Mor(E₁.L₁, E₂.L₂) = Mor(E₁, E₂ · α(L₂/L₁))`, composed through
`mul`. It is equivalent to Mathlib's `Pseudofunctor.CoGrothendieck` of the pseudofunctor of `T`
(`TorsorTwist.Sanity.nonempty_equiv_coGrothendieck`).
See more: beilinson-drinfeld-hitchin, §3.4.3, unnumbered.
Catalogue: rt-def-groupoid-z-tors-theta-theta-twisted-z-torsors. -/
instance TorsorTwist.category {B : Type*} [Category B] {Θ : Type*} (T : TorsorTwist B Θ) :
    Category T.Obj where
  Hom x y := x.tors ⟶ (T.tw x.theta y.theta).obj y.tors
  id x := (T.one x.theta).hom.app x.tors
  comp f g := f ≫ (T.tw _ _).map g ≫ (T.mul _ _ _).hom.app _
  id_comp f := by
    rw [← Category.assoc, ← NatTrans.naturality, Functor.id_map, Category.assoc, T.one_mul,
      Category.comp_id]
  comp_id f := by rw [T.mul_one]; exact Category.comp_id f
  assoc := fun {W X Y _} f g h => by
    have e := (T.mul W.theta X.theta Y.theta).hom.naturality h
    simp only [Functor.map_comp, Category.assoc]
    erw [T.mul_assoc, reassoc_of% e]

end CategoryTheory

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {p : X ⟶ Spec R}

/-- A morphism of theta characteristics (of `ω^{1/2}(X)`): `f : L ≅ L'` with
`(f ⊗ f) ≫ ι' = ι`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (190).
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
@[ext]
structure Scheme.ThetaCharacteristic.Hom (L L' : Scheme.ThetaCharacteristic p) where
  /-- The isomorphism of square roots. -/
  iso : L.root ≅ L'.root
  comm : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (MonoidalCategory.tensorHom (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      (SheafOfModules.Hom.val iso.hom) (SheafOfModules.Hom.val iso.hom)) ≫ L'.iso.hom = L.iso.hom

/-- The groupoid `ω^{1/2}(X)` of square roots of `ω_X`, the domain of the functor (190).
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (190).
Catalogue: rt-con-category-nu-1-2-square-roots-nu-functor-pf-omega-1-2-nu-1-2. -/
instance Scheme.ThetaCharacteristic.category : Category (Scheme.ThetaCharacteristic p) where
  Hom := Hom
  id L := ⟨Iso.refl _, by
    erw [SheafOfModules.id_val, id_tensorHom_id, CategoryTheory.Functor.map_id]
    exact Category.id_comp _⟩
  comp f g := ⟨f.iso ≪≫ g.iso, by
    erw [SheafOfModules.comp_val, ← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc,
      g.comm, f.comm]⟩
  id_comp f := Hom.ext (Iso.refl_trans f.iso)
  comp_id f := Hom.ext (Iso.trans_refl f.iso)
  assoc f g h := Hom.ext (Iso.trans_assoc f.iso g.iso h.iso)

end AlgebraicGeometry
