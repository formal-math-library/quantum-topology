import Canon.AlgebraicTopology.CofibrationCategory.Stable
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.CategoryTheory.Monoidal.Category

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
universe w v u v' u'
namespace SymmetricSpectrum
variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}

/-- A symmetric ring spectrum `R` over `S`: its category of right modules with underlying spectra,
flat modules, `R` as a module, the unit `𝕊 → R`, the action of `π_*R` on `π_*M`, free modules
`F_n Sᵐ ∧ R` with their classes `ι · 1`, and mapping cones of modules, whose underlying spectra are
the mapping cones of `S`. Laws: free modules and cones of flat modules are flat, every module has a
functorial flat resolution (Construction I.5.53 for `R = 𝕊`), `F_0 S⁰ ∧ R ≅ R` with `ι · 1 ↦ 1`,
the action is natural, unital, associative and `∂`-linear, `F_n Sᵐ ∧ R` is free on `F_n Sᵐ`
(matching `ι` with `ι · 1`), and `π_*(F_n Sᵐ ∧ R)` is free on `ι · 1`. The flat cofibrations of
Proposition 1.27 are not part of the data, and the class of flat modules is fixed by these laws only
up to an equivalence of derived categories.
See more: Schwede, Symmetric spectra, p. 402, prose, unnumbered.
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
structure RingSpectrum (S : HomotopySetting.{w} C) where
  /-- The right `R`-modules. -/
  Mod : Type u
  /-- The `R`-module homomorphisms. -/
  [category : Category.{v} Mod]
  /-- The underlying symmetric spectrum of a module. -/
  forget : Mod ⥤ C
  /-- The flat modules. -/
  IsFlat : Mod → Prop
  /-- `R` as a right module over itself. -/
  self : Mod
  /-- The unit `𝕊 → R`. -/
  unit : S.sphere ⟶ forget.obj self
  /-- The action `π_a M × π_b R → π_c M`, `a + b = c` (for `M = R` the product of `π_*R`). -/
  act (M : Mod) {a b c : ℤ} (h : a + b = c) : (S.trueHomotopy a).obj (forget.obj M) →+
    (S.trueHomotopy b).obj (forget.obj self) →+ (S.trueHomotopy c).obj (forget.obj M)
  /-- The free module `F_n Sᵐ ∧ R`. -/
  free (n m : ℕ) : Mod
  /-- The class `ι · 1 ∈ π_{m-n}(F_n Sᵐ ∧ R)`. -/
  freeClass (n m : ℕ) {k : ℤ} (h : (m : ℤ) - n = k) :
    (S.trueHomotopy k).obj (forget.obj (free n m))
  /-- The mapping cone of a module homomorphism. -/
  cone : Arrow Mod ⥤ Mod
  /-- The inclusion `Y → C(f)`. -/
  coneIncl : Arrow.rightFunc ⟶ cone
  /-- The underlying spectrum of `C(f)` is the mapping cone of the underlying map. -/
  forgetCone (f : Arrow Mod) : forget.obj (cone.obj f) ≅ S.cone.obj (forget.mapArrow.obj f)
  /-- Under `forgetCone`, the inclusion is that of the underlying mapping cone. -/
  forget_coneIncl (f : Arrow Mod) :
    forget.map (coneIncl.app f) ≫ (forgetCone f).hom = S.coneIncl.app (forget.mapArrow.obj f)
  /-- Free modules are flat. -/
  isFlat_free (n m : ℕ) : IsFlat (free n m)
  /-- Flatness is invariant under isomorphism. -/
  isFlat_of_iso {M N : Mod} (e : M ≅ N) : IsFlat M → IsFlat N
  /-- The mapping cone of a map of flat modules is flat. -/
  isFlat_cone (f : Arrow Mod) : IsFlat f.left → IsFlat f.right → IsFlat (cone.obj f)
  /-- A functorial flat resolution: flat modules `M♭` and natural stable equivalences `M♭ → M`. -/
  exists_flatResolution : ∃ (P : Mod ⥤ Mod) (r : P ⟶ 𝟭 Mod),
    ∀ M, IsFlat (P.obj M) ∧ S.stableEquivalence (forget.map (r.app M))
  /-- `F_0 S⁰ ∧ R ≅ R`. -/
  freeZeroIso : free 0 0 ≅ self
  /-- Under `F_0 S⁰ ∧ R ≅ R`, `ι · 1` is the unit class `1 ∈ π_0 R`, the image of `1 ∈ π_0 𝕊`. -/
  map_freeClass_zero :
    (S.trueHomotopy 0).map (forget.map freeZeroIso.hom) (freeClass 0 0 (sub_self _)) =
      (S.trueHomotopy 0).map unit S.sphereFundamentalClass
  /-- The action is natural in module maps: `π_*(g)(w · y) = π_*(g)(w) · y`. -/
  map_act {M N : Mod} (g : M ⟶ N) {a b c : ℤ} (h : a + b = c)
    (w : (S.trueHomotopy a).obj (forget.obj M)) (y : (S.trueHomotopy b).obj (forget.obj self)) :
    (S.trueHomotopy c).map (forget.map g) (act M h w y) =
      act N h ((S.trueHomotopy a).map (forget.map g) w) y
  /-- The unit law `w · 1 = w`. -/
  act_one (M : Mod) {a : ℤ} (w : (S.trueHomotopy a).obj (forget.obj M)) :
    act M (add_zero a) w ((S.trueHomotopy 0).map unit S.sphereFundamentalClass) = w
  /-- The connecting map `∂ : π_{1+*} C(f) → π_* X` of a module cone is `π_*R`-linear,
  `∂(w · y) = ∂(w) · y` (right action: no sign). -/
  connecting_act (f : Arrow Mod) {a b c : ℤ} (h : a + b = c)
    (w : (S.trueHomotopy (1 + a)).obj (forget.obj (cone.obj f)))
    (y : (S.trueHomotopy b).obj (forget.obj self)) :
    S.coneConnecting c (forget.mapArrow.obj f).hom
        ((S.trueHomotopy (1 + c)).map (forgetCone f).hom (act (cone.obj f) (by omega) w y)) =
      act f.left h (S.coneConnecting a (forget.mapArrow.obj f).hom
        ((S.trueHomotopy (1 + a)).map (forgetCone f).hom w)) y
  /-- The action is associative, `(w · y) · z = w · (y · z)`, the product of `π_*R` being the
  action on `R` itself. -/
  act_assoc (M : Mod) {a b c d e f : ℤ} (h₁ : a + b = e) (h₂ : e + c = f) (h₃ : b + c = d)
    (h₄ : a + d = f) (w : (S.trueHomotopy a).obj (forget.obj M))
    (y : (S.trueHomotopy b).obj (forget.obj self)) (z : (S.trueHomotopy c).obj (forget.obj self)) :
    act M h₂ (act M h₁ w y) z = act M h₄ w (act self h₃ y z)
  /-- `F_n Sᵐ ∧ R` is free on `F_n Sᵐ`: module maps `F_n Sᵐ ∧ R → M` are maps `F_n Sᵐ → M`. -/
  homEquiv (n m : ℕ) (M : Mod) : (free n m ⟶ M) ≃ (S.free n m ⟶ forget.obj M)
  /-- The bijection `homEquiv` is natural in `M`. -/
  homEquiv_comp (n m : ℕ) {M N : Mod} (f : free n m ⟶ M) (g : M ⟶ N) :
    homEquiv n m N (f ≫ g) = homEquiv n m M f ≫ forget.map g
  /-- The bijection matches the fundamental class `ι` of `F_n Sᵐ` with `ι · 1`. -/
  map_homEquiv_fundamentalClass (n m : ℕ) {M : Mod} (f : free n m ⟶ M) :
    (S.trueHomotopy _).map (homEquiv n m M f) (S.fundamentalClass n m) =
      (S.trueHomotopy _).map (forget.map f) (freeClass n m rfl)
  /-- `π_*(F_n Sᵐ ∧ R)` is free on `ι · 1`: `w ↦ ι · w` is bijective `π_b R → π_{(m-n)+b}`. -/
  act_freeClass_bijective (n m : ℕ) {k b d : ℤ} (hk : (m : ℤ) - n = k) (h : k + b = d) :
    Function.Bijective (act (free n m) h (freeClass n m hk))

namespace RingSpectrum
attribute [instance] category
variable (R : RingSpectrum S)

/-- The underlying symmetric spectrum of `R`.
See more: Schwede, Symmetric spectra, p. 402, prose, unnumbered.
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
abbrev spectrum : C := R.forget.obj R.self

/-- The category `(mod-R)♭` of flat right `R`-modules.
See more: Schwede, Symmetric spectra, p. 402, prose, unnumbered.
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
abbrev FlatModule : Type u := ObjectProperty.FullSubcategory R.IsFlat

/-- The weak equivalences of `(mod-R)♭`: maps whose underlying map is a stable equivalence.
See more: Schwede, Symmetric spectra, p. 402, prose, unnumbered.
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
instance FlatModule.categoryWithWeakEquivalences : CategoryWithWeakEquivalences R.FlatModule where
  weakEquivalences := S.stableEquivalence.inverseImage (ObjectProperty.ι _ ⋙ R.forget)

/-- The derived category `D(R) = Ho((mod-R)♭)`: flat `R`-modules, stable equivalences inverted.
See more: Schwede, Symmetric spectra, p. 402, prose, unnumbered.
Catalogue: ht-con-derived-category-of-a-ring-spectrum. -/
abbrev DerivedCategory : Type u := HoCat R.FlatModule

/-- A left multiplication `λ_x : F_n S^{k+n} ∧ R → M` by `x ∈ π_k M`: it takes `ι · 1` to `x`
(it exists iff `x` is in the image of `c : π̂_k M → π_k M`).
See more: Schwede, Symmetric spectra, Exercise E.IV.16.
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
structure LeftMultiplication (M : R.Mod) {k : ℤ} (x : (S.trueHomotopy k).obj (R.forget.obj M)) where
  /-- The level `n`. -/
  n : ℕ
  /-- The sphere dimension `m = k + n`. -/
  m : ℕ
  /-- `m - n = k`. -/
  hk : (m : ℤ) - n = k
  /-- The homomorphism `λ_x`. -/
  hom : R.free n m ⟶ M
  /-- `λ_x` takes `ι · 1` to `x`. -/
  map_freeClass : (S.trueHomotopy k).map (R.forget.map hom) (R.freeClass n m hk) = x

namespace LeftMultiplication
variable {R} {M : R.Mod} {k : ℤ} {x : (S.trueHomotopy k).obj (R.forget.obj M)}
  (lam : R.LeftMultiplication M x)

/-- The arrow `λ_x` whose mapping cone is `M/xR`.
See more: Schwede, Symmetric spectra, Exercise E.IV.16.
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
abbrev arrow : Arrow R.Mod := Arrow.mk lam.hom

/-- `M/xR`, the mapping cone of `λ_x`.
See more: Schwede, Symmetric spectra, Exercise E.IV.16.
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
abbrev quotient : R.Mod := R.cone.obj lam.arrow

/-- The inclusion `M → M/xR`.
See more: Schwede, Symmetric spectra, Exercise E.IV.16.
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
abbrev quotientIncl : M ⟶ lam.quotient := R.coneIncl.app lam.arrow

/-- The connecting map `π_{1+d}(M/xR) → π_d(F_n S^{k+n} ∧ R)` of the mapping cone of `λ_x`.
See more: Schwede, Symmetric spectra, Exercise E.IV.16.
Catalogue: ht-con-cone-of-left-multiplication-by-a-homotopy-class. -/
noncomputable def connecting (d : ℤ) : (S.trueHomotopy (1 + d)).obj (R.forget.obj lam.quotient) ⟶
    (S.trueHomotopy d).obj (R.forget.obj (R.free lam.n lam.m)) :=
  (S.trueHomotopy (1 + d)).map (R.forgetCone lam.arrow).hom ≫
    S.coneConnecting d (R.forget.mapArrow.obj lam.arrow).hom

/-- The Toda bracket `⟨x, y, z⟩ ⊆ π_{1+k+l+j} M`: all `α` with `j(α) = ỹ · z` for some
`ỹ ∈ π_{1+k+l}(M/xR)` with `δ(ỹ) = y`; `δ(ỹ) = y` is read as `∂ỹ = ι · y`, through
`π_*(F_n S^{k+n} ∧ R) ≅ π_{*-k} R`. No hypothesis `xy = 0 = yz` is taken: the set is empty
when `xy ≠ 0` or `yz ≠ 0`.
See more: Schwede, Symmetric spectra, Exercise E.IV.16(ii).
Catalogue: ht-def-toda-bracket. -/
def todaBracket {l j : ℤ} (y : (S.trueHomotopy l).obj R.spectrum)
    (z : (S.trueHomotopy j).obj R.spectrum) :
    Set ((S.trueHomotopy (1 + (k + l) + j)).obj (R.forget.obj M)) :=
  {α | ∃ yt : (S.trueHomotopy (1 + (k + l))).obj (R.forget.obj lam.quotient),
    lam.connecting (k + l) yt = R.act (R.free lam.n lam.m) rfl (R.freeClass lam.n lam.m lam.hk) y ∧
      (S.trueHomotopy _).map (R.forget.map lam.quotientIncl) α = R.act lam.quotient rfl yt z}

end LeftMultiplication

/-- Levels of `R` and of a module `M` in a monoidal category `V` of based spaces: spheres, cones,
`Sᵃ ∧ Sᵇ ≅ S^{a+b}`, `Mₙ`, `Rₘ`, actions `Mₙ ∧ Rₘ → M_{n+m}`, products, the gluing sphere of
Construction 2.8, and the naive classes of `S^d → M_q` and `S^d → R_q` (zero on maps extending
over the cone). Laws: Prop. I.6.25(iii) as printed, `⟨f⟩·⟨g⟩ = (−1)^{nl}·⟨f·g⟩` for the action and
`⟨g⟩·⟨h⟩ = (−1)^{mj}·⟨g·h⟩` for the product (`f : Sᵃ → Mₙ`, `g : Sᵇ → Rₘ`, `h : Sᶜ → Rₚ`,
`k = a − n`, `l = b − m`, `j = c − p`), associativity of `Sᵃ ∧ Sᵇ ≅ S^{a+b}` and of the action, and
`exists_lift`, which ties the gluing sphere and the classes to the mapping cone `M/xR`: it is the
geometric step behind Prop. IV.2.9, whose sign `±` is left open here as it is there.
The print's `R_{m+j}`, `M_{n+m+j}` and `S^{j+n}` are read as `R_{m+p}`, `M_{n+m+p}` and `S^{j+p}`.
Not claimed: that the levels of a symmetric ring spectrum in based spaces form an instance.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
structure GeometricLevels (M : R.Mod) (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [HasPushouts V] where
  /-- `Sᵈ`. -/
  sphere : ℕ → V
  /-- The cone `C(Sᵈ)`. -/
  cone : ℕ → V
  /-- `Sᵈ → C(Sᵈ)`. -/
  coneIncl (d : ℕ) : sphere d ⟶ cone d
  /-- `Sᵃ ∧ Sᵇ ≅ S^{a+b}`. -/
  sphereMul (a b : ℕ) : sphere a ⊗ sphere b ≅ sphere (a + b)
  /-- `Mₙ`. -/
  modLevel : ℕ → V
  /-- `Rₘ`. -/
  ringLevel : ℕ → V
  /-- `a_{n,m} : Mₙ ∧ Rₘ → M_{n+m}`. -/
  act (n m : ℕ) : modLevel n ⊗ ringLevel m ⟶ modLevel (n + m)
  /-- `μ_{n,m} : Rₙ ∧ Rₘ → R_{n+m}`. -/
  mul (n m : ℕ) : ringLevel n ⊗ ringLevel m ⟶ ringLevel (n + m)
  /-- `C(S^{a+b}) ∧ Sᶜ ∪ Sᵃ ∧ C(S^{b+c})` is the sphere `S^{1+a+b+c}`. -/
  gluedSphere (a b c : ℕ) : pushout (((sphereMul a b).hom ≫ coneIncl (a + b)) ▷ sphere c)
    ((α_ _ _ _).hom ≫ sphere a ◁ ((sphereMul b c).hom ≫ coneIncl (b + c))) ≅
      sphere (1 + (a + b + c))
  /-- The naive class in `π̂_k M`, `k = d - q`, of `S^d → M_q`. -/
  levelClass {d q : ℕ} {k : ℤ} (hk : (d : ℤ) - q = k) :
    (sphere d ⟶ modLevel q) → (S.naive k).obj (R.forget.obj M)
  /-- A map extending over the cone has class `0`. -/
  levelClass_coneIncl {d q : ℕ} {k : ℤ} (hk : (d : ℤ) - q = k) (u : cone d ⟶ modLevel q) :
    levelClass hk (coneIncl d ≫ u) = 0
  /-- The naive class in `π̂_k R`, `k = d - q`, of `S^d → R_q`. -/
  ringLevelClass {d q : ℕ} {k : ℤ} (hk : (d : ℤ) - q = k) :
    (sphere d ⟶ ringLevel q) → (S.naive k).obj R.spectrum
  /-- A map extending over the cone has class `0`. -/
  ringLevelClass_coneIncl {d q : ℕ} {k : ℤ} (hk : (d : ℤ) - q = k) (u : cone d ⟶ ringLevel q) :
    ringLevelClass hk (coneIncl d ≫ u) = 0
  /-- Prop. I.6.25(iii): `⟨f⟩·⟨g⟩ = (−1)^{nl}·⟨f·g⟩`, `l = b − m`, for `f·g = a_{n,m} ∘ (f ∧ g)`. -/
  comparison_levelClass_product {a b n m : ℕ} {k l : ℤ} (hk : (a : ℤ) - n = k)
    (hl : (b : ℤ) - m = l) (f : sphere a ⟶ modLevel n) (g : sphere b ⟶ ringLevel m) :
    R.act M rfl ((S.comparison k).app _ (levelClass hk f))
        ((S.comparison l).app _ (ringLevelClass hl g)) =
      ((-1 : ℤˣ) ^ (n * l)) • (S.comparison (k + l)).app _
        (levelClass (by push_cast; omega) ((sphereMul a b).inv ≫ (f ⊗ₘ g) ≫ act n m))
  /-- Prop. I.6.25(iii) for `M = R`: `⟨g⟩·⟨h⟩ = (−1)^{mj}·⟨g·h⟩`, `j = c − p`, for
  `g·h = μ_{m,p} ∘ (g ∧ h)`, the product being that of `π_*R`. -/
  comparison_ringLevelClass_ringProduct {b c m p : ℕ} {l j : ℤ} (hl : (b : ℤ) - m = l)
    (hj : (c : ℤ) - p = j) (g : sphere b ⟶ ringLevel m) (h : sphere c ⟶ ringLevel p) :
    R.act R.self rfl ((S.comparison l).app _ (ringLevelClass hl g))
        ((S.comparison j).app _ (ringLevelClass hj h)) =
      ((-1 : ℤˣ) ^ (m * j)) • (S.comparison (l + j)).app _
        (ringLevelClass (by push_cast; omega) ((sphereMul b c).inv ≫ (g ⊗ₘ h) ≫ mul m p))
  /-- `Sᵃ ∧ Sᵇ ∧ Sᶜ ≅ S^{a+b+c}` is associative. -/
  sphereMul_assoc (a b c : ℕ) : (sphereMul a b).hom ▷ sphere c ≫ (sphereMul (a + b) c).hom =
    (α_ _ _ _).hom ≫ sphere a ◁ (sphereMul b c).hom ≫ (sphereMul a (b + c)).hom ≫
      eqToHom (by rw [Nat.add_assoc])
  /-- The action is associative: `a_{n+m,p} ∘ (a_{n,m} ∧ R_p) = a_{n,m+p} ∘ (Mₙ ∧ μ_{m,p}) ∘ α`. -/
  act_assoc (n m p : ℕ) : act n m ▷ ringLevel p ≫ act (n + m) p =
    (α_ _ _ _).hom ≫ modLevel n ◁ mul m p ≫ act n (m + p) ≫ eqToHom (by rw [Nat.add_assoc])
  /-- A nullhomotopy `H` of `f·g` and the cone on `ι·⟨g⟩` glue to a class `ỹ ∈ π_{1+k+l}(M/xR)`,
  `x = ⟨f⟩`, with `∂ỹ = ι·⟨g⟩`. Let `H̄` be a nullhomotopy of `g·h` and `u` the glued map on
  `S^{1+a+b+c}`, that is `H·Sᶜ` on `C(S^{a+b}) ∧ Sᶜ` and `Sᵃ·H̄` on `Sᵃ ∧ C(S^{b+c})`. Then
  `M → M/xR` takes `⟨u⟩` to `±ỹ·⟨h⟩`. -/
  exists_lift {a b n m : ℕ} {k l : ℤ} (hk : (a : ℤ) - n = k) (hl : (b : ℤ) - m = l)
    (f : sphere a ⟶ modLevel n) (g : sphere b ⟶ ringLevel m) (H : cone (a + b) ⟶ modLevel (n + m))
    (_ : coneIncl (a + b) ≫ H = (sphereMul a b).inv ≫ (f ⊗ₘ g) ≫ act n m)
    (lam : R.LeftMultiplication M ((S.comparison k).app _ (levelClass hk f))) :
    ∃ yt : (S.trueHomotopy (1 + (k + l))).obj (R.forget.obj lam.quotient),
      lam.connecting (k + l) yt = R.act (R.free lam.n lam.m) rfl (R.freeClass lam.n lam.m lam.hk)
        ((S.comparison l).app _ (ringLevelClass hl g)) ∧
      ∀ {c p : ℕ} {j : ℤ} (hj : (c : ℤ) - p = j) (h : sphere c ⟶ ringLevel p)
        (H' : cone (b + c) ⟶ ringLevel (m + p))
        (u : sphere (1 + (a + b + c)) ⟶ modLevel (n + m + p)),
        coneIncl (b + c) ≫ H' = (sphereMul b c).inv ≫ (g ⊗ₘ h) ≫ mul m p →
        pushout.inl _ _ ≫ (gluedSphere a b c).hom ≫ u = (H ⊗ₘ h) ≫ act (n + m) p →
        pushout.inr _ _ ≫ (gluedSphere a b c).hom ≫ u =
          (f ⊗ₘ H') ≫ act n (m + p) ≫ eqToHom (by rw [Nat.add_assoc]) →
        ∃ s : ℤˣ, (S.trueHomotopy (1 + (k + l) + j)).map (R.forget.map lam.quotientIncl)
            (s • (S.comparison _).app _ (levelClass (by push_cast; omega) u)) =
          R.act lam.quotient rfl yt ((S.comparison j).app _ (ringLevelClass hj h))

namespace GeometricLevels
variable {R} {M : R.Mod} {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [HasPushouts V]
  (L : R.GeometricLevels M V) {a b c n m p : ℕ}

/-- The geometric product `f·g : S^{a+b} → M_{n+m}`, `a_{n,m} ∘ (f ∧ g)`.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
def product (f : L.sphere a ⟶ L.modLevel n) (g : L.sphere b ⟶ L.ringLevel m) :
    L.sphere (a + b) ⟶ L.modLevel (n + m) := (L.sphereMul a b).inv ≫ (f ⊗ₘ g) ≫ L.act n m

/-- The geometric product `g·h : S^{b+c} → R_{m+p}`, `μ_{m,p} ∘ (g ∧ h)`.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
def ringProduct (g : L.sphere b ⟶ L.ringLevel m) (h : L.sphere c ⟶ L.ringLevel p) :
    L.sphere (b + c) ⟶ L.ringLevel (m + p) := (L.sphereMul b c).inv ≫ (g ⊗ₘ h) ≫ L.mul m p

/-- A nullhomotopy of `u : Sᵈ → X`: an extension `C(Sᵈ) → X` of `u` over the cone.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
structure Nullhomotopy {d : ℕ} {X : V} (u : L.sphere d ⟶ X) where
  /-- The extension `H : C(Sᵈ) → X`. -/
  hom : L.cone d ⟶ X
  /-- `H` extends `u`. -/
  coneIncl_comp : L.coneIncl d ≫ hom = u

/-- The maps `H·Sᶜ` on `C(S^{a+b}) ∧ Sᶜ` and `Sᵃ·H̄` on `Sᵃ ∧ C(S^{b+c})` have the same restriction
to `Sᵃ ∧ Sᵇ ∧ Sᶜ`.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
abbrev Agree {f : L.sphere a ⟶ L.modLevel n} {g : L.sphere b ⟶ L.ringLevel m}
    {h : L.sphere c ⟶ L.ringLevel p} (H : L.Nullhomotopy (L.product f g))
    (H' : L.Nullhomotopy (L.ringProduct g h)) : Prop :=
  ((L.sphereMul a b).hom ≫ L.coneIncl (a + b)) ▷ L.sphere c ≫ (H.hom ⊗ₘ h) ≫ L.act (n + m) p =
    ((α_ _ _ _).hom ≫ L.sphere a ◁ ((L.sphereMul b c).hom ≫ L.coneIncl (b + c))) ≫
      (f ⊗ₘ H'.hom) ≫ L.act n (m + p) ≫ eqToHom (by rw [Nat.add_assoc])

/-- `H·Sᶜ` and `Sᵃ·H̄` agree on `Sᵃ ∧ Sᵇ ∧ Sᶜ`, where both are `f·g·h`, since the action is
associative. -/
theorem _root_.ComplementaryLemmas.nullhomotopies_agree {f : L.sphere a ⟶ L.modLevel n}
    {g : L.sphere b ⟶ L.ringLevel m} {h : L.sphere c ⟶ L.ringLevel p}
    (H : L.Nullhomotopy (L.product f g)) (H' : L.Nullhomotopy (L.ringProduct g h)) :
    L.Agree H H' := by
  have e₁ : (L.sphereMul a b).hom ≫ L.coneIncl (a + b) ≫ H.hom = (f ⊗ₘ g) ≫ L.act n m := by
    rw [H.coneIncl_comp, product, Iso.hom_inv_id_assoc]
  have e₂ : (L.sphereMul b c).hom ≫ L.coneIncl (b + c) ≫ H'.hom = (g ⊗ₘ h) ≫ L.mul m p := by
    rw [H'.coneIncl_comp, ringProduct, Iso.hom_inv_id_assoc]
  have e₃ : ((L.sphereMul a b).hom ≫ L.coneIncl (a + b)) ▷ L.sphere c ≫ (H.hom ⊗ₘ h) =
      ((f ⊗ₘ g) ⊗ₘ h) ≫ L.act n m ▷ L.ringLevel p := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, e₁,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e₄ : L.sphere a ◁ ((L.sphereMul b c).hom ≫ L.coneIncl (b + c)) ≫ (f ⊗ₘ H'.hom) =
      (f ⊗ₘ (g ⊗ₘ h)) ≫ L.modLevel n ◁ L.mul m p := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, e₂,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [Agree, reassoc_of% e₃, L.act_assoc, Category.assoc, reassoc_of% e₄,
    associator_naturality_assoc]

/-- The glued map `(H·S^c) ∪ (S^a·H̄) : S^{1+a+b+c} → M_{n+m+p}` on the pushout.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
noncomputable def glue {f : L.sphere a ⟶ L.modLevel n} {g : L.sphere b ⟶ L.ringLevel m}
    {h : L.sphere c ⟶ L.ringLevel p} (H : L.Nullhomotopy (L.product f g))
    (H' : L.Nullhomotopy (L.ringProduct g h)) :
    L.sphere (1 + (a + b + c)) ⟶ L.modLevel (n + m + p) :=
  (L.gluedSphere a b c).inv ≫ pushout.desc _ _ (ComplementaryLemmas.nullhomotopies_agree L H H')

/-- The geometric representative `⟨(H·S^c) ∪ (S^a·H̄)⟩ ∈ π_{1+k+l+j} M` (`k = a - n`, `l = b - m`,
`j = c - p`): the true class of the glued map.
See more: Schwede, Symmetric spectra, Construction 2.8.
Catalogue: ht-con-geometric-representative-of-a-toda-bracket-from-based-map-nu. -/
noncomputable def representative {f : L.sphere a ⟶ L.modLevel n}
    {g : L.sphere b ⟶ L.ringLevel m} {h : L.sphere c ⟶ L.ringLevel p}
    (H : L.Nullhomotopy (L.product f g)) (H' : L.Nullhomotopy (L.ringProduct g h)) {k l j : ℤ}
    (hk : (a : ℤ) - n = k) (hl : (b : ℤ) - m = l) (hj : (c : ℤ) - p = j) :
    (S.trueHomotopy (1 + (k + l) + j)).obj (R.forget.obj M) :=
  (S.comparison _).app _ (L.levelClass (by push_cast; omega) (L.glue H H'))

end GeometricLevels
end RingSpectrum
end SymmetricSpectrum
