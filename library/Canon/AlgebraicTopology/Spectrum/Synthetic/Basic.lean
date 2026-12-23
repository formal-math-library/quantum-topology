import Canon.AlgebraicTopology.AdamsSpectralSequence.Extension
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Shift.CommShiftTwo

universe w u

open CategoryTheory MonoidalCategory Limits Pretriangulated Simplicial

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The indicator `e(f) ∈ {0, 1}`: `0` if `AF(f) = 0`, `1` if `AF(f) > 0` (so `e(0) = 1` when `⊗`
is additive, `[MonoidalPreadditive C]`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.19.
Catalogue: ht-not-the-indicator-e-f-and-the-synthetic-map-f. -/
def adamsIndicator (H : C) {A B : C} (f : A ⟶ B) : ℕ :=
  if adamsFiltration H f = 0 then 0 else 1

/-- The bigraded sphere `S^{s,w} = Σ^{s-w} ν(S^w)` of a functor `ν`, with `S^w = S⟦w⟧` the
`w`-fold shift of the monoidal unit `S`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.2 ([50, Definition 4.6]).
Catalogue: ht-def-bigraded-sphere-synthetic-spectra. -/
def Functor.bigradedSphere {D : Type*} [Category D] [HasShift D ℤ] (ν : C ⥤ D) (s w : ℤ) : D :=
  (ν.obj ((𝟙_ C)⟦w⟧))⟦s - w⟧

/-- Helper for `λ^k` (`lambdaPowSourceIso`): `Y⟦a⟧ ⊗ Z⟦b⟧ ≅ (Y ⊗ Z)⟦c⟧` for `a + b = c`, when
every `X ⊗ -` commutes with the shift (the shift in the first variable is moved through the
braiding). This iso is not in LWX Definition 3.3; it is the identification `S^a ⊗ S^b ≅ S^{a+b}`
that reading `λ^k` on `Σ^{0,-k}` needs.
See more: none in the source (a coherence iso of a braided monoidal category whose `X ⊗ -` commute
with the shift); used for Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3.
Catalogue: ht-def-synthetic-spectra. -/
def shiftTensorShiftIso {D : Type*} [Category D] [HasShift D ℤ] [MonoidalCategory D]
    [BraidedCategory D] [∀ X : D, (tensorLeft X).CommShift ℤ] (Y Z : D) (a b c : ℤ)
    (h : a + b = c) : Y⟦a⟧ ⊗ Z⟦b⟧ ≅ (Y ⊗ Z)⟦c⟧ :=
  ((tensorLeft (Y⟦a⟧)).commShiftIso b).app Z ≪≫
    (shiftFunctor D b).mapIso (β_ (Y⟦a⟧) Z ≪≫ ((tensorLeft Z).commShiftIso a).app Y ≪≫
      (shiftFunctor D a).mapIso (β_ Z Y)) ≪≫ (shiftFunctorAdd' D a b c h).symm.app _

/-- Helper for the `σ`–`λ` law of `SSet.SyntheticSpectra`: `e_X : Σ FX ≅ Σ F(S^{-1}) ⊗ F(ΣX)`,
through `X ≅ S^{-1} ⊗ ΣX` in `C`, `μ⁻¹` at `(S^{-1}, ΣX)` (`F` strong monoidal on spheres) and
the shift moved through the braiding in `D`.
See more: Pstrągowski, Synthetic spectra and the cellular motivic category, Lemma 4.24, as used in
Lin–Wang–Xu, On the last Kervaire invariant problem, Proposition 3.17.
Catalogue: ht-con-synthetic-spectra-pstragowski-2. -/
def Functor.shiftObjIsoSphereTensor {C D : Type*} [Category C] [HasShift C ℤ] [MonoidalCategory C]
    [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ] [Category D] [HasShift D ℤ]
    [MonoidalCategory D] [BraidedCategory D] [∀ X : D, (tensorLeft X).CommShift ℤ] (F : C ⥤ D)
    [F.LaxMonoidal] (X : C) [IsIso (Functor.LaxMonoidal.μ F ((𝟙_ C)⟦(-1 : ℤ)⟧) (X⟦(1 : ℤ)⟧))] :
    (F.obj X)⟦(1 : ℤ)⟧ ≅ (F.obj ((𝟙_ C)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ⊗ F.obj (X⟦(1 : ℤ)⟧) :=
  (shiftFunctor D (1 : ℤ)).mapIso (F.mapIso
      ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).symm.app X ≪≫
        (shiftFunctor C (-1 : ℤ)).mapIso (ρ_ _).symm ≪≫
        ((tensorLeft (X⟦(1 : ℤ)⟧)).commShiftIso (-1 : ℤ)).symm.app (𝟙_ C) ≪≫ β_ _ _) ≪≫
      (asIso (Functor.LaxMonoidal.μ F _ _)).symm ≪≫ β_ _ _) ≪≫
    ((tensorLeft (F.obj (X⟦(1 : ℤ)⟧))).commShiftIso (1 : ℤ)).symm.app _ ≪≫ β_ _ _

end CategoryTheory

namespace SSet

variable (Sp : SSet.{u}) [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  (H : hoFunctor.obj Sp)

/-- `H`-synthetic spectra (`H = HF₂`): a stable presentable quasi-category `Syn_H` with a symmetric
monoidal triangulated homotopy category whose `⊗` is exact in each variable, and `ν : Sp ⟶ Syn_H`
preserving filtered colimits, lax symmetric monoidal with `ν(S⁰) ≅ 𝟙` and strong on spheres,
additive, with a comparison `σ : Σν ⟶ νΣ` that is `λ ∧ id` under `Σ νX ≅ Σν(S^{-1}) ⊗ ν(ΣX)`,
translation `Σ^{1,0}`, and carrying `X → Y → Z →ʰ ΣX` to a triangle iff `h` is zero on
`H`-homology. `⊗` on `hSp` is additive, exact in both variables (`CommShift₂Int`) and unital as an
exact functor (the smash product is exact).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §3, unnumbered, prose.
Catalogue: ht-con-synthetic-spectra-pstragowski-2. -/
structure SyntheticSpectra [MonoidalPreadditive (hoFunctor.obj Sp)]
    [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ] where
  /-- The quasi-category `Syn_H`. -/
  carrier : SSet.{u}
  /-- `Syn_H` is a stable quasi-category. -/
  isStableCategory : IsStableCategory carrier
  /-- `Syn_H` is presentable (generated under `w`-small colimits by a `w`-small set). -/
  isPresentable : IsPresentable.{w} carrier
  /-- The homotopy category `hSyn_H` is preadditive. -/
  [preadditive : Preadditive (hoFunctor.obj carrier)]
  /-- `hSyn_H` has a zero object. -/
  [hasZeroObject : HasZeroObject (hoFunctor.obj carrier)]
  /-- The translation (shift by `ℤ`) on `hSyn_H`. -/
  [hasShift : HasShift (hoFunctor.obj carrier) ℤ]
  /-- Each translation `Σⁿ` of `hSyn_H` is additive. -/
  [shift_additive : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj carrier) n).Additive]
  /-- The triangulation of `hSyn_H` (its distinguished triangles). -/
  [pretriangulated : Pretriangulated (hoFunctor.obj carrier)]
  /-- The monoidal structure `⊗` on `hSyn_H`. -/
  [monoidal : MonoidalCategory (hoFunctor.obj carrier)]
  /-- `⊗` on `hSyn_H` is symmetric. -/
  [symmetric : SymmetricCategory (hoFunctor.obj carrier)]
  /-- `⊗` on `hSyn_H` is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive (hoFunctor.obj carrier)]
  /-- `⊗` on `hSyn_H` is exact in both variables: the shift isos of `X ⊗ -` and `- ⊗ Y` are
  natural in `X` and `Y` and differ on `X⟦p⟧ ⊗ Y⟦q⟧` by `(-1)^{pq}`. -/
  [commShift₂ : (curriedTensor (hoFunctor.obj carrier)).CommShift₂Int]
  /-- The left unitor `𝟙 ⊗ X ≅ X` of `hSyn_H` commutes with the translation. -/
  [leftUnitor_commShift : NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj carrier)).hom ℤ]
  /-- Each `X ⊗ -` on `hSyn_H` carries distinguished triangles to distinguished triangles. -/
  [tensorLeft_isTriangulated : ∀ X : hoFunctor.obj carrier, (tensorLeft X).IsTriangulated]
  /-- The functor `ν : Sp ⟶ Syn_H`. -/
  ν : Sp ⟶ carrier
  /-- `ν` is lax symmetric monoidal on homotopy categories. -/
  [laxBraided : (hoFunctor.map ν).toFunctor.LaxBraided]
  /-- `ν` is additive on homotopy categories. -/
  [additive : (hoFunctor.map ν).toFunctor.Additive]
  /-- `ε : 𝟙 ⟶ ν(S⁰)` is invertible (`S^{0,0} = ν(S⁰)` is the unit). -/
  [isIso_ε : IsIso (Functor.LaxMonoidal.ε (hoFunctor.map ν).toFunctor)]
  /-- `ν` is strong monoidal on spheres: `μ : νS^n ⊗ νX ⟶ ν(S^n ⊗ X)` is invertible (Pstrągowski
  Lemma 4.24, `H_*S^n` is projective). -/
  [isIso_μ_sphere : ∀ (n : ℤ) (X : hoFunctor.obj Sp),
    IsIso (Functor.LaxMonoidal.μ (hoFunctor.map ν).toFunctor ((𝟙_ _)⟦n⟧) X)]
  /-- `ν` preserves small `ℵ₀`-filtered colimits. -/
  preservesFilteredColimits : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ Sp)
    (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone c →
      MapsToColimit ν c
  /-- The translation functor is `Σ^{1,0} = S^{1,0} ⊗ -`. -/
  shiftIso : shiftFunctor (hoFunctor.obj carrier) (1 : ℤ) ≅
    tensorLeft ((hoFunctor.map ν).toFunctor.bigradedSphere 1 0)
  /-- The comparison `σ_X : Σ νX ⟶ ν(ΣX)`. -/
  σ : (hoFunctor.map ν).toFunctor ⋙ shiftFunctor _ (1 : ℤ) ⟶
    shiftFunctor _ (1 : ℤ) ⋙ (hoFunctor.map ν).toFunctor
  /-- `σ_X` is `λ ∧ id_{ν(ΣX)}` under `e_X : Σ νX ≅ Σν(S^{-1}) ⊗ ν(ΣX)` (built from `μ` on
  spheres), with `λ = σ_{S^{-1}}` followed by `ν(ΣS^{-1}) ≅ ν(S⁰) ≅ 𝟙` (Pstrągowski §4: `σ` is
  `ν`-linear; LWX Prop. 3.17). -/
  σ_app_eq_lambdaSmash : ∀ X : hoFunctor.obj Sp, σ.app X =
    ((hoFunctor.map ν).toFunctor.shiftObjIsoSphereTensor X).hom ≫
      σ.app ((𝟙_ _)⟦(-1 : ℤ)⟧) ▷ _ ≫
        (hoFunctor.map ν).toFunctor.map
          ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).hom.app _) ▷ _ ≫
          inv (Functor.LaxMonoidal.ε (hoFunctor.map ν).toFunctor) ▷ _ ≫ (λ_ _).hom
  /-- A triangle `X → Y → Z →ʰ ΣX` with `h` zero on `H`-homology goes to a triangle
  `νX → νY → νZ →ʰ' ΣνX` with `νh = σ_X ∘ h'` (Pstrągowski Lemma 4.23). -/
  exists_distinguished : ∀ T ∈ distTriang (hoFunctor.obj Sp), TrivialOnHomology H T.mor₃ →
    ∃ h' : (hoFunctor.map ν).toFunctor.obj T.obj₃ ⟶ ((hoFunctor.map ν).toFunctor.obj T.obj₁)⟦1⟧,
      Triangle.mk ((hoFunctor.map ν).toFunctor.map T.mor₁) ((hoFunctor.map ν).toFunctor.map T.mor₂)
        h' ∈ distTriang _ ∧ (hoFunctor.map ν).toFunctor.map T.mor₃ = h' ≫ σ.app T.obj₁
  /-- Conversely, if `ν` carries `X → Y → Z →ʰ ΣX` to a triangle, `h` is zero on `H`-homology. -/
  trivialOnHomology_of_distinguished : ∀ T ∈ distTriang (hoFunctor.obj Sp),
    (∃ h' : (hoFunctor.map ν).toFunctor.obj T.obj₃ ⟶ ((hoFunctor.map ν).toFunctor.obj T.obj₁)⟦1⟧,
      Triangle.mk ((hoFunctor.map ν).toFunctor.map T.mor₁) ((hoFunctor.map ν).toFunctor.map T.mor₂)
        h' ∈ distTriang _) → TrivialOnHomology H T.mor₃

namespace SyntheticSpectra

attribute [instance] preadditive hasZeroObject hasShift shift_additive pretriangulated monoidal
  symmetric monoidalPreadditive commShift₂ leftUnitor_commShift tensorLeft_isTriangulated laxBraided
  additive isIso_ε isIso_μ_sphere

variable {Sp H} (S : SyntheticSpectra.{w} Sp H)

/-- `ν : hSp ⥤ hSyn_H` on homotopy categories.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §3, unnumbered, prose.
Catalogue: ht-con-synthetic-spectra-pstragowski-2. -/
abbrev nu : hoFunctor.obj Sp ⥤ hoFunctor.obj S.carrier := (hoFunctor.map S.ν).toFunctor

/-- The bigraded suspension `Σ^{s,w} X = S^{s,w} ⊗ X`; `Σ^{1,0}` is the translation (`shiftIso`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §4, unnumbered remark (p. 21, prose).
Catalogue: ht-not-grading-convention-for-the-triangulation-translation-functor. -/
def bigradedSuspension (s w : ℤ) : hoFunctor.obj S.carrier ⥤ hoFunctor.obj S.carrier :=
  tensorLeft (S.nu.bigradedSphere s w)

/-- `λ : S^{0,-1} = Σν(S^{-1}) ⟶ ν(ΣS^{-1}) = S^{0,0}`, the comparison map `σ` at `S^{-1}`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambda : (S.nu.obj ((𝟙_ _)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ⟶ S.nu.obj (((𝟙_ _)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) :=
  S.σ.app _

/-- `λ ∧ id_X : Σ^{0,-1} X ⟶ X`, through `ν(ΣS^{-1}) ≅ ν(S⁰) ≅ 𝟙` (`ε` is invertible).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambdaSmash (X : hoFunctor.obj S.carrier) :
    (S.nu.obj ((𝟙_ _)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ⊗ X ⟶ X :=
  S.lambda ▷ X ≫ S.nu.map ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).hom.app _) ▷ X ≫
    inv (Functor.LaxMonoidal.ε S.nu) ▷ X ≫ (λ_ X).hom

/-- The `k`-fold `Σ^{0,-1}` (`Σ^{0,-k}`), the source of `λ^k`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambdaPowSource (k : ℕ) (X : hoFunctor.obj S.carrier) : hoFunctor.obj S.carrier :=
  match k with
  | 0 => X
  | k + 1 => (S.nu.obj ((𝟙_ _)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ⊗ lambdaPowSource k X

/-- `λ^k : Σ^{0,-k} X ⟶ X` (`λ^0 = id`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambdaPow (k : ℕ) (X : hoFunctor.obj S.carrier) : S.lambdaPowSource k X ⟶ X :=
  match k with
  | 0 => 𝟙 X
  | k + 1 => _ ◁ lambdaPow k X ≫ S.lambdaSmash X

/-- `Σ^{0,-1}` iterated `k` times is `Σ^{0,-k} = Σ^k ν(S^{-k}) ⊗ -`:
`Σ^{0,-1}Σ^{0,-k} ≅ Σ^{0,-(k+1)}` through `S^a ⊗ S^b ≅ S^{a+b}` on `hSp` and on `hSyn_H` and
`νS^{-1} ⊗ νS^{-k} ≅ ν(S^{-1} ⊗ S^{-k})` (`μ` on spheres); `Σ^0 ν(S^0) ≅ 𝟙` for `k = 0`. Uses that
`⊗` on `hSp` commutes with the shift (a hypothesis of the structure). `Σ^k ν(S^{-k}) = S^{0,-k}`
is a sanity proposition, not definitional.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambdaPowSourceIso (k : ℕ) (X : hoFunctor.obj S.carrier) :
    S.lambdaPowSource k X ≅ (S.nu.obj ((𝟙_ _)⟦-(k : ℤ)⟧))⟦(k : ℤ)⟧ ⊗ X :=
  match k with
  | 0 => (λ_ X).symm ≪≫ whiskerRightIso
      ((shiftFunctorZero' _ _ (by simp only [Nat.cast_zero])).app _ ≪≫
      S.nu.mapIso ((shiftFunctorZero' _ _ (by simp only [Nat.cast_zero, neg_zero])).app _) ≪≫
        (asIso (Functor.LaxMonoidal.ε S.nu)).symm).symm X
  | k + 1 => whiskerLeftIso _ (lambdaPowSourceIso k X) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (shiftTensorShiftIso _ _ 1 (k : ℤ) ((k + 1 : ℕ) : ℤ) (by push_cast; ring) ≪≫
        (shiftFunctor _ _).mapIso
          (asIso (Functor.LaxMonoidal.μ S.nu _ _) ≪≫ S.nu.mapIso
            (shiftTensorShiftIso _ _ (-1) (-(k : ℤ)) (-((k + 1 : ℕ) : ℤ)) (by push_cast; ring) ≪≫
              (shiftFunctor _ _).mapIso (λ_ _)))) X

/-- `λ^k : Σ^{0,-k} X ⟶ X` on `Σ^{0,-k} = Σ^k ν(S^{-k}) ⊗ -`, `λ^k` read through
`lambdaPowSourceIso`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def lambdaPowBigraded (k : ℕ) (X : hoFunctor.obj S.carrier) :
    (S.nu.obj ((𝟙_ _)⟦-(k : ℤ)⟧))⟦(k : ℤ)⟧ ⊗ X ⟶ X :=
  (S.lambdaPowSourceIso k X).inv ≫ S.lambdaPow k X

/-- The triangle `Σ^{0,-1} X →λ X → X/λ → ΣΣ^{0,-1}X` on a chosen cofibre of `λ`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
def modLambdaTriangle (X : hoFunctor.obj S.carrier) : Triangle (hoFunctor.obj S.carrier) :=
  Triangle.mk (S.lambdaSmash X) (distinguished_cocone_triangle (S.lambdaSmash X)).choose_spec.choose
    (distinguished_cocone_triangle (S.lambdaSmash X)).choose_spec.choose_spec.choose

/-- The mod-`λ` cofibre `X/λ`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Definition 3.3 ([50, Definition 4.27]).
Catalogue: ht-def-synthetic-spectra. -/
abbrev modLambda (X : hoFunctor.obj S.carrier) : hoFunctor.obj S.carrier :=
  (S.modLambdaTriangle X).obj₃

/-- `g : νX ⟶ Σ^{0,-e(f)} νY` is a synthetic map `f̂` of `f`: `νf = λ^{e(f)} ∘ g` (for
`AF(f) = 0`, `g = νf`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.19.
Catalogue: ht-not-the-indicator-e-f-and-the-synthetic-map-f. -/
def IsSyntheticLift {X Y : hoFunctor.obj Sp} (f : X ⟶ Y)
    (g : S.nu.obj X ⟶ S.lambdaPowSource (adamsIndicator H f) (S.nu.obj Y)) : Prop :=
  S.nu.map f = g ≫ S.lambdaPow (adamsIndicator H f) (S.nu.obj Y)

end SyntheticSpectra

end SSet
