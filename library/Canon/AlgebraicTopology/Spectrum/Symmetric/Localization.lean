import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

open CategoryTheory MonoidalCategory Equiv

universe v u v' u'

namespace FinInjOmega

namespace FinitePart

/-- The object `n` of `I`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
abbrev of (n : ℕ) : FinitePart := n

/-- The cardinality `n` of the object `(n)` of `I`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
abbrev card (p : FinitePart) : ℕ := p

/-- An injection `Fin p ↪ Fin q` as a morphism `p → q` of `I`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def ofEmb {p q : ℕ} (e : Fin p ↪ Fin q) : of p ⟶ of q :=
  InducedCategory.homMk (show fin p ⟶ fin q from e)

/-- `γ ∈ Σₙ = I(n, n)`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def perm {n : ℕ} (γ : Perm (Fin n)) : of n ⟶ of n := ofEmb γ.toEmbedding

/-- The inclusion `ι : n → n + 1`, `i ↦ i`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def incl (n : ℕ) : of n ⟶ of (n + 1) := ofEmb Fin.castSuccEmb

/-- `α + β : p + q → p' + q'`: `α` on the first block, `β` on the second.
See more: Schwede, Symmetric spectra, Construction 6.52.
Catalogue: ht-con-pairing-of-localizations. -/
def sum {p p' q q' : ℕ} (α : of p ⟶ of p') (β : of q ⟶ of q') : of (p + q) ⟶ of (p' + q') :=
  ofEmb ((finSumFinEquiv (m := p) (n := q)).symm.toEmbedding.trans
    ((Function.Embedding.sumMap (show Fin p ↪ Fin p' from α.hom)
      (show Fin q ↪ Fin q' from β.hom)).trans finSumFinEquiv.toEmbedding))

end FinitePart

end FinInjOmega

open FinInjOmega

namespace SymmetricSpectrum

/-- The levels `X ↦ Xₙ` (based `Σₙ`-objects of `V`) and natural structure maps `Xₙ ∧ S¹ → Xₙ₊₁` of
a category `C` of symmetric spectra; `susp` stands for `- ∧ S¹` on `V`. A spectrum is determined by
its levels and structure maps: maps agreeing in every level are equal (`hom_ext`), and `Σₙ`-maps of
levels commuting with the structure maps are the levels of a map (`homMk`). `σₙ` is
`Σₙ`-equivariant, `γ` acting on `Xₙ₊₁` through `γ + 1` (`σ_equivariant`).
This is an interface (auxiliary, not printed), not the definition of a symmetric spectrum:
`susp` is an abstract endofunctor, so the `Σₙ × Σₘ`-equivariance of the iterated structure maps
is absent.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
structure LevelStructure (V : Type u) [Category.{v} V] (C : Type u') [Category.{v'} C] where
  /-- `- ∧ S¹`. -/
  susp : V ⥤ V
  /-- `X ↦ Xₙ` with its `Σₙ`-action. -/
  ev (n : ℕ) : C ⥤ Action V (Perm (Fin n))
  /-- `σₙ : Xₙ ∧ S¹ → Xₙ₊₁`. -/
  σ (n : ℕ) : ev n ⋙ Action.forget V _ ⋙ susp ⟶ ev (n + 1) ⋙ Action.forget V _
  /-- `σₙ` is `Σₙ`-equivariant: `σₙ ∘ (γ ∧ S¹) = (γ + 1) ∘ σₙ`. -/
  σ_equivariant (n : ℕ) (X : C) (γ : Perm (Fin n)) :
    susp.map (((ev n).obj X).ρ γ) ≫ (σ n).app X =
      (σ n).app X ≫ ((ev (n + 1)).obj X).ρ (finSumFinEquiv.permCongr (γ.sumCongr 1))
  /-- Maps of spectra agreeing in every level are equal. -/
  hom_ext {X Y : C} (f g : X ⟶ Y) (h : ∀ n, (ev n).map f = (ev n).map g) : f = g
  /-- `Σₙ`-maps `φₙ : Xₙ → Yₙ` with `φₙ₊₁ ∘ σₙ = σₙ ∘ (φₙ ∧ S¹)` form a map `X → Y`. -/
  homMk {X Y : C} (φ : ∀ n, (ev n).obj X ⟶ (ev n).obj Y)
    (hφ : ∀ n, (σ n).app X ≫ (φ (n + 1)).hom = susp.map (φ n).hom ≫ (σ n).app Y) : X ⟶ Y
  /-- The levels of `homMk φ hφ` are the `φₙ`. -/
  ev_map_homMk {X Y : C} (φ : ∀ n, (ev n).obj X ⟶ (ev n).obj Y)
    (hφ : ∀ n, (σ n).app X ≫ (φ (n + 1)).hom = susp.map (φ n).hom ≫ (σ n).app Y) (n : ℕ) :
    (ev n).map (homMk φ hφ) = φ n

variable {V : Type u} [Category.{v} V] {C : Type u'} [Category.{v'} C]

namespace LevelStructure

variable (L : LevelStructure V C)

/-- `(diag H)ₙ = H(n)ₙ`, `γ ∈ Σₙ` acting diagonally: internally, then by `H(γ)`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def diagonalLevel (H : FinitePart ⥤ C) (n : ℕ) : Action V (Perm (Fin n)) where
  V := ((L.ev n).obj (H.obj (FinitePart.of n))).V
  ρ :=
    { toFun γ := ((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ ≫
        ((L.ev n).map (H.map (FinitePart.perm γ))).hom
      map_one' := by
        rw [map_one, show FinitePart.perm (1 : Perm (Fin n)) = 𝟙 _ from rfl, H.map_id,
          CategoryTheory.Functor.map_id, Action.id_hom]
        exact Category.comp_id _
      map_mul' γ δ := by
        have h := ((L.ev n).map (H.map (FinitePart.perm δ))).comm γ
        rw [show FinitePart.perm (γ * δ) = FinitePart.perm δ ≫ FinitePart.perm γ from rfl,
          H.map_comp, CategoryTheory.Functor.map_comp, Action.comp_hom, map_mul]
        simp only [End.mul_def, Category.assoc]
        rw [reassoc_of% h] }

/-- The structure map `H(n)ₙ ∧ S¹ → H(n)ₙ₊₁ → H(n+1)ₙ₊₁` of `diag H`: `σₙ`, then `H(ι)`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def diagonalσ (H : FinitePart ⥤ C) (n : ℕ) :
    L.susp.obj (L.diagonalLevel H n).V ⟶ (L.diagonalLevel H (n + 1)).V :=
  (L.σ n).app (H.obj (FinitePart.of n)) ≫ ((L.ev (n + 1)).map (H.map (FinitePart.incl n))).hom

/-- `diag η : (diag H)ₙ → (diag H')ₙ` for a map `η : H → H'` of `I`-spectra: `(η_n)ₙ`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
def diagonalLevelMap {H H' : FinitePart ⥤ C} (η : H ⟶ H') (n : ℕ) :
    L.diagonalLevel H n ⟶ L.diagonalLevel H' n where
  hom := ((L.ev n).map (η.app (FinitePart.of n))).hom
  comm γ := by
    have h1 := congrArg (fun g => ((L.ev n).map g).hom) (η.naturality (FinitePart.perm γ))
    have h2 := ((L.ev n).map (η.app (FinitePart.of n))).comm γ
    simp only [CategoryTheory.Functor.map_comp, Action.comp_hom] at h1
    show (((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ ≫
        ((L.ev n).map (H.map (FinitePart.perm γ))).hom) ≫
        ((L.ev n).map (η.app (FinitePart.of n))).hom =
        ((L.ev n).map (η.app (FinitePart.of n))).hom ≫
        (((L.ev n).obj (H'.obj (FinitePart.of n))).ρ γ ≫
          ((L.ev n).map (H'.map (FinitePart.perm γ))).hom)
    rw [Category.assoc, h1, reassoc_of% h2]

/-- The diagonal `diag H` of an `I`-spectrum: a spectrum with levels `diagonalLevel H n` and
structure maps `diagonalσ H n`.
See more: Schwede, Symmetric spectra, Construction 8.33.
Catalogue: ht-con-diagonal-of-an-i-spectrum. -/
structure Diagonal (H : FinitePart ⥤ C) where
  /-- The spectrum `diag H`. -/
  obj : C
  /-- `(diag H)ₙ ≅ H(n)ₙ`, `Σₙ`-equivariantly for the diagonal action. -/
  iso (n : ℕ) : (L.ev n).obj obj ≅ L.diagonalLevel H n
  /-- The structure maps of `diag H` are `diagonalσ`. -/
  iso_σ (n : ℕ) :
    (L.σ n).app obj ≫ (iso (n + 1)).hom.hom = L.susp.map (iso n).hom.hom ≫ L.diagonalσ H n

/-- `j : H(0)ₙ → H(n)ₙ = (diag H)ₙ`, level `n` of `H(0 → n)` (`Σₙ`-equivariant: every injection out
of `0` is the same); for `H = X(f, -)` the map `X → f⁻¹X`, for `R(λ_x, -)` the map `j : R → R[1/x]`.
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def diagonalLevelFromZero (H : FinitePart ⥤ C) (n : ℕ) :
    (L.ev n).obj (H.obj (FinitePart.of 0)) ⟶ L.diagonalLevel H n where
  hom := ((L.ev n).map (H.map
    (FinitePart.ofEmb (p := 0) (q := n) Function.Embedding.ofIsEmpty))).hom
  comm γ := by
    have hj : FinitePart.ofEmb (p := 0) (q := n) Function.Embedding.ofIsEmpty ≫ FinitePart.perm γ =
        FinitePart.ofEmb (p := 0) (q := n) Function.Embedding.ofIsEmpty :=
      InducedCategory.hom_ext (Function.Embedding.ext fun i => i.elim0)
    have h1 := ((L.ev n).map (H.map (FinitePart.ofEmb (p := 0) (q := n)
      Function.Embedding.ofIsEmpty))).comm γ
    have h2 := ((L.ev n).map (H.map (FinitePart.perm γ))).comm γ
    have h3 := congrArg (fun g => ((L.ev n).map (H.map g)).hom) hj
    simp only [CategoryTheory.Functor.map_comp, Action.comp_hom] at h3
    have key : ((L.ev n).map (H.map (FinitePart.ofEmb (p := 0) (q := n)
        Function.Embedding.ofIsEmpty))).hom ≫ ((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ ≫
        ((L.ev n).map (H.map (FinitePart.perm γ))).hom =
        ((L.ev n).map (H.map (FinitePart.ofEmb (p := 0) (q := n)
          Function.Embedding.ofIsEmpty))).hom ≫ ((L.ev n).obj (H.obj (FinitePart.of n))).ρ γ := by
      rw [h2, reassoc_of% h3]
    exact h1.trans key.symm

end LevelStructure

/-- `X(f, -) : I → Sp` for `f : X → X`: `p ↦ X`, `α : p → q ↦ f^{q-p}` (`Σ_p` acting trivially).
The sequence X → X → ⋯ of 6.46's first paragraph as an I-functor; it is X(f,−) only at K = S⁰,
n = 0. Graded f : K ∧ X → shⁿX is not built (it needs map(K,−) and sh on C).
See more: Schwede, Symmetric spectra, Construction 6.46.
Catalogue: ht-con-mapping-telescope-inverting-a-self-map-of-a-spectrum. -/
def selfMapFunctor {X : C} (f : X ⟶ X) : FinitePart ⥤ C where
  obj _ := X
  map {p q} _ := ((show End X from f) ^ (q.card - p.card))
  map_id p := by
    change ((show End X from f) ^ (p.card - p.card)) = 𝟙 X
    rw [Nat.sub_self, pow_zero]; rfl
  map_comp {p q r} a b := by
    have hpq := Fin.le_of_embedding (show Fin p.card ↪ Fin q.card from a.hom)
    have hqr := Fin.le_of_embedding (show Fin q.card ↪ Fin r.card from b.hom)
    change ((show End X from f) ^ (r.card - p.card)) =
      ((show End X from f) ^ (q.card - p.card)) ≫ ((show End X from f) ^ (r.card - q.card))
    rw [← End.mul_def, ← pow_add]; congr 1; omega

/-- `φ_* : X(f, -) → Y(g, -)`, `φ` in each degree, for `φ : X → Y` with `f ≫ φ = φ ≫ g`.
Degree 0 only (K = S⁰, n = 0) of the functoriality printed after (6.47); this is the
transformation of I-functors. The induced ϕ_* on diagonals and the graded case are not built.
See more: Schwede, Symmetric spectra, Construction 6.46.
Catalogue: ht-con-mapping-telescope-inverting-a-self-map-of-a-spectrum. -/
def selfMapFunctorMap {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y} (φ : X ⟶ Y) (h : f ≫ φ = φ ≫ g) :
    selfMapFunctor f ⟶ selfMapFunctor g where
  app _ := φ
  naturality p q _ := by
    change ((show End X from f) ^ (q.card - p.card)) ≫ φ =
      φ ≫ ((show End Y from g) ^ (q.card - p.card))
    generalize q.card - p.card = k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact (Category.id_comp φ).trans (Category.comp_id φ).symm
    | succ k ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih, reassoc_of% h]

/-- `f⁻¹X = diag X(f, -)`: level `n` is `Xₙ` (original `Σₙ`-action), structure map `fₙ₊₁ ∘ σₙ`.
See more: Schwede, Symmetric spectra, Construction 6.46.
Catalogue: ht-con-mapping-telescope-inverting-a-self-map-of-a-spectrum. -/
abbrev LevelStructure.Telescope (L : LevelStructure V C) {X : C} (f : X ⟶ X) :=
  L.Diagonal (selfMapFunctor f)

section Monoidal

variable [MonoidalCategory C]

/-- A pairing of `I`-spectra: `Σ_p × Σ_q`-maps `H₁(p) ∧ H₂(q) → H₃(p + q)`, natural in `(α, β)`.
See more: Schwede, Symmetric spectra, Construction 6.52.
Catalogue: ht-con-pairing-of-localizations. -/
structure IPairing (H₁ H₂ H₃ : FinitePart ⥤ C) where
  /-- `α_{p,q} : H₁(p) ∧ H₂(q) → H₃(p + q)`. -/
  app (p q : ℕ) :
    H₁.obj (FinitePart.of p) ⊗ H₂.obj (FinitePart.of q) ⟶ H₃.obj (FinitePart.of (p + q))
  /-- `H₃(α + β) ∘ α_{p,q} = α_{p',q'} ∘ (H₁(α) ∧ H₂(β))`. -/
  naturality {p p' q q' : ℕ} (α : FinitePart.of p ⟶ FinitePart.of p')
    (β : FinitePart.of q ⟶ FinitePart.of q') :
    (H₁.map α ⊗ₘ H₂.map β) ≫ app p' q' = app p q ≫ H₃.map (FinitePart.sum α β)

/-- The pairing `X(f, -) ∧ Y(g, -) → Z(h, -)` induced by `μ : X ∧ Y → Z` compatible with `f, g`,
`h`.
Degree 0 only (K = S⁰, n = 0 of 6.52): ξ is the identity and every α_{p,q} is μ. Not built:
twisted f, g, h; the induced map on diagonals. No further law of 6.52 is claimed.
See more: Schwede, Symmetric spectra, Construction 6.52.
Catalogue: ht-con-pairing-of-localizations. -/
def selfMapPairing {X Y Z : C} {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z} (μ : X ⊗ Y ⟶ Z)
    (hf : f ▷ Y ≫ μ = μ ≫ h) (hg : X ◁ g ≫ μ = μ ≫ h) :
    IPairing (selfMapFunctor f) (selfMapFunctor g) (selfMapFunctor h) where
  app _ _ := μ
  naturality {p p' q q'} α β := by
    have h1 := Fin.le_of_embedding (show Fin p ↪ Fin p' from α.hom)
    have h2 := Fin.le_of_embedding (show Fin q ↪ Fin q' from β.hom)
    change (((show End X from f) ^ (p' - p)) ⊗ₘ ((show End Y from g) ^ (q' - q))) ≫ μ =
      μ ≫ ((show End Z from h) ^ (p' + q' - (p + q)))
    have ef (k : ℕ) : (((show End X from f) ^ k)) ▷ Y ≫ μ = μ ≫ ((show End Z from h) ^ k) := by
      induction k with
      | zero =>
        simp only [pow_zero]
        exact (by simp only [id_whiskerRight, Category.id_comp] :
          𝟙 X ▷ Y ≫ μ = μ).trans (Category.comp_id μ).symm
      | succ k ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, comp_whiskerRight,
          Category.assoc, ih, reassoc_of% hf]
    have eg (k : ℕ) : X ◁ (((show End Y from g) ^ k)) ≫ μ = μ ≫ ((show End Z from h) ^ k) := by
      induction k with
      | zero =>
        simp only [pow_zero]
        exact (by simp only [whiskerLeft_id, Category.id_comp] :
          X ◁ 𝟙 Y ≫ μ = μ).trans (Category.comp_id μ).symm
      | succ k ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, whiskerLeft_comp,
          Category.assoc, ih, reassoc_of% hg]
    rw [tensorHom_def, Category.assoc, eg, reassoc_of% ef, ← End.mul_def, ← pow_add]
    congr 2; omega

/-- `x : S⁰ → R` is central: `x · r = r · x`.
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def IsCentral {R : C} [MonObj R] (x : 𝟙_ C ⟶ R) : Prop :=
  (λ_ R).inv ≫ x ▷ R ≫ MonObj.mul = (ρ_ R).inv ≫ R ◁ x ≫ MonObj.mul

/-- `λ_x : M → M`, `m ↦ x · m`, for `x : S⁰ → R` and a left `R`-module `M`.
degree 0 (k = n = 0); R-linear for central x, `SymmetricSpectrum.Sanity.leftMul_linear`.
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def leftMul {R : C} [MonObj R] (x : 𝟙_ C ⟶ R) (M : C) [ModObj R M] : M ⟶ M :=
  (λ_ M).inv ≫ x ▷ M ≫ ModObj.smul (M := R) (X := M)

/-- The underlying spectrum of `M[1/x] = λ_x⁻¹ M = diag M(λ_x, -)`, in degree `0` only
(`x : S⁰ → R`, `k = n = 0`; centrality of `x` not assumed). Not claimed: the left `R`-module
structure of `M[1/x]`, its `R[1/x]`-action `a[1/x]` (the diagonal of `localizedAction`), and
central `x : Sᵏ → Rₙ` for `(k, n) ≠ (0, 0)`.
It is defined as the telescope `L.Telescope` in `C` of left multiplication by `x` on `M`, taken
with respect to the level structure `L` (with its isomorphisms `iso_σ`).
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
abbrev LevelStructure.LocalizedModule (L : LevelStructure V C) {R : C} [MonObj R] (x : 𝟙_ C ⟶ R)
    (M : C) [ModObj R M] := L.Telescope (leftMul x M)

/-- The underlying spectrum of `R[1/x] = diag R(λ_x, -)`, `λ_x = (r ↦ x · r)`, in degree `0` only
(`x : S⁰ → R`, `k = n = 0`; centrality of `x` not assumed). Not claimed: the multiplication
`μ[1/x]`, so no ring structure on `R[1/x]`, and central `x : Sᵏ → Rₙ` for `(k, n) ≠ (0, 0)`.
It is defined as the telescope `L.Telescope` in `C` of the self-map `λ_x` of `R`, taken with
respect to the level structure `L` (with its isomorphisms `iso_σ`).
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
abbrev LevelStructure.LocalizedRing (L : LevelStructure V C) {R : C} [MonObj R]
    (x : 𝟙_ C ⟶ R) :=
  L.Telescope ((λ_ R).inv ≫ x ▷ R ≫ MonObj.mul)

/-- For central `x` the squares (6.54) hold (the first for every `x`, the second by centrality).
The degree-0 pairing of I-functors R(λ_x,−) ∧ M(λ_x,−) → M(λ_x,−+−), with every component the
action a. The source's a[1/x], the induced map on diagonals, is not built, and a further
statement of the source about it is not formalised here.
See more: Schwede, Symmetric spectra, Construction 6.53.
Catalogue: ht-con-localization-of-a-ring-spectrum-at-an-element. -/
def localizedAction {R : C} [MonObj R] (x : 𝟙_ C ⟶ R) (hx : IsCentral x) (M : C) [ModObj R M] :
    IPairing (selfMapFunctor ((λ_ R).inv ≫ x ▷ R ≫ MonObj.mul)) (selfMapFunctor (leftMul x M))
      (selfMapFunctor (leftMul x M)) :=
  have hR : ((λ_ R).inv ≫ x ▷ R ≫ MonObj.mul) ▷ M ≫ ModObj.smul (M := R) (X := M) =
      ModObj.smul (M := R) (X := M) ≫ leftMul x M := by
    simp only [comp_whiskerRight, leftUnitor_inv_whiskerRight, Category.assoc,
      ModObj.mul_smul_self, selfLeftAction_actionObj, leftMul]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
  selfMapPairing _ hR (by
    rw [← hR, hx]
    simp only [leftMul, whiskerLeft_comp, Category.assoc, comp_whiskerRight, whisker_assoc,
      triangle_assoc_comp_right_inv_assoc, ModObj.mul_smul_self, Iso.inv_hom_id_assoc])

end Monoidal

/-- Levels of a symmetric ring spectrum: `Σₙ`-objects `Rₙ` and `Sⁿ` of a braided `V`, with
`S⁰ ≅ 𝟙`, `Sⁿ⁺¹ ≅ Sⁿ ∧ S¹` (`Σₙ × Σ₁`-equivariant, the last two coordinates of `Sⁿ⁺²` swapped by
the twist of `S¹ ∧ S¹`), associative `Σₙ × Σₘ`-equivariant `μₙ,ₘ : Rₙ ∧ Rₘ → Rₙ₊ₘ`, and
`Σₙ`-maps `ιₙ : Sⁿ → Rₙ` with `ι₀` unital, `ιₙ₊₁ = μₙ,₁ ∘ (ιₙ ∧ ι₁)` (`n ≥ 1`) and `ι₁` central.
`γ × τ` acts on `Rₙ₊ₘ` through `γ + τ` (first block, then second). `S¹ ≅ S⁰ ∧ S¹` is
`λ⁻¹` followed by `S⁰ ≅ 𝟙` (`sphereSucc_zero`), so `sphereSucc_equivariant` and `sphere_swap` fix
every `Sⁿ` from `S¹` (not proved here). V and S¹ are arbitrary; `sphere n = 𝟙`
qualifies (not proved here), giving a graded monoid with a central element; the page has
based spaces or simplicial sets.
See more: Schwede, Symmetric spectra, Remark 6.57; Definition 1.3 and Remark 1.6 (`ι₁` central).
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
structure RingLevels (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] where
  /-- `Sⁿ`, `Σₙ` permuting the coordinates. -/
  sphere (n : ℕ) : Action V (Perm (Fin n))
  /-- `S⁰ ≅ 𝟙`. -/
  sphereZero : (sphere 0).V ≅ 𝟙_ V
  /-- `Sⁿ⁺¹ ≅ Sⁿ ∧ S¹`. -/
  sphereSucc (n : ℕ) : (sphere (n + 1)).V ≅ (sphere n).V ⊗ (sphere 1).V
  /-- `S¹ ≅ S⁰ ∧ S¹` is `S¹ ≅ 𝟙 ∧ S¹ ≅ S⁰ ∧ S¹`. -/
  sphereSucc_zero : (sphereSucc 0).hom = (λ_ (sphere 1).V).inv ≫ sphereZero.inv ▷ (sphere 1).V
  /-- `Sⁿ⁺¹ ≅ Sⁿ ∧ S¹` is `Σₙ × Σ₁`-equivariant. -/
  sphereSucc_equivariant (n : ℕ) (γ : Perm (Fin n)) :
    (sphere (n + 1)).ρ (finSumFinEquiv.permCongr (γ.sumCongr 1)) ≫ (sphereSucc n).hom =
      (sphereSucc n).hom ≫ (sphere n).ρ γ ▷ (sphere 1).V
  /-- The transposition of `S²` is the twist of `S¹ ∧ S¹`. -/
  sphere_swap_two :
    (sphere 2).ρ (swap 0 1) ≫ (sphereSucc 1).hom = (sphereSucc 1).hom ≫ (β_ _ _).hom
  /-- Swapping the last two coordinates of `Sⁿ⁺² ≅ Sⁿ ∧ S¹ ∧ S¹` is `Sⁿ ∧ twist`. -/
  sphere_swap (n : ℕ) :
    (sphere (n + 2)).ρ (finSumFinEquiv.permCongr ((1 : Perm (Fin n)).sumCongr (swap 0 1))) ≫
        (sphereSucc (n + 1)).hom ≫ (sphereSucc n).hom ▷ (sphere 1).V ≫ (α_ _ _ _).hom =
      (sphereSucc (n + 1)).hom ≫ (sphereSucc n).hom ▷ (sphere 1).V ≫ (α_ _ _ _).hom ≫
        (sphere n).V ◁ (β_ _ _).hom
  /-- `Rₙ` with its `Σₙ`-action. -/
  R (n : ℕ) : Action V (Perm (Fin n))
  /-- `μₙ,ₘ`. -/
  mul (n m : ℕ) : (R n).V ⊗ (R m).V ⟶ (R (n + m)).V
  /-- `μₙ,ₘ` is `Σₙ × Σₘ`-equivariant. -/
  mul_equivariant (n m : ℕ) (γ : Perm (Fin n)) (τ : Perm (Fin m)) :
    ((R n).ρ γ ⊗ₘ (R m).ρ τ) ≫ mul n m =
      mul n m ≫ (R (n + m)).ρ (finSumFinEquiv.permCongr (γ.sumCongr τ))
  /-- `μ` is associative. -/
  mul_assoc (n m k : ℕ) :
    mul n m ▷ (R k).V ≫ mul (n + m) k = (α_ _ _ _).hom ≫ (R n).V ◁ mul m k ≫ mul n (m + k) ≫
      eqToHom (congrArg (fun j => (R j).V) (Nat.add_assoc n m k).symm)
  /-- `ιₙ`, `Σₙ`-equivariant. -/
  unit (n : ℕ) : sphere n ⟶ R n
  /-- `ι₀` is a left unit. -/
  unit_mul (n : ℕ) :
    (λ_ (R n).V).inv ≫ (sphereZero.inv ≫ (unit 0).hom) ▷ (R n).V ≫ mul 0 n =
      eqToHom (congrArg (fun j => (R j).V) (Nat.zero_add n).symm)
  /-- `ι₀` is a right unit. -/
  mul_unit (n : ℕ) :
    (ρ_ (R n).V).inv ≫ (R n).V ◁ (sphereZero.inv ≫ (unit 0).hom) ≫ mul n 0 = 𝟙 _
  /-- `ιₙ₊₂ = μₙ₊₁,₁ ∘ (ιₙ₊₁ ∧ ι₁)`. -/
  unit_succ (n : ℕ) : (unit (n + 2)).hom =
    (sphereSucc (n + 1)).hom ≫ ((unit (n + 1)).hom ⊗ₘ (unit 1).hom) ≫ mul (n + 1) 1
  /-- `ι₁` is central: `χ₁,ₘ ∘ μ₁,ₘ ∘ (ι₁ ∧ Rₘ) = μₘ,₁ ∘ (Rₘ ∧ ι₁) ∘ twist` for all `m`. -/
  unit_central (m : ℕ) : (unit 1).hom ▷ (R m).V ≫ mul 1 m ≫
      (R (1 + m)).ρ (finAddFlip.trans (finCongr (Nat.add_comm m 1))) ≫
      eqToHom (congrArg (fun j => (R j).V) (Nat.add_comm 1 m)) =
    (β_ (sphere 1).V (R m).V).hom ≫ (R m).V ◁ (unit 1).hom ≫ mul m 1

namespace RingLevels

variable [MonoidalCategory V] [BraidedCategory V] (A : RingLevels V)

/-- `x : S¹ → R₁` is central: `χ₁,ₘ ∘ μ₁,ₘ ∘ (x ∧ Rₘ) = μₘ,₁ ∘ (Rₘ ∧ x) ∘ twist` for all `m`.
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def IsCentral (x : (A.sphere 1).V ⟶ (A.R 1).V) : Prop :=
  ∀ m, x ▷ (A.R m).V ≫ A.mul 1 m ≫
      (A.R (1 + m)).ρ (finAddFlip.trans (finCongr (Nat.add_comm m 1))) ≫
      eqToHom (congrArg (fun j => (A.R j).V) (Nat.add_comm 1 m)) =
    (β_ (A.sphere 1).V (A.R m).V).hom ≫ (A.R m).V ◁ x ≫ A.mul m 1

/-- `Sⁿ → R₁ ∧ ⋯ ∧ R₁ → Rₙ`: `x^(n)`, then iterated multiplication (`ι₀` for `n = 0`).
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def twistedUnitMap (x : (A.sphere 1).V ⟶ (A.R 1).V) : ∀ n, (A.sphere n).V ⟶ (A.R n).V
  | 0 => (A.unit 0).hom
  | 1 => x
  | n + 2 => (A.sphereSucc (n + 1)).hom ≫ (twistedUnitMap x (n + 1) ⊗ₘ x) ≫ A.mul (n + 1) 1

/-- The twisted unit `Sⁿ → Rₙ` of a central `x`, `Σₙ`-equivariant: `Σₙ` is generated by
`Σₙ₋₁ × Σ₁` and the last transposition, which centrality of `x` handles.
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def twistedUnit (x : (A.sphere 1).V ⟶ (A.R 1).V) (hx : A.IsCentral x) (n : ℕ) :
    A.sphere n ⟶ A.R n where
  hom := A.twistedUnitMap x n
  comm := by
    have hv : (β_ (A.sphere 1).V (A.sphere 1).V).hom ≫ (x ⊗ₘ x) ≫ A.mul 1 1 =
        (x ⊗ₘ x) ≫ A.mul 1 1 ≫ (A.R 2).ρ (swap 0 1) := by
      have h := hx 1
      rw [eqToHom_refl, Category.comp_id,
        show (finAddFlip.trans (finCongr (Nat.add_comm 1 1)) : Perm (Fin (1 + 1))) = swap 0 1 by
          decide] at h
      change _ = (x ⊗ₘ x) ≫ A.mul 1 1 ≫ (A.R (1 + 1)).ρ (swap 0 1)
      simp only [tensorHom_def', Category.assoc]
      rw [h, BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]
    induction n with
    | zero => exact (A.unit 0).comm
    | succ n ih =>
      cases n with
      | zero =>
        intro γ
        rw [Subsingleton.elim (α := Perm (Fin 1)) γ 1, Action.ρ_one, Action.ρ_one,
          Category.id_comp, Category.comp_id]
      | succ n =>
        let M : Submonoid (Perm (Fin (n + 1 + 1))) :=
          { carrier := {σ | (A.sphere (n + 1 + 1)).ρ σ ≫ A.twistedUnitMap x (n + 1 + 1) =
              A.twistedUnitMap x (n + 1 + 1) ≫ (A.R (n + 1 + 1)).ρ σ}
            mul_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq, map_mul, End.mul_def, Category.assoc] at ha hb ⊢
              rw [ha, reassoc_of% hb]
            one_mem' := by
              simp only [Set.mem_ofPred_eq, Action.ρ_one, Category.id_comp, Category.comp_id] }
        have hsum (γ : Perm (Fin (n + 1))) :
            finSumFinEquiv.permCongr (γ.sumCongr (1 : Perm (Fin 1))) ∈ M := by
          change (A.sphere (n + 1 + 1)).ρ _ ≫ (A.sphereSucc (n + 1)).hom ≫
              (A.twistedUnitMap x (n + 1) ⊗ₘ x) ≫ A.mul (n + 1) 1 =
            ((A.sphereSucc (n + 1)).hom ≫ (A.twistedUnitMap x (n + 1) ⊗ₘ x) ≫
              A.mul (n + 1) 1) ≫ (A.R (n + 1 + 1)).ρ _
          rw [reassoc_of% (A.sphereSucc_equivariant (n + 1) γ), Category.assoc, Category.assoc,
            ← A.mul_equivariant, Action.ρ_one, whiskerRight_comp_tensorHom_assoc,
            tensorHom_comp_tensorHom_assoc, ih γ, Category.comp_id]
        have hlast : (finSumFinEquiv.permCongr ((1 : Perm (Fin n)).sumCongr (swap 0 1)) :
            Perm (Fin (n + 2))) ∈ M := by
          cases n with
          | zero =>
            rw [show (finSumFinEquiv.permCongr ((1 : Perm (Fin 0)).sumCongr (swap 0 1)) :
              Perm (Fin (0 + 2))) = swap 0 1 by decide]
            change (A.sphere 2).ρ (swap 0 1) ≫ (A.sphereSucc 1).hom ≫ (x ⊗ₘ x) ≫ A.mul 1 1 =
              ((A.sphereSucc 1).hom ≫ (x ⊗ₘ x) ≫ A.mul 1 1) ≫ (A.R 2).ρ (swap 0 1)
            rw [reassoc_of% A.sphere_swap_two, hv]
            simp only [Category.assoc]
          | succ k =>
            have hA := A.mul_assoc (k + 1) 1 1
            change _ = _ ≫ _ ≫ A.mul (k + 1) 2 ≫ eqToHom (rfl : (A.R (k + 1 + 2)).V = _) at hA
            rw [eqToHom_refl, Category.comp_id] at hA
            have hU : A.twistedUnitMap x (k + 1 + 1 + 1) =
                ((A.sphereSucc (k + 1 + 1)).hom ≫ (A.sphereSucc (k + 1)).hom ▷ (A.sphere 1).V ≫
                  (α_ _ _ _).hom) ≫ (A.twistedUnitMap x (k + 1) ⊗ₘ ((x ⊗ₘ x) ≫ A.mul 1 1)) ≫
                  A.mul (k + 1) 2 := by
              change (A.sphereSucc (k + 1 + 1)).hom ≫ (((A.sphereSucc (k + 1)).hom ≫
                (A.twistedUnitMap x (k + 1) ⊗ₘ x) ≫ A.mul (k + 1) 1) ⊗ₘ x) ≫
                A.mul (k + 1 + 1) 1 = _
              rw [← whiskerRight_comp_tensorHom, ← whiskerRight_comp_tensorHom,
                tensorHom_def' (A.mul (k + 1) 1) x]
              simp only [Category.assoc]
              rw [hA, ← tensorHom_def_assoc, associator_naturality_assoc,
                tensorHom_comp_whiskerLeft_assoc]
            change (A.sphere (k + 1 + 2)).ρ _ ≫ A.twistedUnitMap x (k + 1 + 1 + 1) =
              A.twistedUnitMap x (k + 1 + 1 + 1) ≫ (A.R (k + 1 + 2)).ρ _
            rw [hU]
            simp only [Category.assoc]
            rw [reassoc_of% (A.sphere_swap (k + 1)), whiskerLeft_comp_tensorHom_assoc, hv,
              ← A.mul_equivariant, Action.ρ_one, tensorHom_comp_tensorHom_assoc, Category.comp_id]
            simp only [Category.assoc]
        have htop : M = ⊤ := by
          refine top_unique ?_
          rw [← Perm.mclosure_swap_castSucc_succ (n + 1), Submonoid.closure_le]
          rintro _ ⟨i, rfl⟩
          beta_reduce
          induction i using Fin.lastCases with
          | last =>
            rw [show swap (Fin.last n).castSucc (Fin.last n).succ =
              (finSumFinEquiv.permCongr ((1 : Perm (Fin n)).sumCongr (swap 0 1)) :
                Perm (Fin (n + 2))) by
              rw [Perm.sumCongr_one_swap, permCongr_def, symm_trans_swap_trans]; rfl]
            exact hlast
          | cast j =>
            rw [show swap j.castSucc.castSucc j.castSucc.succ =
              finSumFinEquiv.permCongr ((swap j.castSucc j.succ).sumCongr (1 : Perm (Fin 1))) by
              rw [Perm.sumCongr_swap_one, permCongr_def, symm_trans_swap_trans]; rfl]
            exact hsum _
        intro γ
        exact (htop ▸ Submonoid.mem_top γ : γ ∈ M)

/-- `R^(x)` for central `x`: the levels and multiplication of `R`, unit maps `twistedUnit x`.
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def twist (x : (A.sphere 1).V ⟶ (A.R 1).V) (hx : A.IsCentral x) : RingLevels V :=
  { A with unit := A.twistedUnit x hx, unit_succ := fun _ => rfl, unit_central := hx }

/-- `Rₚ ∧ Sᵖ → Rₚ ∧ Rₚ → Rₚ₊ₚ`, `μₚ,ₚ ∘ (Rₚ ∧ ιₚ)` (the original unit `ιₚ`).
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def comparisonAdjoint (p : ℕ) : (A.R p).V ⊗ (A.sphere p).V ⟶ (A.R (p + p)).V :=
  (A.R p).V ◁ (A.unit p).hom ≫ A.mul p p

/-- `ϕₚ : R^(x)ₚ = Rₚ → map(Sᵖ, Rₚ₊ₚ)`, adjoint to `comparisonAdjoint p` (level
components only: the graded `R[1/x]` is not yet a spectrum).
Not claimed: Σ_p-equivariance, compatibility with μ and the units, and that the target is
R[1/x]ₚ; Remark 6.57's ϕ is a morphism of symmetric ring spectra.
See more: Schwede, Symmetric spectra, Remark 6.57.
Catalogue: ht-def-the-ring-spectrum-r-x-with-twisted-unit-maps-and-its-compari. -/
def comparison [MonoidalClosed V] (p : ℕ) :
    (A.R p).V ⟶ (ihom (A.sphere p).V).obj (A.R (p + p)).V :=
  MonoidalClosed.curry ((β_ (A.sphere p).V (A.R p).V).hom ≫ A.comparisonAdjoint p)

end RingLevels

end SymmetricSpectrum
