import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Mathlib.CategoryTheory.Action.Basic

open CategoryTheory Limits Equiv InjectionMonoid
open scoped TensorProduct
noncomputable section
attribute [local instance high] Rep.hV2 Finsupp.module Submodule.Quotient.module
universe w v u
namespace SymmetricSpectrum

variable {W : Type w} [AddCommGroup W] {_ : Module ℤ W} {C : Type u} [Category.{v} C]
  {S : HomotopySetting.{w} C} {P : LevelSetting S}

/-- `A ↦ (Aₙ ⊗ ℤ̃[Sⁿ])ₙ` into `C`, on `π^0` in levels `n ≥ 2` (levels `0, 1` of `π^0` are `0`):
`π_n(Aₙ ⊗ ℤ̃[Sⁿ]) ≅ Aₙ`, `γ_* ↦ sgn(γ) γ`; on `π^k`, `k ≠ 0`: `0` (`Aₙ ⊗ ℤ̃[Sⁿ]` is a `K(Aₙ, n)`).
See more: Schwede, Symmetric spectra, Example 8.10 (Eilenberg-Mac Lane spectra).
Catalogue: ht-con-eilenberg-maclane-spectrum-of-an-m-module. -/
structure EilenbergMacLaneSetting (P : LevelSetting S) where
  /-- The symmetric spectrum `(Aₙ ⊗ ℤ̃[Sⁿ])ₙ`. -/
  linearize : CoefficientSystem.{w} → C
  /-- `π_{n+2}(A_{n+2} ⊗ ℤ̃[S^{n+2}]) ≅ A_{n+2}`. -/
  homotopyIso (A : CoefficientSystem.{w}) (n : ℕ) :
    (P.homotopy 0 (linearize A)).levels.obj (n + 2) ≅ A.levels.obj (n + 2)
  /-- `ι` corresponds to `A_{n+2} → A_{m+2}`. -/
  homotopyIso_map (A : CoefficientSystem.{w}) {n m : ℕ} (h : n ≤ m) :
    (P.homotopy 0 (linearize A)).levels.map (homOfLE (Nat.add_le_add_right h 2)) ≫
        (homotopyIso A m).hom =
      (homotopyIso A n).hom ≫ A.levels.map (homOfLE (Nat.add_le_add_right h 2))
  /-- `γ_*` corresponds to `sgn(γ) γ`. -/
  homotopyIso_act (A : CoefficientSystem.{w}) (n : ℕ) (γ : Perm (Fin (n + 2)))
    (x : (P.homotopy 0 (linearize A)).levels.obj (n + 2)) :
    (homotopyIso A n).hom ((P.homotopy 0 (linearize A)).act (n + 2) γ x) =
      ((Perm.sign γ : ℤˣ) : ℤ) • A.act (n + 2) γ ((homotopyIso A n).hom x)
  /-- `π_{k+n}(Aₙ ⊗ ℤ̃[Sⁿ]) = 0` for `k ≠ 0`: `Aₙ ⊗ ℤ̃[Sⁿ]` is a `K(Aₙ, n)`. -/
  homotopy_subsingleton (A : CoefficientSystem.{w}) (k : ℤ) (hk : k ≠ 0) (n : ℕ) :
    Subsingleton ((P.homotopy k (linearize A)).levels.obj n)

/-- The Eilenberg-Mac Lane spectrum `HW`, `(HW)ₙ = W^(n) ⊗ ℤ̃[Sⁿ]`.
See more: Schwede, Symmetric spectra, Example 8.10 (Eilenberg-Mac Lane spectra).
Catalogue: ht-con-eilenberg-maclane-spectrum-of-an-m-module. -/
def EilenbergMacLaneSetting.eilenbergMacLane (E : EilenbergMacLaneSetting P)
    (ρ : Representation ℤ InjectionMonoid W) : C :=
  E.linearize (eilenbergMacLaneCoefficients ρ)

/-- `X → X≤i`, the quotient by the levels `> i`, on levels: bijective for `n ≤ i`, a point above;
on the unstable groups `π^k` of `P`: isomorphic for `n ≤ i`, `0` above. `(F₁S¹)₀` is a point.
See more: Schwede, Symmetric spectra, Example 8.23, unnumbered.
Catalogue: ht-con-free-symmetric-spectrum-f1-s1-truncated-above-level-i. -/
structure TruncationSetting (P : LevelSetting S) where
  /-- The underlying pointed set of level `n`. -/
  ev (n : ℕ) : C ⥤ Pointed.{w}
  /-- `X ↦ X≤i`. -/
  truncate (i : ℕ) : C ⥤ C
  /-- The quotient map `X → X≤i`. -/
  toTruncate (i : ℕ) : 𝟭 C ⟶ truncate i
  /-- Levels `n ≤ i` are kept. -/
  isIso_ev (i n : ℕ) (h : n ≤ i) (X : C) : IsIso ((ev n).map ((toTruncate i).app X))
  /-- Levels `n > i` are a point. -/
  subsingleton_ev (i n : ℕ) (h : i < n) (X : C) : Subsingleton ((ev n).obj ((truncate i).obj X)).X
  /-- `π_{k+n} Xₙ ≅ π_{k+n} (X≤i)ₙ` for `n ≤ i`. -/
  isIso_homotopyMap (i n : ℕ) (h : n ≤ i) (k : ℤ) (X : C) :
    IsIso ((P.homotopyMap k ((toTruncate i).app X)).app n)
  /-- `π_{k+n} (X≤i)ₙ = 0` for `n > i` (the level is a point). -/
  subsingleton_homotopy (i n : ℕ) (h : i < n) (k : ℤ) (X : C) :
    Subsingleton ((P.homotopy k ((truncate i).obj X)).levels.obj n)
  /-- `(F₁S¹)₀ = ∗`. -/
  subsingleton_ev_free : Subsingleton ((ev 0).obj (S.free 1 1)).X

/-- `(F₁S¹)≤i`: `F₁S¹` (`S.free 1 1`) truncated above level `i`; the source takes `i ≥ 1`.
See more: Schwede, Symmetric spectra, Example 8.23, unnumbered.
Catalogue: ht-con-free-symmetric-spectrum-f1-s1-truncated-above-level-i. -/
def TruncationSetting.truncatedFree (T : TruncationSetting P) (i : ℕ) : C :=
  (T.truncate i).obj (S.free 1 1)

/-- An injection of the natural numbers agrees on the first `n` numbers with a permutation of a
finite set, which has at least `r` elements. -/
theorem exists_perm_extending (f : InjectionMonoid) (n r : ℕ) :
    ∃ (m : ℕ) (h : n ≤ m + r) (γ : Perm (Fin (m + r))),
      ∀ j : Fin n, (γ (Fin.castLE h j) : ℕ) = f.1 j := by
  classical
  let m := n + ((Finset.range n).sup f.1 + 1)
  have hm : n ≤ m + r := by omega
  have hf (j : Fin n) : f.1 j < m + r := by
    have := Finset.le_sup (f := f.1) (Finset.mem_range.2 j.2); omega
  let g : Fin n → Fin (m + r) := fun j => ⟨f.1 j, hf j⟩
  have hg : Function.Injective g := fun a b hab => Fin.ext (f.2 (congrArg Fin.val hab))
  have hc : Function.Injective (Fin.castLE hm) := Fin.castLE_injective hm
  let e : {x : Fin (m + r) // x ∈ Set.range (Fin.castLE hm)} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective g hg)
  refine ⟨m, hm, e.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨j, rfl⟩]
  simp [e, g, Equiv.ofInjective_symm_apply hc j]

namespace LevelSetting

variable (P)

/-- The map `f_* : π̂_k X → π̂_k Y` of a morphism `f`. -/
def naiveMap (k : ℤ) {X Y : C} (f : X ⟶ Y) : (P.homotopy k X).naive →+ (P.homotopy k Y).naive :=
  (colimMap (P.homotopyMap k f)).hom

theorem naiveMap_ι (k : ℤ) {X Y : C} (f : X ⟶ Y) (n : ℕ) (x : (P.homotopy k X).levels.obj n) :
    P.naiveMap k f (colimit.ι (P.homotopy k X).levels n x) =
      colimit.ι (P.homotopy k Y).levels n ((P.homotopyMap k f).app n x) :=
  ConcreteCategory.congr_hom (ι_colimMap (P.homotopyMap k f) n) x

theorem naive_hom_ext {k : ℤ} {X : C} {A : Type w} [AddCommGroup A]
    {φ ψ : (P.homotopy k X).naive →+ A}
    (h : ∀ n (x : (P.homotopy k X).levels.obj n), φ (colimit.ι (P.homotopy k X).levels n x) =
      ψ (colimit.ι (P.homotopy k X).levels n x)) : φ = ψ :=
  congrArg AddCommGrpCat.Hom.hom (colimit.hom_ext (f := AddCommGrpCat.ofHom φ)
    (f' := AddCommGrpCat.ofHom ψ) fun n => by ext x; exact h n x)

theorem naiveMap_id (k : ℤ) (X : C) : P.naiveMap k (𝟙 X) = AddMonoidHom.id _ :=
  P.naive_hom_ext fun n x => by rw [naiveMap_ι, P.homotopyMap_id]; rfl

theorem naiveMap_comp (k : ℤ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.naiveMap k (f ≫ g) = (P.naiveMap k g).comp (P.naiveMap k f) :=
  P.naive_hom_ext fun n x => by
    rw [AddMonoidHom.comp_apply, naiveMap_ι, naiveMap_ι, naiveMap_ι, P.homotopyMap_comp]; rfl

/-- The map `f_*` is linear over the injection monoid. -/
theorem naiveMap_ρ (k : ℤ) {X Y : C} (f : X ⟶ Y) (g : InjectionMonoid)
    (x : (P.homotopy k X).naive) :
    P.naiveMap k f ((P.action k X).ρ g x) = (P.action k Y).ρ g (P.naiveMap k f x) := by
  have key : (P.naiveMap k f).comp ((P.action k X).ρ g).toAddMonoidHom =
      ((P.action k Y).ρ g).toAddMonoidHom.comp (P.naiveMap k f) := by
    refine P.naive_hom_ext fun n y => ?_
    obtain ⟨m, h, γ, hγ⟩ := exists_perm_extending g n 0
    have h1 := (P.action k X).ρ_ι g h γ hγ y
    have h2 := (P.action k Y).ρ_ι g h γ hγ ((P.homotopyMap k f).app n y)
    have h3 := ConcreteCategory.congr_hom ((P.homotopyMap k f).naturality (homOfLE h)) y
    simp only [ConcreteCategory.comp_apply] at h3
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, naiveMap_ι]
    rw [h1, h2, naiveMap_ι, map_zsmul, P.homotopyMap_act, h3]
  exact DFunLike.congr_fun key x

variable {m : ℕ}

/-- The group `π̂_k Z` of an object `Z` with an action of `Σₘ`, as a `Σₘ × M`-module: `Σₘ` acts by
the maps `σ_*`.
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products). -/
def equivariantNaive (k : ℤ) (Z : Action C (Perm (Fin m))) :
    Rep.{w} ℤ (Perm (Fin m) × InjectionMonoid) :=
  Rep.of (X := (P.homotopy k Z.V).naive)
    { toFun p := (P.naiveMap k (Z.ρ p.1)).toIntLinearMap ∘ₗ (P.action k Z.V).ρ p.2
      map_one' := by
        ext x
        simp only [Prod.fst_one, Prod.snd_one, map_one]
        exact DFunLike.congr_fun (P.naiveMap_id k Z.V) x
      map_mul' p q := by
        ext x
        have h : P.naiveMap k (Z.ρ p.1 * Z.ρ q.1) =
            (P.naiveMap k (Z.ρ p.1)).comp (P.naiveMap k (Z.ρ q.1)) := P.naiveMap_comp k _ _
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, h]
        exact congrArg (P.naiveMap k (Z.ρ p.1)) (P.naiveMap_ρ k (Z.ρ q.1) p.2 _) }

/-- The map `φ_* : π̂_k Z → π̂_k Z'` of a `Σₘ`-equivariant morphism, a map of `Σₘ × M`-modules. -/
def equivariantNaiveMap (k : ℤ) {Z Z' : Action C (Perm (Fin m))} (φ : Z ⟶ Z') :
    P.equivariantNaive k Z ⟶ P.equivariantNaive k Z' :=
  Rep.ofHom
    { toLinearMap := (P.naiveMap k φ.hom).toIntLinearMap
      isIntertwining' p := by
        ext x
        have h : (P.naiveMap k φ.hom).comp (P.naiveMap k (Z.ρ p.1)) =
            (P.naiveMap k (Z'.ρ p.1)).comp (P.naiveMap k φ.hom) := by
          rw [← P.naiveMap_comp, ← P.naiveMap_comp, φ.comm]
        exact (DFunLike.congr_fun h _).trans
          (congrArg (P.naiveMap k (Z'.ρ p.1)) (P.naiveMap_ρ k φ.hom p.2 x)) }

end LevelSetting

/-- The twisted smash products `L ⊳ₘ X` of based `Σₘ`-spaces `L` and symmetric spectra `X`, with the
shift identification (8.14) of naive homotopy groups. The spectra `L ∧ X` and `shᵐ Y` with their
`Σₘ`-actions are given. They fix `L ⊳ₘ X` up to isomorphism by the bijection (3.29) of the source,
which `η_{L,X} : L ∧ X → shᵐ(L ⊳ₘ X)` induces.

Like `LevelSetting` this is an interface: `C` is any category, and nothing says that the spectra
`L ∧ X` and `shᵐ Y` are those of the source.
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products), with Example 3.27.
Catalogue: ht-con-the-map-computing-the-naive-homotopy-groups-of-a-twisted-sma. -/
structure TwistedSmash (P : LevelSetting S) (m : ℕ) where
  /-- The based `Σₘ`-spaces `L`. -/
  Coeff : Type w
  /-- The spectra `L ∧ X`, with `Σₘ` acting through `L`. -/
  smash : Coeff → C → Action C (Perm (Fin m))
  /-- The shifts `shᵐ Y`, with `Σₘ` acting on the shifted coordinates. -/
  shift : C ⥤ Action C (Perm (Fin m))
  /-- The twisted smash products `L ⊳ₘ X`. -/
  twisted : Coeff → C → C
  /-- The map `η_{L,X} : L ∧ X → shᵐ(L ⊳ₘ X)`, `[1 ∧ −]` in each level. -/
  eta (L : Coeff) (X : C) : smash L X ⟶ shift.obj (twisted L X)
  /-- (3.29): every `Σₘ`-map `L ∧ X → shᵐ Y` comes from exactly one map `L ⊳ₘ X → Y`. -/
  existsUnique_lift (L : Coeff) (X Y : C) (φ : smash L X ⟶ shift.obj Y) :
    ∃! ψ : twisted L X ⟶ Y, eta L X ≫ shift.map ψ = φ
  /-- (8.14): `π̂_{k+m}(shᵐ Y) = shᵐ(π̂_k Y)` as `Σₘ × M`-modules. -/
  shiftIso (k : ℤ) (Y : C) :
    P.equivariantNaive (k + m) (shift.obj Y) ≅ Rep.of (twistedShift m (P.action k Y).ρ)
  /-- (8.14) is natural in `Y`. -/
  shiftIso_naturality (k : ℤ) {Y Z : C} (f : Y ⟶ Z)
    (x : (P.homotopy (k + m) (shift.obj Y).V).naive) :
    (shiftIso k Z).hom (P.naiveMap (k + m) (shift.map f).hom x) =
      P.naiveMap k f ((shiftIso k Y).hom x)

end SymmetricSpectrum
