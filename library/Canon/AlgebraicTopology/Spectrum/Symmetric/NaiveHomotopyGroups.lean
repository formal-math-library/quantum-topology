import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidModule
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Category.Pointed

open CategoryTheory Limits Equiv InjectionMonoid
open scoped TensorProduct
noncomputable section
attribute [local instance high] Rep.hV2 Finsupp.module Submodule.Quotient.module
universe w v u
namespace SymmetricSpectrum

/-- `π^k X`: `Aₙ = π_{k+n} Xₙ` (`0` if `k + n < 2`), stabilisations `ι^{m-n}` as a functor, `γ_*`
for `γ ∈ Σₙ`; `γ_* ι^{m-n} = sgn(γ) sgn(σ) ι^{m-n} σ_*` if `γ ∈ Σₘ` extends `σ ∈ Σₙ` (equivariance
for `γ = σ + 1`, (8.3) for `γ = 1 + τ`).
See more: Schwede, Symmetric spectra, Construction 8.2.
Catalogue: ht-con-injection-monoid-action-on-the-naive-homotopy-groups-of-a-sy. -/
structure LevelHomotopy where
  /-- `n ↦ π_{k+n} Xₙ` with the iterated stabilisation maps `ι^{m-n}`. -/
  levels : ℕ ⥤ AddCommGrpCat.{w}
  /-- The action `γ ↦ γ_*` of `Σₙ` on `π_{k+n} Xₙ`. -/
  act (n : ℕ) : Representation ℤ (Perm (Fin n)) (levels.obj n)
  /-- `γ_* ι^{m-n} = sgn(γ) sgn(σ) ι^{m-n} σ_*` when `γ` extends `σ`. -/
  act_map {n m : ℕ} (h : n ≤ m) (σ : Perm (Fin n)) (γ : Perm (Fin m))
    (hγ : ∀ j, γ (Fin.castLE h j) = Fin.castLE h (σ j)) (x : levels.obj n) :
    act m γ (levels.map (homOfLE h) x) =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) • levels.map (homOfLE h) (act n σ x)

namespace LevelHomotopy

/-- The naive homotopy group `π̂_k X = colim_n π_{k+n} Xₙ`.
See more: Schwede, Symmetric spectra, Construction 8.2.
Catalogue: ht-con-injection-monoid-action-on-the-naive-homotopy-groups-of-a-sy. -/
abbrev naive (D : LevelHomotopy.{w}) : AddCommGrpCat.{w} := colimit D.levels

/-- The `M`-action on `π̂_k X`: `f · [x] = [sgn(γ) γ_* ι^{m-n} x]` for `x ∈ π_{k+n} Xₙ`, `n ≤ m`,
`γ ∈ Σₘ` agreeing with `f` on `{1, …, n}`. The law determines `ρ`; existence is Construction 8.2.
See more: Schwede, Symmetric spectra, Construction 8.2.
Catalogue: ht-con-injection-monoid-action-on-the-naive-homotopy-groups-of-a-sy. -/
structure NaiveAction (D : LevelHomotopy.{w}) where
  /-- The action of `M` on `π̂_k X`. -/
  ρ : Representation ℤ InjectionMonoid D.naive
  /-- `f · [x] = [sgn(γ) γ_* ι^{m-n} x]`. -/
  ρ_ι (f : InjectionMonoid) {n m : ℕ} (h : n ≤ m) (γ : Perm (Fin m))
    (hγ : ∀ j : Fin n, (γ (Fin.castLE h j) : ℕ) = f.1 j) (x : D.levels.obj n) :
    ρ f (colimit.ι D.levels n x) =
      colimit.ι D.levels m (((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x))

end LevelHomotopy

/-- Symmetric spectra `C` with `π^k X` functorial in `X`, the `M`-action on its colimit, and
`colim π^k X ≅ π̂_k X` natural in `X`. An axiomatic interface, not Construction 8.2 computed: `C` is
an arbitrary category, `π̂_k` is postulated by `S`, and the levels `homotopy k X` are postulated,
not computed as `π_{k+n} Xₙ`; they are tied to `X` only through `naiveIso`. The action is a field
obeying the signed formula, which it is determined by; the fields do not pin the levels, and
constant levels with `γ_* = sgn(γ)` carry only the trivial action. Not claimed: that the levels
are `π_{k+n} Xₙ`, nor any nontrivial action without further data.
See more: Schwede, Symmetric spectra, Construction 8.2.
Catalogue: ht-con-injection-monoid-action-on-the-naive-homotopy-groups-of-a-sy. -/
structure LevelSetting {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) where
  /-- The unstable groups `π^k X`. -/
  homotopy (k : ℤ) (X : C) : LevelHomotopy.{w}
  /-- `f_* : π_{k+n} Xₙ → π_{k+n} Yₙ`, compatibly with `ι`. -/
  homotopyMap (k : ℤ) {X Y : C} (f : X ⟶ Y) : (homotopy k X).levels ⟶ (homotopy k Y).levels
  /-- `f_*` is `Σₙ`-equivariant. -/
  homotopyMap_act (k : ℤ) {X Y : C} (f : X ⟶ Y) (n : ℕ) (γ : Perm (Fin n))
    (x : (homotopy k X).levels.obj n) :
    (homotopyMap k f).app n ((homotopy k X).act n γ x) =
      (homotopy k Y).act n γ ((homotopyMap k f).app n x)
  /-- `(𝟙 X)_* = 𝟙`. -/
  homotopyMap_id (k : ℤ) (X : C) : homotopyMap k (𝟙 X) = 𝟙 _
  /-- `(f ≫ g)_* = f_* ≫ g_*`. -/
  homotopyMap_comp (k : ℤ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homotopyMap k (f ≫ g) = homotopyMap k f ≫ homotopyMap k g
  /-- `π_{k+n} Xₙ = 0` for `k + n < 2`. -/
  subsingleton (k : ℤ) (X : C) (n : ℕ) : k + n < 2 → Subsingleton ((homotopy k X).levels.obj n)
  /-- The `M`-action of Construction 8.2. -/
  action (k : ℤ) (X : C) : (homotopy k X).NaiveAction
  /-- `colim_n π_{k+n} Xₙ ≅ π̂_k X`. -/
  naiveIso (k : ℤ) (X : C) : (homotopy k X).naive ≅ (S.naive k).obj X
  /-- `colim_n π_{k+n} Xₙ ≅ π̂_k X` is natural in `X`. -/
  naiveIso_naturality (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    colimMap (homotopyMap k f) ≫ (naiveIso k Y).hom = (naiveIso k X).hom ≫ (S.naive k).map f

/-- Coefficients of `(Aₙ ⊗ ℤ̃[Sⁿ])ₙ`: groups `Aₙ`, maps `Aₙ → Aₘ`, `Σₙ`-actions, `γ ∈ Σₘ` extending
`σ ∈ Σₙ` acting on the image of `Aₙ` as `σ` (`1 + τ` trivially): the data of an `I`-functor.
See more: Schwede, Symmetric spectra, Example 8.10 (Eilenberg-Mac Lane spectra).
Catalogue: ht-con-eilenberg-maclane-spectrum-of-an-m-module. -/
structure CoefficientSystem where
  /-- The groups `Aₙ` and maps `Aₙ → Aₘ`. -/
  levels : ℕ ⥤ AddCommGrpCat.{w}
  /-- The action of `Σₙ` on `Aₙ`. -/
  act (n : ℕ) : Representation ℤ (Perm (Fin n)) (levels.obj n)
  /-- `γ` extending `σ` acts on the image of `Aₙ` as `σ`. -/
  act_map {n m : ℕ} (h : n ≤ m) (σ : Perm (Fin n)) (γ : Perm (Fin m))
    (hγ : ∀ j, γ (Fin.castLE h j) = Fin.castLE h (σ j)) (x : levels.obj n) :
    act m γ (levels.map (homOfLE h) x) = levels.map (homOfLE h) (act n σ x)

variable {W : Type w} [AddCommGroup W] {_ : Module ℤ W} {C : Type u} [Category.{v} C]
  {S : HomotopySetting.{w} C} {P : LevelSetting S}

/-- The coefficients `n ↦ W^(n)` of `HW` (inclusions, `Σₙ ⊆ M` acting); any `M`-module `W`.
See more: Schwede, Symmetric spectra, Example 8.10 (Eilenberg-Mac Lane spectra).
Catalogue: ht-con-eilenberg-maclane-spectrum-of-an-m-module. -/
def eilenbergMacLaneCoefficients (ρ : Representation ℤ InjectionMonoid W) : CoefficientSystem.{w} :=
  have ext {n : ℕ} (σ : Perm (Fin n)) (i : ℕ) (hi : i < n) : (permExtend n σ).1 i = σ ⟨i, hi⟩ :=
    σ.extendDomain_apply_subtype Fin.equivSubtype hi
  have conj {n : ℕ} (σ : Perm (Fin n)) (g : InjectionMonoid)
      (hg : ∀ i < n, g.1 i = (permExtend n σ).1 i) (x : W) (hx : x ∈ filtration ρ n) :
      ρ g x = ρ (permExtend n σ) x := by
    have e : g = permExtend n σ * (permExtend n σ⁻¹ * g) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have fix : ∀ i < n, (permExtend n σ⁻¹ * g).1 i = i := fun i hin => by
      show (permExtend n σ⁻¹).1 (g.1 i) = i
      rw [hg i hin, ext σ i hin, ext σ⁻¹ _ (σ ⟨i, hin⟩).2, Fin.eta]
      simp only [Perm.coe_inv, symm_apply_apply]
    rw [e, map_mul, Module.End.mul_apply]
    refine congrArg _ (hx _ ?_)
    unfold fixLength
    exact le_iInf₂ fun i hi => Nat.cast_le.2 (not_lt.1 fun hin => hi (fix i hin))
  { levels :=
      { obj n := AddCommGrpCat.of (filtration ρ n)
        map h := AddCommGrpCat.ofHom (AddSubgroup.inclusion fun _ hx f hf =>
          hx f ((Nat.cast_le.2 (leOfHom h)).trans hf))
        map_id _ := rfl
        map_comp _ _ := rfl }
    act n :=
      { toFun σ := (((ρ (permExtend n σ)).toAddMonoidHom.comp (filtration ρ n).subtype).codRestrict
          (filtration ρ n) fun x f hf => by
            show ρ f (ρ (permExtend n σ) x) = ρ (permExtend n σ) x
            rw [← Module.End.mul_apply, ← map_mul]
            refine conj σ _ (fun i hi => ?_) x x.2
            show f.1 ((permExtend n σ).1 i) = _
            rw [ext σ i hi]
            by_contra hne
            unfold fixLength at hf
            exact (σ ⟨i, hi⟩).2.not_ge (Nat.cast_le.1 (hf.trans (iInf₂_le (σ ⟨i, hi⟩ : ℕ) hne)))
            ).toIntLinearMap
        map_one' := LinearMap.ext fun x => Subtype.ext (show ρ (permExtend n 1) x = x by
          rw [map_one, map_one]; rfl)
        map_mul' σ τ := LinearMap.ext fun x => Subtype.ext
          (show ρ (permExtend n (σ * τ)) x = ρ (permExtend n σ) (ρ (permExtend n τ) x) by
            rw [map_mul, map_mul]; rfl) }
    act_map h σ γ hγ x := Subtype.ext (conj σ (permExtend _ γ) (fun i hi => by
      rw [ext γ i (lt_of_lt_of_le hi h), ext σ i hi]
      exact congrArg Fin.val (hγ ⟨i, hi⟩)) x x.2) }

variable {m : ℕ} (U : Rep.{w} ℤ (Perm (Fin m) × InjectionMonoid))

/-- Relations `a(σ + g) ⊗ u = sgn(σ) a ⊗ (σ, g)u` of `ℤM⟨m⟩ ⊗_{Σₘ×M} U`, `ℤM⟨m⟩` acted on through
`(σ, g) ↦ sgn(σ)(σ + g)`.
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products).
Catalogue: ht-con-the-map-computing-the-naive-homotopy-groups-of-a-twisted-sma. -/
def balancing : Submodule ℤ (InjectionMonoid →₀ U) :=
  Submodule.span ℤ {t | ∃ (a : InjectionMonoid) (p : Perm (Fin m) × InjectionMonoid) (u : U),
    t = .single (a * blockSum m p) u - ((Perm.sign p.1 : ℤˣ) : ℤ) • .single a (U.ρ p u)}

/-- `ℤM⟨m⟩ ⊗_{Σₘ×M} U`, with `ℤM ⊗ U = (M →₀ U)`.
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products).
Catalogue: ht-con-the-map-computing-the-naive-homotopy-groups-of-a-twisted-sma. -/
abbrev InducedShift : Type w := (InjectionMonoid →₀ U) ⧸ balancing U

/-- The left `M`-action `f · [a ⊗ u] = [fa ⊗ u]` on `ℤM⟨m⟩ ⊗_{Σₘ×M} U`: `Finsupp.lmapDomain (f * ·)`
maps the relations `balancing U` to themselves.
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products).
Catalogue: ht-con-the-map-computing-the-naive-homotopy-groups-of-a-twisted-sma. -/
def InducedShift.rep : Representation ℤ InjectionMonoid (InducedShift U) where
  toFun f := (balancing U).mapQ (balancing U) (Finsupp.lmapDomain U ℤ (f * ·))
    (Submodule.span_le.2 fun t ⟨a, p, u, ht⟩ => Submodule.mem_comap.2 (Submodule.subset_span
      ⟨f * a, p, u, by
        simp only [ht, map_sub, LinearMap.map_smul_of_tower, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, mul_assoc]⟩))
  map_one' := Submodule.linearMap_qext _ (Finsupp.lhom_ext fun a u => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, one_mul, Module.End.one_apply])
  map_mul' f g := Submodule.linearMap_qext _ (Finsupp.lhom_ext fun a u => by
    show (Submodule.Quotient.mk (Finsupp.mapDomain (f * g * ·) (Finsupp.single a u)) :
        InducedShift U) = Submodule.Quotient.mk
      (Finsupp.mapDomain (f * ·) (Finsupp.mapDomain (g * ·) (Finsupp.single a u)))
    simp only [Finsupp.mapDomain_single, mul_assoc])

/-- The `M`-map `ℤM⟨m⟩ ⊗_{Σₘ×M} U → V`, `f ⊗ x ↦ f · φ(x)`, adjoint to a `Σₘ × M`-map
`φ : U → shᵐ V`: the general restriction/extension adjunct, for any `U`, `V`, `φ`. The map (8.16)
is its instance at `U = π̂_{k+m}(L ∧ X)`, `V = π̂_k(L ⊳ₘ X)`, `φ = (η_{L,X})_*` followed by (8.14).
See more: Schwede, Symmetric spectra, Example 8.15 (Twisted smash products).
Catalogue: ht-con-the-map-computing-the-naive-homotopy-groups-of-a-twisted-sma. -/
def inducedShiftLift {V : Rep.{w} ℤ InjectionMonoid} (φ : U ⟶ Rep.of (twistedShift m V.ρ)) :
    Rep.of (InducedShift.rep U) ⟶ V :=
  ConcreteCategory.ofHom (C := Rep.{w} ℤ InjectionMonoid)
    { toLinearMap := (balancing U).liftQ (Finsupp.lsum ℕ fun a => V.ρ a ∘ₗ φ.hom.toLinearMap)
        (Submodule.span_le.2 fun t ⟨a, p, u, ht⟩ => by
          rw [ht, SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.map_smul_of_tower,
            Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.IntertwiningMap.isIntertwining, map_mul, Module.End.mul_apply]
          show _ - _ • V.ρ a ((((Perm.sign p.1 : ℤˣ) : ℤ) • V.ρ (blockSum m p)) (φ.hom u)) = 0
          simp only [zsmul_eq_mul, Module.End.mul_apply, Module.End.intCast_apply,
            LinearMap.map_smul_of_tower, smul_smul, ← Units.val_mul, Int.units_mul_self,
            Units.val_one, one_smul, sub_self])
      isIntertwining' f := Submodule.linearMap_qext _ (Finsupp.lhom_ext fun a u => by
        show (Finsupp.lsum ℕ fun b => V.ρ b ∘ₗ φ.hom.toLinearMap)
            (Finsupp.mapDomain (f * ·) (Finsupp.single a u)) =
          V.ρ f ((Finsupp.lsum ℕ fun b => V.ρ b ∘ₗ φ.hom.toLinearMap) (Finsupp.single a u))
        rw [Finsupp.mapDomain_single, Finsupp.lsum_single, Finsupp.lsum_single,
          LinearMap.comp_apply, LinearMap.comp_apply, map_mul, Module.End.mul_apply]) }

end SymmetricSpectrum
