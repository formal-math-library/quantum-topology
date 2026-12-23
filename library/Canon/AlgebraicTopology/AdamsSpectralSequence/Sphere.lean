import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic

universe w

open CategoryTheory

/-- `C[R, r]`: the free module on the generators `s*_g`, `g < r`, as in `MinimalResolution`. -/
local notation "C[" R ", " r "]" => {g : ℕ // (g : ℕ∞) < r} →₀ R

/-- The `A`-module `𝔽₂` (`A` the mod `2` Steenrod algebra). -/
local notation "𝔽₂" => Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 2) (SteenrodAlgebra 2))
  (SteenrodAlgebra.augmentation 2)

noncomputable section

namespace SteenrodAlgebra.MinimalResolution

/-- The *Kervaire invariant class* `h_i² = h_i · h_i ∈ Ext_A^{2,2^{i+1}}(𝔽₂, 𝔽₂)`, `i ≥ 1`: the
Yoneda square of `h_i`, computed from a chain-map lift `l` of `h_i`. (`h_0²` detects `4` in stem
`0`, not of the form `4k + 2`, and is not a Kervaire class.)
See more: Schwede, Symmetric spectra, Remark 10.36, unnumbered.
Catalogue: ht-def-kervaire-invariant-class. -/
def kervaireClass (P : MinimalResolution) (i : ℕ) (_hi : 1 ≤ i) (l : P.CocycleLift 1 (P.adamsH i)) :
    C[SteenrodAlgebra 2, P.rank 2] →ₗ[SteenrodAlgebra 2] 𝔽₂ :=
  P.yonedaProduct (P.adamsH i) l

end SteenrodAlgebra.MinimalResolution

namespace CategoryTheory.ExactCouple

variable (X : ExactCouple.{w})

/-- The filtration `F^s D^{0,n} = im(iˢ : D^{s,n} → D^{0,n})`; for an Adams couple, the
classes of Adams filtration at least `s`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 11.14(1).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
def filtration (s : ℕ) (n : ℤ) : AddSubgroup (X.D 0 n) :=
  (X.iIter s 0 s n (zero_add _)).hom.range

/-- `y ↦ [j y] ∈ E_∞^{s,n}`; `j y` is a permanent cycle since `k ∘ j = 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 11.14(1).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
def toPageInfty (s n : ℤ) : X.D s n →+ X.pageInfty s n :=
  let Z := ⨅ m, (X.imageIter m (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom
  let B := ⨆ m, (X.kernelIter m s n).map (X.j s n).hom
  (QuotientAddGroup.mk' (B.addSubgroupOf Z)).comp ((X.j s n).hom.codRestrict Z fun y =>
    AddSubgroup.mem_iInf.2 fun m => by
      change (X.j s n ≫ X.k s (s + 1) rfl n (n + 1) rfl).hom y ∈ X.imageIter m (s + 1) (n + 1)
      rw [X.j_k]
      exact zero_mem _)

/-- `y ∈ D^{0,n}` is *detected* by `x ∈ E_∞^{s,n}`: `x ≠ 0` and `x = [j y']` for a lift
`iˢ y' = y`, i.e. `y ∈ F^s` and `x` is the image of `y` under `F^s/F^{s+1} → E_∞^{s,n}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 11.14(1).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
def Detects {n : ℤ} (y : X.D 0 n) (s : ℕ) (x : X.pageInfty s n) : Prop :=
  x ≠ 0 ∧ ∃ y' : X.D s n, (X.iIter s 0 s n (zero_add _)).hom y' = y ∧ X.toPageInfty s n y' = x

/-- `y` is *weakly detected* by `x ∈ E_∞^{s,n}`: `y` lifts to filtration `s`; if `x ≠ 0` it is the
image of `y` (`y` is detected by `x`), and if `x = 0` then `y` lifts to filtration `s + 1`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 11.14(1).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
def WeaklyDetects {n : ℤ} (y : X.D 0 n) (s : ℕ) (x : X.pageInfty s n) : Prop :=
  X.Detects y s x ∨ (x = 0 ∧ y ∈ X.filtration (s + 1) n)

/-- A *pairing* `X ∧ Y → Z` on Adams couples: `π_*(X) ⊗ π_*(Y) → π_*(Z)` on `D^{0,*}` and
`E_∞(X) ⊗ E_∞(Y) → E_∞(Z)`, filtrations adding, such that a product of weakly detected classes is
weakly detected by the product of the detecting classes.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 9.5.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
structure Pairing (X Y Z : ExactCouple.{w}) where
  /-- The pairing on homotopy, `D^{0,a} ⊗ D^{0,b} → D^{0,a+b}`. -/
  mul (a b : ℤ) : X.D 0 a →+ Y.D 0 b →+ Z.D 0 (a + b)
  /-- The pairing `E_∞^{s,a} ⊗ E_∞^{s',b} → E_∞^{s+s',a+b}`. -/
  mulInfty (s s' : ℕ) (a b : ℤ) :
    X.pageInfty s a →+ Y.pageInfty s' b →+ Z.pageInfty ((s + s' : ℕ) : ℤ) (a + b)
  weaklyDetects_mul {a b : ℤ} {α : X.D 0 a} {β : Y.D 0 b} {s s' : ℕ} {x : X.pageInfty s a}
    {y : Y.pageInfty s' b} : X.WeaklyDetects α s x → Y.WeaklyDetects β s' y →
      Z.WeaklyDetects (mul a b α β) (s + s') (mulInfty s s' a b x y)

namespace Pairing

variable {X} {Y Z : ExactCouple.{w}} (P : Pairing X Y Z)

/-- Condition (3) of a hidden extension fails: some `β''` detected in Adams filtration
`s'' > s'` has `αβ''` detected by `c`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 9.5.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
def ExistsHigherLift {a b : ℤ} (α : X.D 0 a) (s' u : ℕ) (c : Z.pageInfty u (a + b)) : Prop :=
  ∃ (β : Y.D 0 b) (s'' : ℕ) (e : Y.pageInfty s'' b), s' < s'' ∧ Y.Detects β s'' e ∧
    Z.Detects (P.mul a b α β) u c

/-- A *hidden `α`-extension* from `b ∈ E_∞(Y)` to `c ∈ E_∞(Z)`, `α` detected by `a`: (1) `ab = 0`
in `E_∞(Z)`; (2) some `β` detected by `b` has `αβ` detected by `c`; (3) no `β''` detected in
Adams filtration above that of `b` has `αβ''` detected by `c`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 9.5.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
def HiddenExtension {a b : ℤ} (α : X.D 0 a) {s s' u : ℕ} (ea : X.pageInfty s a)
    (eb : Y.pageInfty s' b) (c : Z.pageInfty u (a + b)) : Prop :=
  X.Detects α s ea ∧ P.mulInfty s s' a b ea eb = 0 ∧
    (∃ β, Y.Detects β s' eb ∧ Z.Detects (P.mul a b α β) u c) ∧ ¬ P.ExistsHigherLift α s' u c

/-- The `α`-multiplication from `b` to `c` is *eclipsed*: conditions (1) and (2) of a hidden
extension hold but (3) fails, a `β''` of higher Adams filtration having `αβ''` detected by `c`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 9.6.
Catalogue: ht-def-eclipsed-hidden-extension. -/
def IsEclipsed {a b : ℤ} (α : X.D 0 a) {s s' u : ℕ} (ea : X.pageInfty s a)
    (eb : Y.pageInfty s' b) (c : Z.pageInfty u (a + b)) : Prop :=
  X.Detects α s ea ∧ P.mulInfty s s' a b ea eb = 0 ∧
    (∃ β, Y.Detects β s' eb ∧ Z.Detects (P.mul a b α β) u c) ∧ P.ExistsHigherLift α s' u c

end Pairing

/-- `e ∈ E₂^{s,n}` is a permanent cycle with `E_∞`-class `x`: a representative `z ∈ Z_∞`
of `e` has class `x` in `E_∞^{s,n}`.
See more: Schwede, Symmetric spectra, Remark 10.36, unnumbered.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (after Thm 1.3).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered (p. 2, after Thm 1.3).
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
def SurvivesTo {s n : ℤ} (e : X.page 2 s n) (x : X.pageInfty s n) : Prop :=
  let K := (X.k s (s + 1) rfl n (n + 1) rfl).hom
  let Z₂ := (X.imageIter (2 : ℕ+).natPred (s + 1) (n + 1)).comap K
  let Z := ⨅ m, (X.imageIter m (s + 1) (n + 1)).comap K
  let B₂ := (X.kernelIter (2 : ℕ+).natPred s n).map (X.j s n).hom
  let B := ⨆ m, (X.kernelIter m s n).map (X.j s n).hom
  ∃ (z : X.E s n) (hz : z ∈ Z),
    (QuotientAddGroup.mk (s := B₂.addSubgroupOf Z₂) ⟨z, AddSubgroup.mem_iInf.1 hz _⟩ :
      X.page 2 s n) = e ∧
    (QuotientAddGroup.mk (s := B.addSubgroupOf Z) ⟨z, hz⟩ : X.pageInfty s n) = x

/-- An identification `E₂^{s,s-t} ≅ Ext_A^{s,t}(𝔽₂, 𝔽₂)` on a minimal resolution `P`: an
additive map from cochains `C_s → 𝔽₂` that sees only the internal-degree-`t` part and is bijective
on it.
See more: Schwede, Symmetric spectra, Remark 10.36, unnumbered.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (after Thm 1.3).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered (p. 2, after Thm 1.3).
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
structure ExtIdentification (P : SteenrodAlgebra.MinimalResolution) where
  /-- `Ext^{s,t} → E₂^{s,s-t}`. -/
  toPage (s t : ℕ) : (C[SteenrodAlgebra 2, P.rank s] →ₗ[SteenrodAlgebra 2] 𝔽₂) →+
    X.page 2 s ((s : ℤ) - t)
  toPage_degreePart (s t : ℕ) φ : toPage s t (P.degreePart s t φ) = toPage s t φ
  injective (s t : ℕ) φ : P.degreePart s t φ = φ → toPage s t φ = 0 → φ = 0
  surjective (s t : ℕ) : Function.Surjective (toPage s t)

variable {X} in
/-- `θ` is a *Kervaire invariant element* `Θ_i` (`i ≥ 1`): a class in stem `2^{i+1} - 2` of Adams
filtration `2` detected by `h_i²`, i.e. by the `E_∞`-class of the permanent cycle `h_i² ∈ E₂^{2,*}`.
See more: Schwede, Symmetric spectra, Remark 10.36, unnumbered.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (after Thm 1.3).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered (p. 2, after Thm 1.3).
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
def IsKervaireElement {P : SteenrodAlgebra.MinimalResolution} (ι : X.ExtIdentification P) (i : ℕ)
    (hi : 1 ≤ i) (l : P.CocycleLift 1 (P.adamsH i)) (θ : X.D 0 ((2 : ℕ) - (2 ^ (i + 1) : ℕ))) :
    Prop :=
  ∃ x : X.pageInfty (2 : ℕ) ((2 : ℕ) - (2 ^ (i + 1) : ℕ)),
    X.SurvivesTo (ι.toPage 2 (2 ^ (i + 1)) (P.kervaireClass i hi l)) x ∧ X.Detects θ 2 x

end CategoryTheory.ExactCouple
