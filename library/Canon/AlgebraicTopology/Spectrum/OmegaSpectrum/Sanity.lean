import Canon.AlgebraicTopology.Spectrum.OmegaSpectrum
import Canon.AlgebraicTopology.Spectrum.LSpectrum.BarResolution

section

noncomputable section

universe u v

namespace OmegaSpectrumSanity

open CategoryTheory OnePoint Topology

theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

/-- A map between spaces with at most one point, the source nonempty, is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquiv_of_allEq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (hA : ∀ a b : A, a = b) (hB : ∀ a b : B, a = b) (f : C(A, B)) (a : A) :
    f.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_inverse f (ContinuousMap.const _ a) (fun _ => hA _ _) fun _ => hB _ _

/-- A map to a space with at most one point from a space with two points in different path
components is not a weak homotopy equivalence (not injective on `π₀`). -/
theorem not_isWeakHomotopyEquiv_of_allEq {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (hB : ∀ a b : B, a = b) (a b : A) (φ : C(A, Bool))
    (ha : φ a = true) (hb : φ b = false) : ¬ f.IsWeakHomotopyEquiv := fun h => by
  have hq : ZerothHomotopy.mk a = ZerothHomotopy.mk b :=
    h.1.1 (congrArg ZerothHomotopy.mk (hB (f a) (f b)))
  obtain ⟨γ⟩ := Quotient.exact hq
  have := PreconnectedSpace.constant inferInstance (f := fun t : unitInterval => φ (γ t))
    (φ.continuous.comp γ.continuous) (x := 0) (y := 1)
  exact Bool.noConfusion (ha.symm.trans ((congrArg φ γ.source.symm).trans
    (this.trans ((congrArg φ γ.target).trans hb))))

/-- The level spaces `BoolAt S n`: `Bool` for `n ∈ S`, the point `{false}` otherwise. -/
abbrev BoolAt (S : Set ℕ) (n : ℕ) : Type := {b : Bool // n ∈ S ∨ b = false}

theorem boolAt_eq {S : Set ℕ} {n : ℕ} (hn : n ∉ S) (a b : BoolAt S n) : a = b :=
  Subtype.ext ((a.2.resolve_left hn).trans (b.2.resolve_left hn).symm)

/-- The based maps `S¹ → BoolAt S n` into a level that is a point are all equal. -/
theorem sphereLoop_eq {S : Set ℕ} {n : ℕ} (hn : n ∉ S) {y : BoolAt S n}
    (c d : SphereLoopSpace 1 y) : c = d :=
  Subtype.ext (ContinuousMap.ext fun _ => boolAt_eq hn _ _)

theorem iterStructureMap_const {X : ℕ → Type} (base : ∀ n, X n) (n m : ℕ) (x : X n)
    (p q : sphere (m + 1)) :
    SymmetricSpectrum.iterStructureMap base (fun k _ _ => base (k + 1)) n (m + 1) x p =
      SymmetricSpectrum.iterStructureMap base (fun k _ _ => base (k + 1)) n (m + 1) x q := by
  induction p using OnePoint.rec <;> induction q using OnePoint.rec <;> rfl

/-- The symmetric spectrum of spaces with levels `BoolAt S n` (discrete), trivial `Σn`-actions
and constant structure maps. -/
def boolAtSym (S : Set ℕ) : SymmetricSpectrum.{0} where
  X := BoolAt S
  cg _ := uCompactlyGeneratedSpace_of_isClosed fun s _ => isClosed_discrete s
  wh _ _ _ := isClosed_discrete _
  base _ := ⟨false, Or.inr rfl⟩
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := ⟨false, Or.inr rfl⟩
  kcont_σ _ := continuous_const.continuousGeneratedBy
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant n m γ τ x p := by
    cases m with
    | zero => induction p using OnePoint.rec <;> rfl
    | succ m => exact iterStructureMap_const _ n m x _ _

/-- Degenerate case: the symmetric spectrum with every level a point is an Ω-spectrum.
Catalogue: ht-def-spectrum-15. -/
theorem isOmegaSpectrum_boolAtSym_empty : (boolAtSym ∅).IsOmegaSpectrum := fun n =>
  isWeakHomotopyEquiv_of_allEq
    (boolAt_eq (by simp only [Set.mem_empty_iff_false, not_false_eq_true]))
    (sphereLoop_eq (n := n + 1) (by simp only [Set.mem_empty_iff_false, not_false_eq_true])) _
    ⟨false, Or.inr rfl⟩

/-- Non-instance: with `X₀ = S⁰` and a point above, `σ̃₀ : S⁰ → Ω∗` is not a weak equivalence,
so `boolAtSym {0}` is not an Ω-spectrum. Catches the condition dropped at `n = 0` (positive
Ω-spectrum in place of Ω-spectrum) and a condition on `π_{≥1}` only or on surjectivity only.
Catalogue: ht-def-spectrum-15. -/
theorem not_isOmegaSpectrum_boolAtSym_zero : ¬ (boolAtSym {0}).IsOmegaSpectrum := fun h =>
  not_isWeakHomotopyEquiv_of_allEq _
    (sphereLoop_eq (n := 1) (by simp only [Set.mem_singleton_iff, one_ne_zero, not_false_eq_true]))
    (⟨true, Or.inl (Set.mem_singleton 0)⟩ : BoolAt {0} 0) ⟨false, Or.inr rfl⟩
    ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl (h 0)

/-- The levels `S⁰ = Bool` (discrete) at `0`, `S¹` at `1`, a point above. -/
def CircleLevel : ℕ → Type
  | 0 => Bool
  | 1 => sphere 1
  | _ + 2 => PUnit

instance instTopologicalSpaceCircleLevel : ∀ n, TopologicalSpace (CircleLevel n)
  | 0 => inferInstanceAs (TopologicalSpace Bool)
  | 1 => inferInstanceAs (TopologicalSpace (sphere 1))
  | _ + 2 => inferInstanceAs (TopologicalSpace PUnit)

theorem t2Space_circleLevel : ∀ n, T2Space (CircleLevel n)
  | 0 => inferInstanceAs (T2Space Bool)
  | 1 => inferInstanceAs (T2Space (sphere 1))
  | _ + 2 => inferInstanceAs (T2Space PUnit)

theorem compactlyGeneratedSpace_circleLevel : ∀ n, CompactlyGeneratedSpace (CircleLevel n)
  | 0 => inferInstanceAs (CompactlyGeneratedSpace Bool)
  | 1 => inferInstanceAs (CompactlyGeneratedSpace (sphere 1))
  | _ + 2 => inferInstanceAs (CompactlyGeneratedSpace PUnit)

theorem circleLevel_eq : ∀ {k : ℕ}, 2 ≤ k → ∀ a b : CircleLevel k, a = b
  | _ + 2, _, _, _ => rfl

/-- The basepoints: `false ∈ S⁰`, `∞ ∈ S¹`. -/
def circleBase : ∀ n, CircleLevel n
  | 0 => false
  | 1 => (∞ : sphere 1)
  | _ + 2 => PUnit.unit

/-- `σ₀(true, v) = v`, `σ₀(false, v) = ∞`; the higher structure maps are constant. -/
def circleσ : ∀ n, CircleLevel n → sphere 1 → CircleLevel (n + 1)
  | 0, x, v => cond (show Bool from x) v ∞
  | _ + 1, _, _ => PUnit.unit

/-- The symmetric spectrum of spaces `X₀ = S⁰`, `X₁ = S¹`, `Xₙ = ∗` for `n ≥ 2`, trivial
actions, `σ₀(true, v) = v` and `σ₀(false, v) = ∞`: `σ̃₀(true)` is the identity loop of `S¹`. -/
def circleSym : SymmetricSpectrum.{0} where
  X := CircleLevel
  cg := compactlyGeneratedSpace_circleLevel
  wh n _ f := have := t2Space_circleLevel n; (isCompact_range f.continuous).isClosed
  base := circleBase
  act _ := 1
  act_base _ _ := rfl
  σ := circleσ
  kcont_σ
    | 0 =>
      have : DiscreteTopology (CircleLevel 0) := inferInstanceAs (DiscreteTopology Bool)
      Continuous.continuousGeneratedBy (continuous_prod_of_discrete_left.2 fun
        | true => continuous_id
        | false => continuous_const)
    | _ + 1 => continuous_const.continuousGeneratedBy
  σ_base
    | 0, _ => rfl
    | _ + 1, _ => rfl
  σ_infty
    | 0, false => rfl
    | 0, true => rfl
    | _ + 1, _ => rfl
  equivariant n m γ τ x p := by
    show SymmetricSpectrum.iterStructureMap circleBase circleσ n m x (sphereAct m τ p) =
      SymmetricSpectrum.iterStructureMap circleBase circleσ n m x p
    match m, τ with
    | 0, τ => rw [Subsingleton.elim τ 1, map_one]; rfl
    | 1, τ => rw [Subsingleton.elim τ 1, map_one]; rfl
    | m + 2, _ => exact circleLevel_eq (by omega) _ _

/-- Pins the value of `σ̃₀` on a spectrum with a non-constant based loop: in `circleSym`,
`σ̃₀(true) = (v ↦ v)` and `σ̃₀(false) = (v ↦ ∞)` differ at `v = 0`. Catches the adjoint replaced
by the constant loop (`x ↦ (v ↦ ∗)`), and any adjoint not determined by `σₙ(x, −)`.
Catalogue: ht-def-spectrum-15. -/
theorem adjointStructureMap_circleSym_ne :
    circleSym.adjointStructureMap 0 (show circleSym.X 0 from true) ≠
      circleSym.adjointStructureMap 0 (show circleSym.X 0 from false) := fun h =>
  coe_ne_infty (0 : Fin 1 → ℝ) (congrArg
    (fun c : SphereLoopSpace 1 (circleSym.base 1) => c.1 ((0 : Fin 1 → ℝ) : sphere 1)) h)

/-- Test, first half: an Ω-spectrum is a positive Ω-spectrum. Catches a positivity condition
stronger than weak equivalence at the positive levels.
Catalogue: ht-def-positive-spectrum-2. -/
theorem isPositiveOmegaSpectrum_of_isOmegaSpectrum (X : SymmetricSpectrum.{u})
    (h : X.IsOmegaSpectrum) : X.IsPositiveOmegaSpectrum := fun n _ => h n

/-- Test, second half: `boolAtSym {0}` (`X₀ = S⁰`, a point above) is a positive Ω-spectrum,
though not an Ω-spectrum (`not_isOmegaSpectrum_boolAtSym_zero`): nothing is asked of `σ̃₀`.
Catches the condition imposed at `n = 0` as well.
Catalogue: ht-def-positive-spectrum-2. -/
theorem isPositiveOmegaSpectrum_boolAtSym_zero : (boolAtSym {0}).IsPositiveOmegaSpectrum :=
  fun n hn => isWeakHomotopyEquiv_of_allEq
    (boolAt_eq (by simp only [Set.mem_singleton_iff]; omega))
    (sphereLoop_eq (n := n + 1) (by simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true])) _ ⟨false, Or.inr rfl⟩

/-- Non-instance: with `X₁ = S⁰` and points elsewhere, `σ̃₁ : S⁰ → Ω∗` is not a weak equivalence,
so `boolAtSym {1}` is not a positive Ω-spectrum. Catches positivity shifted to `n ≥ 2`.
Catalogue: ht-def-positive-spectrum-2. -/
theorem not_isPositiveOmegaSpectrum_boolAtSym_one :
    ¬ (boolAtSym {1}).IsPositiveOmegaSpectrum := fun h =>
  not_isWeakHomotopyEquiv_of_allEq _ (sphereLoop_eq (n := 2)
      (by simp only [Set.mem_singleton_iff, OfNat.ofNat_ne_one, not_false_eq_true]))
    (⟨true, Or.inl (Set.mem_singleton 1)⟩ : BoolAt {1} 1) ⟨false, Or.inr rfl⟩
    ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl (h 1 one_pos)

/-- Degenerate case: if every level of `Y` realizes to a point, `Y` is an Ω-spectrum.
Catalogue: ht-def-spectrum-16. -/
theorem isRealizationOmegaSpectrum_of_allEq (Y : SSet.SymmetricSpectrum.{u})
    (hY : ∀ n (a b : SSet.toTop.obj (Y.X n)), a = b) : Y.IsRealizationOmegaSpectrum := fun R n =>
  have h : ∀ k (a b : R.spectrum.X k), a = b := fun k _ _ =>
    (R.levelHomeo k).symm.injective (hY k _ _)
  isWeakHomotopyEquiv_of_allEq (h n) (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ =>
    h (n + 1) _ _)) _ (R.spectrum.base n)

/-- Non-instance and positive instance: if `|Y₀|` has two points separated by a map to `Bool` and
every `|Yₙ|`, `n > 0`, is a point, then `Y` is a positive Ω-spectrum and (given a realization) not
an Ω-spectrum. Catches the two conditions swapped or either one's level range shifted.
Catalogue: ht-def-spectrum-16. -/
theorem isRealizationPositive_not_isRealizationOmega (Y : SSet.SymmetricSpectrum.{u})
    (hY : ∀ n, 0 < n → ∀ a b : SSet.toTop.obj (Y.X n), a = b) (R : Y.Realization)
    (a b : SSet.toTop.obj (Y.X 0)) (φ : C(SSet.toTop.obj (Y.X 0), Bool)) (ha : φ a = true)
    (hb : φ b = false) :
    Y.IsRealizationPositiveOmegaSpectrum ∧ ¬ Y.IsRealizationOmegaSpectrum := by
  have h : ∀ (R : Y.Realization) k, 0 < k → ∀ c d : R.spectrum.X k, c = d := fun R k hk _ _ =>
    (R.levelHomeo k).symm.injective (hY k hk _ _)
  refine ⟨fun R' n hn => isWeakHomotopyEquiv_of_allEq (h R' n hn)
      (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => h R' (n + 1) n.succ_pos _ _)) _
      (R'.spectrum.base n), fun hΩ => not_isWeakHomotopyEquiv_of_allEq _
      (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => h R 1 one_pos _ _))
      (R.levelHomeo 0 a) (R.levelHomeo 0 b) (φ.comp ⟨_, (R.levelHomeo 0).symm.continuous⟩)
      (by simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.symm_apply_apply] using ha)
      (by simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.symm_apply_apply] using hb) (hΩ R 0)⟩

section TwoPoint

open Limits

/-- The simplicial point `Δ[0]`. -/
abbrev Δ₀ : SSet.{0} := SSet.stdSimplex.obj (SimplexCategory.mk 0)

/-- The levels `Y₀ = Δ[0] ⨿ Δ[0]` (indexed by `Bool`), `Yₙ = Δ[0]` for `n > 0`. -/
def twoPointLevel : ℕ → SSet.{0}
  | 0 => ∐ fun _ : Bool => Δ₀
  | _ + 1 => Δ₀

theorem stdSimplex₀_eq {k : SimplexCategoryᵒᵖ} (a b : Δ₀.obj k) : a = b :=
  SSet.stdSimplex.objEquiv.injective (by ext; simp only [Fin.val_eq_zero])

/-- `Y₀ = Δ[0] ⨿ Δ[0]` based at the `false` copy, `Yₙ = Δ[0]` above, trivial actions, constant
structure maps. -/
def twoPointSSet : SSet.SymmetricSpectrum.{0} where
  X := twoPointLevel
  base
    | 0 => SSet.stdSimplex.isTerminalObj₀.from _ ≫ Sigma.ι (fun _ : Bool => Δ₀) false
    | _ + 1 => SSet.stdSimplex.isTerminalObj₀.from _
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := SSet.stdSimplex.isTerminalObj₀.from _
  σ_base _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  σ_boundary _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => exact stdSimplex₀_eq _ _

/-- `|Δ[0] ⨿ Δ[0]| ≅ ∐ |Δ[0]| ≅ Σ (_ : Bool), |Δ[0]|` (`|−|` preserves coproducts). -/
def realizeLevelZeroIso : SSet.toTop.obj (twoPointLevel 0) ≅
    TopCat.of (Σ _ : Bool, SSet.toTop.obj Δ₀) :=
  PreservesCoproduct.iso SSet.toTop (fun _ : Bool => Δ₀) ≪≫
    TopCat.sigmaIsoSigma.{0, 0} fun _ : Bool => SSet.toTop.obj Δ₀

/-- `Σ (_ : Bool), |Δ[0]| ≃ₜ BoolAt {0} 0` (both discrete). -/
def sigmaHomeo : (Σ _ : Bool, SSet.toTop.obj Δ₀) ≃ₜ BoolAt {0} 0 :=
  Equiv.toHomeomorphOfDiscrete
    { toFun := fun p => ⟨p.1, Or.inl (Set.mem_singleton 0)⟩
      invFun := fun b => ⟨b.1, default⟩
      left_inv := fun _ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      right_inv := fun _ => rfl }

/-- The level homeomorphisms `|Yₙ| ≃ₜ (boolAtSym {0})ₙ`. -/
def twoPointLevelHomeo : ∀ n, SSet.toTop.obj (twoPointSSet.X n) ≃ₜ (boolAtSym {0}).X n
  | 0 => (TopCat.homeoOfIso realizeLevelZeroIso).trans sigmaHomeo
  | n + 1 =>
    { toFun := fun _ => ⟨false, Or.inr rfl⟩
      invFun := fun _ => (default : SSet.toTop.obj Δ₀)
      left_inv := fun _ => Subsingleton.elim (α := SSet.toTop.obj Δ₀) _ _
      right_inv := fun _ => boolAt_eq (by simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true]) _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- `|ι_false| : |Δ[0]| → |Y₀|` followed by the level homeomorphism is the basepoint. -/
theorem twoPointLevelHomeo_map_ι (x : SSet.toTop.obj Δ₀) :
    twoPointLevelHomeo 0 (SSet.toTop.map (Sigma.ι (fun _ : Bool => Δ₀) false) x) =
      ⟨false, Or.inr rfl⟩ := by
  have h : SSet.toTop.map (Sigma.ι (fun _ : Bool => Δ₀) false) ≫
      (PreservesCoproduct.iso SSet.toTop (fun _ : Bool => Δ₀)).hom =
        Sigma.ι (fun _ : Bool => SSet.toTop.obj Δ₀) false := by
    rw [← ι_comp_sigmaComparison, ← PreservesCoproduct.inv_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  show sigmaHomeo ((TopCat.sigmaIsoSigma.{0, 0} fun _ : Bool => SSet.toTop.obj Δ₀).hom
    ((PreservesCoproduct.iso SSet.toTop (fun _ : Bool => Δ₀)).hom
      (SSet.toTop.map (Sigma.ι (fun _ : Bool => Δ₀) false) x))) = _
  rw [← ConcreteCategory.comp_apply (SSet.toTop.map _), h, TopCat.sigmaIsoSigma_hom_ι_apply]
  rfl

/-- A geometric realization of `twoPointSSet`: the spectrum `boolAtSym {0}`, with the level
homeomorphisms `twoPointLevelHomeo`; the unit is forced by `unit_app`. -/
def twoPointRealization : twoPointSSet.Realization where
  spectrum := boolAtSym {0}
  levelHomeo := twoPointLevelHomeo
  unit :=
    { app n := sSetTopAdj.unit.app (twoPointSSet.X n) ≫ TopCat.toSSet.map
        (TopCat.ofHom (twoPointLevelHomeo n : C(SSet.toTop.obj (twoPointSSet.X n), _)))
      base n := by
        cases n with
        | zero =>
          ext k u
          apply (TopCat.toSSetObjEquiv _ k).injective
          ext p
          have hn := congrArg (fun φ => φ.app k (SSet.stdSimplex.isTerminalObj₀.from _ |>.app k u))
            (sSetTopAdj.unit.naturality (Sigma.ι (fun _ : Bool => Δ₀) false))
          exact (congrArg (fun z => twoPointLevelHomeo 0 (TopCat.toSSetObjEquiv _ k z p)) hn).trans
            (twoPointLevelHomeo_map_ι _)
        | succ n =>
          ext k u
          apply (TopCat.toSSetObjEquiv _ k).injective
          ext p
          exact boolAt_eq (by simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, not_false_eq_true]) _ _
      act n γ := by
        ext k u
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext p
        rfl
      σ n := by
        ext k u
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext p
        exact boolAt_eq (by simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, not_false_eq_true]) _ _ }
  unit_app _ := rfl

/-- Non-instance, unconditional: `twoPointSSet` (`|Y₀|` two points, `|Yₙ|` a point above) has a
realization (`twoPointRealization`), so `isRealizationPositive_not_isRealizationOmega` applies:
it is a positive Ω-spectrum and not an Ω-spectrum. The predicates are not vacuous: an empty
`Realization` type would make `IsRealizationOmegaSpectrum` hold of every `Y`.
Catalogue: ht-def-spectrum-16. -/
theorem twoPointSSet_isRealizationPositive_not_isRealizationOmega :
    twoPointSSet.IsRealizationPositiveOmegaSpectrum ∧
      ¬ twoPointSSet.IsRealizationOmegaSpectrum :=
  isRealizationPositive_not_isRealizationOmega twoPointSSet
    (fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
      exact fun a b => Subsingleton.elim (α := SSet.toTop.obj Δ₀) a b)
    twoPointRealization ((twoPointLevelHomeo 0).symm ⟨true, Or.inl (Set.mem_singleton 0)⟩)
    ((twoPointLevelHomeo 0).symm ⟨false, Or.inr rfl⟩)
    ⟨fun a => (twoPointLevelHomeo 0 a).1,
      continuous_subtype_val.comp (twoPointLevelHomeo 0).continuous⟩
    (congrArg Subtype.val ((twoPointLevelHomeo 0).apply_symm_apply _))
    (congrArg Subtype.val ((twoPointLevelHomeo 0).apply_symm_apply _))

end TwoPoint

section DSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The trivial `D`-spectrum: every level a point. -/
def trivialSpectrum (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    MatrixGroupSpectrum.{0} ℝ G where
  X _ := PUnit
  base _ := PUnit.unit
  act _ _ x := x
  σ _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

/-- The level spaces: `Bool` at level `0`, the point `{false}` above. -/
abbrev LevelZero (n : ℕ) : Type := {b : Bool // n = 0 ∨ b = false}

open scoped Classical in
/-- `X₀ = Bool` based at `false`, `Xₙ = ∗` for `n > 0`, trivial actions; the only nonconstant
structure map is `σ : X₀ ∧ S⁰ → X₀`, `x ∧ v ↦ x` (`v ≠ ∞`). -/
def levelZeroSpectrum (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    MatrixGroupSpectrum.{0} ℝ G where
  X := LevelZero
  base _ := ⟨false, Or.inr rfl⟩
  act _ _ x := x
  σ _ _ k _ x v := ⟨x.1 && decide (k = 0) && decide (v ≠ ∞), by
    by_cases hk : k = 0 <;> simp only [hk, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_and, ne_eq, decide_not, Bool.and_eq_false_imp,
      Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq, true_or, or_true]⟩
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hk : k = 0
    · obtain rfl : m = 0 := by omega
      exact continuous_of_discreteTopology
    · convert continuous_const (y := (⟨false, Or.inr rfl⟩ : LevelZero k)) using 1
      funext p
      exact Subtype.ext (by simp only [hk, decide_false, Bool.and_false, ne_eq, decide_not,
        Bool.false_and])
  σ_base _ _ _ _ _ := Subtype.ext (by simp only [Bool.false_and, ne_eq, decide_not])
  σ_infty _ _ _ _ _ := Subtype.ext (by simp only [ne_eq, not_true_eq_false, decide_false,
    Bool.and_false])
  σ_zero n x := Subtype.ext (by
    rcases x with ⟨b, rfl | rfl⟩ <;> simp only [decide_true, Bool.and_true, Bool.false_and,
      Matrix.zero_empty, ne_eq, coe_ne_infty, not_false_eq_true])
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (by
    by_cases hl : l = 0
    · have hk : k = 0 := by omega
      simp only [hk, hl, decide_true, Bool.and_true, ne_eq, coe_ne_infty, not_false_eq_true]
    · simp only [hl, ne_eq, coe_ne_infty, not_false_eq_true, decide_true, decide_false,
        Bool.and_true, Bool.and_false])
  σ_equivariant _ _ _ _ _ _ _ _ x v := Subtype.ext (by
    induction v using OnePoint.rec <;> simp only [map_infty, map_some, ne_eq, not_true_eq_false,
      coe_ne_infty, not_false_eq_true, decide_true, decide_false, Bool.and_true, Bool.and_false])

end DSpectrum

section LSpectrum

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, v} U}

/-- Characterisation (the source's gloss): a weak equivalence of `𝕃`-spectra induces bijections
`πₙ M → πₙ N` on the homotopy groups of the underlying spectra, for every `n ∈ ℤ`, computed at
every level `V`. Catches the condition placed on `𝕃f` (the free `𝕃`-spectrum map) instead of `f`.
Catalogue: ht-def-weak-equivalence-2. -/
theorem lSpectrum_bijective_homotopyGroupMap {M N : LSpectrum 𝕃} {f : M ⟶ N}
    (hf : LSpectrum.IsWeakEquivalence f) (n : ℤ) (V : (IndexingSet.univ : IndexingSet U))
    (h : 0 ≤ n + Module.finrank ℝ V.1) :
    Function.Bijective (Spectrum.homotopyGroupMap f.f n V h) := by
  have key : ∀ y (hxy : f.f.hom.map V (M.A.obj.base V) = y), Function.Bijective
      (Prespectrum.Hom.mapHomotopyGroup f.f.hom V (Fin (n + Module.finrank ℝ V.1).toNat) _ y
        hxy) := by
    rintro y rfl
    exact hf V _ _
  exact key _ _

/-- Agreement: the identity of an `𝕃`-spectrum is a weak equivalence. Catches a condition that
identities fail (e.g. on a map other than the underlying one).
Catalogue: ht-def-weak-equivalence-2. -/
theorem lSpectrum_isWeakEquivalence_id (M : LSpectrum 𝕃) :
    LSpectrum.IsWeakEquivalence (𝟙 M) := fun V k x => by
  have h : ∀ a, Prespectrum.Hom.mapHomotopyGroup (𝟙 M : M ⟶ M).f.hom V (Fin k) x _ rfl a = a :=
    fun a => Quotient.inductionOn a fun _ => rfl
  exact ⟨fun a b hab => (h a).symm.trans (hab.trans (h b)), fun b => ⟨b, h b⟩⟩

/-- Agreement: this module's predicate and `LSpectrum.weakEquivalences` (`LSpectrum.BarResolution`,
the same EKMM notion, catalogued as `ht-con-stable-homotopy-category`) coincide by definition.
Catalogue: ht-def-weak-equivalence-2. -/
theorem lSpectrum_weakEquivalences_iff {M N : LSpectrum 𝕃} (f : M ⟶ N) :
    LSpectrum.weakEquivalences 𝕃 f ↔ LSpectrum.IsWeakEquivalence f :=
  Iff.rfl

end LSpectrum

section WSpace

open PointedTop

/-- The inclusion `W → T` as a W-space. -/
def inclusion : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := ObjectProperty.ι _
  continuous_map _ _ _ _ _ _ _ hf := hf
  map_const _ _ := rfl

/-- The constant W-space at the point. -/
def ptFunctor : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := (Functor.const _).obj ⟨PUnit, PUnit.unit⟩
  continuous_map _ _ _ _ _ _ _ _ :=
    continuous_of_const fun _ _ => Subsingleton.elim (α := PUnit) _ _
  map_const _ _ := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)

/-- Instance: the inclusion `W → T` is a homotopy functor. Catches a definition in which the
hypothesis that `f` is a weak equivalence is dropped (the inclusion does not send every map of
`W` to a weak equivalence).
Catalogue: ht-def-homotopy-functor-2. -/
theorem isHomotopyFunctor_inclusion : inclusion.IsHomotopyFunctor := fun _ _ _ hf => hf

/-- Degenerate case: the point W-space is a homotopy functor. Catches the implication reversed
(for the point W-space, `X(S⁰ → ∗)` is a weak equivalence, while `S⁰ → ∗` is not).
Catalogue: ht-def-homotopy-functor-2. -/
theorem isHomotopyFunctor_ptFunctor : ptFunctor.IsHomotopyFunctor := fun _ _ _ _ =>
  isWeakHomotopyEquiv_of_allEq (fun _ _ => rfl) (fun _ _ => rfl) _ PUnit.unit

end WSpace

end OmegaSpectrumSanity

end
end
