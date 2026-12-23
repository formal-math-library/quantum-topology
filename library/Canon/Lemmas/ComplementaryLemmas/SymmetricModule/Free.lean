import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.InducedTopology
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Free modules over a symmetric ring spectrum

The free right module `F_n Sᵐ ∧ R` over a symmetric ring spectrum of spaces has a based map
`Sᵐ → (F_n Sᵐ ∧ R)_n`, and every based map `Sᵐ → M_n` to a right module comes from exactly one
homomorphism `F_n Sᵐ ∧ R → M`. A based map on `Sᵐ` is given as a loop on the cube of dimension `m`.
The points of the free module are the words in the generators, the permutations and the action of
`R`, two words being equal when they have the same value in every module with such a loop; a map
from a compact Hausdorff space is continuous when its values are.

## Main results

* `ComplementaryLemmas.SymmetricModule.freeModule`: the free module.
* `ComplementaryLemmas.SymmetricModule.freeLoop`: its generator.
* `ComplementaryLemmas.SymmetricModule.freeHom`: the homomorphism that a loop in a module gives.
* `ComplementaryLemmas.SymmetricModule.existsUnique_freeHom`: the universal property.
-/

open CategoryTheory OnePoint Topology SymmetricRingSpectrum SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

variable (R : SymmetricRingSpectrum.{u}) (n m : ℕ)

/-- The words at a level: basepoints, generators, permuted words and products with elements of the
ring. -/
inductive FreeWord : ℕ → Type u
  /-- The basepoint. -/
  | base (q : ℕ) : FreeWord q
  /-- A point of the sphere `Sᵐ = Iᵐ/∂Iᵐ`. -/
  | gen (t : Fin m → unitInterval) : FreeWord n
  /-- A permuted word. -/
  | act {q : ℕ} (γ : Equiv.Perm (Fin q)) (w : FreeWord q) : FreeWord q
  /-- The product of a word and an element of the ring. -/
  | mul (q a k : ℕ) (h : q + a = k) (w : FreeWord q) (r : R.R a) : FreeWord k

variable {R n m}

/-- The value of a word in a module with a loop `Sᵐ → M_n`. -/
def FreeWord.eval {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) :
    ∀ {q : ℕ}, FreeWord R n m q → M.M q
  | _, .base q => M.base q
  | _, .gen t => p t
  | _, .act γ w => M.act _ γ (w.eval p)
  | _, .mul q a k h w r => M.α q a k h (w.eval p) r

variable (R n m)

/-- Two words are equal when they have the same value in every module with a loop. -/
def freeWordSetoid (q : ℕ) : Setoid (FreeWord R n m q) where
  r v w := ∀ (M : R.RightModule) (p : GenLoop (Fin m) (M.M n) (M.base n)), v.eval p = w.eval p
  iseqv := ⟨fun _ _ _ => rfl, fun h M p => (h M p).symm, fun h h' M p => (h M p).trans (h' M p)⟩

/-- The points of the free module at a level. -/
def FreeLevel (q : ℕ) : Type u := Quotient (freeWordSetoid R n m q)

variable {R n m}

/-- The point of a word. -/
def FreeWord.point {q : ℕ} (w : FreeWord R n m q) : FreeLevel R n m q := Quotient.mk _ w

namespace FreeLevel

/-- The value of a point of the free module in a module with a loop. -/
def eval {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) {q : ℕ} :
    FreeLevel R n m q → M.M q :=
  Quotient.lift (FreeWord.eval p) fun _ _ h => h M p

/-- Points of the free module are equal when all their values are. -/
theorem ext {q : ℕ} {x y : FreeLevel R n m q}
    (h : ∀ (M : R.RightModule) (p : GenLoop (Fin m) (M.M n) (M.base n)), x.eval p = y.eval p) :
    x = y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact Quotient.sound h

/-- The k-topology induced by the values. -/
instance (q : ℕ) : TopologicalSpace (FreeLevel R n m q) :=
  kInduced fun p : Σ M : R.RightModule, GenLoop (Fin m) (M.M n) (M.base n) => eval p.2

/-- A map from a compact Hausdorff space to a level is continuous when its values are. -/
theorem continuous_iff {q : ℕ} {K : CompHaus.{u}} {f : K → FreeLevel R n m q} : Continuous f ↔
    ∀ (M : R.RightModule) (p : GenLoop (Fin m) (M.M n) (M.base n)),
      Continuous fun k => (f k).eval p :=
  (continuous_kInduced_iff _).trans ⟨fun h M p => h ⟨M, p⟩, fun h p => h p.1 p.2⟩

/-- The value in a module is continuous. -/
theorem continuous_eval {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) (q : ℕ) :
    Continuous (eval p (q := q)) :=
  continuous_kInduced (fun p : Σ M : R.RightModule, GenLoop (Fin m) (M.M n) (M.base n) => eval p.2)
    ⟨M, p⟩

instance (q : ℕ) : CompactlyGeneratedSpace (FreeLevel R n m q) :=
  compactlyGeneratedSpace_kInduced _

/-- A permuted point. -/
def act {q : ℕ} (γ : Equiv.Perm (Fin q)) : FreeLevel R n m q → FreeLevel R n m q :=
  Quotient.lift (fun w => (w.act γ).point) fun _ _ h =>
    Quotient.sound fun M p => congrArg (M.act q γ) (h M p)

/-- The product of a point and an element of the ring. -/
def mul (q a k : ℕ) (h : q + a = k) (x : FreeLevel R n m q) (r : R.R a) : FreeLevel R n m k :=
  Quotient.lift (fun w => (FreeWord.mul q a k h w r).point)
    (fun _ _ (e : (freeWordSetoid R n m q).r _ _) =>
      Quotient.sound fun M p => congrArg (M.α q a k h · r) (e M p)) x

/-- The value of a permuted point. -/
theorem eval_act {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) {q : ℕ}
    (γ : Equiv.Perm (Fin q)) (x : FreeLevel R n m q) :
    (x.act γ).eval p = M.act q γ (x.eval p) := by
  induction x using Quotient.ind
  rfl

/-- The value of a product. -/
theorem eval_mul {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) (q a k : ℕ)
    (h : q + a = k) (x : FreeLevel R n m q) (r : R.R a) :
    (mul q a k h x r).eval p = M.α q a k h (x.eval p) r := by
  induction x using Quotient.ind
  rfl

/-- The permutations act by continuous maps. -/
theorem continuous_act {q : ℕ} (γ : Equiv.Perm (Fin q)) :
    Continuous (act γ : FreeLevel R n m q → FreeLevel R n m q) :=
  continuous_from_uCompactlyGeneratedSpace _ fun K f => continuous_iff.2 fun M p => by
    simp only [Function.comp_apply, eval_act]
    exact (M.act q γ).continuous.comp ((continuous_eval p q).comp f.continuous)

end FreeLevel

variable (R n m)

/-- **The free right module** `F_n Sᵐ ∧ R` over a symmetric ring spectrum of spaces. -/
def freeModule : R.RightModule where
  M := FreeLevel R n m
  cg _ := inferInstance
  wh q K f := by
    have (p : Σ M : R.RightModule, GenLoop (Fin m) (M.M n) (M.base n)) :
        WeakHausdorffSpace.{u} (p.1.M q) := ⟨p.1.wh q⟩
    exact isClosed_range_kInduced (fun _ _ h => FreeLevel.ext fun M p => h ⟨M, p⟩) f.continuous
  base q := (FreeWord.base q).point
  act q :=
    { toFun γ :=
        { toFun := FreeLevel.act γ
          invFun := FreeLevel.act γ⁻¹
          left_inv x := FreeLevel.ext fun M p => by
            rw [FreeLevel.eval_act, FreeLevel.eval_act, map_inv]
            exact (M.act q γ).symm_apply_apply _
          right_inv x := FreeLevel.ext fun M p => by
            rw [FreeLevel.eval_act, FreeLevel.eval_act, map_inv]
            exact (M.act q γ).apply_symm_apply _
          continuous_toFun := FreeLevel.continuous_act γ
          continuous_invFun := FreeLevel.continuous_act γ⁻¹ }
      map_one' := Homeomorph.ext fun x => FreeLevel.ext fun M p => by
        refine (FreeLevel.eval_act p 1 x).trans ?_
        rw [map_one]
        rfl
      map_mul' γ τ := Homeomorph.ext fun x => FreeLevel.ext fun M p => by
        refine (FreeLevel.eval_act p (γ * τ) x).trans ?_
        rw [map_mul]
        exact ((FreeLevel.eval_act p γ _).trans
          (congrArg (M.act q γ) (FreeLevel.eval_act p τ x))).symm }
  act_base q γ := FreeLevel.ext fun M _ => M.act_base q γ
  α := FreeLevel.mul
  kcont_α q a k h K f := FreeLevel.continuous_iff.2 fun M p => by
    simp only [Function.comp_apply, FreeLevel.eval_mul]
    exact M.kcont_α q a k h ⟨fun l => ((f l).1.eval p, (f l).2),
      ((FreeLevel.continuous_eval p q).comp (continuous_fst.comp f.continuous)).prodMk
        (continuous_snd.comp f.continuous)⟩
  α_base_left q a k h r := FreeLevel.ext fun M _ => M.α_base_left q a k h r
  α_base_right q a k h x := FreeLevel.ext fun M p =>
    (FreeLevel.eval_mul p q a k h x _).trans (M.α_base_right q a k h _)
  α_equivariant q a k h γ τ x r := FreeLevel.ext fun M p => by
    refine (FreeLevel.eval_mul p q a k h _ _).trans (Eq.trans ?_
      (FreeLevel.eval_act p _ _).symm)
    rw [FreeLevel.eval_mul]
    exact (congrArg (M.α q a k h · _) (FreeLevel.eval_act p γ x)).trans
      (M.α_equivariant q a k h γ τ _ r)
  α_assoc q a b x r s := FreeLevel.ext fun M p => by
    rw [FreeLevel.eval_mul, FreeLevel.eval_mul, FreeLevel.eval_mul]
    exact M.α_assoc q a b _ r s
  α_unit q x := FreeLevel.ext fun M p => (FreeLevel.eval_mul p q 0 q rfl x _).trans (M.α_unit q _)

/-- **The generator** `Sᵐ → (F_n Sᵐ ∧ R)_n` of the free module. -/
def freeLoop : GenLoop (Fin m) ((freeModule R n m).M n) ((freeModule R n m).base n) :=
  ⟨⟨fun t => (FreeWord.gen t).point, by
    have h : Continuous fun t : CompHaus.of (ULift.{u} (Fin m → unitInterval)) =>
        ((FreeWord.gen t.down).point : FreeLevel R n m n) :=
      FreeLevel.continuous_iff.2 fun M p => p.1.continuous.comp continuous_uliftDown
    exact h.comp continuous_uliftUp⟩, fun t ht => FreeLevel.ext fun M p => p.2 t ht⟩

variable {R n m}

/-- **The homomorphism** `F_n Sᵐ ∧ R → M` that a based map `Sᵐ → M_n` gives. -/
def freeHom {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) : freeModule R n m ⟶ M :=
  ({ f := fun q => ⟨FreeLevel.eval p, FreeLevel.continuous_eval p q⟩
     f_base := fun _ => rfl
     f_act := fun _ => FreeLevel.eval_act p
     f_α := fun _ _ _ _ => FreeLevel.eval_mul p _ _ _ _ } : RightModule.Hom R (freeModule R n m) M)

/-- The homomorphism takes the generator to the given map. -/
theorem freeHom_freeLoop {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n))
    (t : Fin m → unitInterval) : (freeHom p).f n (freeLoop R n m t) = p t :=
  rfl

/-- Homomorphisms that agree on the generator are equal. -/
theorem freeModule_hom_ext {M : R.RightModule} {φ ψ : freeModule R n m ⟶ M}
    (h : ∀ t, φ.f n (freeLoop R n m t) = ψ.f n (freeLoop R n m t)) : φ = ψ := by
  refine RightModule.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.ind with | _ w
  induction w with
  | base q => exact (φ.f_base q).trans (ψ.f_base q).symm
  | gen t => exact h t
  | act γ w ih => exact (φ.f_act _ γ _).trans ((congrArg (M.act _ γ) ih).trans (ψ.f_act _ γ _).symm)
  | mul q a k e w r ih =>
    exact (φ.f_α q a k e w.point r).trans
      ((congrArg (M.α q a k e · r) ih).trans (ψ.f_α q a k e w.point r).symm)

/-- **The universal property** of the free module. -/
theorem existsUnique_freeHom {M : R.RightModule} (p : GenLoop (Fin m) (M.M n) (M.base n)) :
    ∃! φ : freeModule R n m ⟶ M, ∀ t, φ.f n (freeLoop R n m t) = p t :=
  ⟨freeHom p, freeHom_freeLoop p, fun _ h => freeModule_hom_ext fun t => h t⟩

end ComplementaryLemmas.SymmetricModule
