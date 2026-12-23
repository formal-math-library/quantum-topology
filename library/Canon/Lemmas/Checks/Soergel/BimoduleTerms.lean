/-
The terms of a complex of graded bimodules, as modules over the enveloping algebra.
-/
import Canon.Lemmas.Checks.Soergel.KoszulResolution
import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Soergel.Hochschild

/-!
# The terms of a complex of graded bimodules

A complex of graded bimodules over the polynomial ring `R` is recorded as one module with commuting
left and right multiplications by the variables.  These make it a module over `R ⊗ R`; the terms of
the complex are submodules, and the differential makes them a cochain complex of `R ⊗ R`-modules.

## Main definitions

* `Checks.Hochschild.term M b`: the term of homological degree `b`.
* `Checks.Hochschild.termComplex M`: the cochain complex of the terms.
-/

open CategoryTheory TensorProduct Soergel BimoduleComplex

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The multiplications by a polynomial from the left and by one from the right commute. -/
theorem commute_lact_ract (f g : MvPolynomial (Fin n) k) : Commute (lact M f) (ract M g) :=
  LinearMap.ext fun m => (comp_lact M M (ract M g) (fun i m => (comp_ract M M (M.xl i)
    (fun j m => M.xl_xr_comm_apply i j m) g m).symm) f m).symm

/-- The action of `R ⊗ R` on a complex of bimodules: `f ⊗ g` multiplies by `f` from the left and by
`g` from the right. -/
def action : Env k n →ₐ[k] Module.End k M.carrier :=
  Algebra.TensorProduct.lift (lact M) (ract M) (commute_lact_ract M)

/-- A complex of bimodules as a module over the enveloping algebra. -/
@[instance_reducible]
def envModule : Module (Env k n) M.carrier :=
  Module.compHom M.carrier (action M).toRingHom

attribute [local instance] envModule

/-- The element `f ⊗ g` acts as the multiplication by `f` from the left and by `g` from the
right. -/
theorem smul_tmul_apply (f g : MvPolynomial (Fin n) k) (m : M.carrier) :
    (f ⊗ₜ[k] g : Env k n) • m = lact M f (ract M g m) :=
  LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _ (commute_lact_ract M) f g) m

/-- The constants of the enveloping algebra act as scalars. -/
theorem algebraMap_smul_apply (c : k) (m : M.carrier) : algebraMap k (Env k n) c • m = c • m :=
  LinearMap.congr_fun ((action M).commutes c) m

variable {M}

/-- An operator of fixed degree maps a term to a term. -/
theorem mem_iSup_of_degree {g : Module.End k M.carrier} {b b' p : ℤ}
    (hg : ∀ a, ∀ m ∈ M.piece a b, g m ∈ M.piece (a + p) b') {m : M.carrier}
    (hm : m ∈ ⨆ a, M.piece a b) : g m ∈ ⨆ a, M.piece a b' :=
  (iSup_le fun a m hm => Submodule.mem_iSup_of_mem (a + p) (hg a m hm) :
    ⨆ a, M.piece a b ≤ (⨆ a, M.piece a b').comap g) hm

/-- The multiplication by a polynomial from the left keeps the homological degree. -/
theorem lact_mem_iSup {b : ℤ} (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ ⨆ a, M.piece a b) : lact M f m ∈ ⨆ a, M.piece a b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => exact lact_C M c m ▸ Submodule.smul_mem _ c hm
  | add p q hp hq => exact (map_add (lact M) p q) ▸ add_mem (hp hm) (hq hm)
  | mul_X p i hp =>
    rw [lact_mul_X]
    exact hp (mem_iSup_of_degree (fun a => M.xl_mem i a b) hm)

/-- The multiplication by a polynomial from the right keeps the homological degree. -/
theorem ract_mem_iSup {b : ℤ} (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ ⨆ a, M.piece a b) : ract M f m ∈ ⨆ a, M.piece a b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => exact ract_C M c m ▸ Submodule.smul_mem _ c hm
  | add p q hp hq => exact (map_add (ract M) p q) ▸ add_mem (hp hm) (hq hm)
  | mul_X p i hp =>
    rw [ract_mul_X]
    exact hp (mem_iSup_of_degree (fun a => M.xr_mem i a b) hm)

variable (M)

/-- The term of homological degree `b` as a submodule. -/
def termSubmodule (b : ℤ) : Submodule (Env k n) M.carrier where
  __ := ⨆ a, M.piece a b
  smul_mem' c m hm := by
    induction c using TensorProduct.induction_on with
    | zero => exact (zero_smul (Env k n) m).symm ▸ zero_mem (⨆ a, M.piece a b)
    | tmul f g => exact smul_tmul_apply M f g m ▸ lact_mem_iSup f (ract_mem_iSup g hm)
    | add c c' h h' => exact (add_smul c c' m).symm ▸ add_mem (S := Submodule k M.carrier) h h'

/-- The term of homological degree `b` of a complex of graded bimodules, as a module over the
enveloping algebra. -/
def term (b : ℤ) : ModuleCat.{0} (Env k n) :=
  ModuleCat.of (Env k n) (termSubmodule M b)

/-- The differential of a complex of bimodules is linear over the enveloping algebra. -/
theorem d_smul (c : Env k n) (m : M.carrier) : M.d (c • m) = c • M.d m := by
  induction c using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg M.d (zero_smul (Env k n) m)).trans (map_zero M.d)).trans
      (zero_smul (Env k n) (M.d m)).symm
  | tmul f g =>
    rw [smul_tmul_apply, smul_tmul_apply, comp_lact M M M.d M.d_xl_apply,
      comp_ract M M M.d M.d_xr_apply]
  | add c c' h h' => rw [add_smul, map_add, h, h', add_smul]

/-- The differential from one term to the next. -/
def termD (b : ℤ) : term M b ⟶ term M (b + 1) :=
  ModuleCat.ofHom
    { toFun m := ⟨M.d m.1, mem_iSup_of_degree (p := 0)
        (fun a m hm => by rw [add_zero]; exact M.d_mem a b m hm) m.2⟩
      map_add' m m' := Subtype.ext (map_add M.d m.1 m'.1)
      map_smul' c m := Subtype.ext (d_smul M c m.1) }

/-- The cochain complex of the terms of a complex of graded bimodules. -/
def termComplex : CochainComplex (ModuleCat.{0} (Env k n)) ℤ :=
  CochainComplex.of (term M) (termD M) fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (M.d_d_apply m.1))

/-- The differential of the complex of the terms is `termD` in each degree. -/
theorem termComplex_d (b : ℤ) : (termComplex M).d b (b + 1) = termD M b :=
  CochainComplex.of_d (term M) (termD M) b

/-- The element `X i ⊗ 1` acts as the left multiplication by the variable `i`. -/
theorem X_tmul_one_smul (i : Fin n) (m : M.carrier) :
    (MvPolynomial.X i ⊗ₜ 1 : Env k n) • m = M.xl i m := by
  have h := lact_X_mul M i 1 m
  rw [smul_tmul_apply, map_one, Module.End.one_apply]
  rwa [mul_one, map_one, Module.End.one_apply] at h

/-- The element `1 ⊗ X i` acts as the right multiplication by the variable `i`. -/
theorem one_tmul_X_smul (i : Fin n) (m : M.carrier) :
    (1 ⊗ₜ MvPolynomial.X i : Env k n) • m = M.xr i m := by
  have h := ract_mul_X M i 1 m
  rw [smul_tmul_apply, map_one, Module.End.one_apply]
  rwa [one_mul, map_one, Module.End.one_apply] at h

/-- On a term the commutator with the variable `i` is the difference `theta i` of its two
multiplications. -/
theorem coe_commutator {b : ℤ} (i : Fin n) (m : termSubmodule M b) :
    (commutator (term M b) i m : termSubmodule M b).1 = M.theta i m := by
  refine (sub_smul _ _ m.1).trans ?_
  rw [X_tmul_one_smul, one_tmul_X_smul]
  rfl

/-- The families of elements of the term of homological degree `b`, indexed by the sets of variables
whose number satisfies `p`. -/
def termFamilies (b : ℤ) (p : ℕ → Prop) : Submodule k (Finset (Fin n) → M.carrier) where
  carrier := {φ | ∀ I, φ I ∈ ⨆ a, M.piece a b ∧ (¬p I.card → φ I = 0)}
  add_mem' hφ hψ I := ⟨add_mem (hφ I).1 (hψ I).1, fun hI => by
    rw [Pi.add_apply, (hφ I).2 hI, (hψ I).2 hI, add_zero]⟩
  zero_mem' I := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' c φ hφ I := ⟨Submodule.smul_mem _ c (hφ I).1, fun hI => by
    rw [Pi.smul_apply, (hφ I).2 hI, smul_zero]⟩

variable {M}

/-- A family of elements of a term as a function to the term. -/
def toTerm {b : ℤ} {p : ℕ → Prop} {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ termFamilies M b p) :
    Finset (Fin n) → term M b :=
  fun I => (⟨φ I, (hφ I).1⟩ : termSubmodule M b)

end Checks.Hochschild
