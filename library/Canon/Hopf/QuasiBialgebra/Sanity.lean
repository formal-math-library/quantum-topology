/-
Tests for quasi-bialgebras, their homomorphisms, antipodes, twists and twist equivalence.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Checks.QuasiHopf.Antipode
import Canon.Lemmas.Checks.QuasiHopf.Modules
import Canon.Lemmas.Checks.QuasiHopf.TwistEquivalence
import Canon.Lemmas.Hopf.AdicCompletionEquiv
import Canon.Lemmas.Hopf.FormalTwist
import Canon.Lemmas.Hopf.FunAlg
import Canon.Lemmas.FurtherNotions.AdicTwist.Algebraic
import Canon.Lemmas.FurtherNotions.AdicTwist.InfiniteSums
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for quasi-bialgebras and quasi-Hopf algebras

The examples are bialgebras and Hopf algebras, with associator `1`, and the algebras of
functions on a finite monoid `M` with associator given by a 3-cocycle `ω`, written
`ofCocycle ω`. For the latter every law becomes an identity between the values of `ω`, so
the tests describe exactly which data of this kind are quasi-bialgebras, homomorphisms,
antipodes, twists and twisted quasi-bialgebras.

The data on function algebras are written out with Mathlib's identification
`Algebra.TensorProduct.piScalarRight` of `A ⊗ (M → k)` with `M → A`: `funComul`, `funPull`,
`funUnitTwo` and `funUnitThree`. The tests `ofCocycle_comul_apply` and
`ofCocycle_associator_apply` read them off by evaluating the legs of a tensor at points.

The laws are also read off from the modules: they say exactly that the modules form a monoidal
category, antipodes are the maps that give duals, and twist equivalence is tensor equivalence.

The twists for a completed tensor product are compared with the twists in `H ⊗ H` and with the
twisted quasi-bialgebras for the completed tensor product. Over `ℚ⟦ℏ⟧` there is one that is no
finite sum of tensors.

Twist equivalence for a completed tensor product is an equivalence relation. It is the algebraic one
for the zero ideal, and for quasi-bialgebras of finite rank over a complete ring. Over `ℚ⟦ℏ⟧` there
are twist equivalent quasi-bialgebras with a comultiplication and an associator that are no finite
sums of tensors.
-/

namespace Hopf

namespace QuasiBialgebra

open TensorProduct

universe u v w

section General

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- A quasi-bialgebra is determined by its comultiplication, counit and associator. -/
theorem ext_data {Q Q' : QuasiBialgebra k H} (h₁ : Q.comul = Q'.comul)
    (h₂ : Q.counit = Q'.counit) (h₃ : Q.associator = Q'.associator) : Q = Q' := by
  cases Q
  cases Q'
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

/-- The associator is normalised in its first leg as well: `(ε ⊗ id ⊗ id)(Φ) = 1 ⊗ 1`. -/
theorem counit_fst_associator (Q : QuasiBialgebra k H) :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) (AlgHom.id k H)
      Q.associator.val = 1 :=
  counit_first_associator Q.comul Q.counit Q.associator Q.counit_comul Q.comul_counit
    Q.pentagon Q.counit_associator

/-- The associator is normalised in its last leg as well: `(id ⊗ id ⊗ ε)(Φ) = 1 ⊗ 1`. -/
theorem counit_lst_associator (Q : QuasiBialgebra k H) :
    Algebra.TensorProduct.rid k k (H ⊗[k] H)
      (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) Q.counit Q.associator.val) = 1 :=
  counit_last_associator Q.comul Q.counit Q.associator Q.counit_comul Q.comul_counit
    Q.pentagon Q.counit_associator

end General

section Bialgebra

variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [Bialgebra k H]

/-- A bialgebra is a quasi-bialgebra with associator `1`. -/
def ofBialgebra : QuasiBialgebra k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  comul_associator h := by
    rw [Units.val_one, mul_one, one_mul]
    exact Coalgebra.coassoc_symm_apply (R := k) h
  pentagon := by
    simp only [Units.val_one, map_one, mul_one, one_mul]
    rfl
  counit_comul h := by
    have h1 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
        (Bialgebra.comulAlgHom k H h) = 1 ⊗ₜ[k] h := Coalgebra.rTensor_counit_comul (R := k) h
    rw [h1]
    simp
  comul_counit h := by
    have h1 : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
        (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 := Coalgebra.lTensor_counit_comul (R := k) h
    rw [h1]
    simp
  counit_associator := by simp

end Bialgebra

/-- The bialgebras are the quasi-bialgebras with associator `1`. -/
theorem associator_eq_one_iff_exists_bialgebra {k : Type u} {H : Type v} [CommRing k] [Ring H]
    [a : Algebra k H] (Q : QuasiBialgebra k H) :
    Q.associator = 1 ↔
      ∃ (B : Bialgebra k H) (h : B.toAlgebra = a), h ▸ ofBialgebra k H = Q := by
  constructor
  · intro h
    have h1 := Q.comul_associator
    rw [h] at h1
    simp only [Units.val_one, mul_one, one_mul] at h1
    refine ⟨Bialgebra.ofAlgHom Q.comul Q.counit (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
      (AlgHom.ext fun x => ?_), rfl, ext_data rfl rfl h.symm⟩
    · simpa [comulLast] using (congrArg (Algebra.TensorProduct.assoc k k k H H H) (h1 x)).symm
    · exact (Algebra.TensorProduct.lid k H).injective (by simpa using Q.counit_comul x)
    · exact (Algebra.TensorProduct.rid k k H).injective (by simpa using Q.comul_counit x)
  · rintro ⟨B, rfl, rfl⟩
    rfl

section FunData

variable (k : Type u) [CommRing k] {M : Type v} {M' : Type w}

/-- Pullback of functions along a map `σ : M → M'`, as an algebra map: its component at `a`
is evaluation at `σ a`, so it sends `f` to `f ∘ σ`. -/
def funPull (σ : M → M') : (M' → k) →ₐ[k] (M → k) :=
  AlgHom.pi fun a => Pi.evalAlgHom k (fun _ : M' => k) (σ a)

variable [Fintype M] [DecidableEq M]

/-- The comultiplication on the algebra of functions on a finite set `M` given by a binary
operation `m`. Under Mathlib's identification `Algebra.TensorProduct.piScalarRight` of
`(M → k) ⊗ (M → k)` with the families of functions indexed by the points at which the
second leg is evaluated, the function `f` goes to the family `b ↦ (a ↦ f (m a b))`. -/
def funComul (m : M → M → M) : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k) :=
  (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm.toAlgHom.comp
    (AlgHom.pi fun b => AlgHom.pi fun a => Pi.evalAlgHom k (fun _ : M => k) (m a b))

variable {k}

/-- The invertible element of `(M → k) ⊗ (M → k)` with the invertible values `j a b`: under
`Algebra.TensorProduct.piScalarRight` it is the family `b ↦ (a ↦ j a b)`. -/
def funUnitTwo (j : M → M → kˣ) : ((M → k) ⊗[k] (M → k))ˣ where
  val := (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm fun b a => (j a b : k)
  inv := (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm fun b a =>
    ((j a b)⁻¹ : kˣ)
  val_inv := (FunAlg.unitTwo j).val_inv
  inv_val := (FunAlg.unitTwo j).inv_val

set_option maxSynthPendingDepth 2 in
/-- The invertible element of `((M → k) ⊗ (M → k)) ⊗ (M → k)` with the invertible values
`ω a b c`: the family `c ↦ (b ↦ (a ↦ ω a b c))` under the same identifications. -/
def funUnitThree (ω : M → M → M → kˣ) : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ where
  val := (Algebra.TensorProduct.piScalarRight k k ((M → k) ⊗[k] (M → k)) M).symm fun c =>
    (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm fun b a => (ω a b c : k)
  inv := (Algebra.TensorProduct.piScalarRight k k ((M → k) ⊗[k] (M → k)) M).symm fun c =>
    (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm fun b a => ((ω a b c)⁻¹ : kˣ)
  val_inv := (FunAlg.unitThree ω).val_inv
  inv_val := (FunAlg.unitThree ω).inv_val


end FunData

section Fun

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- Quasi-bialgebra structures on the algebra of functions on a finite set `M` whose
comultiplication comes from an operation `m`, whose counit is evaluation at `e` and whose
associator has the values `ω a b c`: they exist exactly when `m` is associative with
two-sided identity `e` and `ω` is a normalised 3-cocycle. -/
theorem exists_fun_iff [Nontrivial k] (m : M → M → M) (e : M) (ω : M → M → M → kˣ) :
    (∃ Q : QuasiBialgebra k (M → k), Q.comul = funComul k m ∧
      Q.counit = Pi.evalAlgHom k (fun _ : M => k) e ∧ Q.associator = funUnitThree ω) ↔
    (∀ a b c, m a (m b c) = m (m a b) c) ∧ (∀ a, m e a = a) ∧ (∀ a, m a e = a) ∧
      (∀ a b c d, ω a b (m c d) * ω (m a b) c d = ω b c d * ω a (m b c) d * ω a b c) ∧
      ∀ a c, ω a e c = 1 := by
  change (∃ Q : QuasiBialgebra k (M → k), Q.comul = FunAlg.comul k m ∧
      Q.counit = FunAlg.counit k e ∧ Q.associator = FunAlg.unitThree ω) ↔ _
  constructor
  · rintro ⟨Q, hΔ, hε, hΦ⟩
    have h1 := Q.comul_associator
    have h2 := Q.pentagon
    have h3 := Q.counit_comul
    have h4 := Q.comul_counit
    have h5 := Q.counit_associator
    rw [hΔ, hΦ] at h1 h2
    rw [hΔ, hε] at h3 h4
    rw [hε, hΦ] at h5
    refine ⟨(FunAlg.comul_associator_iff m _).1 h1, (FunAlg.counit_comul_iff m e).1 h3,
      (FunAlg.comul_counit_iff m e).1 h4, fun a b c d => ?_, fun a c => ?_⟩
    · have := (FunAlg.pentagon_iff m _).1 h2 a b c d
      simp only [FunAlg.evalThree_unitThree] at this
      exact_mod_cast this
    · have := (FunAlg.counit_associator_iff e _).1 h5 a c
      simp only [FunAlg.evalThree_unitThree] at this
      exact Units.val_eq_one.1 this
  · rintro ⟨h1, h3, h4, h2, h5⟩
    refine ⟨⟨FunAlg.comul k m, FunAlg.counit k e, FunAlg.unitThree ω,
      (FunAlg.comul_associator_iff m _).2 h1, (FunAlg.pentagon_iff m _).2 fun a b c d => ?_,
      (FunAlg.counit_comul_iff m e).2 h3, (FunAlg.comul_counit_iff m e).2 h4,
      (FunAlg.counit_associator_iff e _).2 fun a c => ?_⟩, rfl, rfl, rfl⟩
    · simp only [FunAlg.evalThree_unitThree]
      exact_mod_cast h2 a b c d
    · simp only [FunAlg.evalThree_unitThree]
      exact Units.val_eq_one.2 (h5 a c)

/-- The function algebra of a finite monoid `M` with associator given by a normalised
3-cocycle `ω` with invertible values: `(Δ f)(a, b) = f (a * b)`, `ε f = f 1` and `Φ` has
the values `ω a b c`. -/
def ofCocycle [Nontrivial k] [Monoid M] (ω : M → M → M → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) : QuasiBialgebra k (M → k) where
  comul := funComul k (· * ·)
  counit := Pi.evalAlgHom k (fun _ : M => k) 1
  associator := funUnitThree ω
  comul_associator := (FunAlg.comul_associator_iff (· * ·) (FunAlg.unitThree ω)).2
    fun a b c => (mul_assoc a b c).symm
  pentagon := (FunAlg.pentagon_iff (· * ·) (FunAlg.unitThree ω)).2 fun a b c d => by
    simp only [FunAlg.evalThree_unitThree]
    exact_mod_cast hω a b c d
  counit_comul := (FunAlg.counit_comul_iff (· * ·) 1).2 one_mul
  comul_counit := (FunAlg.comul_counit_iff (· * ·) 1).2 mul_one
  counit_associator := (FunAlg.counit_associator_iff 1 (FunAlg.unitThree ω)).2 fun a c => by
    simp only [FunAlg.evalThree_unitThree]
    exact Units.val_eq_one.2 (hn a c)

/-- The algebra of functions on a finite monoid `M` as a quasi-bialgebra with associator
`1`: `(Δ f)(a, b) = f (a * b)` and `ε f = f 1`. -/
def ofMonoid (k : Type u) [CommRing k] [Nontrivial k] (M : Type v) [Fintype M] [DecidableEq M]
    [Monoid M] : QuasiBialgebra k (M → k) :=
  ofCocycle (fun _ _ _ => 1) (fun _ _ _ _ => by simp) fun _ _ => rfl

/-- The associator of `ofMonoid k M` is `1`. -/
theorem ofMonoid_associator [Nontrivial k] [Monoid M] : (ofMonoid k M).associator = 1 :=
  FunAlg.unitThree_one

/-- The comultiplication of `ofCocycle ω` read off by evaluation: evaluating the first leg
of `Δ f` at `a` and the second at `b` and multiplying gives `f (a * b)`. -/
theorem ofCocycle_comul_apply [Nontrivial k] [Monoid M] (ω : M → M → M → kˣ) (hω) (hn)
    (f : M → k) (a b : M) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b)
      ((ofCocycle ω hω hn).comul f)) = f (a * b) := by
  rw [FunAlg.lmul'_map_eval]
  exact FunAlg.evalTwo_comul _ f a b

/-- The counit of `ofCocycle ω` is evaluation at `1`. -/
theorem ofCocycle_counit_apply [Nontrivial k] [Monoid M] (ω : M → M → M → kˣ) (hω) (hn)
    (f : M → k) : (ofCocycle ω hω hn).counit f = f 1 :=
  rfl

/-- The associator of `ofCocycle ω` read off by evaluation: evaluating its three legs at
`a`, `b` and `c` and multiplying gives `ω a b c`. -/
theorem ofCocycle_associator_apply [Nontrivial k] [Monoid M] (ω : M → M → M → kˣ) (hω) (hn)
    (a b c : M) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
        (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b)))
      (Pi.evalAlgHom k (fun _ : M => k) c)
      ((ofCocycle ω hω hn).associator : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))) = ω a b c := by
  rw [FunAlg.lmul'_map_lmul'_map_eval]
  exact FunAlg.evalThree_unitThree ω a b c

/-- These evaluations determine `ofCocycle ω`: a quasi-bialgebra on the function algebra
with the same evaluations of its comultiplication, counit and associator is equal to it. -/
theorem eq_ofCocycle [Nontrivial k] [Monoid M] (ω : M → M → M → kˣ) (hω) (hn)
    (Q : QuasiBialgebra k (M → k))
    (h₁ : ∀ (f : M → k) (a b : M), Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b)
      (Q.comul f)) = f (a * b))
    (h₂ : ∀ f : M → k, Q.counit f = f 1)
    (h₃ : ∀ a b c : M, Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
        (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b)))
      (Pi.evalAlgHom k (fun _ : M => k) c)
      (Q.associator : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))) = ω a b c) :
    Q = ofCocycle ω hω hn := by
  refine ext_data (AlgHom.ext fun f => FunAlg.ext_evalTwo fun a b => ?_)
    (AlgHom.ext fun f => h₂ f) (Units.ext (FunAlg.ext_evalThree fun a b c => ?_))
  · rw [← FunAlg.lmul'_map_eval, h₁, ← FunAlg.lmul'_map_eval, ofCocycle_comul_apply]
  · rw [← FunAlg.lmul'_map_lmul'_map_eval, h₃, ← FunAlg.lmul'_map_lmul'_map_eval,
      ofCocycle_associator_apply]

/-- The function algebra of the group `ℤˣ` of order two with the associator whose value is
`-1` at `(-1, -1, -1)` and `1` elsewhere: a quasi-bialgebra whose associator is not `1`. -/
def signQuasiBialgebra (k : Type u) [CommRing k] [Nontrivial k] : QuasiBialgebra k (ℤˣ → k) :=
  ofCocycle (fun a b c : ℤˣ => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : kˣ) else 1)
    FunAlg.signCocycle_cocycle FunAlg.signCocycle_normalised

end Fun

section Hom

variable {k : Type u} {H : Type v} {H' : Type w} [CommRing k] [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H']

/-- The identity is a homomorphism of quasi-bialgebras. -/
theorem isHom_id (Q : QuasiBialgebra k H) : Q.IsHom Q (AlgHom.id k H) := by
  refine ⟨fun x => ?_, fun x => rfl, ?_⟩
  · simp
  · simp

/-- Homomorphisms of quasi-bialgebras compose. -/
theorem IsHom.comp {H'' : Type*} [Ring H''] [Algebra k H''] {Q : QuasiBialgebra k H}
    {Q' : QuasiBialgebra k H'} {Q'' : QuasiBialgebra k H''} {g : H' →ₐ[k] H''}
    {f : H →ₐ[k] H'} (hg : Q'.IsHom Q'' g) (hf : Q.IsHom Q' f) : Q.IsHom Q'' (g.comp f) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [AlgHom.comp_apply, hg.1, hf.1, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  · rw [AlgHom.comp_apply, hg.2.1, hf.2.1]
  · rw [← hg.2.2, ← hf.2.2, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp]

/-- The inverse of an isomorphism of quasi-bialgebras is a homomorphism. -/
theorem IsHom.symm {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} {e : H ≃ₐ[k] H'}
    (h : Q.IsHom Q' e.toAlgHom) : Q'.IsHom Q e.symm.toAlgHom := by
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · apply (Algebra.TensorProduct.congr e e).injective
    have h1 : Q'.comul y = Algebra.TensorProduct.congr e e (Q.comul (e.symm y)) := by
      have := h.1 (e.symm y)
      rwa [show e.toAlgHom (e.symm y) = y from e.apply_symm_apply y] at this
    exact h1.symm.trans ((Algebra.TensorProduct.congr e e).apply_symm_apply (Q'.comul y)).symm
  · have h2 := h.2.1 (e.symm y)
    rw [show e.toAlgHom (e.symm y) = y from e.apply_symm_apply y] at h2
    exact h2.symm
  · apply (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr e e) e).injective
    exact ((Algebra.TensorProduct.congr (Algebra.TensorProduct.congr e e) e).apply_symm_apply
      _).trans h.2.2.symm

/-- A homomorphism of bialgebras is a homomorphism of the quasi-bialgebras with associator
`1`. -/
theorem isHom_ofBialgebra {A : Type v} {B : Type w} [Ring A] [Ring B] [Bialgebra k A]
    [Bialgebra k B] (f : A →ₐc[k] B) :
    (ofBialgebra k A).IsHom (ofBialgebra k B) (f : A →ₐ[k] B) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · exact (AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom (R := k) f) x).symm
  · exact AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp (R := k) f) x
  · simp [ofBialgebra]

end Hom

section FunHom

variable {k : Type u} [CommRing k] [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M]
  [Monoid M] {M' : Type w} [Fintype M'] [DecidableEq M'] [Monoid M']

/-- Pullback along a map `σ : M → M'` of finite monoids is a homomorphism between the
function algebras with cocycles `ω'` and `ω` exactly when `σ` is a monoid homomorphism and
`ω` is the pullback of `ω'`. -/
theorem isHom_pull_iff (ω : M → M → M → kˣ) (hω) (hn) (ω' : M' → M' → M' → kˣ) (hω') (hn')
    (σ : M → M') :
    (ofCocycle ω' hω' hn').IsHom (ofCocycle ω hω hn) (funPull k σ) ↔
      (∀ a b, σ (a * b) = σ a * σ b) ∧ σ 1 = 1 ∧ ∀ a b c, ω' (σ a) (σ b) (σ c) = ω a b c := by
  rw [show funPull k σ = FunAlg.pull k σ from rfl]
  unfold IsHom
  refine and_congr (FunAlg.comul_pull_iff (· * ·) (· * ·) σ)
    (and_congr (FunAlg.counit_pull_iff 1 1 σ) ?_)
  rw [FunAlg.map_pull_eq_iff]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  rw [show ((ofCocycle ω' hω' hn').associator : ((M' → k) ⊗[k] (M' → k)) ⊗[k] (M' → k)) =
      FunAlg.unitThree ω' from rfl,
    show ((ofCocycle ω hω hn).associator : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) =
      FunAlg.unitThree ω from rfl, FunAlg.evalThree_unitThree, FunAlg.evalThree_unitThree]
  exact Units.val_inj

end FunHom

section Cocycle

variable {k : Type u} [CommRing k] {M : Type v} [Monoid M]

/-- A normalised 3-cocycle is also normalised in the first argument. -/
theorem cocycle_one_left {ω : M → M → M → kˣ}
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) (c d : M) : ω 1 c d = 1 := by
  have h := hω 1 1 c d
  simp only [one_mul, hn, mul_one] at h
  exact (mul_eq_left.1 h.symm)

/-- A normalised 3-cocycle is also normalised in the last argument. -/
theorem cocycle_one_right {ω : M → M → M → kˣ}
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) (a b : M) : ω a b 1 = 1 := by
  have h := hω a b 1 1
  simp only [one_mul, hn, mul_one] at h
  exact (mul_eq_left.1 h.symm)

end Cocycle

section Antipode

variable {k : Type u} [CommRing k] [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M]
  [Monoid M]

/-- Antipodes of the function algebra of a finite monoid with cocycle `ω` whose map is the
pullback along `σ : M → M`: the triple `(σ*, α, β)` is an antipode exactly when `σ g` is a
two-sided inverse of `g` wherever the functions `α`, `β` do not vanish, and
`ω(g, σ g, g) β(g) α(g) = 1 = ω(σ g, g, σ g)⁻¹ α(g) β(g)` for all `g`. -/
theorem isAntipode_pull_iff (ω : M → M → M → kˣ) (hω) (hn) (σ : M → M) (α β : M → k) :
    (ofCocycle ω hω hn).IsAntipode (funPull k σ).toLinearMap α β ↔
      (∀ g, σ g * g = 1 ∨ α g = 0) ∧ (∀ g, g * σ g = 1 ∨ β g = 0) ∧
      (∀ g, (ω g (σ g) g : k) * β g * α g = 1) ∧
      ∀ g, ((ω (σ g) g (σ g))⁻¹ : kˣ) * α g * β g = 1 := by
  rw [show funPull k σ = FunAlg.pull k σ from rfl]
  unfold IsAntipode
  rw [FunAlg.antipode_associator_iff, FunAlg.antipode_associator_inv_iff]
  have h1 : (FunAlg.pull k σ).toLinearMap 1 = 1 := map_one (FunAlg.pull k σ)
  have h2 : ∀ a b : M → k, (FunAlg.pull k σ).toLinearMap (a * b) =
      (FunAlg.pull k σ).toLinearMap b * (FunAlg.pull k σ).toLinearMap a := fun a b => by
    rw [mul_comm]
    exact map_mul (FunAlg.pull k σ) b a
  simp only [h1, h2, implies_true, true_and]
  exact and_congr (FunAlg.antipode_left_iff (· * ·) 1 σ α)
    (and_congr (FunAlg.antipode_right_iff (· * ·) 1 σ β) (by
      rw [show (ofCocycle ω hω hn).associator = FunAlg.unitThree ω from rfl]
      simp))

end Antipode

section AntipodeExamples

variable {k : Type u} [CommRing k] [Nontrivial k] {G : Type v} [Fintype G] [DecidableEq G]
  [Group G]

/-- All antipodes of the function algebra of a finite group with a normalised 3-cocycle `ω`
whose map is `S f = f ∘ (·)⁻¹`: the triple `(S, α, β)` is an antipode exactly when
`α g * β g = ω(g, g⁻¹, g)⁻¹` for all `g`. -/
theorem isAntipode_inv_iff (ω : G → G → G → kˣ) (hω) (hn) (α β : G → k) :
    (ofCocycle ω hω hn).IsAntipode (funPull k fun g : G => g⁻¹).toLinearMap α β ↔
      ∀ g, α g * β g = ((ω g g⁻¹ g)⁻¹ : kˣ) := by
  rw [isAntipode_pull_iff]
  have key : ∀ g : G, (ω g⁻¹ g g⁻¹)⁻¹ * (ω g g⁻¹ g)⁻¹ = 1 := fun g => by
    have h := hω g g⁻¹ g g⁻¹
    rw [mul_inv_cancel, inv_mul_cancel, hn, cocycle_one_left hω hn, cocycle_one_right hω hn,
      mul_one, mul_one] at h
    rw [← mul_inv, ← h, inv_one]
  constructor
  · rintro ⟨-, -, h3, -⟩ g
    calc α g * β g = ((ω g g⁻¹ g)⁻¹ : kˣ) * ((ω g g⁻¹ g : k) * β g * α g) := by
          rw [mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_comm]
      _ = ((ω g g⁻¹ g)⁻¹ : kˣ) := by rw [h3, mul_one]
  · intro h
    refine ⟨fun g => Or.inl (inv_mul_cancel g), fun g => Or.inl (mul_inv_cancel g),
      fun g => ?_, fun g => ?_⟩
    · rw [mul_assoc, mul_comm (β g), h, Units.mul_inv]
    · rw [mul_assoc, h]
      simpa using congrArg Units.val (key g)

/-- The function algebra of a finite group with a normalised 3-cocycle `ω` has the antipode
`(S, α, β)` with `S f = f ∘ (·)⁻¹`, `α g = ω(g, g⁻¹, g)⁻¹` and `β = 1`. The inverse in `α`
is forced by (5.28): see `isAntipode_inv_uninverted_iff` for the triple without it. -/
theorem isAntipode_inv (ω : G → G → G → kˣ) (hω) (hn) :
    (ofCocycle ω hω hn).IsAntipode (funPull k fun g : G => g⁻¹).toLinearMap
      (fun g => ((ω g g⁻¹ g)⁻¹ : kˣ)) 1 :=
  (isAntipode_inv_iff ω hω hn _ _).2 fun g => by simp

/-- The triple with `α g = ω(g, g⁻¹, g)`, without the inverse, and `β = 1` is an antipode
of the function algebra of a finite group with cocycle `ω` only when `ω(g, g⁻¹, g)² = 1` for
all `g`. -/
theorem isAntipode_inv_uninverted_iff (ω : G → G → G → kˣ) (hω) (hn) :
    (ofCocycle ω hω hn).IsAntipode (funPull k fun g : G => g⁻¹).toLinearMap
      (fun g => (ω g g⁻¹ g : k)) 1 ↔ ∀ g, ω g g⁻¹ g * ω g g⁻¹ g = 1 := by
  rw [isAntipode_inv_iff]
  refine forall_congr' fun g => ?_
  rw [Pi.one_apply, mul_one, ← Units.val_inj (a := ω g g⁻¹ g * ω g g⁻¹ g), Units.val_mul,
    Units.val_one]
  constructor
  · intro h
    nth_rewrite 2 [h]
    exact Units.mul_inv _
  · intro h
    calc (ω g g⁻¹ g : k) = ((ω g g⁻¹ g)⁻¹ : kˣ) * ((ω g g⁻¹ g : k) * (ω g g⁻¹ g : k)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((ω g g⁻¹ g)⁻¹ : kˣ) := by rw [h, mul_one]

/-- The function algebra of a finite group with a normalised 3-cocycle is a quasi-Hopf
algebra. -/
theorem isQuasiHopf_ofCocycle (ω : G → G → G → kˣ) (hω) (hn) :
    (ofCocycle ω hω hn).IsQuasiHopf := by
  refine ⟨_, _, _, isAntipode_inv ω hω hn, ?_⟩
  have hinv : Function.Involutive (funPull k fun g : G => g⁻¹) := fun f => by
    funext g
    simp [funPull]
  exact hinv.bijective

end AntipodeExamples

section UnitAntipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- Antipodes are not unique: if `(S, α, β)` is an antipode and `u` is an invertible element
of `H`, then `h ↦ u * S h * u⁻¹` with the elements `u * α` and `β * u⁻¹` is an antipode. -/
theorem IsAntipode.conj_unit {Q : QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) (u : Hˣ) :
    Q.IsAntipode (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S)
      (u * α) (β * ((u⁻¹ : Hˣ) : H)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : ∀ z : H ⊗[k] H, mulInsertTwo
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S) (u * α)
      LinearMap.id z = u * mulInsertTwo S α LinearMap.id z := fun z => by
    induction z with
    | zero => simp
    | tmul a b => simp [mulInsertTwo_tmul, mul_assoc]
    | add x y hx hy => simp [hx, hy, mul_add]
  have e2 : ∀ z : H ⊗[k] H, mulInsertTwo LinearMap.id (β * ((u⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S) z =
      mulInsertTwo LinearMap.id β S z * ((u⁻¹ : Hˣ) : H) := fun z => by
    induction z with
    | zero => simp
    | tmul a b => simp [mulInsertTwo_tmul, mul_assoc]
    | add x y hx hy => simp [hx, hy, add_mul]
  have e3 : ∀ t : (H ⊗[k] H) ⊗[k] H, mulInsertThree LinearMap.id (β * ((u⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S) (u * α)
      LinearMap.id t = mulInsertThree LinearMap.id β S α LinearMap.id t := fun t => by
    induction t with
    | zero => simp
    | tmul z c =>
      induction z with
      | zero => simp
      | tmul a b => simp [mulInsertThree_tmul, mul_assoc]
      | add x y hx hy => simp [add_tmul, hx, hy]
    | add x y hx hy => simp [hx, hy]
  have e4 : ∀ t : (H ⊗[k] H) ⊗[k] H, mulInsertThree
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S) (u * α)
      LinearMap.id (β * ((u⁻¹ : Hˣ) : H))
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ S) t =
      u * mulInsertThree S α LinearMap.id β S t * ((u⁻¹ : Hˣ) : H) := fun t => by
    induction t with
    | zero => simp
    | tmul z c =>
      induction z with
      | zero => simp
      | tmul a b => simp [mulInsertThree_tmul, mul_assoc]
      | add x y hx hy => simp [add_tmul, hx, hy, mul_add, add_mul]
    | add x y hx hy => simp [hx, hy, mul_add, add_mul]
  refine ⟨by simp [h1], fun a b => by simp [h2, mul_assoc], fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [e1, h3, mul_smul_comm]
  · rw [e2, h4, smul_mul_assoc]
  · rw [e3, h5]
  · rw [e4, h6, mul_one, Units.mul_inv]

/-- Antipodes are unique up to a unique unit: any two antipodes `(S, α, β)` and `(S', α', β')`
of a quasi-bialgebra are related by `S' h = u * S h * u⁻¹`, `α' = u * α` and `β' = β * u⁻¹`
for exactly one invertible element `u`. -/
theorem IsAntipode.existsUnique_unit {Q : QuasiBialgebra k H} {S S' : H →ₗ[k] H}
    {α β α' β' : H} (h : Q.IsAntipode S α β) (h' : Q.IsAntipode S' α' β') :
    ∃! u : Hˣ, (∀ a : H, S' a = u * S a * ((u⁻¹ : Hˣ) : H)) ∧ α' = u * α ∧
      β' = β * ((u⁻¹ : Hˣ) : H) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  have vint := mulInsertThree_outer_intertwine S S' α β' Q.comul Q.counit Q.associator h2 h2'
    h3 h4' Q.counit_comul Q.comul_counit Q.comul_associator
  have uint := mulInsertThree_outer_intertwine S' S α' β Q.comul Q.counit Q.associator h2' h2
    h3' h4 Q.counit_comul Q.comul_counit Q.comul_associator
  have vα := antipode_unique_left S S' α Q.comul Q.counit Q.associator h2 h1 h2' h3 h3' h4'
    Q.counit_comul Q.comul_counit Q.pentagon Q.counit_associator h5'
  have uα := antipode_unique_left S' S α' Q.comul Q.counit Q.associator h2' h1' h2 h3' h3 h4
    Q.counit_comul Q.comul_counit Q.pentagon Q.counit_associator h5
  have βv := antipode_unique_right S S' α β Q.comul Q.counit Q.associator h2 h2' h1' h3 h4 h4'
    Q.counit_comul Q.comul_counit Q.pentagon Q.counit_associator h5
  set v := mulInsertThree S α LinearMap.id β' S' Q.associator⁻¹.val with hv
  set u := mulInsertThree S' α' LinearMap.id β S Q.associator⁻¹.val with hu
  have huv : u * v = 1 := by
    have hc : ∀ a : H, u * v * S' a = S' a * (u * v) := fun a => by
      rw [mul_assoc, ← vint, ← mul_assoc, ← uint, mul_assoc]
    have := mul_mulInsertThree S' S' α' LinearMap.id β' S' (u * v) hc Q.associator⁻¹.val
    rwa [h6', mul_one, mul_assoc, vα, uα, h6'] at this
  have hvu : v * u = 1 := by
    have hc : ∀ a : H, v * u * S a = S a * (v * u) := fun a => by
      rw [mul_assoc, ← uint, ← mul_assoc, ← vint, mul_assoc]
    have := mul_mulInsertThree S S α LinearMap.id β S (v * u) hc Q.associator⁻¹.val
    rwa [h6, mul_one, mul_assoc, uα, vα, h6] at this
  refine ⟨⟨u, v, huv, hvu⟩, ⟨fun a => ?_, uα.symm, βv.symm⟩, ?_⟩
  · show S' a = u * S a * v
    rw [← uint, mul_assoc, huv, mul_one]
  · rintro w ⟨hw1, hw2, -⟩
    have hc : ∀ a : H, (w : H) * S a = S' a * w := fun a => by
      rw [hw1, mul_assoc, Units.inv_mul, mul_one]
    have := mul_mulInsertThree S S' α LinearMap.id β S (w : H) hc Q.associator⁻¹.val
    rw [h6, mul_one, ← hw2] at this
    exact Units.ext this

/-- Bijectivity does not depend on the antipode chosen: of two antipodes of a quasi-bialgebra,
one is bijective exactly when the other is. -/
theorem IsAntipode.bijective_iff {Q : QuasiBialgebra k H} {S S' : H →ₗ[k] H}
    {α β α' β' : H} (h : Q.IsAntipode S α β) (h' : Q.IsAntipode S' α' β') :
    Function.Bijective S' ↔ Function.Bijective S := by
  obtain ⟨u, ⟨hu, -, -⟩, -⟩ := h.existsUnique_unit h'
  have hS : (S' : H → H) = (fun x => (u : H) * x * ((u⁻¹ : Hˣ) : H)) ∘ S := funext hu
  have hc : Function.Bijective fun x : H => (u : H) * x * ((u⁻¹ : Hˣ) : H) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun x => ((u⁻¹ : Hˣ) : H) * x * u, fun x => by simp [mul_assoc],
        fun x => by simp [mul_assoc]⟩
  rw [hS]
  exact hc.of_comp_iff' _

/-- Once a quasi-bialgebra has an antipode `(S, α, β)`, it is a quasi-Hopf algebra exactly
when `S` is bijective; in particular every antipode of a quasi-Hopf algebra is bijective. -/
theorem IsAntipode.isQuasiHopf_iff {Q : QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) : Q.IsQuasiHopf ↔ Function.Bijective S :=
  ⟨fun ⟨_, _, _, h', hb⟩ => (h'.bijective_iff h).mpr hb, fun hb => ⟨S, α, β, h, hb⟩⟩

end UnitAntipode

section Hopf

variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The antipode of a Hopf algebra, with `α = β = 1`, is an antipode of the quasi-bialgebra
with associator `1`. -/
theorem isAntipode_ofBialgebra :
    (ofBialgebra k H).IsAntipode (HopfAlgebra.antipode k) 1 1 := by
  refine ⟨HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, fun a => ?_,
    fun a => ?_, ?_, ?_⟩
  · have h : mulInsertTwo (HopfAlgebra.antipode k) (1 : H) LinearMap.id =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H := by
      ext x y
      simp
    rw [h]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · have h : mulInsertTwo LinearMap.id (1 : H) (HopfAlgebra.antipode k) =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H := by
      ext x y
      simp
    rw [h]
    exact (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · have h : (((ofBialgebra k H).associator : (H ⊗[k] H) ⊗[k] H)) = (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 := rfl
    rw [h, mulInsertThree_tmul]
    simp
  · have h : (((ofBialgebra k H).associator⁻¹ : ((H ⊗[k] H) ⊗[k] H)ˣ) : (H ⊗[k] H) ⊗[k] H) =
        (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 := by
      simp [ofBialgebra, Algebra.TensorProduct.one_def]
    rw [h, mulInsertThree_tmul]
    simp

/-- A Hopf algebra is a quasi-Hopf algebra exactly when its antipode is bijective. -/
theorem isQuasiHopf_ofBialgebra_iff :
    (ofBialgebra k H).IsQuasiHopf ↔ Function.Bijective (HopfAlgebra.antipode k (A := H)) :=
  (isAntipode_ofBialgebra k H).isQuasiHopf_iff

/-- A Hopf algebra has antipodes with `α ≠ 1`: for an invertible element `u` the conjugate
`h ↦ u * S h * u⁻¹` of its antipode `S`, with `α = u` and `β = u⁻¹`, is an antipode of the
quasi-bialgebra with associator `1`. -/
theorem isAntipode_ofBialgebra_conj_unit (u : Hˣ) :
    (ofBialgebra k H).IsAntipode
      (LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ
        HopfAlgebra.antipode k) (u : H) ((u⁻¹ : Hˣ) : H) := by
  have h := (isAntipode_ofBialgebra k H).conj_unit u
  rwa [mul_one, one_mul] at h

/-- The antipodes of a Hopf algebra `H`, regarded as a quasi-bialgebra, are exactly the
conjugates `(h ↦ u * S h * u⁻¹, u, u⁻¹)` of its antipode `S` by the invertible elements `u`
of `H`. -/
theorem isAntipode_ofBialgebra_iff (S' : H →ₗ[k] H) (α' β' : H) :
    (ofBialgebra k H).IsAntipode S' α' β' ↔
      ∃ u : Hˣ, S' = LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k ((u⁻¹ : Hˣ) : H) ∘ₗ
        HopfAlgebra.antipode k ∧ α' = u ∧ β' = ((u⁻¹ : Hˣ) : H) := by
  constructor
  · intro h
    obtain ⟨u, ⟨h1, h2, h3⟩, -⟩ := (isAntipode_ofBialgebra k H).existsUnique_unit h
    exact ⟨u, LinearMap.ext fun a => by simp [h1, mul_assoc], by rw [h2, mul_one],
      by rw [h3, one_mul]⟩
  · rintro ⟨u, rfl, rfl, rfl⟩
    exact isAntipode_ofBialgebra_conj_unit k H u

/-- On a Hopf algebra, an antipode of the quasi-bialgebra with associator `1` that has
`α = 1` is the antipode of the Hopf algebra. -/
theorem eq_antipode_of_isAntipode_ofBialgebra {S' : H →ₗ[k] H} {β' : H}
    (h : (ofBialgebra k H).IsAntipode S' 1 β') : S' = HopfAlgebra.antipode k ∧ β' = 1 := by
  obtain ⟨u, rfl, h1, rfl⟩ := (isAntipode_ofBialgebra_iff k H S' 1 β').mp h
  have hu : u = 1 := Units.ext h1.symm
  subst hu
  exact ⟨LinearMap.ext fun a => by simp, by simp⟩

/-- The group algebra `k[G]` of any group, a Hopf algebra with antipode `g ↦ g⁻¹`, is a
quasi-Hopf algebra with associator `1`. -/
theorem isQuasiHopf_ofBialgebra_monoidAlgebra (G : Type w) [Group G] :
    (ofBialgebra k (MonoidAlgebra k G)).IsQuasiHopf := by
  rw [isQuasiHopf_ofBialgebra_iff]
  have hinv : Function.Involutive (HopfAlgebra.antipode k (A := MonoidAlgebra k G)) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g a => simp [CommSemiring.antipode_eq_id]
  exact hinv.bijective

end Hopf

section NonExamples

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The associator of `signQuasiBialgebra` is not `1` when `-1 ≠ 1` in `k`. -/
theorem signQuasiBialgebra_associator_ne_one (h : (-1 : k) ≠ 1) :
    (signQuasiBialgebra k).associator ≠ 1 := by
  intro h1
  have h2 : FunAlg.evalThree k (-1) (-1) (-1) (signQuasiBialgebra k).associator.val = -1 := by
    rw [show (signQuasiBialgebra k).associator = FunAlg.unitThree (FunAlg.signCocycle k) from rfl]
    simp [FunAlg.signCocycle]
  rw [h1, Units.val_one, FunAlg.evalThree_one] at h2
  exact h h2.symm

/-- The comultiplication can be coassociative although the associator is not `1`: on
`signQuasiBialgebra k`, whose associator is not `1`, the two ways of applying `Δ` twice
agree. -/
theorem signQuasiBialgebra_coassoc (f : ℤˣ → k) :
    comulLast (ℤˣ → k) (signQuasiBialgebra k).comul ((signQuasiBialgebra k).comul f) =
      Algebra.TensorProduct.map (signQuasiBialgebra k).comul (AlgHom.id k (ℤˣ → k))
        ((signQuasiBialgebra k).comul f) := by
  have h := (ofMonoid k ℤˣ).comul_associator f
  rwa [ofMonoid_associator, Units.val_one, mul_one, one_mul] at h

/-- On `signQuasiBialgebra k` the Hopf antipode `(id, 1, 1)` of the function algebra is not
an antipode when `-1 ≠ 1` in `k`. -/
theorem not_isAntipode_sign_id (h : (-1 : k) ≠ 1) :
    ¬ (signQuasiBialgebra k).IsAntipode LinearMap.id 1 1 := by
  intro hA
  rw [FunAlg.id_eq_pull, show FunAlg.pull k (id : ℤˣ → ℤˣ) = funPull k id from rfl] at hA
  obtain ⟨-, -, h3, -⟩ := (isAntipode_pull_iff (FunAlg.signCocycle k) FunAlg.signCocycle_cocycle
    FunAlg.signCocycle_normalised id 1 1).1 hA
  have := h3 (-1)
  simp [FunAlg.signCocycle] at this
  exact h this

/-- On the same quasi-bialgebra `(id, α, 1)` is an antipode, where `α` is the function
with `α 1 = 1` and `α (-1) = -1`. -/
theorem isAntipode_sign :
    (signQuasiBialgebra k).IsAntipode LinearMap.id
      (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1 := by
  have h := isAntipode_inv (k := k) (FunAlg.signCocycle k) FunAlg.signCocycle_cocycle
    FunAlg.signCocycle_normalised
  have h' : (fun g : ℤˣ => g⁻¹) = id := by
    funext g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  have hα : (fun g : ℤˣ => (((FunAlg.signCocycle k g g⁻¹ g)⁻¹ : kˣ) : k)) =
      fun g : ℤˣ => if g = -1 then (-1 : k) else 1 := by
    funext g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FunAlg.signCocycle]
  rw [h', hα, show funPull k (id : ℤˣ → ℤˣ) = FunAlg.pull k id from rfl,
    ← FunAlg.id_eq_pull] at h
  exact h

variable {M : Type v} [Fintype M] [DecidableEq M] [Monoid M]

/-- If the function algebra of a finite monoid with a cocycle has an antipode, then every
element of the monoid has a left inverse. -/
theorem IsAntipode.exists_left_inv {ω : M → M → M → kˣ} {hω} {hn}
    {S : (M → k) →ₗ[k] (M → k)} {α β : M → k} (h : (ofCocycle ω hω hn).IsAntipode S α β)
    (g : M) : ∃ a, a * g = 1 := by
  by_contra hg
  rw [not_exists] at hg
  obtain ⟨-, -, h1, -, h3, -⟩ := h
  have hα : α g = 0 := by
    have h1' := congrFun (h1 (Pi.single 1 1)) g
    rw [FunAlg.mulInsertTwo_id_apply] at h1'
    have h0 : FunAlg.evalLast k (M → k) g ((ofCocycle ω hω hn).comul (Pi.single 1 1)) = 0 := by
      funext a
      rw [show (ofCocycle ω hω hn).comul = FunAlg.comul k (· * ·) from rfl]
      simp [hg a]
    rw [h0, map_zero] at h1'
    simpa [ofCocycle] using h1'.symm
  have h3' := congrFun h3 g
  rw [FunAlg.mulInsertThree_apply_eq, hα, zero_mul] at h3'
  exact zero_ne_one h3'

/-- The function algebra of the multiplicative monoid `ZMod 2` with associator `1` is a
quasi-bialgebra, indeed a bialgebra, that is not a quasi-Hopf algebra. -/
theorem not_isQuasiHopf_zmod_two :
    ¬ (ofMonoid k (ZMod 2)).IsQuasiHopf := by
  rintro ⟨S, α, β, h, -⟩
  obtain ⟨a, ha⟩ := h.exists_left_inv 0
  rw [mul_zero] at ha
  exact absurd ha (by decide)

/-- The function algebra of a finite monoid, with associator `1`, is a quasi-Hopf algebra
exactly when the monoid is a group. -/
theorem isQuasiHopf_ofMonoid_iff : (ofMonoid k M).IsQuasiHopf ↔ ∀ m : M, IsUnit m := by
  constructor
  · rintro ⟨S, α, β, h, -⟩ m
    obtain ⟨a, ha⟩ := h.exists_left_inv m
    obtain ⟨b, hb⟩ := h.exists_left_inv a
    have hbm : b = m := by
      calc b = b * (a * m) := by rw [ha, mul_one]
        _ = m := by rw [← mul_assoc, hb, one_mul]
    exact ⟨⟨m, a, hbm ▸ hb, ha⟩, rfl⟩
  · intro h
    let _ : Group M := groupOfIsUnit h
    exact isQuasiHopf_ofCocycle (k := k) (G := M) (fun _ _ _ => 1) (fun _ _ _ _ => by simp)
      fun _ _ => rfl

end NonExamples

section Twist

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The element `1 ⊗ 1` is a twist. -/
theorem isTwist_one (Q : QuasiBialgebra k H) : Q.IsTwist 1 := by
  constructor <;> simp

/-- The product of two twists is a twist. -/
theorem IsTwist.mul {Q : QuasiBialgebra k H} {J J' : (H ⊗[k] H)ˣ} (h : Q.IsTwist J)
    (h' : Q.IsTwist J') : Q.IsTwist (J * J') := by
  constructor
  · rw [Units.val_mul, map_mul, map_mul, h.1, h'.1, one_mul]
  · rw [Units.val_mul, map_mul, map_mul, h.2, h'.2, one_mul]

/-- The inverse of a twist is a twist. -/
theorem IsTwist.inv {Q : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} (h : Q.IsTwist J) :
    Q.IsTwist J⁻¹ := by
  have h1 := isTwist_one Q
  rw [← inv_mul_cancel J] at h1
  constructor
  · have := h1.1
    rw [Units.val_mul, map_mul, map_mul, h.1, mul_one] at this
    exact this
  · have := h1.2
    rw [Units.val_mul, map_mul, map_mul, h.2, mul_one] at this
    exact this

/-- Twisting by `1 ⊗ 1` does not change the associator. -/
theorem twistAssociator_one (Q : QuasiBialgebra k H) : Q.twistAssociator 1 = Q.associator := by
  simp [twistAssociator]

/-- The twist of a quasi-bialgebra by `1 ⊗ 1` is the quasi-bialgebra itself. -/
theorem isTwistBy_one_iff {Q Q' : QuasiBialgebra k H} : Q.IsTwistBy 1 Q' ↔ Q' = Q := by
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    refine ext_data (AlgHom.ext fun x => ?_) h2 (h4.trans (twistAssociator_one Q))
    simpa using h3 x
  · rintro rfl
    exact ⟨isTwist_one Q', rfl, fun x => by simp, (twistAssociator_one Q').symm⟩

/-- The twist of a quasi-bialgebra by a given element is unique. -/
theorem IsTwistBy.unique {Q Q' Q'' : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ}
    (h' : Q.IsTwistBy J Q') (h'' : Q.IsTwistBy J Q'') : Q' = Q'' :=
  ext_data (AlgHom.ext fun x => (h'.2.2.1 x).trans (h''.2.2.1 x).symm)
    (h'.2.1.trans h''.2.1.symm) (h'.2.2.2.trans h''.2.2.2.symm)

/-- The twisted quasi-bialgebra `H^J` of a quasi-bialgebra by a twist `J`: the same algebra
and counit, the comultiplication `x ↦ J⁻¹ * Δ x * J` and the twisted associator. The laws
are the general computation with the conjugated comultiplication. -/
def twist (Q : QuasiBialgebra k H) (J : (H ⊗[k] H)ˣ) (hJ : Q.IsTwist J) : QuasiBialgebra k H where
  comul := conjHom Q.comul J
  counit := Q.counit
  associator := Q.twistAssociator J
  comul_associator := twist_comul_associator Q.comul Q.associator J Q.comul_associator rfl
  pentagon := congrArg Units.val
    (twist_pentagon Q.comul Q.associator J Q.comul_associator Q.pentagon
      (Φ' := Q.twistAssociator J) rfl)
  counit_comul := twist_counit_comul Q.comul J Q.counit Q.counit_comul hJ.1
  comul_counit := twist_comul_counit Q.comul J Q.counit Q.comul_counit hJ.2
  counit_associator := twist_counit_associator Q.comul Q.associator J Q.counit Q.counit_comul
    Q.comul_counit Q.counit_associator hJ.1 hJ.2 (Φ' := Q.twistAssociator J) rfl

/-- For every quasi-bialgebra and every twist `J` the twisted data `J⁻¹ * Δ * J` and `Φ^J`
form a quasi-bialgebra again. -/
theorem isTwistBy_twist (Q : QuasiBialgebra k H) (J : (H ⊗[k] H)ˣ) (hJ : Q.IsTwist J) :
    Q.IsTwistBy J (twist Q J hJ) :=
  ⟨hJ, rfl, fun _ => rfl, rfl⟩

/-- Every twist `J` of a quasi-bialgebra `H` has a twisted quasi-bialgebra `H^J`, and by
`IsTwistBy.unique` exactly one. -/
theorem IsTwist.exists_isTwistBy {Q : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} (hJ : Q.IsTwist J) :
    ∃ Q' : QuasiBialgebra k H, Q.IsTwistBy J Q' :=
  ⟨twist Q J hJ, isTwistBy_twist Q J hJ⟩

/-- A twist of `H` exists for `J` exactly when `J` is a twist. -/
theorem exists_isTwistBy_iff {Q : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} :
    (∃ Q' : QuasiBialgebra k H, Q.IsTwistBy J Q') ↔ Q.IsTwist J :=
  ⟨fun ⟨_, h⟩ => h.1, IsTwist.exists_isTwistBy⟩

/-- Twisting by `J` and then by `K` is twisting by `J * K`. -/
theorem IsTwistBy.mul {Q Q₁ Q₂ : QuasiBialgebra k H} {J K : (H ⊗[k] H)ˣ}
    (h₁ : Q.IsTwistBy J Q₁) (h₂ : Q₁.IsTwistBy K Q₂) : Q.IsTwistBy (J * K) Q₂ := by
  have hK : Q.IsTwist K := ⟨h₁.2.1 ▸ h₂.1.1, h₁.2.1 ▸ h₂.1.2⟩
  have hΔ : Q₁.comul = conjHom Q.comul J := AlgHom.ext h₁.2.2.1
  refine ⟨IsTwist.mul h₁.1 hK, h₂.2.1.trans h₁.2.1, fun x => ?_, ?_⟩
  · rw [h₂.2.2.1, h₁.2.2.1, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  · rw [h₂.2.2.2]
    exact twist_twist Q.comul Q.associator J K h₁.2.2.2 (by rw [← hΔ]; rfl)

/-- Twisting `H^J` back by `J⁻¹` recovers `H`. -/
theorem IsTwistBy.inv {Q Q₁ : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} (h : Q.IsTwistBy J Q₁) :
    Q₁.IsTwistBy J⁻¹ Q := by
  have hJ : Q₁.IsTwist J⁻¹ :=
    ⟨h.2.1 ▸ (IsTwist.inv h.1).1, h.2.1 ▸ (IsTwist.inv h.1).2⟩
  obtain ⟨Q₂, h₂⟩ := IsTwist.exists_isTwistBy hJ
  have h₃ := h.mul h₂
  rw [mul_inv_cancel, isTwistBy_one_iff] at h₃
  exact h₃ ▸ h₂

end Twist

section TwistHom

variable {k : Type u} {H : Type v} {H' : Type w} [CommRing k] [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H']

/-- A homomorphism `f` of quasi-bialgebras sends twists `J` to twists `(f ⊗ f)(J)`. -/
theorem IsHom.isTwist_map {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} {f : H →ₐ[k] H'}
    {J : (H ⊗[k] H)ˣ} (hf : Q.IsHom Q' f) (hJ : Q.IsTwist J) :
    Q'.IsTwist (Units.map (Algebra.TensorProduct.map f f).toMonoidHom J) := by
  have h1 : ∀ x : H ⊗[k] H, Algebra.TensorProduct.lid k H'
      (Algebra.TensorProduct.map Q'.counit (AlgHom.id k H') (Algebra.TensorProduct.map f f x)) =
      f (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map Q.counit (AlgHom.id k H) x)) := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp [hf.2.1]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ x : H ⊗[k] H, Algebra.TensorProduct.rid k k H'
      (Algebra.TensorProduct.map (AlgHom.id k H') Q'.counit (Algebra.TensorProduct.map f f x)) =
      f (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit x)) := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp [hf.2.1]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact ⟨(h1 J.val).trans (by rw [hJ.1, map_one]), (h2 J.val).trans (by rw [hJ.2, map_one])⟩

/-- Twisting is functorial: a homomorphism `f : H → H'` of quasi-bialgebras is also a
homomorphism `H^J → H'^{(f ⊗ f)(J)}` of the twisted quasi-bialgebras. -/
theorem IsHom.twist {Q QJ : QuasiBialgebra k H} {Q' Q'J : QuasiBialgebra k H'}
    {f : H →ₐ[k] H'} {J : (H ⊗[k] H)ˣ} (hf : Q.IsHom Q' f) (h : Q.IsTwistBy J QJ)
    (h' : Q'.IsTwistBy (Units.map (Algebra.TensorProduct.map f f).toMonoidHom J) Q'J) :
    QJ.IsHom Q'J f := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [h'.2.2.1, h.2.2.1, hf.1, map_mul, map_mul]
    rfl
  · rw [h'.2.1, h.2.1, hf.2.1]
  · have key := map_twist Q.comul Q.associator J f Q'.comul hf.1 h.2.2.2
    rw [show Units.map (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f)
      f).toMonoidHom Q.associator = Q'.associator from Units.ext hf.2.2] at key
    exact (congrArg Units.val key).trans (congrArg Units.val h'.2.2.2).symm

end TwistHom

section Gauge

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- Conjugation by a unit `v`, as an algebra map: `x ↦ v * x * v⁻¹`. -/
def unitConj (v : Hˣ) : H →ₐ[k] H where
  toFun x := ↑v * x * ↑v⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- Gauge equivalent twists give isomorphic quasi-bialgebras: if
`J₂ = Δ(v) * J₁ * (v⁻¹ ⊗ v⁻¹)` for a unit `v` of `H`, then conjugation by `v` is a
homomorphism of quasi-bialgebras from `H^{J₁}` to `H^{J₂}`. -/
theorem isHom_unitConj_of_gauge {Q Q₁ Q₂ : QuasiBialgebra k H} {J₁ J₂ : (H ⊗[k] H)ˣ} (v : Hˣ)
    (h₁ : Q.IsTwistBy J₁ Q₁) (h₂ : Q.IsTwistBy J₂ Q₂)
    (hJ : J₂.val = Q.comul v * J₁.val * ((v⁻¹ : Hˣ) : H) ⊗ₜ[k] ((v⁻¹ : Hˣ) : H)) :
    Q₁.IsHom Q₂ (unitConj v) := by
  have hJ' : J₂ = Units.map Q.comul.toMonoidHom v * J₁ * (tmulUnits v v)⁻¹ := Units.ext hJ
  have hc : unitConj (k := k) v = conjHom (AlgHom.id k H) v⁻¹ := rfl
  have h2 : Algebra.TensorProduct.map (unitConj (k := k) v) (unitConj v) =
      conjHom (AlgHom.id k (H ⊗[k] H)) (tmulUnits v v)⁻¹ := by
    rw [hc, map_conjHom_conjHom, Algebra.TensorProduct.map_id]
    rfl
  have h3 : Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (unitConj (k := k) v) (unitConj v)) (unitConj v) =
      conjHom (AlgHom.id k ((H ⊗[k] H) ⊗[k] H)) (tmulUnits (tmulUnits v v) v)⁻¹ := by
    rw [h2, hc, map_conjHom_conjHom, Algebra.TensorProduct.map_id]
    rfl
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [h₂.2.2.1, h₁.2.2.1, h2, hJ']
    show _ * Q.comul (↑v * x * ↑v⁻¹) * _ = _
    rw [map_mul, map_mul]
    exact twist_gauge_comul_aux (Units.map Q.comul.toMonoidHom v) J₁ (tmulUnits v v)
      (Q.comul x)
  · rw [h₂.2.1, h₁.2.1]
    show Q.counit (↑v * x * ↑v⁻¹) = Q.counit x
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  · rw [h3, h₁.2.2.2, h₂.2.2.2]
    exact (congrArg Units.val
      (twist_gauge Q.comul Q.associator J₁ v (Q.comul_associator v) hJ')).symm

/-- Gauge equivalent twists give twist equivalent, indeed isomorphic, quasi-bialgebras. -/
theorem isTwistEquivalent_of_gauge {Q Q₁ Q₂ : QuasiBialgebra k H} {J₁ J₂ : (H ⊗[k] H)ˣ}
    (v : Hˣ) (h₁ : Q.IsTwistBy J₁ Q₁) (h₂ : Q.IsTwistBy J₂ Q₂)
    (hJ : J₂.val = Q.comul v * J₁.val * ((v⁻¹ : Hˣ) : H) ⊗ₜ[k] ((v⁻¹ : Hˣ) : H)) :
    Q₁.IsTwistEquivalent Q₂ :=
  ⟨1, Q₁, AlgEquiv.ofAlgHom (unitConj v) (unitConj v⁻¹)
      (AlgHom.ext fun x => by simp [unitConj, mul_assoc])
      (AlgHom.ext fun x => by simp [unitConj, mul_assoc]),
    isTwistBy_one_iff.2 rfl, isHom_unitConj_of_gauge v h₁ h₂ hJ⟩

end Gauge

section TwistAntipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- A twist of a quasi-bialgebra with an antipode has an antipode: if `(S, α, β)` is an
antipode of `H`, `J = ∑ aᵢ ⊗ bᵢ` and `J⁻¹ = ∑ āᵢ ⊗ b̄ᵢ`, then `S` with the elements
`∑ S aᵢ * α * bᵢ` and `∑ āᵢ * β * S b̄ᵢ` is an antipode of `H^J`. -/
theorem IsAntipode.twist {Q Q' : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} {S : H →ₗ[k] H}
    {α β : H} (hS : Q.IsAntipode S α β) (h : Q.IsTwistBy J Q') :
    Q'.IsAntipode S (mulInsertTwo S α LinearMap.id J.val)
      (mulInsertTwo LinearMap.id β S (J⁻¹).val) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hΔ : Q'.comul = conjHom Q.comul J := AlgHom.ext h.2.2.1
  refine ⟨h1, h2, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [hΔ, h.2.1]
    exact twist_antipode_left S α Q.comul Q.counit J h2 h3 a
  · rw [hΔ, h.2.1]
    exact twist_antipode_right S β Q.comul Q.counit J h2 h4 a
  · exact twist_antipode_mid S α β Q.comul Q.counit Q.associator J h2 h3 h4 h.1.1 h.1.2 h5
      h.2.2.2
  · exact twist_antipode_outer S α β Q.comul Q.counit Q.associator J h2 h1 h3 h4 h.1.1 h.1.2
      h6 h.2.2.2

/-- A twist of a quasi-Hopf algebra is a quasi-Hopf algebra. -/
theorem IsQuasiHopf.twist {Q Q' : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ} (hQ : Q.IsQuasiHopf)
    (h : Q.IsTwistBy J Q') : Q'.IsQuasiHopf := by
  obtain ⟨S, α, β, hS, hb⟩ := hQ
  exact ⟨S, _, _, hS.twist h, hb⟩

/-- Being a quasi-Hopf algebra is invariant under twisting by any twist `J`. -/
theorem isQuasiHopf_twist_iff (Q : QuasiBialgebra k H) (J : (H ⊗[k] H)ˣ) (hJ : Q.IsTwist J) :
    (twist Q J hJ).IsQuasiHopf ↔ Q.IsQuasiHopf :=
  ⟨fun h => h.twist (isTwistBy_twist Q J hJ).inv, fun h => h.twist (isTwistBy_twist Q J hJ)⟩

end TwistAntipode

section BialgebraTwist

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]

/-- Bialgebra twists: the twist `H^J` of a bialgebra `H` has associator `1`, so is a
bialgebra again, exactly when `J` satisfies the twist equation
`(id ⊗ Δ)(J) * (1 ⊗ J) = (Δ ⊗ id)(J) * (J ⊗ 1)`. -/
theorem twist_ofBialgebra_associator_eq_one_iff {J : (H ⊗[k] H)ˣ}
    (hJ : (ofBialgebra k H).IsTwist J) :
    (twist (ofBialgebra k H) J hJ).associator = 1 ↔
      comulLast H (Bialgebra.comulAlgHom k H) J.val *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H) J.val =
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) J.val *
          J.val ⊗ₜ[k] (1 : H) := by
  show (ofBialgebra k H).twistAssociator J = 1 ↔ _
  unfold twistAssociator
  rw [show (ofBialgebra k H).associator = 1 from rfl, mul_one, ← mul_inv_rev, mul_assoc,
    inv_mul_eq_one, Units.ext_iff]
  exact Iff.rfl

end BialgebraTwist

section BialgebraTwistAntipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Twisting a Hopf algebra by a bialgebra twist gives a Hopf algebra: let `S` be the antipode
of `H` and `J = ∑ aᵢ ⊗ bᵢ`, with inverse `∑ āᵢ ⊗ b̄ᵢ`, a twist whose twisted associator is
`1`. Then `∑ S aᵢ * bᵢ` and `∑ āᵢ * S b̄ᵢ` are inverse to each other, and the conjugate
`x ↦ (∑ āᵢ * S b̄ᵢ) * S x * (∑ S aᵢ * bᵢ)` of `S`, with `α = β = 1`, is an antipode of
`H^J`. -/
theorem isAntipode_twist_ofBialgebra {J : (H ⊗[k] H)ˣ} (hJ : (ofBialgebra k H).IsTwist J)
    (h : (twist (ofBialgebra k H) J hJ).associator = 1) :
    LinearMap.mul' k H (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id J.val) *
        LinearMap.mul' k H (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) J⁻¹.val) =
        1 ∧
      LinearMap.mul' k H (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) J⁻¹.val) *
        LinearMap.mul' k H (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id J.val) =
        1 ∧
      (twist (ofBialgebra k H) J hJ).IsAntipode
        (LinearMap.mulLeft k
            (LinearMap.mul' k H
              (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) J⁻¹.val)) ∘ₗ
          LinearMap.mulRight k
            (LinearMap.mul' k H
              (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id J.val)) ∘ₗ
          HopfAlgebra.antipode k) 1 1 := by
  have hA := (isAntipode_ofBialgebra k H).twist (isTwistBy_twist _ J hJ)
  have e1 : mulInsertTwo (HopfAlgebra.antipode k) (1 : H) LinearMap.id =
      LinearMap.mul' k H ∘ₗ TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id := by
    ext x y
    simp
  have e2 : mulInsertTwo LinearMap.id (1 : H) (HopfAlgebra.antipode k) =
      LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) := by
    ext x y
    simp
  rw [e1, e2] at hA
  simp only [LinearMap.comp_apply] at hA
  obtain ⟨-, -, -, -, h5, h6⟩ := id hA
  have h1 : (((twist (ofBialgebra k H) J hJ).associator : ((H ⊗[k] H) ⊗[k] H)ˣ) :
      (H ⊗[k] H) ⊗[k] H) = (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 := by
    rw [h]; rfl
  have h1' : (((twist (ofBialgebra k H) J hJ).associator⁻¹ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
      (H ⊗[k] H) ⊗[k] H) = (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 := by
    rw [h, inv_one]; rfl
  rw [h1, mulInsertThree_tmul] at h5
  rw [h1', mulInsertThree_tmul] at h6
  simp only [LinearMap.id_apply, HopfAlgebra.antipode_one, one_mul, mul_one] at h5 h6
  refine ⟨h6, h5, ?_⟩
  have hc := hA.conj_unit ⟨_, _, h5, h6⟩
  simp only [Units.val_mk, Units.inv_mk, h5] at hc
  exact hc

end BialgebraTwistAntipode

section FunTwist

variable {k : Type u} [CommRing k] [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M]
  [Monoid M]

/-- Twists of the function algebra of a finite monoid: the invertible element with values
`j a b` is a twist exactly when `j 1 a = 1 = j a 1` for all `a`. -/
theorem isTwist_unitTwo_iff (ω : M → M → M → kˣ) (hω) (hn) (j : M → M → kˣ) :
    (ofCocycle ω hω hn).IsTwist (funUnitTwo j) ↔ (∀ a, j 1 a = 1) ∧ ∀ a, j a 1 = 1 := by
  rw [show funUnitTwo j = FunAlg.unitTwo j from rfl]
  unfold IsTwist
  refine and_congr ?_ ?_
  · rw [show (ofCocycle ω hω hn).counit = FunAlg.counit k 1 from rfl,
      FunAlg.lid_map_counit_eq_one_iff]
    simp
  · rw [show (ofCocycle ω hω hn).counit = FunAlg.counit k 1 from rfl,
      FunAlg.rid_map_counit_eq_one_iff]
    simp

/-- Twisting the function algebra of a finite monoid with cocycle `ω` by the element with
values `j a b` gives the function algebra with the cocycle
`ω'(a, b, c) = j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)`. -/
theorem isTwistBy_unitTwo_iff (ω : M → M → M → kˣ) (hω) (hn) (ω' : M → M → M → kˣ) (hω')
    (hn') (j : M → M → kˣ) :
    (ofCocycle ω hω hn).IsTwistBy (funUnitTwo j) (ofCocycle ω' hω' hn') ↔
      ((∀ a, j 1 a = 1) ∧ ∀ a, j a 1 = 1) ∧
      ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b := by
  unfold IsTwistBy
  rw [isTwist_unitTwo_iff, show funUnitTwo j = FunAlg.unitTwo j from rfl]
  refine and_congr Iff.rfl ?_
  have h1 : (ofCocycle ω' hω' hn').counit = (ofCocycle ω hω hn).counit := rfl
  have h2 : ∀ x : M → k, (ofCocycle ω' hω' hn').comul x =
      (FunAlg.unitTwo j)⁻¹.val * (ofCocycle ω hω hn).comul x * (FunAlg.unitTwo j).val :=
    fun x => (FunAlg.units_inv_mul_mul _ _).symm
  have h3 : (ofCocycle ω hω hn).twistAssociator (FunAlg.unitTwo j) = FunAlg.unitThree
      fun a b c => (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b :=
    FunAlg.twist_unitThree (· * ·) ω j
  simp only [h1, h2, implies_true, true_and, h3]
  rw [show (ofCocycle ω' hω' hn').associator = FunAlg.unitThree ω' from rfl,
    FunAlg.unitThree_injective.eq_iff]
  simp only [funext_iff]

end FunTwist

section CompletedTwist

open AdicAlgebra

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H] {I : Ideal k}

/-- For a completed tensor product, too, the element `1 ⊗ 1` is a twist. -/
theorem isTwist_completed_one (ε : H →ₐ[k] k) :
    IsTwist.completed ε (1 : (completion I (H ⊗[k] H))ˣ) :=
  ⟨map_one _, map_one _⟩

/-- The product of two twists for a completed tensor product is a twist. -/
theorem isTwist_completed_mul {ε : H →ₐ[k] k} {J J' : (completion I (H ⊗[k] H))ˣ}
    (h : IsTwist.completed ε J) (h' : IsTwist.completed ε J') : IsTwist.completed ε (J * J') :=
  ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul],
    by rw [Units.val_mul, map_mul, h.2, h'.2, one_mul]⟩

/-- The inverse of a twist for a completed tensor product is a twist. -/
theorem isTwist_completed_inv {ε : H →ₐ[k] k} {J : (completion I (H ⊗[k] H))ˣ}
    (h : IsTwist.completed ε J) : IsTwist.completed ε J⁻¹ :=
  ⟨map_units_inv_eq_one _ J h.1, map_units_inv_eq_one _ J h.2⟩

/-- The twists for a quasi-bialgebra `Q` for a completed tensor product, such as a topological
quasi-bialgebra over `K⟦ℏ⟧`, are the elements by which it can be twisted: the element `J` is a twist
for the counit of `Q` exactly when `Q` has a twisted comultiplication `Δ'` and a twisted associator
`Φ'` by `J`. -/
theorem isTwist_completed_iff_exists_isTwistedBy (Q : AdicQuasiBialgebra I H)
    (J : (completion I (H ⊗[k] H))ˣ) :
    IsTwist.completed Q.counit J ↔ ∃ Δ' Φ', Q.IsTwistedBy J Δ' Φ' :=
  ⟨fun h => ⟨conjHom Q.comul J, _, h.1, h.2, fun _ => rfl, rfl⟩,
    fun ⟨_, _, h⟩ => ⟨h.counit_left, h.counit_right⟩⟩

/-- The two kinds of twist agree: when `H` is separated for the ideal `I`, an invertible element
`J` of `H ⊗ H` is a twist for a quasi-bialgebra over `k` exactly when its image in `H ⊗̂ H` is a
twist for the counit. -/
theorem isTwist_completed_map_of_iff [IsHausdorff I H] (Q : QuasiBialgebra k H)
    (J : (H ⊗[k] H)ˣ) :
    IsTwist.completed Q.counit (Units.map (of I (H ⊗[k] H)).toMonoidHom J) ↔ Q.IsTwist J := by
  have key : ∀ f : H ⊗[k] H →ₐ[k] H, map I f (of I (H ⊗[k] H) J.val) = 1 ↔ f J.val = 1 :=
    fun f => by rw [map_of, ← map_one (of I H), (of_injective I H).eq_iff]
  exact and_congr (key _) (key _)

/-- For `I = ⊥` nothing is completed: the twists are the images of the twists in `H ⊗ H`, each of
exactly one. -/
theorem isTwist_completed_bot_iff (Q : QuasiBialgebra k H)
    (J : (completion (⊥ : Ideal k) (H ⊗[k] H))ˣ) :
    IsTwist.completed Q.counit J ↔ ∃! J₀ : (H ⊗[k] H)ˣ, Q.IsTwist J₀ ∧
      Units.map (of (⊥ : Ideal k) (H ⊗[k] H)).toMonoidHom J₀ = J := by
  constructor
  · intro hJ
    have e : Units.map (of (⊥ : Ideal k) (H ⊗[k] H)).toMonoidHom
        (Units.map (ofEquiv (⊥ : Ideal k) (H ⊗[k] H)).symm.toAlgHom.toMonoidHom J) = J :=
      Units.ext ((ofEquiv (⊥ : Ideal k) (H ⊗[k] H)).apply_symm_apply J.val)
    refine ⟨_, ⟨(isTwist_completed_map_of_iff Q _).1 (e.symm ▸ hJ), e⟩, ?_⟩
    rintro J' ⟨-, h'⟩
    exact Units.map_injective (of_injective (⊥ : Ideal k) (H ⊗[k] H)) (h'.trans e.symm)
  · rintro ⟨J₀, ⟨h, rfl⟩, -⟩
    exact (isTwist_completed_map_of_iff Q J₀).2 h

/-- At the unit ideal the completion is the zero ring, and its only element is a twist. -/
theorem isTwist_completed_top (ε : H →ₐ[k] k) (J : (completion (⊤ : Ideal k) (H ⊗[k] H))ˣ) :
    J = 1 ∧ IsTwist.completed ε J := by
  have h : ∀ n, Subsingleton ((H ⊗[k] H) ⧸ powIdeal (⊤ : Ideal k) (H ⊗[k] H) n) := fun n =>
    Ideal.Quotient.subsingleton_iff.2 (by rw [powIdeal, Ideal.top_pow, Ideal.map_top])
  have hJ : J = 1 := Units.ext (completion_ext _ _ fun n => (h n).elim _ _)
  exact ⟨hJ, hJ ▸ isTwist_completed_one ε⟩

/-- A twist `J` in `H ⊗̂ H` read modulo the powers of `I`: if the element `s n` of `H ⊗ H`
represents `J` modulo `Iⁿ`, then `J` is a twist exactly when `(ε ⊗ id)(s n)` and `(id ⊗ ε)(s n)`
are congruent to `1` modulo `Iⁿ` for all `n`. -/
theorem isTwist_completed_iff_forall (ε : H →ₐ[k] k) (J : (completion I (H ⊗[k] H))ˣ)
    (s : ℕ → H ⊗[k] H)
    (hs : ∀ n, J.val.1 n = Ideal.Quotient.mk (powIdeal I (H ⊗[k] H) n) (s n)) :
    IsTwist.completed ε J ↔ ∀ n,
      Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map ε (AlgHom.id k H) (s n)) -
        1 ∈ powIdeal I H n ∧
      Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H) ε (s n)) -
        1 ∈ powIdeal I H n := by
  have key : ∀ f : H ⊗[k] H →ₐ[k] H,
      map I f J.val = 1 ↔ ∀ n, f (s n) - 1 ∈ powIdeal I H n := fun f => by
    refine ⟨fun h n => ?_, fun h => completion_ext I H fun n => ?_⟩
    · have h' := map_apply_mk I f J.val n (s n) (hs n)
      rw [h] at h'
      exact (Ideal.Quotient.eq (I := powIdeal I H n)).1 h'.symm
    · rw [map_apply_mk I f J.val n (s n) (hs n)]
      exact (Ideal.Quotient.eq (I := powIdeal I H n)).2 (h n)
  exact (and_congr (key _) (key _)).trans forall_and.symm

/-- The completed tensor product is the `I`-adic completion of `H ⊗ H` in Mathlib: the invertible
element `J` is a twist exactly when the linear maps `ε ⊗ id` and `id ⊗ ε` from `H ⊗ H` to `H`,
extended to Mathlib's completions, send it to the image of `1`. -/
theorem isTwist_completed_iff_adicCompletion (ε : H →ₐ[k] k) (J : (completion I (H ⊗[k] H))ˣ) :
    IsTwist.completed ε J ↔
      AdicCompletion.map I ((TensorProduct.lid k H).toLinearMap ∘ₗ ε.toLinearMap.rTensor H)
          (completionEquiv I (H ⊗[k] H) J.val) = AdicCompletion.of I H 1 ∧
        AdicCompletion.map I ((TensorProduct.rid k H).toLinearMap ∘ₗ ε.toLinearMap.lTensor H)
          (completionEquiv I (H ⊗[k] H) J.val) = AdicCompletion.of I H 1 := by
  have key : ∀ (f : H ⊗[k] H →ₐ[k] H) (g : H ⊗[k] H →ₗ[k] H), (∀ x, g x = f x) →
      (map I f J.val = 1 ↔ AdicCompletion.map I g
        (completionEquiv I (H ⊗[k] H) J.val) = AdicCompletion.of I H 1) := fun f g h => by
    have e : completionEquiv I H (map I f J.val) =
        AdicCompletion.map I g (completionEquiv I (H ⊗[k] H) J.val) := by
      refine AdicCompletion.ext fun n => ?_
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (J.val.1 n)
      rw [completionEquiv_val, map_apply_mk I f J.val n s hs.symm, AdicCompletion.map_val_apply,
        completionEquiv_val, ← hs, quotientEquiv_mk, quotientEquiv_mk, ← h]
      rfl
    rw [← e, ← completionEquiv_of, (completionEquiv I H).injective.eq_iff, map_one]
  exact and_congr (key _ _ fun _ => rfl) (key _ _ fun _ => rfl)

/-- For `a` in `I` and `x`, `y` in `H`, the element `1 - a • x ⊗ y` of `H ⊗ H` is invertible in
the completion. It is a twist exactly when the elements `a • ε x • y` and `a • ε y • x` of `H`
vanish in the completion of `H`. -/
theorem isTwist_completed_one_sub_iff (ε : H →ₐ[k] k) {a : k} (ha : a ∈ I) (x y : H) :
    IsTwist.completed ε (isUnit_of_one_sub_smul I (H ⊗[k] H) ha (x ⊗ₜ[k] y)).unit ↔
      of I H (a • ε x • y) = 0 ∧ of I H (a • ε y • x) = 0 := by
  have key : ∀ f : H ⊗[k] H →ₐ[k] H, map I f (of I (H ⊗[k] H) (1 - a • x ⊗ₜ[k] y)) = 1 ↔
      of I H (a • f (x ⊗ₜ[k] y)) = 0 := fun f => by
    rw [map_of, map_sub, map_one, map_smul, map_sub, map_one, sub_eq_self]
  refine and_congr ((key _).trans ?_) ((key _).trans ?_)
  · simp
  · simp

end CompletedTwist

section FormalTwist

open AdicAlgebra FormalTwist

variable {k : Type u} [CommRing k] {I : Ideal k}

/-- A twist for a completed tensor product. Let `k[g]` be the bialgebra of polynomials in a
group-like element `g`. For `a` in `I` the element `1 - a • (g - 1) ⊗ (g - 1)` of `k[g] ⊗ k[g]`
is invertible in the completion, and it is a twist. -/
theorem isTwist_completed_formalTwist {a : k} (ha : a ∈ I) :
    IsTwist.completed (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))
      (FormalTwist.twist I ha) :=
  ⟨map_lid_counit_twist I ha, map_rid_counit_twist I ha⟩

/-- The inverse of the twist `1 - a • (g - 1) ⊗ (g - 1)`, the sum of a geometric series, is not
the image of an element of `k[g] ⊗ k[g]`, when `k` is a domain and separated for `I` and `a` is
not `0`. -/
theorem of_ne_formalTwist_inv [IsDomain k] [IsHausdorff I k] {a : k} (ha : a ∈ I) (h0 : a ≠ 0)
    (s : MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ)) :
    of I _ s ≠ ((FormalTwist.twist I ha)⁻¹).val := by
  intro h
  have h1 : of I _ ((1 - a • elt k) * s) = of I _ 1 := by
    rw [map_mul, h, ← twist_val I ha, Units.mul_inv, map_one]
  have h2 := map_sub_mem_powIdeal_of_of_eq I (toPolynomial k) h1
  have h3 : toPolynomial k ((1 - a • elt k) * s) = 1 := by
    rw [← sub_eq_zero]
    refine Polynomial.ext fun m => IsHausdorff.haus ‹IsHausdorff I k› _ fun n => ?_
    have h4 := h2 n
    rw [powIdeal, Polynomial.algebraMap_eq, Ideal.mem_map_C_iff, map_one] at h4
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact h4 m
  rw [map_mul] at h3
  have h5 := Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ h3)
  rw [toPolynomial_one_sub_smul_elt, Polynomial.natDegree_linear h0] at h5
  exact one_ne_zero h5

/-- The element `a • (g - 1)` of `k[g]` does not vanish in the completion, when `k` is separated
for `I` and `a` is not `0`. -/
theorem of_smul_g_sub_one_ne_zero [IsHausdorff I k] {a : k} (h0 : a ≠ 0) :
    of I (MonoidAlgebra k (Multiplicative ℕ)) (a • (g k - 1)) ≠ 0 := by
  intro h
  refine h0 (IsHausdorff.haus ‹IsHausdorff I k› _ fun n => ?_)
  have h1 := map_sub_mem_powIdeal_of_of_eq I (evalAt k Polynomial.X) (h.trans (map_zero _).symm) n
  rw [map_smul, evalAt_g_sub_one, map_zero, sub_zero, powIdeal, Polynomial.algebraMap_eq,
    Ideal.mem_map_C_iff] at h1
  have h2 := h1 1
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  simpa [Polynomial.coeff_one] using h2

/-- Both equations are needed for a completed tensor product. For `a ≠ 0` in `I` the elements
`1 - a • g ⊗ (g - 1)` and `1 - a • (g - 1) ⊗ g` are invertible in the completion of
`k[g] ⊗ k[g]` and satisfy one of the equations each; they are no twists. -/
theorem not_isTwist_completed_one_sub [IsHausdorff I k] {a : k} (ha : a ∈ I) (h0 : a ≠ 0) :
    ¬ IsTwist.completed (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))
        (isUnit_of_one_sub_smul I _ ha (g k ⊗ₜ[k] (g k - 1))).unit ∧
      ¬ IsTwist.completed (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))
        (isUnit_of_one_sub_smul I _ ha ((g k - 1) ⊗ₜ[k] g k)).unit := by
  have h1 : Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)) (g k) = 1 := counit_g k
  rw [isTwist_completed_one_sub_iff _ ha, isTwist_completed_one_sub_iff _ ha, h1, one_smul]
  exact ⟨fun h => of_smul_g_sub_one_ne_zero h0 h.1, fun h => of_smul_g_sub_one_ne_zero h0 h.2⟩

/-- A twist for a completed tensor product need not be a finite sum of tensors. For the bialgebra
`A = ℚ⟦ℏ⟧[g]` of polynomials in a group-like element `g`, the `ℏ`-adic completion of `A ⊗ A` has
a twist that is not the image of an element of `A ⊗ A`. -/
theorem exists_isTwist_completed_powerSeries :
    ∃ J : (completion (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ) ⊗[PowerSeries ℚ]
          MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ)))ˣ,
      IsTwist.completed (Bialgebra.counitAlgHom (PowerSeries ℚ)
        (MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ))) J ∧
      ∀ s, of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _ s ≠ J.val := by
  have _ : IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) (PowerSeries ℚ) := by
    refine IsHausdorff.of_isDomain _ ?_
    rw [Ne, Ideal.span_singleton_eq_top]
    exact PowerSeries.X_prime.not_isUnit
  have ha := Ideal.mem_span_singleton_self (PowerSeries.X : PowerSeries ℚ)
  exact ⟨_, isTwist_completed_inv (isTwist_completed_formalTwist ha),
    of_ne_formalTwist_inv ha PowerSeries.X_ne_zero⟩

end FormalTwist

section Equivalent

variable {k : Type u} {H : Type v} {H' : Type w} [CommRing k] [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H']

/-- Every quasi-bialgebra is twist equivalent to itself. -/
theorem IsTwistEquivalent.refl (Q : QuasiBialgebra k H) : Q.IsTwistEquivalent Q :=
  ⟨1, Q, AlgEquiv.refl, isTwistBy_one_iff.2 rfl, isHom_id Q⟩

/-- Isomorphic quasi-bialgebras are twist equivalent. -/
theorem isTwistEquivalent_of_isHom {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    (e : H ≃ₐ[k] H') (h : Q.IsHom Q' e.toAlgHom) : Q.IsTwistEquivalent Q' :=
  ⟨1, Q, e, isTwistBy_one_iff.2 rfl, h⟩

/-- A twist of a quasi-bialgebra is twist equivalent to it. -/
theorem IsTwistBy.isTwistEquivalent {Q Q' : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ}
    (h : Q.IsTwistBy J Q') : Q.IsTwistEquivalent Q' :=
  ⟨J, Q', AlgEquiv.refl, h, isHom_id Q'⟩

/-- Twist equivalence is symmetric: if `H'` is isomorphic to `H^J` then `H` is isomorphic to
the twist of `H'` by the image of `J⁻¹`. -/
theorem IsTwistEquivalent.symm {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    (h : Q.IsTwistEquivalent Q') : Q'.IsTwistEquivalent Q := by
  obtain ⟨J, QJ, e, hJ, he⟩ := h
  have hinv := hJ.inv
  obtain ⟨Q'', h''⟩ := IsTwist.exists_isTwistBy (he.isTwist_map hinv.1)
  exact ⟨_, Q'', e.symm, h'', (he.twist hinv h'').symm⟩

/-- Twist equivalence is transitive. -/
theorem IsTwistEquivalent.trans {H'' : Type*} [Ring H''] [Algebra k H'']
    {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} {Q'' : QuasiBialgebra k H''}
    (h : Q.IsTwistEquivalent Q') (h' : Q'.IsTwistEquivalent Q'') : Q.IsTwistEquivalent Q'' := by
  obtain ⟨J, QJ, e, hJ, he⟩ := h
  obtain ⟨K, QK, e', hK, he'⟩ := h'
  obtain ⟨R, hR⟩ := IsTwist.exists_isTwistBy (he.symm.isTwist_map hK.1)
  have hKK : Units.map (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).toMonoidHom
      (Units.map (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).toMonoidHom K) =
      K :=
    Units.ext ((Algebra.TensorProduct.congr e e).apply_symm_apply K.val)
  have hRK : R.IsHom QK e.toAlgHom := he.twist hR (hKK.symm ▸ hK)
  exact ⟨_, R, e.trans e', hJ.mul hR, he'.comp hRK⟩

/-- An algebra isomorphism acts injectively on triple tensor powers. -/
theorem map_map_injective (e : H ≃ₐ[k] H') : Function.Injective
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) e.toAlgHom) :=
  (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr e e) e).injective

/-- An algebra map `e` carries `∑ f a * x * g b` to the same sum for the images under `e`. -/
theorem map_mulInsertTwo (e : H →ₐ[k] H') {f g : H →ₗ[k] H} {f' g' : H' →ₗ[k] H'}
    (hf : ∀ a, f' (e a) = e (f a)) (hg : ∀ a, g' (e a) = e (g a)) (x : H) (z : H ⊗[k] H) :
    mulInsertTwo f' (e x) g' (Algebra.TensorProduct.map e e z) = e (mulInsertTwo f x g z) := by
  induction z with
  | zero => simp
  | tmul a b => simp [hf, hg]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An algebra map `e` carries `∑ f a * x * g b * y * h c` to the same sum for the images
under `e`. -/
theorem map_mulInsertThree (e : H →ₐ[k] H') {f g h : H →ₗ[k] H} {f' g' h' : H' →ₗ[k] H'}
    (hf : ∀ a, f' (e a) = e (f a)) (hg : ∀ a, g' (e a) = e (g a))
    (hh : ∀ a, h' (e a) = e (h a)) (x y : H) (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree f' (e x) g' (e y) h'
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map e e) e z) =
      e (mulInsertThree f x g y h z) := by
  induction z with
  | zero => simp
  | tmul w c =>
    rw [Algebra.TensorProduct.map_tmul, mulInsertThree_tmul_right, mulInsertThree_tmul_right,
      map_mulInsertTwo e hf hg, hh, map_mul, map_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An isomorphism `e` of quasi-bialgebras carries antipodes to antipodes: if `(S, α, β)` is
an antipode of `H`, then `(e ∘ S ∘ e⁻¹, e α, e β)` is an antipode of `H'`. -/
theorem IsAntipode.map {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} {e : H ≃ₐ[k] H'}
    (he : Q.IsHom Q' e.toAlgHom) {S : H →ₗ[k] H} {α β : H} (h : Q.IsAntipode S α β) :
    Q'.IsAntipode (e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap) (e α) (e β) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hS : ∀ a, (e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap) (e.toAlgHom a) =
      e.toAlgHom (S a) := fun a => by simp
  have hid : ∀ a, (LinearMap.id : H' →ₗ[k] H') (e.toAlgHom a) =
      e.toAlgHom ((LinearMap.id : H →ₗ[k] H) a) := fun a => rfl
  have hΦ : Q'.associator = Units.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) e.toAlgHom).toMonoidHom Q.associator :=
    Units.ext he.2.2.symm
  refine ⟨by simp [h1], fun a b => by simp [h2], fun a => ?_, fun a => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    have := map_mulInsertTwo e.toAlgHom hS hid α (Q.comul a)
    rw [← he.1 a, h3 a] at this
    rw [show e a = e.toAlgHom a from rfl, he.2.1 a]
    simpa using this
  · obtain ⟨a, rfl⟩ := e.surjective a
    have := map_mulInsertTwo e.toAlgHom hid hS β (Q.comul a)
    rw [← he.1 a, h4 a] at this
    rw [show e a = e.toAlgHom a from rfl, he.2.1 a]
    simpa using this
  · have := map_mulInsertThree e.toAlgHom hid hS hid β α Q.associator.val
    rw [he.2.2, h5] at this
    simpa using this
  · have := map_mulInsertThree e.toAlgHom hS hid hS α β Q.associator⁻¹.val
    rw [h6] at this
    rw [hΦ, ← map_inv]
    simpa using this

/-- Isomorphic quasi-bialgebras are quasi-Hopf algebras together. -/
theorem IsHom.isQuasiHopf_iff {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    {e : H ≃ₐ[k] H'} (he : Q.IsHom Q' e.toAlgHom) : Q.IsQuasiHopf ↔ Q'.IsQuasiHopf := by
  constructor
  · rintro ⟨S, α, β, hS, hb⟩
    exact ⟨_, _, _, hS.map he, e.bijective.comp (hb.comp e.symm.bijective)⟩
  · rintro ⟨S, α, β, hS, hb⟩
    exact ⟨_, _, _, hS.map he.symm, e.symm.bijective.comp (hb.comp e.symm.symm.bijective)⟩

/-- Being a quasi-Hopf algebra is a property of the twist equivalence class: of two twist
equivalent quasi-bialgebras, one is a quasi-Hopf algebra exactly when the other is. -/
theorem IsTwistEquivalent.isQuasiHopf_iff {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    (h : Q.IsTwistEquivalent Q') : Q.IsQuasiHopf ↔ Q'.IsQuasiHopf := by
  obtain ⟨J, QJ, e, hJ, he⟩ := h
  exact (Iff.intro (fun hQ => hQ.twist hJ) fun hQ => hQ.twist hJ.inv).trans he.isQuasiHopf_iff

/-- The source's notion given back: twist equivalence is the least transitive relation that holds
between a quasi-bialgebra and its twists `H^J`, which keep the algebra fixed, and between isomorphic
quasi-bialgebras. -/
theorem isTwistEquivalent_iff_forall_relation {A B : Type v} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {Q : QuasiBialgebra k A} {Q' : QuasiBialgebra k B} :
    Q.IsTwistEquivalent Q' ↔
      ∀ r : ∀ {A B : Type v} [Ring A] [Algebra k A] [Ring B] [Algebra k B],
          QuasiBialgebra k A → QuasiBialgebra k B → Prop,
        (∀ {A B C : Type v} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
          (P : QuasiBialgebra k A) (P' : QuasiBialgebra k B) (P'' : QuasiBialgebra k C),
            r P P' → r P' P'' → r P P'') →
        (∀ {A : Type v} [Ring A] [Algebra k A] (P P' : QuasiBialgebra k A) (J : (A ⊗[k] A)ˣ),
            P.IsTwistBy J P' → r P P') →
        (∀ {A B : Type v} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (P : QuasiBialgebra k A)
          (P' : QuasiBialgebra k B) (e : A ≃ₐ[k] B), P.IsHom P' e.toAlgHom → r P P') →
        r Q Q' := by
  refine ⟨?_, fun h => h (fun P P' => P.IsTwistEquivalent P')
    (fun _ _ _ => IsTwistEquivalent.trans) (fun _ _ _ => IsTwistBy.isTwistEquivalent)
    fun _ _ => isTwistEquivalent_of_isHom⟩
  rintro ⟨J, QJ, e, hJ, he⟩ r ht h₁ h₂
  exact ht _ _ _ (h₁ _ _ J hJ) (h₂ _ _ e he)

end Equivalent

section FunEquivalent

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The quasi-bialgebra `signQuasiBialgebra k` is not twist equivalent to the same algebra
with associator `1`, when `-1 ≠ 1` in `k`: the cocycle is not a coboundary. -/
theorem not_isTwistEquivalent_sign (h : (-1 : k) ≠ 1) :
    ¬ (signQuasiBialgebra k).IsTwistEquivalent (ofMonoid k ℤˣ) := by
  rintro ⟨J, QJ, e, ⟨hJ, -, -, hΦ⟩, -, -, hassoc⟩
  obtain ⟨j, rfl⟩ : ∃ j, J = FunAlg.unitTwo j := ⟨_, FunAlg.eq_unitTwo J⟩
  obtain ⟨hj1, hj2⟩ := (isTwist_unitTwo_iff _ _ _ j).1 hJ
  have hΦ' := hΦ.trans (FunAlg.twist_unitThree (· * ·) (FunAlg.signCocycle k) j)
  rw [ofMonoid_associator, Units.val_one] at hassoc
  have h2 : QJ.associator.val = 1 :=
    map_map_injective e (hassoc.trans (map_one _).symm)
  have h3 := congrArg (FunAlg.evalThree k (-1) (-1) (-1)) h2
  rw [hΦ'] at h3
  simp [FunAlg.signCocycle, hj1, hj2] at h3
  exact h h3

variable {M : Type v} [Fintype M] [DecidableEq M] [Monoid M]

/-- Function algebras of a finite monoid whose cocycles differ by the coboundary of a
normalised 2-cochain `j` are twist equivalent. -/
theorem isTwistEquivalent_of_coboundary (ω : M → M → M → kˣ) (hω) (hn)
    (ω' : M → M → M → kˣ) (hω') (hn') (j : M → M → kˣ) (hj₁ : ∀ a, j 1 a = 1)
    (hj₂ : ∀ a, j a 1 = 1)
    (h : ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b) :
    (ofCocycle ω hω hn).IsTwistEquivalent (ofCocycle ω' hω' hn') :=
  ((isTwistBy_unitTwo_iff ω hω hn ω' hω' hn' j).2 ⟨⟨hj₁, hj₂⟩, h⟩).isTwistEquivalent

end FunEquivalent

section CompletedEquivalent

open AdicAlgebra AdicQuasiBialgebra

variable {k : Type u} {H : Type v} {H' : Type w} [CommRing k] [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H'] {I : Ideal k}

/-- For a completed tensor product, too, a quasi-bialgebra `Q` is twist equivalent to its twists:
to the quasi-bialgebras `P` that have its counit and the twisted comultiplication and associator. -/
theorem isTwistEquivalent_completed_of_isTwistedBy {Q P : AdicQuasiBialgebra I H}
    {J : (completion I (H ⊗[k] H))ˣ} (hε : P.counit = Q.counit)
    (h : Q.IsTwistedBy J P.comul P.associator.val) : IsTwistEquivalent.completed Q P :=
  FurtherNotions.AdicTwist.completed_of_isTwistedBy hε h

/-- Twist equivalence for a completed tensor product is reflexive. -/
theorem isTwistEquivalent_completed_refl (Q : AdicQuasiBialgebra I H) :
    IsTwistEquivalent.completed Q Q :=
  FurtherNotions.AdicTwist.completed_refl Q

/-- Twist equivalence for a completed tensor product is symmetric. -/
theorem isTwistEquivalent_completed_symm {Q : AdicQuasiBialgebra I H}
    {Q' : AdicQuasiBialgebra I H'} (h : IsTwistEquivalent.completed Q Q') :
    IsTwistEquivalent.completed Q' Q :=
  FurtherNotions.AdicTwist.completed_symm h

/-- Twist equivalence for a completed tensor product is transitive. -/
theorem isTwistEquivalent_completed_trans {H'' : Type*} [Ring H''] [Algebra k H'']
    {Q : AdicQuasiBialgebra I H} {Q' : AdicQuasiBialgebra I H'} {Q'' : AdicQuasiBialgebra I H''}
    (h : IsTwistEquivalent.completed Q Q') (h' : IsTwistEquivalent.completed Q' Q'') :
    IsTwistEquivalent.completed Q Q'' :=
  FurtherNotions.AdicTwist.completed_trans h h'

/-- For `I = ⊥` nothing is completed, and twist equivalence for the completed tensor product is
twist equivalence of quasi-bialgebras over `k`. -/
theorem isTwistEquivalent_completed_bot_iff (Q : QuasiBialgebra k H) (Q' : QuasiBialgebra k H') :
    IsTwistEquivalent.completed (ofQuasiBialgebra ⊥ Q) (ofQuasiBialgebra ⊥ Q') ↔
      Q.IsTwistEquivalent Q' :=
  FurtherNotions.AdicTwist.completed_ofQuasiBialgebra_iff ⊥

/-- Quasi-bialgebras over `k` that are twist equivalent are so for every completed tensor
product. -/
theorem IsTwistEquivalent.completed_ofQuasiBialgebra {Q : QuasiBialgebra k H}
    {Q' : QuasiBialgebra k H'} (h : Q.IsTwistEquivalent Q') (I : Ideal k) :
    IsTwistEquivalent.completed (ofQuasiBialgebra I Q) (ofQuasiBialgebra I Q') :=
  FurtherNotions.AdicTwist.completed_ofQuasiBialgebra I h

/-- The two relations also agree for quasi-bialgebras of finite rank over a complete ring, such as
`K⟦ℏ⟧` with the ideal `(ℏ)`: a tensor product of finite free modules is complete already. -/
theorem isTwistEquivalent_completed_iff_of_free [IsAdicComplete I k] [Module.Free k H]
    [Module.Finite k H] (Q : QuasiBialgebra k H) (Q' : QuasiBialgebra k H') :
    IsTwistEquivalent.completed (ofQuasiBialgebra I Q) (ofQuasiBialgebra I Q') ↔
      Q.IsTwistEquivalent Q' :=
  FurtherNotions.AdicTwist.completed_ofQuasiBialgebra_iff_of_free I

/-- Over `ℚ⟦ℏ⟧` the quasi-bialgebra `signQuasiBialgebra` is not twist equivalent to the same algebra
with associator `1` for the `ℏ`-adically completed tensor product. -/
theorem not_isTwistEquivalent_completed_sign :
    ¬ IsTwistEquivalent.completed
      (ofQuasiBialgebra (Ideal.span {PowerSeries.X}) (signQuasiBialgebra (PowerSeries ℚ)))
      (ofQuasiBialgebra (Ideal.span {PowerSeries.X}) (ofMonoid (PowerSeries ℚ) ℤˣ)) := by
  rw [isTwistEquivalent_completed_iff_of_free]
  refine not_isTwistEquivalent_sign fun h => ?_
  have h' := congrArg PowerSeries.constantCoeff h
  norm_num at h'

/-- Twist equivalence of topological quasi-bialgebras, where nothing need be a finite sum of
tensors. Over `ℚ⟦ℏ⟧` the bialgebra of noncommutative polynomials in two group-like elements is twist
equivalent, for the `ℏ`-adically completed tensor product, to a quasi-bialgebra whose
comultiplication has a value that is no finite sum of tensors, and whose associator is none. -/
theorem exists_isTwistEquivalent_completed_powerSeries :
    ∃ P : AdicQuasiBialgebra (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (MonoidAlgebra (PowerSeries ℚ) (FreeMonoid (Fin 2))),
      IsTwistEquivalent.completed (AdicQuasiBialgebra.ofBialgebra _
          (MonoidAlgebra (PowerSeries ℚ) (FreeMonoid (Fin 2)))) P ∧
        (∃ x, P.comul x ∉ Set.range (of _ _)) ∧ P.associator.val ∉ Set.range (of _ _) := by
  obtain ⟨P, h, h₁, h₂⟩ := FurtherNotions.AdicTwist.exists_completed_infinite_sums
    (Ideal.mem_span_singleton_self (PowerSeries.X : PowerSeries ℚ)) PowerSeries.X_ne_zero
  exact ⟨P, h, ⟨_, h₁⟩, h₂⟩

end CompletedEquivalent

section Three

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The 2-cochain on the cyclic group of order three, written multiplicatively, with value
`t` at the pair (generator, its square) and `1` elsewhere. -/
def threeCochain (t : kˣ) (a b : Multiplicative (ZMod 3)) : kˣ :=
  if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 2 then t else 1

/-- The function algebra of the cyclic group of order three with the associator obtained
from `1` by twisting with the 2-cochain `threeCochain t`. -/
def twistedThree (t : kˣ) : QuasiBialgebra k (Multiplicative (ZMod 3) → k) :=
  ofCocycle (fun a b c => (threeCochain t b c)⁻¹ * (threeCochain t a (b * c))⁻¹ *
      1 * threeCochain t (a * b) c * threeCochain t a b)
    (FunAlg.cocycle_twist (ω := fun _ _ _ => 1) (fun _ _ _ _ => by simp) fun _ _ _ => rfl)
    (FunAlg.normalised_twist (ω := fun _ _ _ => 1) (fun _ _ => rfl)
      (FunAlg.cochainThree_one_left t) (FunAlg.cochainThree_one_right t) fun _ _ _ => rfl)

/-- The function algebra of the cyclic group of order three with associator `1` is twist
equivalent to `twistedThree t`. -/
theorem isTwistEquivalent_twistedThree (t : kˣ) :
    (ofMonoid k (Multiplicative (ZMod 3))).IsTwistEquivalent (twistedThree t) :=
  isTwistEquivalent_of_coboundary _ _ _ _ _ _ (threeCochain t)
    (FunAlg.cochainThree_one_left t) (FunAlg.cochainThree_one_right t) fun _ _ _ => rfl

/-- For `t ≠ 1` the two are not isomorphic as quasi-bialgebras: the associator of
`twistedThree t` has the value `t⁻¹` at the triple (generator, generator, generator). So
twist equivalence is coarser than isomorphism. -/
theorem not_isHom_twistedThree (t : kˣ) (ht : t ≠ 1)
    (e : (Multiplicative (ZMod 3) → k) ≃ₐ[k] (Multiplicative (ZMod 3) → k)) :
    ¬ (ofMonoid k (Multiplicative (ZMod 3))).IsHom (twistedThree t) e.toAlgHom := by
  rintro ⟨-, -, h3⟩
  rw [ofMonoid_associator, Units.val_one, map_one] at h3
  have h4 := congrArg (FunAlg.evalThree k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)) h3
  have h5 : (Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 2 := by decide
  have h6 : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
  have h7 : (Multiplicative.ofAdd (2 : ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  rw [show ((twistedThree t).associator :
      ((Multiplicative (ZMod 3) → k) ⊗[k] (Multiplicative (ZMod 3) → k)) ⊗[k]
        (Multiplicative (ZMod 3) → k)) = FunAlg.unitThree fun a b c =>
      (threeCochain t b c)⁻¹ * (threeCochain t a (b * c))⁻¹ * 1 * threeCochain t (a * b) c *
        threeCochain t a b from rfl] at h4
  simp [threeCochain, h5, h6, h7] at h4
  exact ht (inv_eq_one.1 (Units.val_eq_one.1 h4.symm))

/-- On `twistedThree t` the cocycle has the value `t` at the triple (generator, its inverse,
generator). So for `t * t ≠ 1` the triple `(S, α, 1)` with `S f = f ∘ (·)⁻¹` and
`α g = ω(g, g⁻¹, g)`, without the inverse, is not an antipode. -/
theorem not_isAntipode_twistedThree_uninverted (t : kˣ) (ht : t * t ≠ 1) :
    ¬ (twistedThree t).IsAntipode
      (funPull k fun g : Multiplicative (ZMod 3) => g⁻¹).toLinearMap
      (fun g => ((threeCochain t g⁻¹ g)⁻¹ * (threeCochain t g (g⁻¹ * g))⁻¹ * 1 *
        threeCochain t (g * g⁻¹) g * threeCochain t g g⁻¹ : kˣ)) 1 := by
  intro h
  have h1 := (isAntipode_inv_uninverted_iff _ _ _).1 h (Multiplicative.ofAdd 1)
  have h5 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by decide
  have h6 : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
  have h7 : (Multiplicative.ofAdd (2 : ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  have h8 : (1 : ZMod 3) ≠ 0 := by decide
  simp [threeCochain, h5, h6, h7, h8] at h1
  exact ht h1

end Three

section Modules

open CategoryTheory
open Checks.QuasiHopf (tensorAction unitAction constraint)

/-- The laws say exactly that the modules form a monoidal category.  Let `H` act on the tensor
products of its modules through `Δ` and on `k` through `ε`.  Then `Δ`, `ε` and `Φ` are a
quasi-bialgebra if and only if `v ⊗ w ⊗ x ↦ Φ (v ⊗ w ⊗ x)` and the unit maps are homomorphisms of
modules that satisfy the pentagon and the triangle identity. -/
theorem exists_iff_forall_constraint {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]
    (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k) (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    (∃ Q : QuasiBialgebra k H, Q.comul = Δ ∧ Q.counit = ε ∧ Q.associator = Φ) ↔
      ∀ (V W X Y : Type v) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] (ρ : H →ₐ[k] Module.End k V)
        (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) (υ : H →ₐ[k] Module.End k Y),
        IsRepHom (tensorAction Δ (tensorAction Δ ρ σ) τ) (tensorAction Δ ρ (tensorAction Δ σ τ))
            (constraint Φ.val ρ σ τ) ∧
          IsRepHom (tensorAction Δ (unitAction ε) ρ) ρ (TensorProduct.lid k V).toLinearMap ∧
          IsRepHom (tensorAction Δ ρ (unitAction ε)) ρ (TensorProduct.rid k V).toLinearMap ∧
          TensorProduct.map LinearMap.id (constraint Φ.val σ τ υ) ∘ₗ
              constraint Φ.val ρ (tensorAction Δ σ τ) υ ∘ₗ
                TensorProduct.map (constraint Φ.val ρ σ τ) LinearMap.id =
            constraint Φ.val ρ σ (tensorAction Δ τ υ) ∘ₗ
              constraint Φ.val (tensorAction Δ ρ σ) τ υ ∧
          TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
              constraint Φ.val ρ (unitAction ε) σ =
            TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id :=
  Checks.QuasiHopf.exists_quasiBialgebra_iff Δ ε Φ

variable {k : Type u} {H : Type v} {H' : Type w} [Field k] [Ring H] [Algebra k H] [Ring H']
  [Algebra k H'] {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}

/-- A map `S` that reverses products, with elements `α` and `β`, is an antipode exactly when
`φ ⊗ v ↦ φ (α v)` and `1 ↦ ∑ β vᵢ ⊗ vᵢ*` make the dual space of every finite-dimensional
representation, on which `H` acts through `S`, a dual object. -/
theorem isAntipode_iff_forall_exactPairing [Module.Finite k H] {S : H →ₗ[k] H} {α β : H}
    (hS₁ : S 1 = 1) (hS : ∀ a b : H, S (a * b) = S b * S a) :
    Q.IsAntipode S α β ↔ ∀ M : Rep Q, ∃ p : ExactPairing M (Rep.antiDual S hS₁ hS M),
      p.evaluation'.1 = contractLeftEnd (M.ρ α) ∧
        p.coevaluation'.1 = coevaluationEnd (M.ρ β) :=
  Checks.QuasiHopf.isAntipode_iff_forall_exactPairing hS₁ hS

/-- The finite-dimensional representations of a quasi-Hopf algebra form a rigid category. -/
theorem IsQuasiHopf.nonempty_rigidCategory (hQ : Q.IsQuasiHopf) :
    Nonempty (RigidCategory (Rep Q)) :=
  Rep.nonempty_rigidCategory hQ

/-- Twist equivalent quasi-bialgebras have tensor equivalent categories of representations. -/
theorem IsTwistEquivalent.isTensorEquivalent (h : Q.IsTwistEquivalent Q') :
    TensorCat.IsTensorEquivalent k (Rep Q) (Rep Q') :=
  Checks.QuasiHopf.isTensorEquivalent_of_isTwistEquivalent h

/-- Over an algebraically closed field, finite-dimensional quasi-bialgebras whose representations
form fusion categories are twist equivalent exactly when these categories are tensor equivalent. -/
theorem isTwistEquivalent_iff_isTensorEquivalent [IsAlgClosed k] {A B : Type v} [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] [Module.Finite k A] [Module.Finite k B]
    {P : QuasiBialgebra k A} {P' : QuasiBialgebra k B} [TensorCat.IsFusion k (Rep P)]
    [TensorCat.IsFusion k (Rep P')] :
    P.IsTwistEquivalent P' ↔ TensorCat.IsTensorEquivalent k (Rep P) (Rep P') :=
  Checks.QuasiHopf.isTwistEquivalent_iff_isTensorEquivalent

end Modules

end QuasiBialgebra

end Hopf
