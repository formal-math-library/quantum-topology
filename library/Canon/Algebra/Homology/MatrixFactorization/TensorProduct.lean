import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.Algebra.Homology.MatrixFactorization.Duality
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Extension of scalars and tensor products of families of duplexes

## Main definitions

* `Duplex.baseChange`: the extension of scalars of a duplex along a ring homomorphism.
* `Duplex.cliffordTensor`: the tensor product of a finite family of duplexes without an order,
  its signs carried by a Clifford ring.

The tensor product `M ⊗_y N` over shared variables is
`MatrixFactorization.HomotopyCategory.tensorShared`, in
`Canon.Algebra.Homology.MatrixFactorization.SharedTensor`.
-/

universe v u

open CategoryTheory TensorProduct

namespace CategoryTheory.Quotient

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] (r₁ : HomRel C₁)
  (r₂ : HomRel C₂)

/-- A functor on `C₁ × C₂` that sends related morphisms in each variable to equal morphisms
descends to the product of the quotient categories. -/
def lift₂ (F : C₁ × C₂ ⥤ D)
    (H₁ : ∀ (X₁ Y₁ : C₁) (f f' : X₁ ⟶ Y₁) (X₂ : C₂), r₁ f f' →
      F.map (Prod.mkHom f (𝟙 X₂)) = F.map (Prod.mkHom f' (𝟙 X₂)))
    (H₂ : ∀ (X₁ : C₁) (X₂ Y₂ : C₂) (g g' : X₂ ⟶ Y₂), r₂ g g' →
      F.map (Prod.mkHom (𝟙 X₁) g) = F.map (Prod.mkHom (𝟙 X₁) g')) :
    Quotient r₁ × Quotient r₂ ⥤ D :=
  Functor.uncurry.obj (Quotient.lift r₁
    { obj X₁ := Quotient.lift r₂ ((Functor.curry.obj F).obj X₁) fun _ _ _ _ h => H₂ _ _ _ _ _ h
      map f := Quotient.natTransLift r₂ ((Functor.curry.obj F).map f)
      map_id X₁ := (congrArg (Quotient.natTransLift r₂) ((Functor.curry.obj F).map_id X₁)).trans
        (Quotient.natTransLift_id r₂ _)
      map_comp f f' :=
        (congrArg (Quotient.natTransLift r₂) ((Functor.curry.obj F).map_comp f f')).trans
          (Quotient.comp_natTransLift r₂ _ _).symm }
    fun _ _ _ _ h => NatTrans.ext (funext fun X₂ => H₁ _ _ _ _ X₂.as h))

end CategoryTheory.Quotient

namespace Duplex

variable {R : Type u} [CommRing R]

/-- The extension of scalars of a duplex along `f : R → S`: the modules `S ⊗_R M⁰`, `S ⊗_R M¹`
with the differentials `1 ⊗ d`, a duplex with potential `f w`. For a local ring `R` with maximal
ideal `𝔪 ∋ w` and the quotient map `R → R/𝔪` it is the complex `M/𝔪M`, whose cohomology is that of
`M`. Applied to the inclusions of `K⟦x, y⟧` and `K⟦y, z⟧` in `K⟦x, y, z⟧` it is the completion step
of the tensor product `M ⊗_y N`; the whole tensor product is
`MatrixFactorization.HomotopyCategory.tensorShared`.

See more: khovanov-rozansky-matrix-factorizations-i p.23; the complex M/𝔪M
See more: khovanov-rozansky-matrix-factorizations-i p.30
See more: khovanov-rozansky-matrix-factorizations-i p.30 -/
def baseChange {S : Type u} [CommRing S] {w : R} (f : R →+* S) (M : Duplex.{v} R w) :
    Duplex.{max u v} S (f w) :=
  letI := f.toAlgebra
  { X₀ := ModuleCat.of S (S ⊗[R] M.X₀)
    X₁ := ModuleCat.of S (S ⊗[R] M.X₁)
    d₀ := M.d₀.baseChange S
    d₁ := M.d₁.baseChange S
    d₁_comp_d₀ := by
      rw [← LinearMap.baseChange_comp, M.d₁_comp_d₀, LinearMap.baseChange_smul,
        LinearMap.baseChange_id]
      exact LinearMap.ext fun x => (algebraMap_smul S w x).symm
    d₀_comp_d₁ := by
      rw [← LinearMap.baseChange_comp, M.d₀_comp_d₁, LinearMap.baseChange_smul,
        LinearMap.baseChange_id]
      exact LinearMap.ext fun x => (algebraMap_smul S w x).symm }

/-- The odd endomorphism `d = d⁰ + d¹` of the sum `M⁰ × M¹` of the modules of a duplex. -/
def oddEnd {w : R} (M : Duplex.{v} R w) : (M.X₀ × M.X₁) →ₗ[R] (M.X₀ × M.X₁) :=
  (M.d₁ ∘ₗ LinearMap.snd R M.X₀ M.X₁).prod (M.d₀ ∘ₗ LinearMap.fst R M.X₀ M.X₁)

end Duplex

/-- The Clifford algebra over `R` on generators `eₐ`, `a ∈ I`, with `eₐ² = 1`, whose generators
carry the signs in a tensor product of several duplexes. -/
abbrev CliffordRing (R : Type u) [CommRing R] (I : Type) [Fintype I] : Type u :=
  CliffordAlgebra (QuadraticMap.weightedSumSquares R (1 : I → R))

/-- The generator `eₐ` of the Clifford ring. -/
def CliffordRing.gen (R : Type u) [CommRing R] {I : Type} [Fintype I] [DecidableEq I] (a : I) :
    CliffordRing R I :=
  CliffordAlgebra.ι _ (Pi.single a 1)

namespace Duplex

variable {R : Type u} [CommRing R] {I : Type} [Fintype I] [DecidableEq I] {w : I → R}
  (M : (a : I) → Duplex.{v} R (w a))

/-- The family of endomorphisms that is the differential of `Mₐ` at `a` and the identity
elsewhere. -/
def familyOdd (a : I) : (b : I) → ((M b).X₀ × (M b).X₁) →ₗ[R] ((M b).X₀ × (M b).X₁) :=
  Function.update (fun _ => LinearMap.id) a (M a).oddEnd

/-- The differential `∑ₐ dₐ ⊗ eₐ` on `(⨂ₐ Mₐ) ⊗ CliffordRing R I`. -/
def cliffordTensorDiff : (⨂[R] a, ((M a).X₀ × (M a).X₁)) ⊗[R] CliffordRing R I →ₗ[R]
    (⨂[R] a, ((M a).X₀ × (M a).X₁)) ⊗[R] CliffordRing R I :=
  ∑ a, map (PiTensorProduct.map (familyOdd M a)) (LinearMap.mulRight R (CliffordRing.gen R a))

/-- The span of the tensors `(⊗ₐ xₐ) ⊗ e_l` for words `l` whose length has the parity `par`,
where `xₐ` is odd exactly when `a` occurs an odd number of times in `l`. -/
def cliffordTensorPart (par : ℕ → Prop) :
    Submodule R ((⨂[R] a, ((M a).X₀ × (M a).X₁)) ⊗[R] CliffordRing R I) :=
  Submodule.span R {y | ∃ (x : (a : I) → (M a).X₀ × (M a).X₁) (l : List I),
    (∀ a, if Even (l.count a) then (x a).2 = 0 else (x a).1 = 0) ∧ par l.length ∧
      y = PiTensorProduct.tprod R x ⊗ₜ (l.map (CliffordRing.gen R)).prod}

/-- The sign-coherent tensor product of a finite family of duplexes, without an order on the
family: its parity parts are the spans `cliffordTensorPart`, its potential the sum of the
potentials. -/
def cliffordTensor {w' : R} (hw : ∑ a, w a = w') : Duplex.{max u v} R w' :=
  have hmaps (p q : ℕ → Prop) (hpq : ∀ n, p n → q (n + 1)) :
      ∀ y ∈ cliffordTensorPart M p, cliffordTensorDiff M y ∈ cliffordTensorPart M q := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, l, hx, hl, rfl⟩ := hy
      simp only [cliffordTensorDiff, LinearMap.sum_apply, map_tmul,
        PiTensorProduct.map_tprod, LinearMap.mulRight_apply]
      refine Submodule.sum_mem _ fun a _ => Submodule.subset_span
        ⟨fun b => familyOdd M a b (x b), l ++ [a], fun b => ?_,
          by simpa only [List.length_append, List.length_cons, List.length_nil, zero_add]
            using hpq _ hl,
          by simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one]⟩
      by_cases hb : b = a
      · subst hb
        have h := hx b
        by_cases he : Even (l.count b)
        · simp_all only [Finset.mem_univ, ↓reduceIte, List.count_append, List.nodup_cons,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_cons, or_false,
            List.count_eq_one_of_mem, Nat.even_add_one, not_true_eq_false, familyOdd, oddEnd,
            Function.update_self, LinearMap.prod_apply, LinearMap.coe_comp, LinearMap.coe_snd,
            LinearMap.coe_fst, Function.prod_apply, Function.comp_apply, map_zero]
        · simp_all only [Finset.mem_univ, ↓reduceIte, Nat.not_even_iff_odd, List.count_append,
            List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
            List.mem_cons, or_false, List.count_eq_one_of_mem, Odd.add_one, familyOdd, oddEnd,
            Function.update_self, LinearMap.prod_apply, LinearMap.coe_comp, LinearMap.coe_snd,
            LinearMap.coe_fst, Function.prod_apply, Function.comp_apply, map_zero]
      · simpa only [List.count_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, ne_eq, Ne.symm hb, List.count_cons_of_ne, List.count_nil,
          add_zero, familyOdd, hb, Function.update_of_ne, LinearMap.id_coe, id_eq] using hx b
    | zero => simp only [map_zero, zero_mem]
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  have hsq (y) : cliffordTensorDiff M (cliffordTensorDiff M y) = w' • y := by
    subst hw
    have hg (a : I) : CliffordRing.gen R a * CliffordRing.gen R a = 1 := by
      simp only [CliffordRing.gen, CliffordAlgebra.ι_sq_scalar]
      simp only [QuadraticMap.weightedSumSquares_apply, Pi.one_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_one]
    have hg' (a b : I) (hab : a ≠ b) :
        CliffordRing.gen R a * CliffordRing.gen R b + CliffordRing.gen R b * CliffordRing.gen R a
          = 0 := by
      simp only [CliffordRing.gen, CliffordAlgebra.ι_mul_ι_add_swap]
      convert map_zero (algebraMap R (CliffordRing R I))
      simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.one_apply,
        Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_one, mul_zero, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab, add_zero,
        Ne.symm hab, zero_add, add_sub_cancel_right, sub_self]
    have hPP (a : I) (t) : PiTensorProduct.map (familyOdd M a)
        (PiTensorProduct.map (familyOdd M a) t) = w a • t := by
      have h1 : (fun i => familyOdd M a i ∘ₗ familyOdd M a i) =
          Function.update (familyOdd M a) a (w a • LinearMap.id) := by
        funext i
        by_cases h : i = a
        · subst h
          have hsq1 : (M i).oddEnd ∘ₗ (M i).oddEnd = w i • LinearMap.id :=
            LinearMap.ext fun p => Prod.ext (LinearMap.congr_fun (M i).d₁_comp_d₀ p.1)
              (LinearMap.congr_fun (M i).d₀_comp_d₁ p.2)
          simpa only [familyOdd, Function.update_self] using hsq1
        · simp only [familyOdd, ne_eq, h, not_false_eq_true, Function.update_of_ne,
            LinearMap.comp_id]
      have h2 : Function.update (familyOdd M a) a LinearMap.id = fun _ => LinearMap.id := by
        funext i
        by_cases h : i = a
        · simp only [familyOdd, Function.update_idem, Function.update_eq_self]
        · simp only [familyOdd, ne_eq, h, not_false_eq_true, Function.update_of_ne]
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, h1, PiTensorProduct.map_update_smul,
        h2, PiTensorProduct.map_id]
      rfl
    have hcomm (a b : I) (hab : a ≠ b) (t) : PiTensorProduct.map (familyOdd M b)
        (PiTensorProduct.map (familyOdd M a) t) =
          PiTensorProduct.map (familyOdd M a) (PiTensorProduct.map (familyOdd M b) t) := by
      have : PiTensorProduct.map (familyOdd M b) ∘ₗ PiTensorProduct.map (familyOdd M a) =
          PiTensorProduct.map (familyOdd M a) ∘ₗ PiTensorProduct.map (familyOdd M b) := by
        rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        congr 1; funext i
        by_cases ha : i = a
        · subst ha
          simp only [familyOdd, ne_eq, hab, not_false_eq_true, Function.update_of_ne,
            Function.update_self, LinearMap.id_comp, LinearMap.comp_id]
        · by_cases hb : i = b
          · subst hb
            simp only [familyOdd, Function.update_self, ne_eq, ha, not_false_eq_true,
              Function.update_of_ne, LinearMap.comp_id, LinearMap.id_comp]
          · simp only [familyOdd, ne_eq, hb, not_false_eq_true, Function.update_of_ne, ha,
              LinearMap.comp_id]
      exact LinearMap.congr_fun this t
    have key (F : I → I → (⨂[R] a, ((M a).X₀ × (M a).X₁)) ⊗[R] CliffordRing R I)
        (hF : ∀ a b, a ≠ b → F a b + F b a = 0) : ∑ b, ∑ a, F a b = ∑ a, F a a := by
      have h1 (b : I) : ∑ a, F a b =
          ∑ a, ((if a = b then 0 else F a b) + if a = b then F a b else 0) :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> simp only [zero_add, add_zero]
      have h0 : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (I × I)),
          (if p.2 = p.1 then 0 else F p.2 p.1) = 0 := by
        refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h => hp ?_)
          (fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun p _ => p.swap_swap)
        · by_cases h : p.2 = p.1
          · simp only [h, ↓reduceIte, Prod.snd_swap, Prod.fst_swap, add_zero]
          · simpa only [h, ↓reduceIte, Prod.snd_swap, Prod.fst_swap, Ne.symm h]
              using hF p.2 p.1 h
        · obtain ⟨b, a⟩ := p
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
          simp only [h.1, ↓reduceIte]
      simp only [Finset.sum_product] at h0
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [h0, zero_add]
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul t c =>
      simp only [cliffordTensorDiff, LinearMap.sum_apply, map_tmul,
        LinearMap.mulRight_apply, map_sum]
      refine (key (fun a b => PiTensorProduct.map (familyOdd M a) (PiTensorProduct.map
        (familyOdd M b) t) ⊗ₜ (c * CliffordRing.gen R b * CliffordRing.gen R a))
          fun a b hab => ?_).trans ?_
      · rw [hcomm a b hab, ← tmul_add, mul_assoc, mul_assoc, ← mul_add,
          add_comm (CliffordRing.gen R b * _), hg' a b hab, mul_zero, tmul_zero]
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hPP, mul_assoc, hg, mul_one, smul_tmul']
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  letI : AddCommGroup (⨂[R] a, ((M a).X₀ × (M a).X₁)) := Module.addCommMonoidToAddCommGroup R
  { X₀ := ModuleCat.of R (cliffordTensorPart M Even)
    X₁ := ModuleCat.of R (cliffordTensorPart M Odd)
    d₀ := (cliffordTensorDiff M).restrict (hmaps Even Odd fun _ h => h.add_one)
    d₁ := (cliffordTensorDiff M).restrict (hmaps Odd Even fun _ h => h.add_one)
    d₁_comp_d₀ := LinearMap.ext fun y => Subtype.ext (hsq y.1)
    d₀_comp_d₁ := LinearMap.ext fun y => Subtype.ext (hsq y.1) }

end Duplex
