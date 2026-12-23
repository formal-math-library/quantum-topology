import Canon.Algebra.Homology.YonedaRing.Linear
import Canon.Algebra.Homology.YonedaRing.Sanity
import Canon.Lemmas.FurtherTheory.ExtAlgebra.Interchange
import Canon.Lemmas.FurtherTheory.ExtAlgebra.TruncatedRing
import Canon.Lemmas.FurtherTheory.ExtAlgebra.UnitSelfExtension
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.FiniteType

/-!
# Tests for the algebra structure of the Yoneda algebra

* `End X` is a subalgebra in degree `0`, multiplied in the same order; scalars are multiples of the
  identity in degree `0`, and act degreewise.
* The scalars that vanish in the algebra are those that annihilate `X`; for `ℤ/2` over `ℤ/4`
  these are the even ones, so the scalars form only a commutative ring, no domain.
* When `End X = k`, the algebra structures with scalars in degree zero are this one after an
  endomorphism of the ring `k`; over `ℤ[i]` a scalar acts on the free module of rank one as itself,
  not as its conjugate.
* For the free module of rank one over a commutative ring `R` the algebra is `R`.
* For the residue field of `k[x₀, …, x_m]/(x₀^N₀, …, x_m^N_m)`, `N_i ≥ 2`, the part of degree `n`
  has dimension `(n + m).choose m` over `k`.
* For the residue field of `k[x]/(x^N)`, `N ≥ 2`, the monomials `η^m` and `η^m ξ` in classes `ξ`,
  `η` of degrees one and two are a basis over `k`, and `ξ` and `η` commute; so the algebra is
  finitely generated.
* For the residue field of the dual numbers over a field, perfect or not, the algebra is the
  polynomial algebra on the class of degree one of the dual numbers.
* **Etingof–Ostrik.**  For the unit object of a finite tensor category in characteristic zero the
  classes of degree one vanish.
* **Etingof–Ostrik.**  For the unit object of a finite multitensor category the algebra is
  graded-commutative.
-/

noncomputable section

universe t w v u

open CategoryTheory MonoidalCategory Abelian Limits

namespace CategoryTheory.Abelian.ExtAlgebraSanity

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

section Linear

variable (k : Type t) [CommRing k] [Linear k C]

/-- Degree zero gives a homomorphism of `k`-algebras from `End X`. -/
theorem exists_algHom_end :
    ∃ φ : End X →ₐ[k] ExtAlgebra X, ∀ f, φ f = ExtAlgebra.of 0 (Ext.mk₀ f) :=
  ⟨{ toFun := fun f => ExtAlgebra.of 0 (Ext.mk₀ f)
     map_one' := of_mk₀_id
     map_mul' := fun f g => (of_mk₀_mul f g).symm
     map_zero' := (congrArg (ExtAlgebra.of 0) (Ext.mk₀_zero X X)).trans (map_zero _)
     map_add' := fun f g => (congrArg (ExtAlgebra.of 0) (Ext.mk₀_add f g)).trans (map_add _ _ _)
     commutes' := fun r => by
       rw [Algebra.algebraMap_eq_smul_one (A := ExtAlgebra X), ← of_mk₀_id]
       exact (congrArg (ExtAlgebra.of 0) (Ext.mk₀_smul r (𝟙 X))).trans
         (DirectSum.of_smul k 0 r (Ext.mk₀ (𝟙 X))) }, fun _ => rfl⟩

/-- The scalars that vanish in the algebra are those that annihilate `X`. -/
theorem algebraMap_eq_zero_iff (r : k) :
    algebraMap k (ExtAlgebra X) r = 0 ↔ r • 𝟙 X = 0 := by
  obtain ⟨φ, hφ⟩ := exists_algHom_end (X := X) k
  rw [← φ.commutes, hφ, map_eq_zero_iff _ (of_injective 0)]
  exact ⟨fun h => (Ext.mk₀_bijective X X).1 (h.trans (Ext.mk₀_zero X X).symm),
    fun h => (congrArg _ h).trans (Ext.mk₀_zero X X)⟩

/-- Scalars are central: `r` times a class is the class composed with `r` times the identity, on
either side. -/
theorem smul_of_eq_comp (r : k) (n : ℕ) (f : Ext X X n) :
    r • ExtAlgebra.of n f = ExtAlgebra.of n ((Ext.mk₀ (r • 𝟙 X)).comp f (zero_add n)) ∧
      r • ExtAlgebra.of n f = ExtAlgebra.of n (f.comp (Ext.mk₀ (r • 𝟙 X)) (add_zero n)) := by
  refine ⟨(DirectSum.of_smul k n r f).symm.trans ?_, (DirectSum.of_smul k n r f).symm.trans ?_⟩ <;>
    rw [Ext.mk₀_smul]
  · rw [Ext.smul_comp, Ext.mk₀_id_comp]
    rfl
  · rw [Ext.comp_smul, Ext.comp_mk₀_id]
    rfl

/-- A scalar is that multiple of the identity in degree zero. -/
theorem algebraMap_eq (r : k) :
    algebraMap k (ExtAlgebra X) r = ExtAlgebra.of 0 (Ext.mk₀ (r • 𝟙 X)) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_end (X := X) k
  exact (φ.commutes r).symm.trans (hφ _)

/-- Scalars act degreewise by the linear structure of the category. -/
theorem smul_of (r : k) (n : ℕ) (f : Ext X X n) :
    r • ExtAlgebra.of n f = ExtAlgebra.of n (r • f) :=
  (DirectSum.of_smul k n r f).symm

/-- The structure is the only one: an algebra over `k` on the Yoneda ring in which scalars act
degreewise by the linear structure of the category is this one. -/
theorem algebra_unique (a : Algebra k (ExtAlgebra X))
    (h : ∀ (r : k) (n : ℕ) (f : Ext X X n),
      a.toSMul.smul r (ExtAlgebra.of n f) = ExtAlgebra.of n (r • f)) :
    a = ExtAlgebra.instAlgebra X k := by
  refine Algebra.algebra_ext _ _ fun r => ?_
  have h0 := h r 0 (Ext.mk₀ (𝟙 X))
  rw [of_mk₀_id] at h0
  refine (@Algebra.algebraMap_eq_smul_one k (ExtAlgebra X) _ _ a r).trans (h0.trans ?_)
  rw [← Ext.mk₀_smul]
  exact (algebraMap_eq k r).symm

/-- When every endomorphism of `X` is a scalar, in one way, a homomorphism of rings from `k` to the
part of degree zero is the algebra structure after an endomorphism of the ring `k`. -/
theorem exists_ringHom_of_degree_zero (hk : Function.Bijective fun r : k => r • 𝟙 X)
    (φ : k →+* ExtAlgebra X) (h : ∀ r : k, ∃ f : Ext X X 0, φ r = ExtAlgebra.of 0 f) :
    ∃ σ : k →+* k, φ = (algebraMap k (ExtAlgebra X)).comp σ := by
  have hinj : Function.Injective (algebraMap k (ExtAlgebra X)) :=
    (injective_iff_map_eq_zero _).2 fun r hr =>
      hk.1 (((algebraMap_eq_zero_iff k r).1 hr).trans (zero_smul k _).symm)
  have hmem : ∀ r : k, φ r ∈ (algebraMap k (ExtAlgebra X)).range := by
    intro r
    obtain ⟨f, hf⟩ := h r
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
    obtain ⟨s, rfl⟩ := hk.2 g
    exact ⟨s, (algebraMap_eq k s).trans hf.symm⟩
  let e := RingEquiv.ofBijective (algebraMap k (ExtAlgebra X)).rangeRestrict
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy),
      (algebraMap k (ExtAlgebra X)).rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (φ.codRestrict _ hmem), RingHom.ext fun r => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨φ r, hmem r⟩)).symm

/-- **Computation.**  If `X` has only scalar endomorphisms and has an extension `X → P → X` by
itself with `P` projective and every map `P → X` zero on the subobject `X`, then its Yoneda
algebra is the polynomial algebra on the class of this extension: in every degree it is one copy
of `k`, spanned by the power of that class. -/
theorem bijective_aeval_extClass {P : C} [Projective P] {i : X ⟶ P} {p : P ⟶ X}
    {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact)
    (hi : ∀ f : P ⟶ X, i ≫ f = 0) (hk : Function.Bijective fun r : k => r • 𝟙 X) :
    Function.Bijective (Polynomial.aeval (R := k)
      (ExtAlgebra.of 1 (hS.extClass : Ext X X 1) : ExtAlgebra X)) := by
  set a : ExtAlgebra X := ExtAlgebra.of 1 (hS.extClass : Ext X X 1) with ha
  have hpow : ∀ n, ∃ c : Ext X X n, a ^ n = ExtAlgebra.of n c := by
    intro n
    induction n with
    | zero => exact ⟨Ext.mk₀ (𝟙 X), (pow_zero a).trans of_mk₀_id.symm⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨hS.extClass.comp c (add_comm 1 n), by rw [pow_succ, hc, ha, ExtAlgebra.of_mul_of]⟩
  choose c hc using hpow
  have hsucc : ∀ (n : ℕ) (f : Ext X X n), ExtAlgebra.of n f * a =
      ExtAlgebra.of (n + 1) (hS.extClass.comp f (add_comm 1 n)) := fun n f =>
    ExtAlgebra.of_mul_of f _
  have hone : ∀ r : k, r • (1 : ExtAlgebra X) = ExtAlgebra.of 0 (Ext.mk₀ (r • 𝟙 X)) := fun r => by
    rw [← Algebra.algebraMap_eq_smul_one, algebraMap_eq]
  have hspan : ∀ (n : ℕ) (f : Ext X X n), ∃ r : k, ExtAlgebra.of n f = r • a ^ n := by
    intro n
    induction n with
    | zero =>
      intro f
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
      obtain ⟨r, rfl⟩ := hk.2 g
      exact ⟨r, by rw [pow_zero, hone]⟩
    | succ n ih =>
      intro f
      obtain ⟨g, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X f
        (((Ext.mk₀ p).comp f (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)
      obtain ⟨r, hr⟩ := ih g
      exact ⟨r, by rw [← hsucc, hr, pow_succ, smul_mul_assoc]⟩
  have hfree : ∀ (n : ℕ) (r : k), r • c n = 0 → r = 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h0 : r • (1 : ExtAlgebra X) = 0 := by
        rw [← pow_zero a, hc, smul_of, hr, map_zero]
      rw [hone] at h0
      have h1 : r • 𝟙 X = (0 : k) • 𝟙 X := by
        rw [zero_smul]
        exact (Ext.mk₀_bijective X X).1
          ((of_injective 0 (h0.trans (map_zero _).symm)).trans (Ext.mk₀_zero X X).symm)
      exact hk.1 h1
    | succ n ih =>
      intro r hr
      apply ih
      have h0 : hS.extClass.comp (r • c n) (add_comm 1 n) = 0 := by
        apply of_injective (n + 1)
        rw [map_zero, ← hsucc, ← smul_of k, smul_mul_assoc, ← hc, ← pow_succ, hc, smul_of, hr,
          map_zero]
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X (r • c n) (add_comm 1 n) h0
      rw [← hy]
      rcases n with _ | n
      · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
        simp [Ext.mk₀_comp_mk₀, hi]
      · rw [show y = 0 from y.eq_zero_of_projective]
        exact Ext.comp_zero _ _ _ _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => Polynomial.ext fun m => ?_, fun x => ?_⟩
  · refine hfree m _ ?_
    have h := congrArg (fun x : DirectSum ℕ (fun n => Ext X X n) =>
      DirectSum.component k ℕ (fun n => Ext X X n) m x) hq
    have key : ∀ (n : ℕ) (r : k), DirectSum.component k ℕ (fun n => Ext X X n) m
        (r • a ^ n : ExtAlgebra X) = if h : n = m then h ▸ (r • c n) else 0 := by
      intro n r
      rw [hc, smul_of]
      exact DirectSum.component.of (R := k) m n (r • c n)
    rw [Polynomial.aeval_eq_sum_range] at h
    replace h := (map_sum (DirectSum.component k ℕ (fun n => Ext X X n) m) _ _).symm.trans
      (h.trans (map_zero _))
    rw [Finset.sum_congr rfl (fun n _ => key n (q.coeff n))] at h
    by_cases hm : m < q.natDegree + 1
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 hm)
        (fun b _ hb => dif_neg hb), dif_pos rfl] at h
      exact h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
  · induction x using ExtAlgebra.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of' n f =>
      obtain ⟨r, hr⟩ := hspan n f
      exact ⟨Polynomial.monomial n r,
        by rw [hr, Polynomial.aeval_monomial, Algebra.smul_def]⟩
    | add u v hu hv =>
      obtain ⟨q, rfl⟩ := hu
      obtain ⟨q', rfl⟩ := hv
      exact ⟨q + q', map_add _ _ _⟩

end Linear

section Examples

/-- The residue field `K` of the dual numbers over a field `K`. -/
def residue (K : Type u) [Field K] : ModuleCat.{u} (DualNumber K) :=
  letI : Module (DualNumber K) K := Module.compHom K (TrivSqZeroExt.fstHom K K K).toRingHom
  ModuleCat.of (DualNumber K) K

/-- **Example.**  For the residue field of `K[ε]`, `K` any field, the Yoneda algebra is the
polynomial algebra on a class of degree one, so every degree is a line. -/
theorem exists_bijective_aeval_residue (K : Type u) [Field K] :
    ∃ x : Ext (residue K) (residue K) 1, Function.Bijective
      (Polynomial.aeval (R := K) (ExtAlgebra.of 1 x : ExtAlgebra (residue K))) := by
  let _ : Module (DualNumber K) K := Module.compHom K (TrivSqZeroExt.fstHom K K K).toRingHom
  have hsmul : ∀ (u : DualNumber K) (c : K), u • c = u.fst * c := fun _ _ => rfl
  let ι : K →ₗ[DualNumber K] DualNumber K :=
    { toFun := fun c => TrivSqZeroExt.inr c
      map_add' := TrivSqZeroExt.inr_add K
      map_smul' := fun u c => TrivSqZeroExt.ext (by simp [hsmul]) (by simp [hsmul, mul_comm]) }
  let π : DualNumber K →ₗ[DualNumber K] K :=
    { toFun := fun u => u.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : ModuleCat.{u} (DualNumber K) := ModuleCat.of (DualNumber K) (DualNumber K)
  let i : residue K ⟶ P := ModuleCat.ofHom ι
  let p : P ⟶ residue K := ModuleCat.ofHom π
  have w : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun c => TrivSqZeroExt.fst_inr K c)
  have hS : (ShortComplex.mk i p w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.moduleCat_exact_iff _).2 fun (u : DualNumber K) (hu : u.fst = 0) =>
        ⟨u.snd, show TrivSqZeroExt.inr u.snd = u from TrivSqZeroExt.ext hu.symm rfl⟩
    · exact (ModuleCat.mono_iff_injective _).2 TrivSqZeroExt.inr_injective
    · exact (ModuleCat.epi_iff_surjective _).2 TrivSqZeroExt.fst_surjective
  have : Projective P :=
    (IsProjective.iff_projective (R := DualNumber K) P).1 (Module.Projective.of_free)
  refine ⟨hS.extClass, bijective_aeval_extClass K hS (fun f => ?_) ⟨fun r s h => ?_, fun f => ?_⟩⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun (c : K) => ?_)
    show f.hom (TrivSqZeroExt.inr c) = 0
    rw [show (TrivSqZeroExt.inr c : DualNumber K) = TrivSqZeroExt.inr c • (1 : DualNumber K) from
      (mul_one _).symm, map_smul]
    exact (hsmul _ _).trans (zero_mul _)
  · have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : K)
    change (algebraMap K (DualNumber K) r) • (1 : K) = (algebraMap K (DualNumber K) s) • (1 : K)
      at h1
    simpa [hsmul, TrivSqZeroExt.algebraMap_eq_inl] using h1
  · refine ⟨f.hom (1 : K), ModuleCat.hom_ext (LinearMap.ext fun (c : K) => ?_)⟩
    show (algebraMap K (DualNumber K) (f.hom (1 : K))) • c = f.hom c
    have hc : c = (TrivSqZeroExt.inl c : DualNumber K) • (1 : K) := by simp [hsmul]
    let v : K := f.hom (1 : K)
    have h1 : f.hom c = c * v :=
      (congrArg f.hom hc).trans ((f.hom.map_smul _ _).trans (hsmul _ v))
    exact ((show (algebraMap K (DualNumber K) v) • c = c * v from
      (hsmul _ c).trans ((congrArg (· * c) rfl).trans (mul_comm v c)))).trans h1.symm

/-- **Example.**  The scalars need not form a domain: on the Yoneda algebra of `ℤ/2` over `ℤ/4`
exactly `0` and `2` act as zero. -/
theorem algebraMap_residueFour (r : ZMod 4) :
    algebraMap (ZMod 4) (ExtAlgebra residueFour) r = 0 ↔ r = 0 ∨ r = 2 := by
  rw [algebraMap_eq_zero_iff]
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
  have h : r • 𝟙 residueFour = 0 ↔ φ r = 0 := by
    constructor
    · intro h
      have h1 : φ r * 1 = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ZMod 2)
      rwa [mul_one] at h1
    · intro h
      refine ModuleCat.hom_ext (LinearMap.ext fun (c : ZMod 2) => ?_)
      show φ r * c = 0
      rw [h, zero_mul]
  rw [h]
  exact (show ∀ s : ZMod 4, φ s = 0 ↔ s = 0 ∨ s = 2 by decide) r

/-- **Value.**  The Yoneda algebra of the free module of rank one over a commutative ring `R` is
`R`: every class is a scalar, and different scalars are different classes. -/
theorem bijective_algebraMap_free (R : Type u) [CommRing R] :
    Function.Bijective (algebraMap R (ExtAlgebra (ModuleCat.of R R))) := by
  have : Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective (R := R) R).1 Module.Projective.of_free
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun x => ?_⟩
  · rw [algebraMap_eq_zero_iff] at hr
    exact (mul_one r).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) (1 : R))
  · induction x using ExtAlgebra.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of' n f =>
      cases n with
      | zero =>
        obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
        refine ⟨g.hom (1 : R), (algebraMap_eq R _).trans ?_⟩
        congr 2
        exact ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _))
      | succ n => exact ⟨0, by rw [f.eq_zero_of_projective, map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r + s, map_add _ _ _⟩

/-- **Example.**  On the Yoneda algebra of the free module of rank one over `ℤ[i]` a scalar is
multiplication by itself, not by its conjugate: the endomorphism in degree zero that it gives
sends `1` to the scalar. -/
theorem algebraMap_gaussianInt (r : GaussianInt)
    (f : ModuleCat.of GaussianInt GaussianInt ⟶ ModuleCat.of GaussianInt GaussianInt)
    (h : algebraMap GaussianInt (ExtAlgebra (ModuleCat.of GaussianInt GaussianInt)) r =
      ExtAlgebra.of 0 (Ext.mk₀ f)) :
    f.hom (1 : GaussianInt) = r := by
  rw [algebraMap_eq] at h
  rw [← (Ext.mk₀_bijective _ _).1 (of_injective 0 h)]
  exact mul_one r

/-- The ring `k[x₁, …, x_m]/(x₁^N₁, …, x_m^N_m)` has a character. -/
theorem exists_character_truncated (k : Type u) [Field k] {m : ℕ} (N : Fin m → ℕ)
    (hN : ∀ i, 2 ≤ N i) :
    Nonempty ((MvPolynomial (Fin m) k ⧸
      Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin m) k) ^ N i))
      →ₐ[k] k) :=
  FurtherTheory.TruncatedExt.exists_character N fun i => by have := hN i; omega

/-- **Value.**  For the residue field of `k[x₀, …, x_m]/(x₀^N₀, …, x_m^N_m)`, `N_i ≥ 2`, over any
field `k` the scalar multiples and sums of the classes of degree `n` form a space over `k` of
dimension `(n + m).choose m`. -/
theorem finrank_degree_truncated (k : Type u) [Field k] {m : ℕ} (N : Fin (m + 1) → ℕ)
    (hN : ∀ i, 2 ≤ N i)
    (ε : (MvPolynomial (Fin (m + 1)) k ⧸
        Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) k) ^ N i))
      →ₐ[k] k) (n : ℕ) :
    Module.finrank k (Submodule.span k (Set.range (ExtAlgebra.of n :
      Ext (FurtherTheory.TruncatedExt.residue ε) (FurtherTheory.TruncatedExt.residue ε) n →
        ExtAlgebra (FurtherTheory.TruncatedExt.residue ε)))) = (n + m).choose m := by
  set X := FurtherTheory.TruncatedExt.residue ε
  let f : Ext X X n →ₗ[k] ExtAlgebra X :=
    { toFun := ExtAlgebra.of n
      map_add' := map_add _
      map_smul' := fun r x => (smul_of k r n x).symm }
  rw [show Submodule.span k (Set.range (ExtAlgebra.of n : Ext X X n → ExtAlgebra X)) =
    LinearMap.range f from (congrArg (Submodule.span k) (LinearMap.coe_range f).symm).trans
      (Submodule.span_eq _), LinearMap.finrank_range_of_inj (f := f) (of_injective n)]
  exact FurtherTheory.TruncatedExt.finrank_ext_trunc N hN ε n

open FurtherTheory in
/-- **Value.**  The Yoneda algebra of the residue field of `k[x]/(x^N)`, `N ≥ 2`: there are a class
`ξ` of degree one and a class `η` of degree two that commute, the monomials `η ^ m` and `η ^ m * ξ`
form a basis over `k`, and the square of `ξ` is `η` for `N = 2` and zero for `N ≥ 3`. -/
theorem exists_basis_residue {k : Type u} [Field k] {N : ℕ} (hN : 2 ≤ N)
    (ε : AdjoinRoot (Polynomial.X ^ N : Polynomial k) →ₐ[k] k) :
    ∃ (x : Ext (TruncatedExt.residue ε) (TruncatedExt.residue ε) 1)
      (y : Ext (TruncatedExt.residue ε) (TruncatedExt.residue ε) 2)
      (ξ η : ExtAlgebra (TruncatedExt.residue ε)),
      ξ = ExtAlgebra.of 1 x ∧ η = ExtAlgebra.of 2 y ∧ Commute ξ η ∧
      ξ * ξ = (if N = 2 then η else 0) ∧
      ∃ b : Module.Basis (ℕ × Fin 2) k (ExtAlgebra (TruncatedExt.residue ε)),
        ∀ p, b p = η ^ p.1 * ξ ^ (p.2 : ℕ) := by
  obtain ⟨h0, x, y, h1, h2, h3, h4⟩ := exists_ext_generators_truncated hN ε
  let ξ : ExtAlgebra (TruncatedExt.residue ε) := ExtAlgebra.of 1 x
  let η : ExtAlgebra (TruncatedExt.residue ε) := ExtAlgebra.of 2 y
  have hc : Commute ξ η := (ExtAlgebra.of_mul_of x y).trans
    ((congrArg (ExtAlgebra.of 3) h3.symm).trans (ExtAlgebra.of_mul_of y x).symm)
  have key : ∀ n, ∃ c : Ext (TruncatedExt.residue ε) (TruncatedExt.residue ε) n,
      ExtAlgebra.of n c = η ^ (n / 2) * ξ ^ (n % 2) ∧ Function.Bijective fun r : k => r • c := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨Ext.mk₀ (𝟙 _), by rw [← ExtAlgebra.one_def]; simp, ?_⟩
      convert (Ext.mk₀_bijective _ _).comp h0 using 1
      exact funext fun r => (Ext.mk₀_smul _ _).symm
    | one => exact ⟨x, by simp [ξ], h1⟩
    | more n ih _ =>
      obtain ⟨c, hc1, hc2⟩ := ih
      refine ⟨y.comp c (add_comm 2 n), (ExtAlgebra.of_mul_of c y).symm.trans ?_, ?_⟩
      · rw [hc1, show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega, pow_succ,
          mul_assoc, mul_assoc]
        exact congrArg _ (hc.pow_left _)
      · convert (h2 n).comp hc2 using 1
        exact funext fun r => (Ext.comp_smul _ _ _ _).symm
  choose c hc1 hc2 using key
  obtain ⟨b, hb⟩ := exists_basis_directSum c hc2
  refine ⟨x, y, ξ, η, rfl, rfl, hc, (ExtAlgebra.of_mul_of x x).trans ?_,
    b.reindex (Nat.divModEquiv 2), fun p => ?_⟩
  · rw [h4]
    split_ifs
    · rfl
    · exact map_zero _
  · obtain ⟨n, rfl⟩ := (Nat.divModEquiv 2).surjective p
    exact ((b.reindex_apply _ _).trans (congrArg b (Equiv.symm_apply_apply _ n))).trans
      ((hb n).trans (hc1 n))

open FurtherTheory in
/-- **Value.**  The Yoneda algebra of the residue field of `k[x]/(x^N)`, `N ≥ 2`, is generated over
`k` by a class of degree one and a class of degree two, so it is a finitely generated algebra. -/
theorem finiteType_residue {k : Type u} [Field k] {N : ℕ} (hN : 2 ≤ N)
    (ε : AdjoinRoot (Polynomial.X ^ N : Polynomial k) →ₐ[k] k) :
    (∃ (x : Ext (TruncatedExt.residue ε) (TruncatedExt.residue ε) 1)
      (y : Ext (TruncatedExt.residue ε) (TruncatedExt.residue ε) 2),
      Algebra.adjoin k {(ExtAlgebra.of 1 x : ExtAlgebra (TruncatedExt.residue ε)),
        ExtAlgebra.of 2 y} = ⊤) ∧
      Algebra.FiniteType k (ExtAlgebra (TruncatedExt.residue ε)) := by
  obtain ⟨x, y, ξ, η, rfl, rfl, -, -, b, hb⟩ := exists_basis_residue hN ε
  have h : Algebra.adjoin k {(ExtAlgebra.of 1 x : ExtAlgebra (TruncatedExt.residue ε)),
      ExtAlgebra.of 2 y} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun p _ => Subalgebra.smul_mem _ ?_ _
    rw [hb]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _)
  exact ⟨⟨x, y, h⟩, ⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, h⟩⟩⟩

/-- **Etingof–Ostrik.**  For the unit object of a finite tensor category over a field of
characteristic zero the Yoneda algebra has nothing in degree one. -/
theorem of_one_unit_eq_zero (k : Type t) [Field k] [CharZero k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [TensorCat.IsTensor k C]
    [TensorCat.IsFiniteAbelian k C] [HasExt.{w} C] (α : Ext (𝟙_ C) (𝟙_ C) 1) :
    ExtAlgebra.of 1 α = 0 := by
  rw [FurtherTheory.ext_one_unit_eq_zero k α, map_zero]

/-- **Etingof–Ostrik.**  So the classes of degree one generate no more than the scalars, while for
the residue field of the dual numbers they generate the whole algebra. -/
theorem mem_adjoin_degree_one_unit (k : Type t) [Field k] [CharZero k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [TensorCat.IsTensor k C]
    [TensorCat.IsFiniteAbelian k C] [HasExt.{w} C] (x : ExtAlgebra (𝟙_ C)) :
    x ∈ Algebra.adjoin k (Set.range (ExtAlgebra.of 1 : Ext (𝟙_ C) (𝟙_ C) 1 → ExtAlgebra (𝟙_ C))) ↔
      ∃ r : k, algebraMap k (ExtAlgebra (𝟙_ C)) r = x := by
  refine ⟨fun hx => Algebra.mem_bot.1 (Algebra.adjoin_le (S := ⊥) ?_ hx), ?_⟩
  · rintro _ ⟨α, rfl⟩
    rw [of_one_unit_eq_zero k α]
    exact zero_mem _
  · rintro ⟨r, rfl⟩
    exact Subalgebra.algebraMap_mem _ r

/-- **Etingof–Ostrik.**  The Yoneda algebra of the unit object of a finite multitensor category is
graded-commutative: classes of degrees `i` and `j` commute up to the scalar `(-1) ^ (i * j)`. -/
theorem unit_mul_comm (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [TensorCat.IsMultitensor k C] [TensorCat.IsFiniteAbelian k C]
    [HasExt.{w} C] {i j : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j) :
    ExtAlgebra.of i a * ExtAlgebra.of j b =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a : ExtAlgebra (𝟙_ C)) := by
  have : EnoughProjectives C := TensorCat.IsFiniteAbelian.enoughProjectives k
  have : MonoidalPreadditive C := TensorCat.IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  have := fun X : C => preservesFiniteLimits_tensorRight_of_hasLeftDual X
  have := fun X : C => preservesFiniteColimits_tensorRight_of_hasRightDual X
  have := fun X : C => preservesFiniteLimits_tensorLeft_of_hasRightDual X
  have := fun X : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual X
  have hcongr : ∀ {n : ℕ} (h : i + j = n), ExtAlgebra.of n (a.comp b h) =
      ExtAlgebra.of (i + j) (a.comp b rfl) := by
    rintro _ rfl
    rfl
  rw [ExtAlgebra.of_mul_of, ExtAlgebra.of_mul_of, hcongr,
    FurtherTheory.unit_comp_comm k b a (add_comm j i), mul_comm j i]
  exact (smul_of k _ _ _).symm

end Examples

end CategoryTheory.Abelian.ExtAlgebraSanity

end
