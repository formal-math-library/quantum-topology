import Canon.AlgebraicTopology.Bordism.AndersonBrownPeterson
import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

open CategoryTheory MonoidalCategory Opposite MvPolynomial

namespace SteenrodAlgebra

open AOneGenerators

namespace ABPSanity

/-- The Steenrod algebra acting on `H̃^*(S⁰; 𝔽₂) = 𝔽₂` through its augmentation. -/
@[reducible] noncomputable def pointModule : Module (SteenrodAlgebra 2) (ZMod 2) :=
  Module.compHom (ZMod 2) (augmentation 2).toRingHom

/-- `ε(Sqⁿ) = 1` if `n = 0` and `0` otherwise. -/
theorem augmentation_power (n : ℕ) :
    augmentation 2 (power 2 n) = if n = 0 then 1 else 0 := by
  simp [augmentation, power, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `H^*(BO(2)) = 𝔽₂[w₁, w₂]`. -/
abbrev R : Type := MvPolynomial (Fin 2) (ZMod 2)

/-- `w₁ⁱ w₂ʲ` is the monomial of exponent `(i, j)`. -/
theorem monomial_eq (i j : ℕ) :
    (X 0 ^ i * X 1 ^ j : R) = monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

/-- On `𝔽₂[w₁, w₂]` with `U = 1`, `Fₙ` lies in the span of the monomials of `w₂`-degree `≤ n`. -/
theorem filtration_le (n : ℤ) :
    MOTwo.filtration (1 : R) n ≤ restrictSupport (ZMod 2) {m | ((m 1 : ℕ) : ℤ) ≤ n} := by
  rw [MOTwo.filtration, Submodule.span_le]
  rintro x ⟨i, j, hj, rfl⟩
  rw [SetLike.mem_coe, mem_restrictSupport_iff (ZMod 2), smul_eq_mul, mul_one, monomial_eq]
  intro m hm
  obtain rfl := Finset.mem_singleton.mp
    (support_monomial_subset (R := ZMod 2) (Finset.mem_coe.mp hm))
  simpa using hj

/-- On `𝔽₂[w₁, w₂]` with `U = 1`, `F̄ₙ` lies in the span of the monomials of `w₂`-degree `n`. -/
theorem filtrationBar_le (n : ℤ) :
    MOTwo.filtrationBar (1 : R) n ≤ restrictSupport (ZMod 2) {m | ((m 1 : ℕ) : ℤ) = n} := by
  rw [MOTwo.filtrationBar, Submodule.span_le]
  rintro x ⟨i, j, hj, rfl⟩
  rw [SetLike.mem_coe, mem_restrictSupport_iff (ZMod 2), smul_eq_mul, mul_one, monomial_eq]
  intro m hm
  obtain rfl := Finset.mem_singleton.mp
    (support_monomial_subset (R := ZMod 2) (Finset.mem_coe.mp hm))
  simpa using hj

/-- Membership in `cellGrading`. -/
@[simp] theorem mem_cellGrading {k : ℕ} (deg : Fin k → ℤ) (n : ℤ) (v : Fin k → ZMod 2) :
    v ∈ cellGrading deg n ↔ ∀ j, deg j ≠ n → v j = 0 := Iff.rfl

/-- A graded ring from a finite family of projections onto its homogeneous parts. -/
@[reducible] noncomputable def gradedRingOfProjections {A : Type*} [Ring A]
    (𝒜 : ℤ → AddSubgroup A) (hone : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ (m n : ℤ) (a b : A), a ∈ 𝒜 m → b ∈ 𝒜 n → a * b ∈ 𝒜 (m + n))
    (p : ℤ → A →+ A) (s : Finset ℤ) (hmem : ∀ (n : ℤ) (a : A), p n a ∈ 𝒜 n)
    (hne : ∀ m n : ℤ, m ≠ n → ∀ a ∈ 𝒜 m, p n a = 0)
    (hsum : ∀ a : A, ∑ n ∈ s, p n a = a) : GradedRing 𝒜 :=
  have same : ∀ (n : ℤ), ∀ a ∈ 𝒜 n, p n a = a := fun n a ha => by
    by_cases hn : n ∈ s
    · have h := Finset.sum_eq_single_of_mem (f := fun m => p m a) n hn
        (fun m _ hm => hne n m hm.symm a ha)
      exact h.symm.trans (hsum a)
    · have h0 : ∑ m ∈ s, p m a = 0 := Finset.sum_eq_zero fun m hm =>
        hne n m (fun h => hn (by rw [h]; exact hm)) a ha
      have h1 : a = 0 := (hsum a).symm.trans h0
      rw [h1, map_zero]
  have left : ∀ a : A, DirectSum.coeAddMonoidHom 𝒜
      (∑ n ∈ s, DirectSum.of (fun n => 𝒜 n) n ⟨p n a, hmem n a⟩) = a := fun a => by
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    exact hsum a
  have key : ∀ (n : ℤ) (x : DirectSum ℤ fun n => 𝒜 n),
      p n (DirectSum.coeAddMonoidHom 𝒜 x) = (x n : A) := fun n x => by
    refine DirectSum.induction_on x ?_ (fun m a => ?_) (fun x y hx hy => ?_)
    · simp
    · rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : m = n
      · subst h
        rw [DirectSum.of_eq_same]
        exact same _ _ a.2
      · rw [hne m n h a a.2]
        first
          | simp [DirectSum.of_eq_of_ne _ _ a h]
          | simp [DirectSum.of_eq_of_ne _ _ a (Ne.symm h)]
          | simp [DirectSum.of_apply, h]
    · first
        | (simp only [map_add, hx, hy]; rfl)
        | simp [hx, hy]
  { one_mem := hone
    mul_mem := by
      intro m n a b ha hb
      exact hmul m n a b ha hb
    decompose' := fun a => ∑ n ∈ s, DirectSum.of (fun n => 𝒜 n) n ⟨p n a, hmem n a⟩
    left_inv := left
    right_inv := fun x => by
      refine DFinsupp.ext fun n => Subtype.ext ?_
      have h := congrArg (p n) (left (DirectSum.coeAddMonoidHom 𝒜 x))
      exact (key n _).symm.trans (h.trans (key n x)) }

/-- The grading of `A/(A Sq¹ + A Sq²)` by the classes of the operations of degree `n`. -/
def koGrading {A : Type*} [Ring A] [Algebra (ZMod 2) A] (g : AOneGenerators A)
    (𝒜 : ℤ → AddSubgroup A) (n : ℤ) : AddSubgroup (A ⧸ Submodule.span A {g.sq1, g.sq2}) :=
  (𝒜 n).map (Submodule.span A {g.sq1, g.sq2}).mkQ.toAddMonoidHom

/-- Membership in `koGrading`. -/
theorem mem_koGrading {A : Type*} [Ring A] [Algebra (ZMod 2) A] (g : AOneGenerators A)
    (𝒜 : ℤ → AddSubgroup A) (n : ℤ) (x : A ⧸ Submodule.span A {g.sq1, g.sq2}) :
    x ∈ koGrading g 𝒜 n ↔ ∃ a ∈ 𝒜 n, x = Submodule.Quotient.mk a := by
  rw [koGrading, AddSubgroup.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- The trivial `A(1)`-structure on `𝔽₂`. -/
def trivialGenerators : AOneGenerators (ZMod 2) := ⟨0, 0, by simp, by simp, rfl⟩

/-- `𝔽₂` concentrated in degree `0`. -/
def trivialOperations (n : ℤ) : AddSubgroup (ZMod 2) where
  carrier := {a | n ≠ 0 → a = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
  neg_mem' := fun ha h => by rw [ha h, neg_zero]

/-- `𝔽₂` is a graded ring, concentrated in degree `0`. -/
@[reducible] noncomputable def trivialGradedRing : GradedRing trivialOperations :=
  gradedRingOfProjections trivialOperations (fun h => absurd rfl h)
    (fun m n a b ha hb h => by
      by_cases hm : m = 0
      · rw [hb (fun hn => h (by rw [hm, hn, add_zero])), mul_zero]
      · rw [ha hm, zero_mul])
    (fun n => if n = 0 then AddMonoidHom.id _ else 0) {0}
    (fun n a h => by simp [h])
    (fun m n h a ha => by
      by_cases hn : n = 0
      · rw [ha (fun hm => h (hm.trans hn.symm)), map_zero]
      · simp [hn])
    (fun a => by simp)

/-- A one-object `KoSetting` in which every homotopy group is zero. -/
noncomputable def trivialSetting : KoSetting (Discrete PUnit.{1}) trivialGenerators where
  operations := trivialOperations
  gradedRing := trivialGradedRing
  sq1_mem := fun _ => rfl
  sq2_mem := fun _ => rfl
  cohomology := (Functor.const _).obj (ModuleCat.of (ZMod 2)
    (ZMod 2 ⧸ Submodule.span (ZMod 2) {trivialGenerators.sq1, trivialGenerators.sq2}))
  grading _ n := koGrading trivialGenerators trivialOperations n
  homotopy _ := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  ko := ⟨PUnit.unit⟩
  koCohomology := LinearEquiv.refl (ZMod 2) _
  mem_grading_ko_iff n x := mem_koGrading trivialGenerators trivialOperations n x

end ABPSanity

open ABPSanity

/-- Degenerate case `n = 0`: since `Sq⁰ = 1`, the Wu formula forces `w₀ · U = U`. -/
theorem SatisfiesWuFormula.smul_eq_of_zero {H T : Type*} [CommRing H] [AddCommGroup T]
    [Module H T] [Module (SteenrodAlgebra 2) T] {U : T} {w : ℕ → H}
    (h : SatisfiesWuFormula U w) : w 0 • U = U := by
  have h0 : power 2 0 = 1 := by
    rw [power, RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.power_zero (p := 2)), map_one]
  rw [← h 0, h0, one_smul]

/-- The rank-zero bundle over a point, with Thom class `1 ∈ H̃^*(S⁰) = 𝔽₂`, satisfies the
Wu formula with `w = 1`, i.e. `w₀ = 1` and `wₙ = 0` for `n > 0`. -/
theorem satisfiesWuFormula_point :
    letI := pointModule
    SatisfiesWuFormula (1 : ZMod 2) (fun n => if n = 0 then (1 : ZMod 2) else 0) := by
  intro n
  change augmentation 2 (power 2 n) * 1 = _
  rw [augmentation_power]
  rfl

/-- Non-instance: on the point, the classes `wₙ = 1` for all `n` violate the Wu formula, since
`Sq¹(1) = 0 ≠ 1 · 1`. -/
theorem not_satisfiesWuFormula_point_one :
    letI := pointModule
    ¬ SatisfiesWuFormula (1 : ZMod 2) (fun _ => (1 : ZMod 2)) := by
  intro h
  have h1 : augmentation 2 (power 2 1) * 1 = 1 * 1 := h 1
  rw [augmentation_power] at h1
  exact absurd h1 (by decide)

/-- Degenerate case: `F₋₁ = F̄₋₁ = 0`. -/
theorem MOTwo.filtration_neg_one {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module (MvPolynomial (Fin 2) (ZMod 2)) M] (U : M) :
    MOTwo.filtration U (-1) = ⊥ ∧ MOTwo.filtrationBar U (-1) = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [MOTwo.filtration, Submodule.span_eq_bot]
    rintro x ⟨i, j, hj, -⟩
    omega
  · rw [MOTwo.filtrationBar, Submodule.span_eq_bot]
    rintro x ⟨i, j, hj, -⟩
    omega

/-- `Fₙ` bounds the `w₂`-exponent and not the `w₁`-exponent: on `𝔽₂[w₁, w₂]` with `U = 1`,
`w₂ ∈ F₁`, `w₁⁵ ∈ F₀` and `w₂ ∉ F₀`. -/
theorem MOTwo.filtration_free :
    (X 1 : R) ∈ MOTwo.filtration (1 : R) 1 ∧ (X 0 ^ 5 : R) ∈ MOTwo.filtration (1 : R) 0 ∧
      (X 1 : R) ∉ MOTwo.filtration (1 : R) 0 := by
  refine ⟨Submodule.subset_span ⟨0, 1, by norm_num, by simp⟩,
    Submodule.subset_span ⟨5, 0, by norm_num, by simp⟩, fun h => ?_⟩
  have := (mem_restrictSupport_iff (ZMod 2)).mp (filtration_le 0 h)
  simp [support_X] at this

/-- `F̄ₙ` is the graded piece, not `Fₙ`: on `𝔽₂[w₁, w₂]` with `U = 1`, `w₁³w₂ ∈ F̄₁` and
`w₁³ ∉ F̄₁`. -/
theorem MOTwo.filtrationBar_free :
    (X 0 ^ 3 * X 1 : R) ∈ MOTwo.filtrationBar (1 : R) 1 ∧
      (X 0 ^ 3 : R) ∉ MOTwo.filtrationBar (1 : R) 1 := by
  refine ⟨Submodule.subset_span ⟨3, 1, by norm_num, by simp⟩, fun h => ?_⟩
  have := (mem_restrictSupport_iff (ZMod 2)).mp (filtrationBar_le 1 h)
  rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero] at this
  simp at this

/-- Test (`H(H^*MO(2); Qᵢ)` has basis `{U w₂^{2n+1}}`): in `M`, the Joker, the class `U w₂` in
degree `2` is a `Q₀`-cycle and a `Q₁`-cycle and is not a boundary for either. -/
theorem MOTwo.joker_margolis (i : Fin 2) :
    Joker.action.milnorQ i • (Pi.single 2 1 : Joker) = 0 ∧
      ∀ x : Joker, Joker.action.milnorQ i • x ≠ Pi.single 2 1 := by
  refine ⟨?_, fun x h => ?_⟩
  · funext j
    fin_cases i <;> fin_cases j <;> simp [milnorQ, Joker.action, Module.End.smul_def]
  · have h2 := congrFun h 2
    fin_cases i <;> simp [milnorQ, Joker.action, Module.End.smul_def] at h2

/-- `N` is the single cell `U w₂³` in degree `6`: it is all of degree `6` and meets no other
degree. -/
theorem MOTwo.N_grading :
    MOTwo.N.grading 6 = ⊤ ∧ ∀ n ≠ 6, ∀ v ∈ MOTwo.N.grading n, v = 0 := by
  refine ⟨eq_top_iff.mpr fun v _ => ?_, fun n hn v hv => ?_⟩
  · simp only [MOTwo.N.grading, mem_cellGrading]
    intro j hj
    fin_cases j
    simp at hj
  · funext j
    fin_cases j
    exact hv 0 (by simpa using (Ne.symm hn))

/-- Test (`Q₀(U) = 0`, `Q₁(U) = U w₃`, `Q₁(U w₂²) = U w₂²w₃`): in `M`, `Q₀ U = 0` and
`Q₁ U = U w₃`; in `N`, `Q₁(U w₂²) = U w₂²w₃`. -/
theorem MSOThree.milnorQ_bottom :
    MSOThree.M.action.milnorQ 0 • (Pi.single 0 1 : MSOThree.M) = 0 ∧
      MSOThree.M.action.milnorQ 1 • (Pi.single 0 1 : MSOThree.M) = Pi.single 2 1 ∧
      MSOThree.N.action.milnorQ 1 • (Pi.single 0 1 : MSOThree.N) = Pi.single 4 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [milnorQ, MSOThree.M.action, MSOThree.N.action, Module.End.smul_def]

/-- `M` and `N` have no free submodules: `b = Sq²Sq²Sq²` acts by zero on both. -/
theorem MSOThree.hasNoFreeSubmodules :
    MSOThree.M.action.HasNoFreeSubmodules MSOThree.M ∧
      MSOThree.N.action.HasNoFreeSubmodules MSOThree.N := by
  refine ⟨fun v => ?_, fun v => ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [bOperator, topElement, MSOThree.M.action, MSOThree.N.action, Module.End.smul_def]

/-- Test (`H(MSO(3); Q₁)` has basis `{U w₂^{2j+1}}`): in `N`, `U w₂³ = e₂ + e₃` is a
`Q₁`-cycle and not a `Q₁`-boundary. In `M`, `U w₂` is a `Q₁`-cycle and not a `Q₁`-boundary. -/
theorem MSOThree.margolis_Q1 :
    (MSOThree.N.action.milnorQ 1 • (Pi.single 2 1 + Pi.single 3 1 : MSOThree.N) = 0 ∧
      ∀ x : MSOThree.N, MSOThree.N.action.milnorQ 1 • x ≠ Pi.single 2 1 + Pi.single 3 1) ∧
    (MSOThree.M.action.milnorQ 1 • (Pi.single 1 1 : MSOThree.M) = 0 ∧
      ∀ x : MSOThree.M, MSOThree.M.action.milnorQ 1 • x ≠ Pi.single 1 1) := by
  refine ⟨⟨?_, fun x h => ?_⟩, ⟨?_, fun x h => ?_⟩⟩
  · funext j
    fin_cases j <;> simp [milnorQ, MSOThree.N.action, Module.End.smul_def]
    decide
  · have h2 := congrFun h 2
    simp [milnorQ, MSOThree.N.action, Module.End.smul_def] at h2
  · funext j
    fin_cases j <;> simp [milnorQ, MSOThree.M.action, Module.End.smul_def]
  · have h1 := congrFun h 1
    simp [milnorQ, MSOThree.M.action, Module.End.smul_def] at h1

/-- The gradings are compatible with the action: `Sq¹` raises degree by `1` and `Sq²` by `2`, on
`M` and on `N`. -/
theorem MSOThree.graded (n : ℤ) :
    (∀ x ∈ MSOThree.M.grading n, MSOThree.M.action.sq1 • x ∈ MSOThree.M.grading (n + 1) ∧
      MSOThree.M.action.sq2 • x ∈ MSOThree.M.grading (n + 2)) ∧
    (∀ x ∈ MSOThree.N.grading n, MSOThree.N.action.sq1 • x ∈ MSOThree.N.grading (n + 1) ∧
      MSOThree.N.action.sq2 • x ∈ MSOThree.N.grading (n + 2)) := by
  refine ⟨fun x hx => ⟨fun j hj => ?_, fun j hj => ?_⟩,
    fun x hx => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩ <;>
  simp only [MSOThree.M.grading, MSOThree.N.grading, mem_cellGrading] at hx <;>
  fin_cases j <;>
  simp [MSOThree.M.action, MSOThree.N.action, Module.End.smul_def] at hj ⊢ <;>
  exact hx _ (by simp; omega)

/-- The homotopy of `ko ∧ W` is determined by `E`: any two factorisations `ko ∧ W → E`,
`ko ∧ W' → E` of the connective cover have isomorphic `πₙ` in every degree, negative ones
included. -/
theorem KoSetting.ConnectiveCoverFactor.homotopy_iso {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} {S : KoSetting C g} {E : C}
    (W W' : S.ConnectiveCoverFactor E) (n : ℤ) :
    Nonempty ((S.homotopy n).obj (S.ko ⊗ W.obj) ≅ (S.homotopy n).obj (S.ko ⊗ W'.obj)) := by
  rcases lt_or_ge n 0 with hn | hn
  · exact ⟨(W.isZero_homotopy n hn).iso (W'.isZero_homotopy n hn)⟩
  · have := W.isIso_homotopy n hn
    have := W'.isIso_homotopy n hn
    exact ⟨asIso ((S.homotopy n).map W.toCover) ≪≫ (asIso ((S.homotopy n).map W'.toCover)).symm⟩

/-- Degenerate case: in the one-object setting with trivial homotopy, the object itself is a
factorisation of the connective cover; the laws are jointly satisfiable. -/
theorem KoSetting.ConnectiveCoverFactor.nonempty_trivial :
    Nonempty (trivialSetting.ConnectiveCoverFactor ⟨PUnit.unit⟩) :=
  ⟨{ obj := ⟨PUnit.unit⟩
     toCover := 𝟙 _
     isZero_homotopy := fun _ _ => @AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)
       (inferInstanceAs (Subsingleton PUnit))
     isIso_homotopy := fun _ _ => by
       change IsIso (𝟙 _)
       infer_instance
     finite_cohomology := Finite.of_surjective _ (Submodule.mkQ_surjective _) }⟩

namespace ABPSanity

/-- `End(Joker)` is finite: `Joker = 𝔽₂⁵`. -/
instance instFiniteEndJoker : Finite (Module.End (ZMod 2) Joker) :=
  Finite.of_injective (fun f : Module.End (ZMod 2) Joker => (f : Joker → Joker))
    DFunLike.coe_injective

/-- The endomorphisms of the Joker that raise degree by `n`; the `j`-th cell has degree `j`. -/
def jokerOperations (n : ℤ) : AddSubgroup (Module.End (ZMod 2) (Fin 5 → ZMod 2)) where
  carrier := {f | ∀ (d : ℤ) (v : Fin 5 → ZMod 2),
    (∀ k : Fin 5, ((k : ℕ) : ℤ) ≠ d → v k = 0) →
      ∀ i : Fin 5, ((i : ℕ) : ℤ) ≠ d + n → f v i = 0}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun {f g} hf hg d v hv i hi => by
    change f v i + g v i = 0
    rw [hf d v hv i hi, hg d v hv i hi, add_zero]
  neg_mem' := fun {f} hf d v hv i hi => by
    change -(f v i) = 0
    rw [hf d v hv i hi, neg_zero]

/-- The projection of the Joker onto its part of degree `d`. -/
noncomputable def jokerCell (d : ℤ) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v k := if ((k : ℕ) : ℤ) = d then v k else 0
  map_add' v w := by
    funext k
    by_cases h : ((k : ℕ) : ℤ) = d <;> simp [h]
  map_smul' c v := by
    funext k
    by_cases h : ((k : ℕ) : ℤ) = d <;> simp [h]

/-- The coordinates of `jokerCell`. -/
theorem jokerCell_apply (d : ℤ) (v : Fin 5 → ZMod 2) (k : Fin 5) :
    jokerCell d v k = if ((k : ℕ) : ℤ) = d then v k else 0 := rfl

/-- The differences of the degrees of two cells of the Joker. -/
def jokerDegrees : Finset ℤ :=
  Finset.univ.image fun p : Fin 5 × Fin 5 => ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)

/-- A vector is the sum of its homogeneous parts. -/
theorem sum_jokerCell (v : Fin 5 → ZMod 2) (i : Fin 5) :
    ∑ n ∈ jokerDegrees, jokerCell (((i : ℕ) : ℤ) - n) v = v := by
  funext k
  have hk : ((i : ℕ) : ℤ) - ((k : ℕ) : ℤ) ∈ jokerDegrees :=
    Finset.mem_image_of_mem (fun p : Fin 5 × Fin 5 => ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))
      (Finset.mem_univ (i, k))
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ hk]
  · rw [jokerCell_apply]
    exact if_pos (by omega)
  · intro n _ hn
    rw [jokerCell_apply]
    exact if_neg (by omega)

/-- The part of degree `n` of an endomorphism of the Joker. -/
noncomputable def jokerProj (n : ℤ) : Module.End (ZMod 2) (Fin 5 → ZMod 2) →+
    Module.End (ZMod 2) (Fin 5 → ZMod 2) where
  toFun f :=
    { toFun := fun v i => f (jokerCell (((i : ℕ) : ℤ) - n) v) i
      map_add' := fun v w => by
        funext i
        simp
      map_smul' := fun c v => by
        funext i
        simp }
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl

/-- `End(Joker)` is a graded ring. -/
@[reducible] noncomputable def jokerGradedRing : GradedRing jokerOperations :=
  gradedRingOfProjections jokerOperations
    (fun d v hv i hi => hv i (by rwa [add_zero] at hi))
    (fun m n f g hf hg d v hv i hi => hf (d + n) (g v) (hg d v hv) i (by omega))
    jokerProj jokerDegrees
    (fun n f d v hv i hi => by
      have h0 : jokerCell (((i : ℕ) : ℤ) - n) v = 0 := funext fun k => by
        rw [jokerCell_apply]
        split_ifs with hk
        · exact hv k (by omega)
        · rfl
      exact congrFun ((congrArg f h0).trans (map_zero f)) i)
    (fun m n h f hf => LinearMap.ext fun v => funext fun i =>
      hf (((i : ℕ) : ℤ) - n) (jokerCell (((i : ℕ) : ℤ) - n) v)
        (fun k hk => by
          rw [jokerCell_apply]
          exact if_neg hk) i (by omega))
    (fun f => LinearMap.ext fun v => funext fun i => by
      refine (congrFun (LinearMap.sum_apply jokerDegrees (fun n => jokerProj n f) v) i).trans ?_
      rw [Finset.sum_apply]
      have h := congrFun (congrArg f (sum_jokerCell v i)) i
      rw [map_sum, Finset.sum_apply] at h
      exact h)

/-- `Sq¹` raises the degree in the Joker by `1`. -/
theorem joker_sq1_mem : Joker.action.sq1 ∈ jokerOperations 1 := by
  refine fun d v hv i hi => ?_
  change Joker.action.sq1 v i = 0
  fin_cases i <;> simp [Joker.action] at hi ⊢ <;>
    exact hv _ (by first | (simp; omega) | omega)

/-- `Sq²` raises the degree in the Joker by `2`. -/
theorem joker_sq2_mem : Joker.action.sq2 ∈ jokerOperations 2 := by
  refine fun d v hv i hi => ?_
  change Joker.action.sq2 v i = 0
  fin_cases i <;> simp [Joker.action] at hi ⊢ <;>
    exact hv _ (by first | (simp; omega) | omega)

/-- The two-degree model: pairs `(A₋₁, A₀)` of abelian groups, with componentwise tensor product. -/
abbrev TwoDeg : Type 1 := ModuleCat.{0} ℤ × ModuleCat.{0} ℤ

/-- `πₙ` of the two-degree model: the first component for `n = −1`, the second for `n = 0`, zero
in every other degree. -/
noncomputable def twoDegHomotopy (n : ℤ) : TwoDeg ⥤ AddCommGrpCat.{0} :=
  if n = -1 then CategoryTheory.Prod.fst _ _ ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  else if n = 0 then CategoryTheory.Prod.snd _ _ ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  else (Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- `π₋₁` is the first component. -/
theorem twoDegHomotopy_neg_one :
    twoDegHomotopy (-1) =
      CategoryTheory.Prod.fst _ _ ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0} := by
  rw [twoDegHomotopy, if_pos rfl]

/-- `π₀` is the second component. -/
theorem twoDegHomotopy_zero :
    twoDegHomotopy 0 =
      CategoryTheory.Prod.snd _ _ ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0} := by
  rw [twoDegHomotopy, if_neg (by decide), if_pos rfl]

/-- `πₙ = 0` for `n ∉ {−1, 0}`. -/
theorem twoDegHomotopy_of_ne (n : ℤ) (h₁ : n ≠ -1) (h₀ : n ≠ 0) :
    twoDegHomotopy n = (Functor.const _).obj (AddCommGrpCat.of PUnit) := by
  rw [twoDegHomotopy, if_neg h₁, if_neg h₀]

/-- The two-degree `KoSetting`: `ko = (0, ℤ)` (connective, `π₀ = ℤ`); cohomology the constant
`A(1)`-module `A/(A Sq¹ + A Sq²)` for `A = End(Joker)` with the Joker's action, so that Stong's
law `H^*(ko) ≅ A//A(1)` holds by `rfl`; graded by the degrees of the operations. -/
noncomputable def twoDegSetting : KoSetting TwoDeg Joker.action where
  operations := jokerOperations
  gradedRing := jokerGradedRing
  sq1_mem := joker_sq1_mem
  sq2_mem := joker_sq2_mem
  cohomology := (Functor.const _).obj (ModuleCat.of (Module.End (ZMod 2) Joker)
    (Module.End (ZMod 2) Joker ⧸
      Submodule.span (Module.End (ZMod 2) Joker) {Joker.action.sq1, Joker.action.sq2}))
  grading _ n := koGrading Joker.action jokerOperations n
  homotopy := twoDegHomotopy
  ko := (ModuleCat.of ℤ PUnit, 𝟙_ (ModuleCat.{0} ℤ))
  koCohomology := LinearEquiv.refl _ _
  mem_grading_ko_iff n x := mem_koGrading Joker.action jokerOperations n x

/-- The homotopy of the setting is `twoDegHomotopy`. -/
theorem twoDegSetting_homotopy : twoDegSetting.homotopy = twoDegHomotopy := rfl

/-- `0 ⊗ M = 0`: every element of the tensor product with the zero module is zero. -/
theorem punit_tensor_eq_zero (M : Type) [AddCommGroup M] [Module ℤ M]
    (x : TensorProduct ℤ PUnit.{1} M) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul a m => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- `π₋₁(ko ∧ W) = 0` for every `W` of the two-degree model: `ko` is connective. -/
theorem subsingleton_homotopy_neg_one_ko_tensor (W : TwoDeg) :
    Subsingleton ((twoDegHomotopy (-1)).obj (twoDegSetting.ko ⊗ W)) := by
  rw [twoDegHomotopy_neg_one]
  exact ⟨fun x y => (punit_tensor_eq_zero W.1 x).trans (punit_tensor_eq_zero W.1 y).symm⟩

/-- The object `E = (ℤ, ℤ)`, non-zero in the negative degree `−1`; its degree-`0` part is written
as the monoidal unit `𝟙_ (ModuleCat ℤ) = ℤ`. -/
noncomputable def twoDegE : TwoDeg := (ModuleCat.of ℤ ℤ, 𝟙_ (ModuleCat.{0} ℤ))

/-- The `ko`-factorisation of the connective cover of `E = (ℤ, ℤ)` in the two-degree model:
`W = S⁰ = 𝟙_`, and `ko ∧ W = ko = (0, ℤ) → E` is zero in degree `−1` and the unitor
`ℤ ⊗ ℤ ≅ ℤ` in degree `0`. Test (`twoDegFactor_kills_neg_one`): the negative degree is killed,
`E₋₁ = ℤ ≠ 0` while `π₋₁(ko ∧ W) = 0`. -/
noncomputable def twoDegFactor : twoDegSetting.ConnectiveCoverFactor twoDegE where
  obj := 𝟙_ TwoDeg
  toCover := (0, (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom)
  isZero_homotopy n hn := by
    rw [twoDegSetting_homotopy]
    by_cases h : n = -1
    · subst h
      exact @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_homotopy_neg_one_ko_tensor _)
    · rw [twoDegHomotopy_of_ne n h (by omega)]
      exact @AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)
        (inferInstanceAs (Subsingleton PUnit))
  isIso_homotopy n hn := by
    rw [twoDegSetting_homotopy]
    by_cases h : n = 0
    · subst h
      rw [twoDegHomotopy_zero]
      change IsIso ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom)
      infer_instance
    · rw [twoDegHomotopy_of_ne n (by omega) h]
      change IsIso (𝟙 (AddCommGrpCat.of PUnit))
      infer_instance
  finite_cohomology := Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- `W = S⁰`, the unit. -/
theorem twoDegFactor_obj : twoDegFactor.obj = 𝟙_ TwoDeg := rfl

/-- `E` has a non-zero negative degree, `E₋₁ = ℤ`. -/
theorem twoDegE_neg_one_nontrivial : Nontrivial ((twoDegHomotopy (-1)).obj twoDegE) := by
  rw [twoDegHomotopy_neg_one]
  exact inferInstanceAs (Nontrivial ℤ)

/-- The negative degree is killed by the cover — `E₋₁ ≠ 0` and `π₋₁(ko ∧ W) = 0`. -/
theorem twoDegFactor_kills_neg_one :
    ¬ Limits.IsZero ((twoDegHomotopy (-1)).obj twoDegE) ∧
      Limits.IsZero ((twoDegHomotopy (-1)).obj (twoDegSetting.ko ⊗ twoDegFactor.obj)) := by
  refine ⟨fun h => ?_, ?_⟩
  · exact not_subsingleton_iff_nontrivial.mpr twoDegE_neg_one_nontrivial
      (AddCommGrpCat.isZero_iff_subsingleton.mp h)
  · rw [← twoDegSetting_homotopy]
    exact twoDegFactor.isZero_homotopy (-1) (by decide)

end ABPSanity

/-- The edges of `M = A(1)·U` carry the right squares: `Sq¹ U = 0` and `Sq² U = U w₂` on the
bottom cell, and `Sq¹ (U w₂) = U w₃`. Catches the labels of the two edges swapped
(`Sq¹ U = U w₂`, `Sq² (U w₂) = U w₃`), which still satisfies the `A(1)` relations.
Catalogue: qt-con-the-a1-modules-m-and-n-used-in-the-mso-3-splitting. -/
theorem MSOThree.M_action_bottom :
    MSOThree.M.action.sq1 • (Pi.single 0 1 : MSOThree.M) = 0 ∧
      MSOThree.M.action.sq2 • (Pi.single 0 1 : MSOThree.M) = Pi.single 1 1 ∧
      MSOThree.M.action.sq1 • (Pi.single 1 1 : MSOThree.M) = Pi.single 2 1 := by
  decide

end SteenrodAlgebra

namespace SteenrodAlgebra

/-- Agreement of `CategoryTheory.Pretriangulated.AdamsResolution.page` with the source's mod `p`
Adams spectral sequence in its `(s, t)` indexing: the `E₁`-page at `(s, t)` is
`π_{t-s}(K_s) = [𝕊, K_s[s - t]]`, the homotopy in total degree `t - s` of the `s`-th cofibre
of the Adams resolution, so the pages abut to `π_{t-s}`.
Catalogue: qt-con-adams-spectral-sequence. -/
theorem adamsResolution_page_one_agreement {C : Type*} [Category C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] {p : ℕ} [Fact p.Prime] {H X : C}
    (A : Pretriangulated.AdamsResolution p H X) (s t : ℤ) :
    Nonempty (A.page 1 s t ≅ AddCommGrpCat.of (𝟙_ C ⟶ (A.K s)⟦s - t⟧)) := by
  let Xc := A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))
  have hZ : (Xc.imageIter 0 (s + 1) (s - t + 1)).comap
      (Xc.k s (s + 1) rfl (s - t) (s - t + 1) rfl).hom = ⊤ := by
    simp only [ExactCouple.imageIter, AddSubgroup.comap_top]
  have hB : ((Xc.kernelIter 0 s (s - t)).map (Xc.j s (s - t)).hom).addSubgroupOf
      ((Xc.imageIter 0 (s + 1) (s - t + 1)).comap
        (Xc.k s (s + 1) rfl (s - t) (s - t + 1) rfl).hom) = ⊥ := by
    simp only [ExactCouple.kernelIter, AddSubgroup.map_bot, AddSubgroup.bot_addSubgroupOf]
  exact ⟨AddEquiv.toAddCommGrpIso (((QuotientAddGroup.quotientAddEquivOfEq hB).trans
    QuotientAddGroup.quotientBot).trans
      ((AddEquiv.addSubgroupCongr hZ).trans AddSubgroup.topEquiv))⟩

end SteenrodAlgebra
