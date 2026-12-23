import Canon.AlgebraicGeometry.DModule.DifferentialOperator
import Canon.AlgebraicGeometry.DModule.Basic
import Canon.RT.Witnesses.AlgebraicGeometry.DModule.LambdaModule
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct Polynomial AlgebraicGeometry WithConv

namespace DifferentialOperatorSanity

/-- The formal disc at `0`: closed subschemes `Spec ℚ[X]/(X^{n+1})`. -/
abbrev disc : ℕ → Ideal ℚ[X] := fun n => Ideal.span {X ^ (n + 1)}

/-- The reduced point `Spec ℚ[X]/(X)` as a one-piece ind-scheme. -/
abbrev point : Unit → Ideal ℚ[X] := fun _ => Ideal.span {X}

/-- `d/dX|₀ : ℚ[X] → ℚ[X]/(X)`, `f ↦ f'(0)`. -/
def dAtZero : Derivation ℚ ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) :=
  (Submodule.mkQ (Ideal.span {(X : ℚ[X])})).compDer Polynomial.derivative'

lemma dAtZero_apply (f : ℚ[X]) :
    dAtZero f = Submodule.mkQ (Ideal.span {(X : ℚ[X])}) (derivative f) := rfl

lemma smul_quot_eq_zero {b : ℚ[X]} (hb : X ∣ b) (y : ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) :
    b • y = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
    Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left hb z

/-- The unit `O_X` of `Mdi(X, O)` (the regular bimodule) is a Diff-bimodule. -/
theorem regular_mem_diffBimodule (k R : Type) [CommRing k] [CommRing R] [Algebra k R] :
    diffBimodule k R (Bimod.regular (structureMon k R)) := fun m => ⟨1, fun l hl => by
  match l, hl with
  | [a], _ =>
    have e : ∀ x y : R, x * y - y * x = 0 := fun x y => by rw [mul_comm, sub_self]
    exact e a m⟩

/-- An `O_X`-bimodule whose two actions agree (an `O`-module) is a Diff-bimodule. -/
theorem mem_diffBimodule_of_symm (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (M : Bimod (structureMon k R) (structureMon k R))
    (h : ∀ (a : R) (m : M.X), M.actLeft.hom (a ⊗ₜ[k] m) = M.actRight.hom (m ⊗ₜ[k] a)) :
    diffBimodule k R M := fun m => ⟨1, fun l hl => by
  match l, hl with
  | [a], _ => exact sub_eq_zero.2 (h a m)⟩

/-- `Mdi(X, O)` is closed under its tensor `⊗_{O_X}` (`Bimod.tensorBimod`, which elaborates on
`ModuleCat k` with the module's scoped instances): `ad(a)(d ⊗ d') = ad(a)d ⊗ d' + d ⊗ ad(a)d'`. -/
theorem diffBimodule_tensorBimod (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    {M N : Bimod (structureMon k R) (structureMon k R)}
    (hM : diffBimodule k R M) (hN : diffBimodule k R N) :
    diffBimodule k R (M.tensorBimod N) := by
  let Killed : ∀ {V : Type} [AddCommGroup V] [Module k V], (R → V →ₗ[k] V) → ℕ → V → Prop :=
    fun f n v => ∀ l : List R, l.length = n → l.foldl (fun x a => f a x) v = 0
  have foldl_zero : ∀ {V : Type} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V)
      (l : List R), l.foldl (fun x a => f a x) 0 = 0 := by
    intro V _ _ f l
    induction l with
    | nil => rfl
    | cons a l ih => simpa only [List.foldl_cons, map_zero] using ih
  have foldl_add : ∀ {V : Type} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V)
      (l : List R) (x y : V), l.foldl (fun x a => f a x) (x + y) =
        l.foldl (fun x a => f a x) x + l.foldl (fun x a => f a x) y := by
    intro V _ _ f l
    induction l with
    | nil => intro x y; rfl
    | cons a l ih => intro x y; simp only [List.foldl_cons, map_add, ih]
  have mono : ∀ {V : Type} [AddCommGroup V] [Module k V] (f : R → V →ₗ[k] V) {n m : ℕ}
      {v : V}, Killed f n v → n ≤ m → Killed f m v := by
    intro V _ _ f n m v hv hnm l hl
    rw [← List.take_append_drop n l, List.foldl_append,
      hv _ (by rw [List.length_take, hl, min_eq_left hnm]), foldl_zero]
  let ad : ∀ P : Bimod (structureMon k R) (structureMon k R), R → P.X →ₗ[k] P.X :=
    fun P a => P.actLeft.hom ∘ₗ TensorProduct.mk k R P.X a -
      P.actRight.hom ∘ₗ (TensorProduct.mk k P.X R).flip a
  let h : R → (M.X ⊗[k] N.X) →ₗ[k] M.X ⊗[k] N.X :=
    fun a => TensorProduct.map (ad M a) LinearMap.id + TensorProduct.map LinearMap.id (ad N a)
  have tmul_killed : ∀ (p q : ℕ) (m : M.X) (n : N.X), Killed (ad M) p m → Killed (ad N) q n →
      Killed h (p + q) (m ⊗ₜ n) := by
    intro p q m n hm hn l hl
    induction l generalizing p q m n with
    | nil =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp at hl; omega
      obtain rfl : m = 0 := hm [] rfl
      rw [TensorProduct.zero_tmul]
      rfl
    | cons a l ih =>
      rw [List.foldl_cons]
      change l.foldl _ (ad M a m ⊗ₜ n + m ⊗ₜ ad N a n) = 0
      rw [foldl_add]
      have h1 : l.foldl (fun x a => h a x) (ad M a m ⊗ₜ n) = 0 := by
        rcases p with _ | p
        · obtain rfl : m = 0 := hm [] rfl
          rw [map_zero, TensorProduct.zero_tmul, foldl_zero]
        · exact ih p q _ n (fun l' hl' => hm (a :: l') (by simp [hl'])) hn
            (by simp at hl; omega)
      have h2 : l.foldl (fun x a => h a x) (m ⊗ₜ ad N a n) = 0 := by
        rcases q with _ | q
        · obtain rfl : n = 0 := hn [] rfl
          rw [map_zero, TensorProduct.tmul_zero, foldl_zero]
        · exact ih p q m _ hm (fun l' hl' => hn (a :: l') (by simp [hl']))
            (by simp at hl; omega)
      rw [h1, h2, add_zero]
  have all_killed : ∀ z : M.X ⊗[k] N.X, ∃ n, Killed h n z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun l _ => foldl_zero h l⟩
    | tmul m n =>
      obtain ⟨p, hp⟩ := hM m
      obtain ⟨q, hq⟩ := hN n
      exact ⟨p + q, tmul_killed p q m n hp hq⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨max n m, fun l hl => ?_⟩
      rw [foldl_add, mono h hn (le_max_left n m) l hl, mono h hm (le_max_right n m) l hl,
        add_zero]
  let π := coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft))
  have hπ : ∀ a, π.hom ∘ₗ h a = ad (M.tensorBimod N) a ∘ₗ π.hom := by
    intro a
    refine TensorProduct.ext' fun m n => ?_
    have hl : (M.tensorBimod N).actLeft.hom (a ⊗ₜ π.hom (m ⊗ₜ n)) =
        π.hom (M.actLeft.hom (a ⊗ₜ m) ⊗ₜ n) :=
      congrArg (fun g => g.hom (a ⊗ₜ[k] (m ⊗ₜ[k] n))) (Bimod.TensorBimod.whiskerLeft_π_actLeft M N)
    have hr : (M.tensorBimod N).actRight.hom (π.hom (m ⊗ₜ n) ⊗ₜ a) =
        π.hom (m ⊗ₜ N.actRight.hom (n ⊗ₜ a)) :=
      congrArg (fun g => g.hom ((m ⊗ₜ[k] n) ⊗ₜ[k] a)) (Bimod.TensorBimod.π_tensor_id_actRight M N)
    have hc : π.hom (M.actRight.hom (m ⊗ₜ a) ⊗ₜ n) = π.hom (m ⊗ₜ N.actLeft.hom (a ⊗ₜ n)) :=
      congrArg (fun g => g.hom ((m ⊗ₜ[k] a) ⊗ₜ[k] n))
        (coequalizer.condition (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft)))
    change π.hom ((M.actLeft.hom (a ⊗ₜ m) - M.actRight.hom (m ⊗ₜ a)) ⊗ₜ n +
        m ⊗ₜ (N.actLeft.hom (a ⊗ₜ n) - N.actRight.hom (n ⊗ₜ a))) =
      (M.tensorBimod N).actLeft.hom (a ⊗ₜ π.hom (m ⊗ₜ n)) -
        (M.tensorBimod N).actRight.hom (π.hom (m ⊗ₜ n) ⊗ₜ a)
    rw [hl, hr, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_add, map_sub, map_sub, hc]
    abel
  have hsurj : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).1 inferInstance
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨n, hn⟩ := all_killed z
  refine ⟨n, fun l hl => ?_⟩
  have key : ∀ (l : List R) (z : M.X ⊗[k] N.X),
      l.foldl (fun x a => ad (M.tensorBimod N) a x) (π.hom z) =
        π.hom (l.foldl (fun x a => h a x) z) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons a l ih =>
      intro z
      simp only [List.foldl_cons]
      exact (congrArg (fun v => l.foldl (fun x a => ad (M.tensorBimod N) a x) v)
        (LinearMap.congr_fun (hπ a) z).symm).trans (ih _)
  exact (key l z).trans ((congrArg π.hom (hn l hl)).trans (map_zero _))

/-- The unit of the monoidal category `Mdi(X, O) = DiffBimod k R` is the regular bimodule `O_X`. -/
theorem tensorUnit_diffBimod (k R : Type) [CommRing k] [CommRing R] [Algebra k R] :
    ((𝟙_ (DiffBimod k R)).obj : Bimod (structureMon k R) (structureMon k R)) =
      Bimod.regular (structureMon k R) := rfl

open MonoidalRightAction in
/-- `M(X, O)` is a right `Mdi(X, O)`-Module: a Diff-bimodule `D` acts on an `O`-module `M` by
`M ⊙ D = M ⊗_{O_X} D` (`Bimod.tensorBimod`). -/
theorem actionObj_diffBimod (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (M : Bimod (𝟙_ (Mon (ModuleCat.{0} k))) (structureMon k R)) (D : DiffBimod k R) :
    M ⊙ᵣ D = M.tensorBimod D.obj := rfl

open MonoidalRightAction in
/-- The unit constraint `M ⊙ 𝟙 = M ⊗_{O_X} O_X ≅ M` of the action is the right unitor of
`Bimod.monBicategory`. -/
theorem actionUnitIso_diffBimod (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (M : Bimod (𝟙_ (Mon (ModuleCat.{0} k))) (structureMon k R)) :
    ρᵣ[DiffBimod k R] M = Bimod.rightUnitorBimod M := rfl

open MonoidalRightAction in
/-- The associativity constraint `M ⊙ (D ⊗ D') ≅ (M ⊙ D) ⊙ D'` of the action is the inverse of the
associator of `Bimod.monBicategory`. -/
theorem actionAssocIso_diffBimod (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (M : Bimod (𝟙_ (Mon (ModuleCat.{0} k))) (structureMon k R)) (D D' : DiffBimod k R) :
    αᵣ M D D' = (Bimod.associatorBimod M D.obj D'.obj).symm := rfl

/-- The translation `σ : f(X) ↦ f(X + 1)` as an algebra map. -/
def shiftAlg : ℚ[X] →ₐ[ℚ] ℚ[X] := Polynomial.aeval (X + 1)

/-- The twisted bimodule `ℚ[X]_σ`: left action by multiplication, right action through `σ`. -/
def twistedBimod : Bimod (structureMon ℚ ℚ[X]) (structureMon ℚ ℚ[X]) where
  X := ModuleCat.of ℚ ℚ[X]
  actLeft := ModuleCat.ofHom (LinearMap.mul' ℚ ℚ[X])
  actRight := ModuleCat.ofHom
    (LinearMap.mul' ℚ ℚ[X] ∘ₗ TensorProduct.map LinearMap.id shiftAlg.toLinearMap)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun r m => by
    change algebraMap ℚ ℚ[X] r * m = r • m
    rw [Algebra.smul_def]
    rfl
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b m : ℚ[X]) => by
    change a * b * m = a * (b * m)
    exact mul_assoc a b m
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun m r => by
    change m * shiftAlg (algebraMap ℚ ℚ[X] r) = r • m
    rw [AlgHom.commutes, Algebra.smul_def, mul_comm]
    rfl
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (m a b : ℚ[X]) => by
    change m * shiftAlg (a * b) = m * shiftAlg a * shiftAlg b
    rw [map_mul, mul_assoc]
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a m b : ℚ[X]) => by
    change a * m * shiftAlg b = a * (m * shiftAlg b)
    exact mul_assoc a m (shiftAlg b)

/-- `ℚ[X]_σ` is not a Diff-bimodule: `ad(X)` acts on constants by `-1`
(`X · c - c · σ(X) = -c`), so no iterated commutator kills `1`. -/
theorem twistedBimod_not_mem_diffBimodule : ¬ diffBimodule ℚ ℚ[X] twistedBimod := by
  intro h
  obtain ⟨n, hn⟩ := h (1 : ℚ[X])
  have key : ∀ (m : ℕ) (q : ℚ), (List.replicate m (X : ℚ[X])).foldl
      (fun x a => twistedBimod.actLeft.hom (a ⊗ₜ[ℚ] x) - twistedBimod.actRight.hom (x ⊗ₜ[ℚ] a))
      (C q) = C ((-1) ^ m * q) := by
    intro m
    induction m with
    | zero => intro q; rw [pow_zero, one_mul]; rfl
    | succ m ih =>
      intro q
      have step : twistedBimod.actLeft.hom (X ⊗ₜ[ℚ] C q) -
          twistedBimod.actRight.hom (C q ⊗ₜ[ℚ] X) = C (-q) := by
        change X * C q - C q * shiftAlg X = C (-q)
        simp only [shiftAlg, aeval_X, C_neg]
        ring
      refine ((congrArg (fun v => (List.replicate m (X : ℚ[X])).foldl (fun x a =>
        twistedBimod.actLeft.hom (a ⊗ₜ[ℚ] x) - twistedBimod.actRight.hom (x ⊗ₜ[ℚ] a)) v) step).trans
        (ih (-q))).trans ?_
      congr 1
      ring
  have h1 := hn (List.replicate n X) (by simp)
  rw [← C_1, key, mul_one] at h1
  exact pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0) (C_eq_zero.1 h1)

lemma diffOpOrderLT_mono {k R : Type} [CommRing k] [CommRing R] [Algebra k R] :
    ∀ {n m : ℕ}, n ≤ m →
      Algebra.diffOpOrderLT (AlgHom.id k R) n ≤ Algebra.diffOpOrderLT (AlgHom.id k R) m
  | 0, _, _ => by simp
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, m + 1, h => fun P hP => (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      diffOpOrderLT_mono (by omega) ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP b)

/-- Grothendieck's ring `D_X = Algebra.diffOp k R` of differential operators on `Spec R`, under
`O_X` by multiplication operators, is a Diff-algebra. -/
theorem isDiffAlgebra_diffOp (k R : Type) [CommRing k] [CommRing R] [Algebra k R] :
    ∃ h : ∀ a, Algebra.lmul k R a ∈ Algebra.diffOp k R,
      Algebra.IsDiffAlgebra (D := Algebra.diffOp k R)
        ((Algebra.lmul k R).codRestrict (Algebra.diffOp k R) h) := by
  have hmul : ∀ a, Algebra.lmul k R a ∈ Algebra.diffOp k R := fun a => by
    show Algebra.lmul k R a ∈ Algebra.diffOpAlong (AlgHom.id k R)
    exact Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      ext x
      simp [Algebra.diffOpCommutator, mul_left_comm]
  set ι := (Algebra.lmul k R).codRestrict (Algebra.diffOp k R) hmul
  refine ⟨hmul, fun d => ?_⟩
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h => diffOpOrderLT_mono h)).1
    (show d.1 ∈ Algebra.diffOpAlong (AlgHom.id k R) from d.2)
  refine ⟨n, fun l hl => ?_⟩
  induction l generalizing n d with
  | nil =>
    subst hl
    exact Subtype.ext ((Submodule.mem_bot _).1 hn)
  | cons a l ih =>
    subst hl
    refine ih _ l.length ?_ rfl
    have h1 := (Algebra.mem_diffOpOrderLT_succ _ _ _).1 hn a
    have h2 : (ι a * d - d * ι a).1 = -Algebra.diffOpCommutator (AlgHom.id k R) d.1 a := by
      ext x
      simp [ι, Algebra.diffOpCommutator]
    show (ι a * d - d * ι a).1 ∈ _
    rw [h2]
    exact neg_mem h1

/-- The translation `f(X) ↦ f(X + 1)`. -/
def shift : Module.End ℚ ℚ[X] := (Polynomial.aeval (X + 1 : ℚ[X])).toLinearMap

/-- `End_ℚ(ℚ[X])` under multiplication operators is not a Diff-algebra: `ad(X)` acts on the
translation by `-1`, so no iterated commutator kills it. -/
theorem not_isDiffAlgebra_end : ¬ Algebra.IsDiffAlgebra (Algebra.lmul ℚ ℚ[X]) := by
  intro h
  obtain ⟨n, hn⟩ := h shift
  have step : ∀ c : ℚ, Algebra.lmul ℚ ℚ[X] X * (c • shift) - (c • shift) * Algebra.lmul ℚ ℚ[X] X =
      (-c) • shift := fun c => by
    refine LinearMap.ext fun p => ?_
    simp [shift, Polynomial.smul_eq_C_mul]
    ring
  have key : ∀ (m : ℕ) (c : ℚ), (List.replicate m X).foldl
      (fun x a => Algebra.lmul ℚ ℚ[X] a * x - x * Algebra.lmul ℚ ℚ[X] a) (c • shift) =
      ((-1) ^ m * c) • shift := by
    intro m
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      simp only [List.replicate_succ, List.foldl_cons]
      rw [step, ih]
      congr 1
      ring
  have h1 := hn (List.replicate n X) (by simp)
  rw [← one_smul ℚ shift, key, mul_one] at h1
  have h2 := congrArg (fun L : Module.End ℚ ℚ[X] => L 1) h1
  simp [shift] at h2

/-- `l` is unital: the counit `ε` (the unit of `H^*`) gives the identity operator. -/
theorem leftInvariantVectorField_counit (k H : Type) [CommRing k] [AddCommGroup H] [Module k H]
    [Coalgebra k H] : Coalgebra.leftInvariantVectorField (Coalgebra.counit : H →ₗ[k] k) = 1 := by
  ext x
  simp [Coalgebra.leftInvariantVectorField, Coalgebra.lTensor_counit_comul]

/-- `r` is unital: the counit `ε` (the unit of `H^*`) gives the identity operator. -/
theorem rightInvariantVectorField_counit (k H : Type) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Coalgebra.rightInvariantVectorField (Coalgebra.counit : H →ₗ[k] k) = 1 := by
  ext x
  simp [Coalgebra.rightInvariantVectorField, HopfAlgebra.counit_comp_antipode,
    Coalgebra.rTensor_counit_comul]

/-- On the character `T n` of `G_m = Spec ℚ[T, T⁻¹]` (group-like), `l(ξ) T^n = ξ(T^n) T^n`. -/
theorem leftInvariantVectorField_T (ξ : LaurentPolynomial ℚ →ₗ[ℚ] ℚ) (n : ℤ) :
    Coalgebra.leftInvariantVectorField ξ (LaurentPolynomial.T n) =
      ξ (LaurentPolynomial.T n) • LaurentPolynomial.T n := by
  simp [Coalgebra.leftInvariantVectorField, LaurentPolynomial.comul_T]

/-- On `T n`, `r(ξ) T^n = ξ(T^{-n}) T^n` (the antipode inverts `T`). -/
theorem rightInvariantVectorField_T (ξ : LaurentPolynomial ℚ →ₗ[ℚ] ℚ) (n : ℤ) :
    Coalgebra.rightInvariantVectorField ξ (LaurentPolynomial.T n) =
      ξ (LaurentPolynomial.T (-n)) • LaurentPolynomial.T n := by
  simp [Coalgebra.rightInvariantVectorField, LaurentPolynomial.comul_T,
    LaurentPolynomial.antipode_T]

/-- `l(ξ)` is left-invariant: it commutes with left translations, `Δ ∘ l(ξ) = (id ⊗ l(ξ)) ∘ Δ`
(coassociativity). -/
theorem comul_comp_leftInvariantVectorField (k H : Type) [CommRing k] [AddCommGroup H]
    [Module k H] [Coalgebra k H] (ξ : H →ₗ[k] k) :
    Coalgebra.comul ∘ₗ Coalgebra.leftInvariantVectorField ξ =
      (Coalgebra.leftInvariantVectorField ξ).lTensor H ∘ₗ Coalgebra.comul := by
  ext f
  have h1 : ∀ y : H ⊗[k] H, Coalgebra.comul (TensorProduct.rid k H (ξ.lTensor H y)) =
      TensorProduct.rid k (H ⊗[k] H) (ξ.lTensor _ (Coalgebra.comul.rTensor H y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ z : H ⊗[k] (H ⊗[k] H),
      TensorProduct.rid k (H ⊗[k] H) (ξ.lTensor _ ((TensorProduct.assoc k H H H).symm z)) =
        (TensorProduct.rid k H ∘ₗ ξ.lTensor H).lTensor H z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a bc =>
      induction bc using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [TensorProduct.tmul_smul]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [Coalgebra.leftInvariantVectorField, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
    ← Coalgebra.coassoc_symm_apply, h2, LinearMap.lTensor_comp_apply]

/-- `r(ξ)` is right-invariant: it commutes with right translations, `Δ ∘ r(ξ) = (r(ξ) ⊗ id) ∘ Δ`,
on every Hopf algebra (false for the side-swapped `(id ⊗ (ξ ∘ S))Δ` when `H` is not
cocommutative). -/
theorem comul_comp_rightInvariantVectorField (k H : Type) [CommRing k] [Ring H]
    [HopfAlgebra k H] (ξ : H →ₗ[k] k) :
    Coalgebra.comul ∘ₗ Coalgebra.rightInvariantVectorField ξ =
      (Coalgebra.rightInvariantVectorField ξ).rTensor H ∘ₗ Coalgebra.comul := by
  ext f
  set φ := ξ ∘ₗ HopfAlgebraStruct.antipode k (A := H)
  have h1 : ∀ y : H ⊗[k] H, Coalgebra.comul (TensorProduct.lid k H (φ.rTensor H y)) =
      TensorProduct.lid k (H ⊗[k] H) (φ.rTensor _ (Coalgebra.comul.lTensor H y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ z : (H ⊗[k] H) ⊗[k] H,
      TensorProduct.lid k (H ⊗[k] H) (φ.rTensor _ (TensorProduct.assoc k H H H z)) =
        (TensorProduct.lid k H ∘ₗ φ.rTensor H).rTensor H z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [Coalgebra.rightInvariantVectorField, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1, ← Coalgebra.coassoc_apply, h2]
  simp only [LinearMap.rTensor_comp_apply, φ]

/-- `l` is multiplicative on the convolution algebra `H^*` of any coalgebra:
`l(ξ * η) = l(ξ) ∘ l(η)` (with `leftInvariantVectorField_counit`, `ξ ↦ l(ξ)` is a unital
homomorphism). -/
theorem l_mul (k H : Type) [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    (ξ η : WithConv (H →ₗ[k] k)) :
    Coalgebra.leftInvariantVectorField (ξ * η).ofConv =
      Coalgebra.leftInvariantVectorField ξ.ofConv * Coalgebra.leftInvariantVectorField η.ofConv :=
  map_mul (Coalgebra.leftInvariantAlgHom (k := k) (H := H)) ξ η

/-- For an algebra map `h` out of a Hopf algebra, `h ∘ S` is a convolution left inverse of `h`. -/
lemma conv_antipode_mul {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H] {B : Type} [Ring B]
    [Algebra k B] (h : H →ₐ[k] B) :
    toConv (h.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k) * toConv h.toLinearMap = 1 := by
  have := LinearMap.algHom_comp_convMul_distrib h (toConv (HopfAlgebraStruct.antipode k))
    (toConv LinearMap.id)
  rw [LinearMap.antipode_mul_id] at this
  simp only [LinearMap.comp_id] at this
  apply WithConv.ofConv_injective
  rw [← this]
  ext x
  simp [LinearMap.convOne_def]

/-- For an algebra map `h` out of a Hopf algebra, `h ∘ S` is a convolution right inverse of `h`. -/
lemma conv_mul_antipode {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H] {B : Type} [Ring B]
    [Algebra k B] (h : H →ₐ[k] B) :
    toConv h.toLinearMap * toConv (h.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k) = 1 := by
  have := LinearMap.algHom_comp_convMul_distrib h (toConv LinearMap.id)
    (toConv (HopfAlgebraStruct.antipode k))
  rw [LinearMap.id_mul_antipode] at this
  simp only [LinearMap.comp_id] at this
  apply WithConv.ofConv_injective
  rw [← this]
  ext x
  simp [LinearMap.convOne_def]

/-- `Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ`: the antipode is a coalgebra anti-homomorphism. -/
lemma comul_comp_antipode {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H] :
    CoalgebraStruct.comul ∘ₗ HopfAlgebraStruct.antipode k (A := H) =
      TensorProduct.map (HopfAlgebraStruct.antipode k) (HopfAlgebraStruct.antipode k) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap ∘ₗ CoalgebraStruct.comul := by
  set L := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)
  set R := Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)
  set S := HopfAlgebraStruct.antipode k (A := H)
  have e1 : ∀ y : H ⊗[k] H,
      LinearMap.mul' k (H ⊗[k] H) (TensorProduct.map L.toLinearMap R.toLinearMap y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [map_tmul, LinearMap.mul'_apply]
      change (a ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] b) = a ⊗ₜ b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have e2 : ∀ y : H ⊗[k] H,
      LinearMap.mul' k (H ⊗[k] H) (TensorProduct.map (R.toLinearMap ∘ₗ S) (L.toLinearMap ∘ₗ S) y) =
        TensorProduct.map S S (TensorProduct.comm k H H y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [map_tmul, LinearMap.mul'_apply, TensorProduct.comm_tmul, map_tmul]
      change ((1 : H) ⊗ₜ[k] S a) * (S b ⊗ₜ[k] (1 : H)) = S b ⊗ₜ S a
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hΔ : toConv (CoalgebraStruct.comul (R := k) (A := H)) =
      toConv L.toLinearMap * toConv R.toLinearMap := by
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.convMul_apply]
    exact (e1 _).symm
  have hc : toConv (map S S ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      CoalgebraStruct.comul) =
      toConv (R.toLinearMap ∘ₗ S) * toConv (L.toLinearMap ∘ₗ S) := by
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.convMul_apply]
    exact (e2 _).symm
  have hΔalg : (CoalgebraStruct.comul (R := k) (A := H)) =
      (Bialgebra.comulAlgHom k H).toLinearMap := rfl
  apply WithConv.toConv_injective
  refine left_inv_eq_right_inv (a := toConv (CoalgebraStruct.comul (R := k) (A := H))) ?_ ?_
  · rw [hΔalg]
    exact conv_antipode_mul _
  · rw [hΔ, hc, mul_assoc, ← mul_assoc (toConv R.toLinearMap), conv_mul_antipode, one_mul,
      conv_mul_antipode]

/-- `ρ(ξ) = (ξ ⊗ id)Δ` reverses convolution products on any coalgebra. -/
lemma lid_rTensor_comul_convMul {k H : Type} [CommRing k] [AddCommGroup H] [Module k H]
    [Coalgebra k H]
    (ξ η : WithConv (H →ₗ[k] k)) :
    (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ (ξ * η).ofConv.rTensor H ∘ₗ
        CoalgebraStruct.comul =
      ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
        CoalgebraStruct.comul) *
      ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ ξ.ofConv.rTensor H ∘ₗ
        CoalgebraStruct.comul) := by
  set m := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ.ofConv η.ofConv
  have inner : ∀ (c : H) (w : H ⊗[k] H), ξ.ofConv c •
      _root_.TensorProduct.lid k H (η.ofConv.rTensor H w) =
      _root_.TensorProduct.lid k H
        (m.rTensor H ((_root_.TensorProduct.assoc k H H H).symm (c ⊗ₜ w))) := by
    intro c w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul a b => simp [m, smul_smul]
  have key : ∀ y : H ⊗[k] H,
      ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
        CoalgebraStruct.comul) (_root_.TensorProduct.lid k H (ξ.ofConv.rTensor H y)) =
      _root_.TensorProduct.lid k H (m.rTensor H
        ((_root_.TensorProduct.assoc k H H H).symm (CoalgebraStruct.comul.lTensor H y))) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c a =>
      rw [LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, LinearMap.map_smul,
        LinearMap.lTensor_tmul]
      exact inner _ _
  ext f
  rw [Module.End.mul_apply]
  change _ = ((_root_.TensorProduct.lid k H).toLinearMap ∘ₗ η.ofConv.rTensor H ∘ₗ
    CoalgebraStruct.comul)
      (_root_.TensorProduct.lid k H (ξ.ofConv.rTensor H (CoalgebraStruct.comul f)))
  rw [key]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.convMul_def,
    WithConv.ofConv_toConv, LinearMap.rTensor_comp_apply, Coalgebra.coassoc_symm_apply, m]

/-- `(ξ * η) ∘ S = (η ∘ S) * (ξ ∘ S)` on `H^*`, from `comul_comp_antipode`. -/
lemma convMul_comp_antipode {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H]
    (ξ η : WithConv (H →ₗ[k] k)) :
    toConv ((ξ * η).ofConv ∘ₗ HopfAlgebraStruct.antipode k) =
      toConv (η.ofConv ∘ₗ HopfAlgebraStruct.antipode k) *
        toConv (ξ.ofConv ∘ₗ HopfAlgebraStruct.antipode k) := by
  apply WithConv.ofConv_injective
  ext x
  have hx := LinearMap.congr_fun (comul_comp_antipode (k := k) (H := H)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  simp only [LinearMap.comp_apply, LinearMap.convMul_apply, hx]
  induction CoalgebraStruct.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [mul_comm]

/-- `r` is multiplicative on the convolution algebra `H^*` of a Hopf algebra:
`r(ξ * η) = r(ξ) ∘ r(η)` (with `rightInvariantVectorField_counit`, `ξ ↦ r(ξ)` is a unital
homomorphism). Both sides send `f` to `Σ ξ(S f_(2)) η(S f_(1)) f_(3)`, by
`Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ` (`comul_comp_antipode`). -/
theorem r_mul (k H : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    (ξ η : WithConv (H →ₗ[k] k)) :
    Coalgebra.rightInvariantVectorField (ξ * η).ofConv =
      Coalgebra.rightInvariantVectorField ξ.ofConv *
        Coalgebra.rightInvariantVectorField η.ofConv := by
  have h := lid_rTensor_comul_convMul (toConv (η.ofConv ∘ₗ HopfAlgebraStruct.antipode k))
    (toConv (ξ.ofConv ∘ₗ HopfAlgebraStruct.antipode k))
  rw [← convMul_comp_antipode] at h
  exact h

/-- The matrix-entry coalgebra `M₂(ℚ)^*` (coordinates `x_ij` of `M₂`, `Δ x_ij = Σ_l x_il ⊗ x_lj`,
`ε x_ij = δ_ij`), not cocommutative. -/
def MatCoalg : Type := Fin 2 × Fin 2 →₀ ℚ

instance : AddCommGroup MatCoalg := inferInstanceAs (AddCommGroup (Fin 2 × Fin 2 →₀ ℚ))

instance : Module ℚ MatCoalg := inferInstanceAs (Module ℚ (Fin 2 × Fin 2 →₀ ℚ))

/-- The coordinate `x_ij`. -/
def entry (i j : Fin 2) : MatCoalg := Finsupp.single (i, j) 1

/-- `Δ x_ij = Σ_l x_il ⊗ x_lj`. -/
def matComul : MatCoalg →ₗ[ℚ] MatCoalg ⊗[ℚ] MatCoalg :=
  Finsupp.linearCombination ℚ fun p : Fin 2 × Fin 2 => ∑ l, entry p.1 l ⊗ₜ[ℚ] entry l p.2

/-- `ε x_ij = δ_ij`. -/
def matCounit : MatCoalg →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (1 : ℚ) else 0

lemma matComul_entry (i j : Fin 2) : matComul (entry i j) = ∑ l, entry i l ⊗ₜ[ℚ] entry l j := by
  show Finsupp.linearCombination ℚ _ (Finsupp.single (i, j) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

lemma matCounit_entry (i j : Fin 2) : matCounit (entry i j) = if i = j then 1 else 0 := by
  show Finsupp.linearCombination ℚ _ (Finsupp.single (i, j) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

instance : CoalgebraStruct ℚ MatCoalg where
  comul := matComul
  counit := matCounit

lemma comul_entry (i j : Fin 2) :
    CoalgebraStruct.comul (R := ℚ) (entry i j) = ∑ l, entry i l ⊗ₜ[ℚ] entry l j :=
  matComul_entry i j

instance : Coalgebra ℚ MatCoalg where
  coassoc := Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
    show (TensorProduct.assoc ℚ _ _ _) (matComul.rTensor _ (matComul (entry p.1 p.2))) =
      matComul.lTensor _ (matComul (entry p.1 p.2))
    simp only [matComul_entry, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
    show matCounit.rTensor _ (matComul (entry p.1 p.2)) = (1 : ℚ) ⊗ₜ entry p.1 p.2
    simp only [matComul_entry, Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, matCounit_entry]
    obtain ⟨i, j⟩ := p
    fin_cases i <;> simp
  lTensor_counit_comp_comul := Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
    show matCounit.lTensor _ (matComul (entry p.1 p.2)) = entry p.1 p.2 ⊗ₜ (1 : ℚ)
    simp only [matComul_entry, Fin.sum_univ_two, map_add, LinearMap.lTensor_tmul, matCounit_entry]
    obtain ⟨i, j⟩ := p
    fin_cases j <;> simp

/-- The functional `ξ = x_01^*` on `M₂(ℚ)^*`. -/
def coord01 : MatCoalg →ₗ[ℚ] ℚ := Finsupp.lapply (0, 1)

lemma coord01_entry_01 : coord01 (entry 0 1) = 1 := Finsupp.single_eq_same

lemma coord01_entry_ne {i j : Fin 2} (h : (i, j) ≠ (0, 1)) : coord01 (entry i j) = 0 :=
  Finsupp.single_eq_of_ne' h

/-- On the non-cocommutative `M₂(ℚ)^*`, `l(x_01^*) x_01 = x_00` (`Σ_l x_0l ξ(x_l1)`). -/
theorem leftInvariantVectorField_coord01 :
    Coalgebra.leftInvariantVectorField coord01 (entry 0 1) = entry 0 0 := by
  simp only [Coalgebra.leftInvariantVectorField, LinearMap.comp_apply, comul_entry,
    Fin.sum_univ_two, map_add, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  rw [coord01_entry_01, coord01_entry_ne (by decide), one_smul, zero_smul, add_zero]

/-- The swapped formula `(ξ ⊗ id)Δ` gives `x_11` there instead, so `l` is not it. -/
theorem swap_coord01 :
    (_root_.TensorProduct.lid ℚ MatCoalg ∘ₗ coord01.rTensor MatCoalg ∘ₗ CoalgebraStruct.comul)
      (entry 0 1) = entry 1 1 ∧ entry 1 1 ≠ entry 0 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [LinearMap.comp_apply, comul_entry, Fin.sum_univ_two, map_add,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    rw [coord01_entry_01, coord01_entry_ne (by decide), one_smul, zero_smul, zero_add]
  · have := congrArg (fun f : Fin 2 × Fin 2 →₀ ℚ => f (1, 1)) h
    simp [entry] at this

/-- Key step: `id ⊗ ξ` is an `(id ⊗ ε)`-derivation of `H ⊗ H` when `ξ` is tangent at `1`. -/
theorem lTensor_tangent_mul {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g)
    (x y : H ⊗[k] H) :
    LinearMap.lTensor H ξ (x * y) =
      LinearMap.lTensor H (Coalgebra.counit : H →ₗ[k] k) x * LinearMap.lTensor H ξ y +
        LinearMap.lTensor H ξ x * LinearMap.lTensor H (Coalgebra.counit : H →ₗ[k] k) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, hξ, TensorProduct.tmul_add]

/-- For a tangent vector `ξ` at `1` (`ξ(fg) = ε(f)ξ(g) + ξ(f)ε(g)`), `l(ξ)` is a derivation of
`O(G) = H`: a vector field. -/
theorem leftInvariantVectorField_mul {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) (f g : H) :
    Coalgebra.leftInvariantVectorField ξ (f * g) =
      f * Coalgebra.leftInvariantVectorField ξ g + Coalgebra.leftInvariantVectorField ξ f * g := by
  have hrid : ∀ z : H ⊗[k] k, TensorProduct.rid k H z = Algebra.TensorProduct.rid k k H z :=
    fun _ => rfl
  have hε : ∀ h : H, Algebra.TensorProduct.rid k k H
      (LinearMap.lTensor H (Coalgebra.counit : H →ₗ[k] k) (Coalgebra.comul h)) = h := by
    intro h
    have := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H)) h
    simp only [LinearMap.comp_apply] at this
    simp [this]
  simp only [Coalgebra.leftInvariantVectorField, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hrid, Bialgebra.comul_mul, lTensor_tangent_mul ξ hξ, map_add, map_mul, hε]

section LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For a tangent vector `ξ` at `1` of a Hopf algebra, `ξ ∘ S = -ξ` (apply `ξ` to
`Σ S(f_(1)) f_(2) = ε(f)`). -/
lemma tangent_comp_antipode {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) :
    ξ ∘ₗ HopfAlgebraStruct.antipode k = -ξ := by
  have h1 : ξ 1 = 0 := by simpa using hξ 1 1
  have key : ∀ z : H ⊗[k] H,
      ξ (LinearMap.mul' k H ((HopfAlgebraStruct.antipode k).rTensor H z)) =
        ξ (TensorProduct.lid k H ((Coalgebra.counit : H →ₗ[k] k).rTensor H z)) +
          ξ (HopfAlgebraStruct.antipode k
            (TensorProduct.rid k H ((Coalgebra.counit : H →ₗ[k] k).lTensor H z))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul a b => simp [hξ, mul_comm]
  ext a
  have h := key (Coalgebra.comul a)
  simp [Coalgebra.rTensor_counit_comul, Coalgebra.lTensor_counit_comul,
    Algebra.algebraMap_eq_smul_one, h1] at h
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  linear_combination -h

/-- The Lie map behind the source's `r` agrees with the antipode form on tangent vectors at `1`:
`-(ξ ⊗ id)Δ = ((ξ ∘ S) ⊗ id)Δ = rightInvariantVectorField ξ`. -/
theorem rightInvariantLieHom_eq_of_tangent {k H : Type} [CommRing k] [Ring H] [HopfAlgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) :
    Coalgebra.rightInvariantLieHom (toConv ξ) = Coalgebra.rightInvariantVectorField ξ := by
  ext f
  simp [Coalgebra.rightInvariantLieHom, Coalgebra.rightInvariantVectorField,
    tangent_comp_antipode ξ hξ, LinearMap.rTensor_neg]

/-- On the non-cocommutative `M₂(ℚ)^*`, `-(x_01^* ⊗ id)Δ x_01 = -x_11`, which is not
`l(x_01^*) x_01 = x_00`: `rightInvariantLieHom` is not `leftInvariantAlgHom`. -/
theorem rightInvariantLieHom_coord01 :
    Coalgebra.rightInvariantLieHom (toConv coord01) (entry 0 1) = -entry 1 1 ∧
      -entry 1 1 ≠ entry 0 0 := by
  refine ⟨?_, fun h => ?_⟩
  · change (-((_root_.TensorProduct.lid ℚ MatCoalg).toLinearMap ∘ₗ coord01.rTensor MatCoalg ∘ₗ
      CoalgebraStruct.comul)) (entry 0 1) = _
    rw [LinearMap.neg_apply, swap_coord01.1]
  · have := congrArg (fun f : Fin 2 × Fin 2 →₀ ℚ => f (1, 1)) h
    change -(Finsupp.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℚ) (1, 1)) =
      Finsupp.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℚ) (1, 1) at this
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at this
    norm_num at this

variable {k H 𝔫 : Type} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H] [LieRing 𝔫]
  [LieAlgebra k 𝔫]

/-- The source's `l : U(𝔫) → D(G)` on a generator: `l(ι x) = l(φ x)`. -/
theorem leftInvariantEnveloping_ι (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) (x : 𝔫) :
    Coalgebra.leftInvariantEnveloping φ (UniversalEnvelopingAlgebra.ι k x) =
      Coalgebra.leftInvariantVectorField (φ x).ofConv :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ x

/-- The source's `r : U(𝔫) → D(G)` on a generator: `r(ι x) = -(φ x ⊗ id)Δ`. -/
theorem rightInvariantEnveloping_ι (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) (x : 𝔫) :
    Coalgebra.rightInvariantEnveloping φ (UniversalEnvelopingAlgebra.ι k x) =
      Coalgebra.rightInvariantLieHom (φ x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ x

/-- The generator `x ℏ` of `Uℏ(𝔫)`. -/
lemma C_ι_mul_X_mem_reesAlgebra (x : 𝔫) :
    C (UniversalEnvelopingAlgebra.ι k x) * X ∈ UniversalEnvelopingAlgebra.reesAlgebra k 𝔫 := by
  intro n
  rw [coeff_C_mul_X]
  split_ifs with h
  · subst h
    rw [pow_one]
    exact Submodule.mem_sup_right ⟨x, rfl⟩
  · exact zero_mem _

/-- The source's `l_ℏ : Uℏ(𝔫) → Dℏ(G)` on a generator: `l_ℏ(x ℏ) = l(φ x) ℏ`. -/
theorem leftInvariantHbar_generator (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) (x : 𝔫) :
    Coalgebra.leftInvariantHbar φ ⟨C (UniversalEnvelopingAlgebra.ι k x) * X,
      C_ι_mul_X_mem_reesAlgebra x⟩ = C (Coalgebra.leftInvariantVectorField (φ x).ofConv) * X := by
  rw [Coalgebra.leftInvariantHbar, AlgHom.comp_apply, Subalgebra.coe_val, Polynomial.coe_mapAlgHom,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, AlgHom.coe_toRingHom,
    leftInvariantEnveloping_ι]

/-- The source's `r_ℏ : Uℏ(𝔫) → Dℏ(G)` on a generator: `r_ℏ(x ℏ) = -(φ x ⊗ id)Δ ℏ`. -/
theorem rightInvariantHbar_generator (φ : 𝔫 →ₗ⁅k⁆ WithConv (H →ₗ[k] k)) (x : 𝔫) :
    Coalgebra.rightInvariantHbar φ ⟨C (UniversalEnvelopingAlgebra.ι k x) * X,
      C_ι_mul_X_mem_reesAlgebra x⟩ = C (Coalgebra.rightInvariantLieHom (φ x)) * X := by
  rw [Coalgebra.rightInvariantHbar, AlgHom.comp_apply, Subalgebra.coe_val, Polynomial.coe_mapAlgHom,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, AlgHom.coe_toRingHom,
    rightInvariantEnveloping_ι]

end LieHom

/-- A derivation of a commutative `H` is a differential operator (of order `≤ 1`). -/
lemma mem_diffOp_of_leibniz {k H : Type} [CommRing k] [CommRing H] [Algebra k H]
    (P : Module.End k H) (hP : ∀ f g, P (f * g) = f * P g + P f * g) :
    P ∈ Algebra.diffOp k H := by
  show P ∈ Algebra.diffOpAlong (AlgHom.id k H)
  refine Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  ext x
  simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, hP, LinearMap.zero_apply]
  ring

/-- For a tangent vector `ξ` at `1` of a commutative Hopf algebra `H`, `l(ξ)` lies in the
source's codomain `D(G) = Algebra.diffOp k H`. -/
theorem leftInvariantVectorField_mem_diffOp {k H : Type} [CommRing k] [CommRing H]
    [HopfAlgebra k H] (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) :
    Coalgebra.leftInvariantVectorField ξ ∈ Algebra.diffOp k H :=
  mem_diffOp_of_leibniz _ (leftInvariantVectorField_mul ξ hξ)

/-- Key step: `ξ ⊗ id` is an `(ε ⊗ id)`-derivation of `H ⊗ H` when `ξ` is tangent at `1`. -/
theorem rTensor_tangent_mul {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g)
    (x y : H ⊗[k] H) :
    LinearMap.rTensor H ξ (x * y) =
      LinearMap.rTensor H (Coalgebra.counit : H →ₗ[k] k) x * LinearMap.rTensor H ξ y +
        LinearMap.rTensor H ξ x * LinearMap.rTensor H (Coalgebra.counit : H →ₗ[k] k) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, hξ, TensorProduct.add_tmul]

/-- For a tangent vector `ξ` at `1`, `(ξ ⊗ id)Δ` is a derivation of `O(G) = H`. -/
theorem lid_rTensor_comul_mul {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) (f g : H) :
    (TensorProduct.lid k H (ξ.rTensor H (Coalgebra.comul (f * g)))) =
      f * TensorProduct.lid k H (ξ.rTensor H (Coalgebra.comul g)) +
        TensorProduct.lid k H (ξ.rTensor H (Coalgebra.comul f)) * g := by
  have hlid : ∀ z : k ⊗[k] H, TensorProduct.lid k H z = Algebra.TensorProduct.lid k H z :=
    fun _ => rfl
  have hε : ∀ h : H, Algebra.TensorProduct.lid k H
      (LinearMap.rTensor H (Coalgebra.counit : H →ₗ[k] k) (Coalgebra.comul h)) = h := by
    intro h
    have := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) h
    simp only [LinearMap.comp_apply] at this
    simp [this]
  simp only [hlid, Bialgebra.comul_mul, rTensor_tangent_mul ξ hξ, map_add, map_mul, hε]

/-- For a tangent vector `ξ` at `1` of a commutative Hopf algebra `H`, `r(ξ)` lies in the
source's codomain `D(G) = Algebra.diffOp k H`. -/
theorem rightInvariantVectorField_mem_diffOp {k H : Type} [CommRing k] [CommRing H]
    [HopfAlgebra k H] (ξ : H →ₗ[k] k)
    (hξ : ∀ f g, ξ (f * g) = Coalgebra.counit f * ξ g + ξ f * Coalgebra.counit g) :
    Coalgebra.rightInvariantVectorField ξ ∈ Algebra.diffOp k H := by
  have hξ' : ∀ f g, (-ξ) (f * g) =
      Coalgebra.counit f * (-ξ) g + (-ξ) f * Coalgebra.counit g := fun f g => by
    simp only [LinearMap.neg_apply, hξ]; ring
  refine mem_diffOp_of_leibniz _ fun f g => ?_
  simp only [Coalgebra.rightInvariantVectorField, tangent_comp_antipode ξ hξ, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  exact lid_rTensor_comul_mul (-ξ) hξ' f g

/-- The foliation by points, `T(F) = 0`. -/
def botFoliation (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Algebra.Foliation k R where
  tangent := ⊥
  lie_mem {ξ η} hξ _ := by
    rw [Submodule.mem_bot] at hξ ⊢
    rw [hξ, zero_lie]

/-- The foliation by the whole of `X`, `T(F) = T(X)`. -/
def topFoliation (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Algebra.Foliation k R where
  tangent := ⊤
  lie_mem _ _ := Submodule.mem_top

/-- For the foliation by points, `Λ_F = O_X` (the multiplication operators). -/
theorem diffOp_botFoliation (k R : Type) [CommRing k] [CommRing R] [Algebra k R] [Algebra ℚ R] :
    (botFoliation k R).diffOp = (Algebra.lmul k R).range := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun x hx =>
    Algebra.subset_adjoin (Or.inl ((AlgHom.mem_range _).1 hx))
  rintro x (hx | ⟨ξ, hξ, rfl⟩)
  · exact (AlgHom.mem_range _).2 hx
  · rw [show ξ = 0 from (Submodule.mem_bot _).1 hξ]
    exact (AlgHom.mem_range _).2 ⟨0, by ext; simp⟩

lemma lmul_mem_diffOp (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (a : R) :
    Algebra.lmul k R a ∈ Algebra.diffOp k R := by
  show Algebra.lmul k R a ∈ Algebra.diffOpAlong (AlgHom.id k R)
  exact Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp [Algebra.diffOpCommutator, mul_left_comm]

/-- `Λ_F ⊆ D_X`: the operators along the leaves are differential operators (a vector field has
order `≤ 1`). -/
theorem diffOp_le_diffOp (k R : Type) [CommRing k] [CommRing R] [Algebra k R] [Algebra ℚ R]
    (F : Algebra.Foliation k R) : F.diffOp ≤ Algebra.diffOp k R := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, rfl⟩ | ⟨ξ, -, rfl⟩)
  · exact lmul_mem_diffOp k R a
  · show (ξ : Module.End k R) ∈ Algebra.diffOpAlong (AlgHom.id k R)
    refine Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
      Derivation.leibniz, smul_eq_mul, LinearMap.zero_apply]
    ring

/-- Example on the affine line: for `F = X`, `Λ_F` is generated by `X` and `d/dX`, i.e. it is the
Weyl algebra `Λ^DR = ⟨O_X, T_X⟩`. -/
theorem diffOp_topFoliation_line : (topFoliation ℚ ℚ[X]).diffOp =
    Algebra.adjoin ℚ {Algebra.lmul ℚ ℚ[X] X,
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · have hX : Algebra.lmul ℚ ℚ[X] X ∈ Algebra.adjoin ℚ {Algebra.lmul ℚ ℚ[X] X,
        (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap} :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hmul : ∀ a : ℚ[X], Algebra.lmul ℚ ℚ[X] a ∈ Algebra.adjoin ℚ {Algebra.lmul ℚ ℚ[X] X,
        (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap} := fun a => by
      have : Algebra.lmul ℚ ℚ[X] a = Polynomial.aeval (Algebra.lmul ℚ ℚ[X] X) a := by
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
      rw [this]
      exact Polynomial.aeval_mem_adjoin_singleton ℚ _ |>
        Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    rintro _ (⟨a, rfl⟩ | ⟨ξ, -, rfl⟩)
    · exact hmul a
    · have hξ : ξ = ξ X • (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) :=
        Polynomial.derivation_ext (by simp)
      have : (ξ : Module.End ℚ ℚ[X]) = Algebra.lmul ℚ ℚ[X] (ξ X) *
          (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap := by
        conv_lhs => rw [hξ]
        ext p
        simp
      show (ξ : Module.End ℚ ℚ[X]) ∈ _
      rw [this]
      exact mul_mem (hmul _) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
  · rintro _ (rfl | rfl)
    · exact Algebra.subset_adjoin (Or.inl ⟨X, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, Submodule.mem_top, rfl⟩)

/-- For `F = X` on the line, `d/dX ∈ Λ_F` (`Λ_F` is then `Λ^DR`). -/
theorem derivative_mem_diffOp_topFoliation :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap ∈
      (topFoliation ℚ ℚ[X]).diffOp :=
  Algebra.subset_adjoin (Or.inr ⟨_, Submodule.mem_top, rfl⟩)

/-- `O_X` with `∇_ξ = ξ` is an integrable connection along the leaves of any foliation. -/
theorem exists_trivial_connection (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (F : Algebra.Foliation k R) :
    ∃ c : F.Connection R, ∀ ξ e, c.nabla ξ e = (ξ : Derivation k R R) e :=
  ⟨{ nabla := fun ξ => (ξ.1 : R →ₗ[k] R)
     nabla_add := fun _ _ _ => by simp
     nabla_smul := fun _ _ _ => by simp
     leibniz := fun ξ a e => by
       show ξ.1 (a * e) = ξ.1 a * e + a * ξ.1 e
       rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
       ring
     flat := fun ξ η ζ h => by
       show (ζ.1 : R →ₗ[k] R) = _
       rw [h, Derivation.commutator_coe_linear_map, Ring.lie_def] }, fun _ _ => rfl⟩

/-- For `F = X` on the line, `∇ = 0` is not a connection on `O_X`: Leibniz at `X · 1` fails. -/
theorem not_exists_zero_connection :
    ¬ ∃ c : (topFoliation ℚ ℚ[X]).Connection ℚ[X], ∀ ξ, c.nabla ξ = 0 := by
  rintro ⟨c, hc⟩
  have h := c.leibniz ⟨Polynomial.derivative', Submodule.mem_top⟩ X 1
  simp [hc] at h

/-- The bracket of two multiples of one vector field: `[aD, bD] = (a D(b) - b D(a)) D`. -/
theorem lie_smul_smul {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (a b : R) : ⁅a • D, b • D⁆ = (a * D b - b * D a) • D := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- The rank-one foliation `T(F) = R · D` spanned by a single vector field `D`. -/
def spanFoliation {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) : Algebra.Foliation k R where
  tangent := Submodule.span R {D}
  lie_mem {ξ η} hξ hη := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hη
    rw [lie_smul_smul]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩

/-- The foliation of the plane `𝔸²_ℚ = Spec ℚ[x, y]` by the horizontal lines `y = const`:
`T(F) = ℚ[x, y] · ∂/∂x`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def horizontalFoliation : Algebra.Foliation ℚ (MvPolynomial (Fin 2) ℚ) :=
  spanFoliation (MvPolynomial.pderiv 0)

/-- `∂/∂x` is tangent to the horizontal foliation. -/
theorem pderiv_zero_mem_horizontalFoliation :
    MvPolynomial.pderiv 0 ∈ horizontalFoliation.tangent :=
  Submodule.subset_span rfl

/-- `∂/∂y` is not tangent to the horizontal foliation: `T(F) ≠ T(𝔸²)`. -/
theorem pderiv_one_not_mem_horizontalFoliation :
    MvPolynomial.pderiv 1 ∉ horizontalFoliation.tangent := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have := congrArg
    (fun D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _ => D (MvPolynomial.X 1)) ha
  simp [MvPolynomial.pderiv_X] at this

/-- The connection `∇_ξ e = ξ(e) + ξ(a) e` along the leaves of any foliation on `O_X`: the twist of
the trivial connection by the leafwise exact one-form `d_F a`. -/
def twistedConnection {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (F : Algebra.Foliation k R) (a : R) : F.Connection R where
  nabla ξ := (ξ.1 : R →ₗ[k] R) + LinearMap.mulLeft k (ξ.1 a)
  nabla_add ξ η e := by
    simp only [LinearMap.add_apply, Submodule.coe_add, Derivation.coe_add_linearMap,
      Derivation.add_apply, LinearMap.mulLeft_apply]
    ring
  nabla_smul c ξ e := by
    simp only [LinearMap.add_apply, Submodule.coe_smul, Derivation.smul_apply, smul_eq_mul,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply]
    ring
  leibniz ξ c e := by
    simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, smul_eq_mul,
      Derivation.leibniz]
    ring
  flat ξ η ζ h := by
    ext e
    simp only [h, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply, Derivation.commutator_apply, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring

/-- The integrable connection `∇_{∂/∂x} = ∂/∂x + y` on `O_{𝔸²}` along the leaves of the horizontal
foliation (`∇_ξ = ξ + ξ(xy)`, the twist of `O` by `d_F(xy)`; leafwise flat sections `exp(-xy)`).
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def horizontalConnection : horizontalFoliation.Connection (MvPolynomial (Fin 2) ℚ) :=
  twistedConnection horizontalFoliation (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- `∇_{∂/∂x} e = ∂e/∂x + y e`: the connection differentiates only along the leaves. -/
theorem horizontalConnection_nabla_pderiv (e : MvPolynomial (Fin 2) ℚ) :
    horizontalConnection.nabla ⟨MvPolynomial.pderiv 0, pderiv_zero_mem_horizontalFoliation⟩ e =
      MvPolynomial.pderiv 0 e + MvPolynomial.X 1 * e := by
  simp [horizontalConnection, twistedConnection, MvPolynomial.pderiv_X]

/-- The connection is not the trivial one: `∇_{∂/∂x} 1 = y ≠ 0`. -/
theorem horizontalConnection_nabla_one :
    horizontalConnection.nabla ⟨MvPolynomial.pderiv 0, pderiv_zero_mem_horizontalFoliation⟩ 1 ≠
      0 := by
  rw [horizontalConnection_nabla_pderiv]
  simp

/-- Verticality survives restriction: every `ξ ∈ T(F)(U)` of the affine model on an affine open `U`
kills the image of `k` in `O_X(U)` (`F.vertical`); false for `T(F)(U) := Der(O_X(U))`. -/
theorem restrictAffine_tangent_vertical {X : Scheme.{0}} {k : Type} [CommRing k]
    {f : X ⟶ Spec (.of k)} (F : Scheme.Foliation f) (U : X.affineOpens)
    {ξ : Derivation ℤ Γ(X, U) Γ(X, U)} (hξ : ξ ∈ (F.restrictAffine U).tangent) (c : k) :
    ξ (f.appLE ⊤ U (fun _ _ => trivial) ((Scheme.ΓSpecIso (.of k)).inv c)) = 0 := by
  obtain ⟨v, rfl⟩ := hξ
  exact F.vertical U ⊤ _ v _

/-- The affine model recovers `T(F)` on `U`: the anchor is an `O_X(U)`-linear isomorphism
`Γ(U, T(F)) ≃ (F.restrictAffine U).tangent` (it is injective); false for `T(F)(U) := 0`. -/
theorem exists_restrictAffine_tangent_equiv {X : Scheme.{0}} {k : Type} [CommRing k]
    {f : X ⟶ Spec (.of k)} (F : Scheme.Foliation f) (U : X.affineOpens) :
    ∃ e : Γ(F.sheaf, U) ≃ₗ[Γ(X, U)] (F.restrictAffine U).tangent,
      ∀ v, (e v : Derivation ℤ Γ(X, U) Γ(X, U)) = F.anchor U v :=
  ⟨LinearEquiv.ofInjective (F.anchor U) (F.anchor_injective U), fun _ => rfl⟩

/-- `T(X)/T(F)` has no torsion: a vector field is tangent to the leaves of a smooth foliation when a
multiple `aξ` is, for a function `a` that is no zero divisor. -/
theorem mem_range_anchor_of_smul_mem {X : Scheme.{0}} {k : Type} [CommRing k]
    {f : X ⟶ Spec (.of k)} (F : Scheme.Foliation f) (U : X.affineOpens) {a : Γ(X, U)}
    (ha : ∀ b, a * b = 0 → b = 0) {ξ : Derivation ℤ Γ(X, U) Γ(X, U)}
    (h : a • ξ ∈ LinearMap.range (F.anchor U)) : ξ ∈ LinearMap.range (F.anchor U) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := F.exists_retraction U
  refine ⟨r ξ, Derivation.ext fun b => sub_eq_zero.1 (ha _ ?_)⟩
  have h1 : a • F.anchor U (r ξ) = a • ξ := by rw [← map_smul, ← map_smul, ← hv, hr]
  rw [mul_sub, sub_eq_zero]
  exact congrArg (fun D : Derivation ℤ Γ(X, U) Γ(X, U) => D b) h1

open RT.Witnesses.AlgebraicGeometry.DModule.LambdaModule in
/-- The affine line with all its vector fields `a ∂/∂x`: a smooth foliation with one leaf. -/
def lineFoliation : Scheme.Foliation (k := ℚ) lineToPoint where
  toInvolutiveVerticalSubsheaf := relativeTangentLine
  exists_retraction U := ⟨
    { toFun := fun D => ofSec U (D (line.presheaf.map (homOfLE le_top).op coord))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun v => by
        change unitSec U v * dU U (line.presheaf.map (homOfLE le_top).op coord) = _
        rw [dU_res, dTop_coord, map_one, mul_one]
        rfl⟩

open RT.Witnesses.AlgebraicGeometry.DModule.LambdaModule in
/-- The vector field `x ∂/∂x` on the line, which vanishes at the origin, spans the tangent sheaf of
no smooth foliation: `∂/∂x` would be a multiple of it. -/
theorem range_anchor_ne_span_coord_smul (F : Scheme.Foliation (k := ℚ) lineToPoint) :
    LinearMap.range (F.anchor ⟨⊤, isAffineOpen_top line⟩) ≠ Submodule.span _ {coord • dTop} := by
  intro h
  let e := (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv
  have he : e coord = Polynomial.X := (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv_hom_id_apply _
  have h1 : dTop ∈ LinearMap.range (F.anchor ⟨⊤, isAffineOpen_top line⟩) := by
    refine mem_range_anchor_of_smul_mem F _ (a := coord) (fun b hb => ?_)
      (h ▸ Submodule.mem_span_singleton_self _)
    have hb' := congrArg e hb
    rw [map_mul, map_zero, he] at hb'
    exact (map_eq_zero_iff e e.injective).1 ((mul_eq_zero.1 hb').resolve_left Polynomial.X_ne_zero)
  rw [h] at h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have h2 : a * (coord * dTop coord) = dTop coord :=
    congrArg (fun D : Derivation ℤ Γ(line, ⊤) Γ(line, ⊤) => D coord) ha
  rw [dTop_coord, mul_one] at h2
  have h3 := congrArg e h2
  rw [map_mul, he, map_one] at h3
  exact Polynomial.not_isUnit_X (.of_mul_eq_one_right _ h3)

/-- With a single `α` (a largest `M̂_α`), `H(M̂) = colim_μ H(M_{μ/α})`. -/
theorem proIndCohomology_of_isInitial {A J C : Type} [Category A] [Category J] [Category C]
    [HasColimitsOfShape J C] [HasLimitsOfShape Aᵒᵖ C] (F : Aᵒᵖ ⥤ J ⥤ C) {α : Aᵒᵖ}
    (h : IsInitial α) : Nonempty (proIndCohomology F ≅ colimit (F.obj α)) :=
  ⟨limit.isoLimitCone ⟨_, limitOfDiagramInitial h (F ⋙ colim)⟩⟩

/-- If the direct system stabilises at `μ₀` (terminal), `H(M̂) = lim_α H(M_{μ₀/α})`. -/
theorem proIndCohomology_of_isTerminal {A J C : Type} [Category A] [Category J] [Category C]
    [HasColimitsOfShape J C] [HasLimitsOfShape Aᵒᵖ C] (F : Aᵒᵖ ⥤ J ⥤ C) {μ : J}
    (h : IsTerminal μ) :
    Nonempty (proIndCohomology F ≅ limit (F ⋙ (evaluation J C).obj μ)) := by
  have : ∀ a, IsIso (colimit.ι (F.obj a) μ) := fun a =>
    IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit _) μ h
  exact ⟨(HasLimit.isoOfNatIso
    (NatIso.ofComponents (fun a => asIso (colimit.ι (F.obj a) μ)) fun f => by simp)).symm⟩

/-- `H(M_{μ/α}) = pt` for `α ≤ μ`, empty otherwise (`α, μ ∈ ℕ`). -/
def stairDiagram : ℕᵒᵖ ⥤ ℕ ⥤ Type where
  obj α :=
    { obj := fun μ => PLift (α.unop ≤ μ)
      map := fun f => ↾fun h => ⟨h.down.trans (leOfHom f)⟩ }
  map f := { app := fun _ => ↾fun h => ⟨(leOfHom f.unop).trans h.down⟩ }

/-- The point of `H(M_{μ/α})` for `α ≤ μ`. -/
def stairPt (α : ℕᵒᵖ) (μ : ℕ) (h : α.unop ≤ μ) : (stairDiagram.obj α).obj μ := ⟨h⟩

/-- `lim_α colim_μ` of the stair diagram is a point: `H(M̂) ≠ ∅`. -/
theorem proIndCohomology_stairDiagram : Nonempty (proIndCohomology stairDiagram) := by
  refine ⟨Types.Limit.mk (stairDiagram ⋙ colim)
    (fun α => colimit.ι (stairDiagram.obj α) α.unop (stairPt α _ le_rfl)) fun α α' f => ?_⟩
  change colimMap (stairDiagram.map f) (colimit.ι (stairDiagram.obj α) α.unop
    (stairPt α _ le_rfl)) = _
  rw [colimit.ι_map_apply]
  exact (colimit.w_apply (stairDiagram.obj α') (homOfLE (leOfHom f.unop))
    (stairPt α' _ le_rfl))

/-- The swapped order `colim_μ lim_α` of the stair diagram is empty, so
`proIndCohomology_stairDiagram` fails for it. -/
theorem isEmpty_colim_lim_stairDiagram : IsEmpty (colimit (stairDiagram.flip ⋙ lim)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨μ, y, -⟩ := Types.jointly_surjective' x
  exact absurd (limit.π (stairDiagram.flip.obj μ) (Opposite.op (μ + 1)) y).down (by simp)

/-- The formal disc is a directed presentation: `X^{n+1}` divides `X^{m+1}` for `n ≤ m`. -/
theorem disc_directed : Directed (· ≥ ·) disc :=
  Antitone.directed_ge fun _ _ hmn =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X (Nat.succ_le_succ hmn))

/-- The one-piece presentation of the reduced point is directed. -/
theorem point_directed : Directed (· ≥ ·) point := fun _ _ => ⟨(), le_rfl, le_rfl⟩

/-- For a directed presentation the parts `M(Y_i)` killed by `J_i` form a directed family. -/
theorem torsionBySet_directed {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {J : ι → Ideal R} (hJ : Directed (· ≥ ·) J) :
    Directed (· ≤ ·) fun i => Submodule.torsionBySet R M (J i) := fun i j => by
  obtain ⟨c, hi, hj⟩ := hJ i j
  exact ⟨c, Submodule.torsionBySet_le_torsionBySet_of_subset hi,
    Submodule.torsionBySet_le_torsionBySet_of_subset hj⟩

/-- `derivationsOn` grows along `Y_i ⊆ Y_j` (`J_j ≤ J_i`). -/
theorem derivationsOn_mono {k R M ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] (J : ι → Ideal R) {i j : ι}
    (h : J j ≤ J i) : IndAffine.derivationsOn k J M i ≤ IndAffine.derivationsOn k J M j :=
  fun _ hD => ⟨fun a => Submodule.torsionBySet_le_torsionBySet_of_subset h (hD.1 a),
    fun a ha => hD.2 a (h ha)⟩

/-- The undirected pair of ideals `(2)`, `(3)` of `ℤ`. -/
abbrev intPair : Bool → Ideal ℤ := fun b => if b then Ideal.span {2} else Ideal.span {3}

/-- The undirected pair of ideals `(2)`, `(3)` of `(ZMod 6)[X]`. -/
abbrev polyPair : Bool → Ideal (ZMod 6)[X] := fun b => if b then Ideal.span {2} else Ideal.span {3}

/-- A constant `a` of `(ZMod 6)[X]` is a multiple of the constant `b` only if `a = b * t` for a
`t : ZMod 6`. -/
theorem exists_of_mem_span_const {a b : ZMod 6} (h : C a ∈ Ideal.span {C b}) :
    ∃ t : ZMod 6, a = b * t := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 h
  exact ⟨d.coeff 0, by simpa only [coeff_C_zero, mul_coeff_zero] using congrArg (coeff · 0) hd⟩

/-- For a directed presentation with `ι` nonempty, `m` is a global section iff it lies in some
`M(Y_i)`: the supremum is the union. False without directedness (`intPair` on `ZMod 6`).
Catalogue: rt-def-global-sections-o-module. -/
theorem mem_globalSections_iff_exists {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ι → Ideal R) [Nonempty ι] (hJ : Directed (· ≥ ·) J) (m : M) :
    m ∈ IndAffine.globalSections J M hJ ↔ ∃ i, m ∈ Submodule.torsionBySet R M (J i) :=
  Submodule.mem_iSup_of_directed _ (torsionBySet_directed hJ)

/-- For a directed presentation with `ι` nonempty, `D` is a derivation of `O_X` iff it lies in
some `derivationsOn`: the supremum is the union.
Catalogue: rt-con-sheaf-derivations. -/
theorem mem_derivations_iff_exists {k R M ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] (J : ι → Ideal R)
    [Nonempty ι] (hJ : Directed (· ≥ ·) J) (D : Derivation k R M) :
    D ∈ IndAffine.derivations k J M hJ ↔ ∃ i, D ∈ IndAffine.derivationsOn k J M i :=
  Submodule.mem_iSup_of_directed _ fun i j => by
    obtain ⟨c, hi, hj⟩ := hJ i j
    exact ⟨c, derivationsOn_mono J hi, derivationsOn_mono J hj⟩

/-- For an empty presentation (`X = ∅`) there are no global sections.
Catalogue: rt-def-global-sections-o-module. -/
theorem globalSections_of_isEmpty {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ι → Ideal R) [IsEmpty ι] (hJ : Directed (· ≥ ·) J) :
    IndAffine.globalSections J M hJ = ⊥ :=
  iSup_of_empty _

/-- Regime guard: the pair `(2)`, `(3)` of ideals of `ℤ` is not a directed presentation, so it is
not an argument of `IndAffine.globalSections` (for such a pair, `1 = 3 + 4` in `ZMod 6`
would lie in the supremum of the parts killed by `(2)` and by `(3)`, and in neither).
Catalogue: rt-def-global-sections-o-module. -/
theorem not_directed_intPair : ¬ Directed (· ≥ ·) intPair := by
  intro h
  obtain ⟨c, h1, h2⟩ := h true false
  cases c
  · have : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h1 (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at this
    omega
  · have : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := h2 (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at this
    omega

/-- The pair `(2)`, `(3)` of ideals of `(ZMod 6)[X]` is not a directed presentation,
so it is not an argument of `IndAffine.derivations` (otherwise
`d/dX = 3 d/dX + 4 d/dX` would lie in the supremum of the `derivationsOn` and in neither).
Catalogue: rt-con-sheaf-derivations. -/
theorem not_directed_polyPair : ¬ Directed (· ≥ ·) polyPair := by
  intro h
  obtain ⟨c, h1, h2⟩ := h true false
  cases c
  · have h3 : C (3 : ZMod 6) ∈ Ideal.span {C (2 : ZMod 6)} := by
      rw [map_ofNat C 3, map_ofNat C 2]
      exact h1 (Ideal.subset_span rfl)
    obtain ⟨t, ht⟩ := exists_of_mem_span_const h3
    revert ht
    revert t
    decide
  · have h3 : C (2 : ZMod 6) ∈ Ideal.span {C (3 : ZMod 6)} := by
      rw [map_ofNat C 3, map_ofNat C 2]
      exact h2 (Ideal.subset_span rfl)
    obtain ⟨t, ht⟩ := exists_of_mem_span_const h3
    revert ht
    revert t
    decide

/-- Over the directed presentation `disc` of the formal disc, every element of `ℚ[X]/(X²)` is a
global section: the global sections `IndAffine.globalSections disc (ℚ[X] ⧸ disc 1)` are `⊤`,
using the directedness `disc_directed`.
Catalogue: rt-def-global-sections-o-module. -/
theorem globalSections_disc_quotient_directed :
    IndAffine.globalSections disc (ℚ[X] ⧸ disc 1) disc_directed = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 1 ?_
  refine (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right z _ (Ideal.mul_mem_left _ c (Ideal.subset_span rfl))

/-- Over the directed presentation of the formal disc, `ℚ[X]` has no global sections: an
element killed by some `X ^ (i + 1)` is zero.
Catalogue: rt-def-global-sections-o-module. -/
theorem globalSections_disc_polynomial_directed :
    IndAffine.globalSections disc ℚ[X] disc_directed = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun i x hx => ?_)
  have h := (Submodule.mem_torsionBySet_iff _ _).1 hx ⟨X ^ (i + 1), Ideal.subset_span rfl⟩
  rw [smul_eq_mul] at h
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero))

/-- Over the directed presentation of the formal disc, `d/dX|₀` is a derivation of `O_X` into
`ℚ[X]/(X)`.
Catalogue: rt-con-sheaf-derivations. -/
theorem dAtZero_mem_derivations_disc_directed :
    dAtZero ∈ IndAffine.derivations ℚ disc (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) disc_directed := by
  refine (mem_derivations_iff_exists _ _ _).2 ⟨1,
    (IndAffine.mem_derivationsOn _ _ _).2 ⟨fun a => ?_, fun a ha => ?_⟩⟩
  · refine (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨b, hb⟩ => smul_quot_eq_zero ?_ _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    exact Dvd.dvd.mul_left (dvd_pow_self X (by norm_num)) c
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [dAtZero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
      X_dvd_iff, coeff_derivative, coeff_mul_X_pow']
    simp

/-- Over the directed one-piece presentation of the reduced point, `d/dX|₀` is not a derivation
of `O_X` into `ℚ[X]/(X)`, because it does not kill `X`.
Catalogue: rt-con-sheaf-derivations. -/
theorem dAtZero_not_mem_derivations_point_directed :
    dAtZero ∉ IndAffine.derivations ℚ point (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) point_directed := by
  intro h
  obtain ⟨_, h⟩ := (mem_derivations_iff_exists _ _ _).1 h
  have h3 := ((IndAffine.mem_derivationsOn _ _ _).1 h).2 X (Ideal.subset_span rfl)
  rw [dAtZero_apply, derivative_X, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, X_dvd_iff, coeff_one_zero] at h3
  exact one_ne_zero h3

/-- On the reduced point, `1 ∈ ℚ[X]/(X²)` is not a global section: `X` does not kill it (the
part killed by `J`, not by `J²`).
Catalogue: rt-def-global-sections-o-module. -/
theorem one_not_mem_globalSections_point_sq
    (hJ : Directed (· ≥ ·) fun _ : Unit => Ideal.span {(X : ℚ[X])}) :
    (1 : ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}) ∉
      IndAffine.globalSections (fun _ : Unit => Ideal.span {(X : ℚ[X])})
        (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}) hJ := by
  intro h
  obtain ⟨_, h⟩ := (mem_globalSections_iff_exists _ hJ _).1 h
  have h1 : (X : ℚ[X]) • Submodule.Quotient.mk (p := Ideal.span {(X : ℚ[X]) ^ 2}) 1 = 0 :=
    (Submodule.mem_torsionBySet_iff _ _).1 h ⟨X, Ideal.subset_span rfl⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one,
    Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  exact absurd (h1 1 (by norm_num)) (by simp)

/-- On the reduced point, `X̄ ∈ ℚ[X]/(X²)` is a global section: `X` kills it.
Catalogue: rt-def-global-sections-o-module. -/
theorem X_mem_globalSections_point_sq
    (hJ : Directed (· ≥ ·) fun _ : Unit => Ideal.span {(X : ℚ[X])}) :
    Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2}) X ∈
      IndAffine.globalSections (fun _ : Unit => Ideal.span {(X : ℚ[X])})
        (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}) hJ := by
  refine Submodule.mem_iSup_of_mem () ((Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ => ?_)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  change (c * X) • Submodule.Quotient.mk (p := Ideal.span {(X : ℚ[X]) ^ 2}) X = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
    Ideal.mem_span_singleton]
  exact ⟨c, by ring⟩

end DifferentialOperatorSanity
