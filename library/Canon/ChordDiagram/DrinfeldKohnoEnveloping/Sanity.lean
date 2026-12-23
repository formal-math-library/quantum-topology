import Canon.ChordDiagram.DrinfeldKohno.Sanity
import Canon.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoComul
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the completed enveloping algebra of the Drinfeld–Kohno Lie algebra

The generators have degree one and nothing else of low degree does, the parts multiply and
together span the algebra, and the completed comultiplication makes a generator primitive.
-/

namespace ChordDiagram.DrinfeldKohnoLieAlgebra.EnvelopingSanity

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra

variable (R : Type*) [CommRing R] {n : ℕ}

/-- A generator has degree one. -/
theorem ι_gen_mem (i j : Fin n) (h : i ≠ j) : ι R (gen R i j h) ∈ envelopingPart R n 1 := by
  rw [envelopingPart, pow_one]
  exact Submodule.subset_span ⟨Chord.mk i j h, rfl⟩

/-- The part of degree zero consists of the scalars. -/
theorem mem_envelopingPart_zero (x : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n)) :
    x ∈ envelopingPart R n 0 ↔ ∃ r : R, algebraMap R _ r = x := by
  rw [envelopingPart, pow_zero, Submodule.mem_one]

/-- An algebra map that sends every generator to the variable. -/
theorem exists_degreeHom :
    ∃ φ : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n) →ₐ[R] Polynomial R,
      ∀ c : Chord n, φ (ι R (genChord R c)) = Polynomial.X := by
  obtain ⟨ψ, hψ⟩ := Sanity.exists_hom R (fun _ : Chord n => (Polynomial.X : Polynomial R))
    (fun i j l m _ _ _ _ _ _ => by rw [LieRing.of_associative_ring_bracket, sub_self])
    (fun i j l _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
  exact ⟨lift R ψ, fun c => by rw [lift_ι_apply, hψ]⟩

/-- Such a map sends the part of degree `d` to the multiples of the `d`-th power of the
variable. -/
theorem degreeHom_mem
    (φ : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n) →ₐ[R] Polynomial R)
    (hφ : ∀ c : Chord n, φ (ι R (genChord R c)) = Polynomial.X) (d : ℕ)
    {x : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n)}
    (hx : x ∈ envelopingPart R n d) :
    φ x ∈ Submodule.span R {(Polynomial.X : Polynomial R) ^ d} := by
  have h1 : (envelopingGens R n).map φ.toLinearMap ≤
      Submodule.span R {(Polynomial.X : Polynomial R)} := by
    rw [envelopingGens, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact Submodule.subset_span (hφ c)
  have h2 := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [envelopingPart, Submodule.map_pow] at h2
  have h3 := pow_le_pow_left' h1 d h2
  rwa [Submodule.span_pow, Set.singleton_pow] at h3

/-- The unit does not have degree one. -/
theorem one_notMem_envelopingPart_one :
    (1 : UniversalEnvelopingAlgebra ℚ (DrinfeldKohnoLieAlgebra ℚ 2)) ∉ envelopingPart ℚ 2 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (degreeHom_mem ℚ φ hφ 1 h)
  have := congrArg (Polynomial.coeff · 0) hr
  simp at this

/-- A generator does not have degree two. -/
theorem ι_gen_notMem_two :
    ι ℚ (gen ℚ (0 : Fin 2) 1 (by decide)) ∉ envelopingPart ℚ 2 2 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (degreeHom_mem ℚ φ hφ 2 h)
  rw [gen, hφ] at hr
  have := congrArg (Polynomial.coeff · 1) hr
  simp at this

/-- A product of two generators has degree two. -/
theorem ι_gen_mul_mem (i j l m : Fin n) (h : i ≠ j) (h' : l ≠ m) :
    ι R (gen R i j h) * ι R (gen R l m h') ∈ envelopingPart R n 2 :=
  SetLike.mul_mem_graded (ι_gen_mem R i j h) (ι_gen_mem R l m h')

/-- The bracket of two chords with a common strand does not have degree one. -/
theorem ι_lie_notMem_one :
    ι ℚ ⁅gen ℚ (0 : Fin 3) 1 (by decide), gen ℚ (0 : Fin 3) 2 (by decide)⁆ ∉
      envelopingPart ℚ 3 1 := by
  intro h
  obtain ⟨ψ, hψ⟩ := Sanity.exists_hom ℚ Sanity.matrixValue
    (fun i j l m hij hlm h1 h2 h3 h4 => by omega)
    (fun i j l hij hil hjl => by
      rw [LieRing.of_associative_ring_bracket]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hil
        | exact absurd rfl hjl
        | (ext a b; fin_cases a <;> fin_cases b <;>
            simp [Sanity.matrixValue, Chord.mk]))
  let diag : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun M => M 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : envelopingPart ℚ 3 1 ≤ LinearMap.ker (diag ∘ₗ (lift ℚ ψ).toLinearMap) := by
    rw [envelopingPart, pow_one, envelopingGens, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      lift_ι_apply, hψ]
    change Sanity.matrixValue c 0 0 = 0
    unfold Sanity.matrixValue
    split_ifs <;> simp
  have h2 := hker h
  rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_ι_apply,
    LieHom.map_lie, gen, gen, hψ, hψ, LieRing.of_associative_ring_bracket] at h2
  simp [Sanity.matrixValue, Chord.mk] at h2
  exact one_ne_zero h2

/-- The parts together span the enveloping algebra. -/
theorem iSup_envelopingPart : ⨆ d, envelopingPart R n d = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have hmul : ∀ x y, x ∈ ⨆ d, envelopingPart R n d → y ∈ ⨆ d, envelopingPart R n d →
      x * y ∈ ⨆ d, envelopingPart R n d := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.iSup_mul] at h
    refine (iSup_le fun i => ?_ : _ ≤ ⨆ d, envelopingPart R n d) h
    rw [Submodule.mul_iSup]
    refine iSup_le fun j => le_trans ?_ (le_iSup (envelopingPart R n) (i + j))
    exact Submodule.mul_le.2 fun u hu v hv => SetLike.mul_mem_graded hu hv
  induction a using hopfAlgebra.induction R (DrinfeldKohnoLieAlgebra R n) with
  | hr r => exact Submodule.mem_iSup_of_mem 0 ((mem_envelopingPart_zero R _).2 ⟨r, rfl⟩)
  | hι x =>
    induction x using Submodule.Quotient.induction_on with | _ a => ?_
    let S : LieSubalgebra R (FreeLieAlgebra R (Chord n)) :=
      { toSubmodule := (⨆ d, envelopingPart R n d).comap
          ((ι R).comp (mk R)).toLinearMap
        lie_mem' := fun {u v} hu hv => by
          simp only [Submodule.mem_carrier, SetLike.mem_coe, Submodule.mem_comap,
            LieHom.coe_toLinearMap] at hu hv ⊢
          rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
          exact Submodule.sub_mem _ (hmul _ _ hu hv) (hmul _ _ hv hu) }
    let e : FreeLieAlgebra R (Chord n) →ₗ⁅R⁆ S := FreeLieAlgebra.lift R fun c =>
      ⟨FreeLieAlgebra.of R c, Submodule.mem_iSup_of_mem 1 (by
        rw [envelopingPart, pow_one]
        exact Submodule.subset_span ⟨c, rfl⟩)⟩
    have he : S.incl.comp e = LieHom.id := FreeLieAlgebra.hom_ext fun c => by
      simp [e, FreeLieAlgebra.lift_of_apply]
    have ha := (e a).2
    rwa [show ((e a : S) : FreeLieAlgebra R (Chord n)) = a from LieHom.congr_fun he a] at ha
  | hmul a b ha hb => exact hmul _ _ (ha trivial) (hb trivial)
  | hadd a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)

/-- A tensor of elements of degrees `i` and `j` has total degree `i + j`. -/
theorem tmul_mem_squarePart {i j : ℕ}
    {a b : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n)}
    (ha : a ∈ envelopingPart R n i) (hb : b ∈ envelopingPart R n j) :
    a ⊗ₜ[R] b ∈ squarePart R n (i + j) := by
  have h := SetLike.mul_mem_graded (A := squarePart R n)
    (map_envelopingPart_le (includeLeft_mem R n) i ha)
    (map_envelopingPart_le (includeRight_mem R n) j hb)
  simpa using h

/-- The unit of the tensor square does not have total degree one. -/
theorem one_notMem_squarePart_one :
    (1 : UniversalEnvelopingAlgebra ℚ (DrinfeldKohnoLieAlgebra ℚ 2) ⊗[ℚ]
      UniversalEnvelopingAlgebra ℚ (DrinfeldKohnoLieAlgebra ℚ 2)) ∉ squarePart ℚ 2 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  let Φ := Algebra.TensorProduct.productMap φ φ
  have h1 : squarePart ℚ 2 1 ≤
      (Submodule.span ℚ {(Polynomial.X : Polynomial ℚ)}).comap Φ.toLinearMap := by
    rw [squarePart, pow_one, squareGens, envelopingGens, Submodule.map_span, Submodule.map_span,
      sup_le_iff, Submodule.span_le, Submodule.span_le]
    constructor <;> rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    · refine Submodule.subset_span ?_
      change Φ (ι ℚ (genChord ℚ c) ⊗ₜ[ℚ] 1) = Polynomial.X
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, hφ]
    · refine Submodule.subset_span ?_
      change Φ (1 ⊗ₜ[ℚ] ι ℚ (genChord ℚ c)) = Polynomial.X
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, hφ]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h1 h)
  have := congrArg (Polynomial.coeff · 0) hr
  simp at this

/-- The part of total degree `d` is the sum of the products of the parts of degrees `i` and `j`
with `i + j = d`. -/
theorem squarePart_eq_iSup (d : ℕ) :
    squarePart R n d = ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = d},
      Submodule.map₂ (TensorProduct.mk R _ _) (envelopingPart R n p.1.1)
        (envelopingPart R n p.1.2) := by
  refine le_antisymm ?_ (iSup_le fun p => Submodule.map₂_le.2 fun a ha b hb => ?_)
  · induction d with
    | zero =>
      rw [squarePart, pow_zero, Submodule.one_le]
      exact Submodule.mem_iSup_of_mem ⟨(0, 0), rfl⟩
        (Submodule.apply_mem_map₂ _ SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem)
    | succ d ih =>
      rw [squarePart, pow_succ]
      refine le_trans (mul_le_mul_left (a := squareGens R n) ih) ?_
      rw [Submodule.iSup_mul]
      refine iSup_le fun p => Submodule.mul_le.2 fun x hx y hy => ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hv
      have hu' : u ∈ envelopingPart R n 1 := by rwa [envelopingPart, pow_one]
      have hv' : v ∈ envelopingPart R n 1 := by rwa [envelopingPart, pow_one]
      suffices h : Submodule.map₂ (TensorProduct.mk R _ _) (envelopingPart R n p.1.1)
          (envelopingPart R n p.1.2) ≤ Submodule.comap
            (LinearMap.mulRight R ((Algebra.TensorProduct.includeLeft (S := R)).toLinearMap u +
              Algebra.TensorProduct.includeRight.toLinearMap v))
            (⨆ q : {q : ℕ × ℕ // q.1 + q.2 = d + 1}, Submodule.map₂ (TensorProduct.mk R _ _)
              (envelopingPart R n q.1.1) (envelopingPart R n q.1.2)) from h hx
      refine Submodule.map₂_le.2 fun a ha b hb => ?_
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply, TensorProduct.mk_apply,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_iSup_of_mem ⟨(p.1.1 + 1, p.1.2), by simp; omega⟩
          (Submodule.apply_mem_map₂ _ (SetLike.mul_mem_graded ha hu') hb)
      · exact Submodule.mem_iSup_of_mem ⟨(p.1.1, p.1.2 + 1), by simp; omega⟩
          (Submodule.apply_mem_map₂ _ ha (SetLike.mul_mem_graded hb hv'))
  · have h := tmul_mem_squarePart R ha hb
    rwa [p.2] at h

/-- A generator tensored with the unit does not have total degree two. -/
theorem tmul_one_notMem_squarePart_two :
    ι ℚ (gen ℚ (0 : Fin 2) 1 (by decide)) ⊗ₜ[ℚ]
      (1 : UniversalEnvelopingAlgebra ℚ (DrinfeldKohnoLieAlgebra ℚ 2)) ∉ squarePart ℚ 2 2 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  let Φ := Algebra.TensorProduct.productMap φ φ
  rw [squarePart_eq_iSup] at h
  have h1 : (⨆ p : {p : ℕ × ℕ // p.1 + p.2 = 2}, Submodule.map₂ (TensorProduct.mk ℚ _ _)
      (envelopingPart ℚ 2 p.1.1) (envelopingPart ℚ 2 p.1.2)) ≤
      (Submodule.span ℚ {(Polynomial.X : Polynomial ℚ) ^ 2}).comap Φ.toLinearMap := by
    refine iSup_le fun p => Submodule.map₂_le.2 fun a ha b hb => ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (degreeHom_mem ℚ φ hφ _ ha)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (degreeHom_mem ℚ φ hφ _ hb)
    refine Submodule.mem_span_singleton.2 ⟨r * s, ?_⟩
    change _ = Φ (a ⊗ₜ[ℚ] b)
    rw [Algebra.TensorProduct.productMap_apply_tmul, ← hr, ← hs, smul_mul_smul_comm, ← pow_add,
      p.2]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h1 h)
  simp only [AlgHom.toLinearMap_apply, Φ, Algebra.TensorProduct.productMap_apply_tmul, map_one,
    mul_one, gen, hφ] at hr
  have := congrArg (Polynomial.coeff · 1) hr
  simp at this

/-- The isomorphism with the algebra of horizontal chord diagrams carries the part of degree `d`
into the diagrams with `d` chords. -/
theorem lift_toChords_mem_gradedPart (d : ℕ)
    {x : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n)}
    (hx : x ∈ envelopingPart R n d) :
    lift R (toChords R n) x ∈ HorizontalAlgebra.gradedPart R n d := by
  rw [envelopingPart] at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  | add x y i _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul m hm i x _ hx =>
    rw [map_mul, Nat.succ_eq_one_add]
    refine SetLike.mul_mem_graded ?_ hx
    rw [envelopingGens] at hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨a, b, h, rfl⟩ := c.exists_eq_mk
      rw [lift_ι_apply]
      change toChords R n (gen R a b h) ∈ _
      rw [toChords_gen]
      exact HorizontalAlgebra.chord_mem_gradedPart_one a b h
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

/-- The enveloping algebra is that algebra of horizontal chord diagrams. -/
theorem bijective_lift : Function.Bijective (lift R (toChords R n)) :=
  bijective_lift_toChords R

/-- The element of the completion given by a generator. -/
abbrev genElem (i j : Fin n) (h : i ≠ j) : GradedCompletion (envelopingPart R n) :=
  GradedCompletion.ofHomogeneous (envelopingPart R n) 1 ⟨_, ι_gen_mem R i j h⟩

/-- A generator is primitive. -/
theorem completedComul_genElem (i j : Fin n) (h : i ≠ j) :
    completedComul R n (genElem R i j h) =
      completedIncludeLeft R n (genElem R i j h) + completedIncludeRight R n (genElem R i j h) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [completedComul, completedIncludeLeft, completedIncludeRight, map_add,
    GradedCompletion.component_map]
  rcases eq_or_ne d 1 with rfl | hd
  · rw [GradedCompletion.component_ofHomogeneous_self, hopfAlgebra.comul_ι]
    rfl
  · have h0 : PowerSeries.coeff d (genElem R i j h :
        PowerSeries (UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n))) = 0 := by
      rw [← GradedCompletion.component_apply, GradedCompletion.component_ofHomogeneous,
        if_neg hd]
    simp [h0]

/-- The left inclusion sends a generator to `t ⊗ 1`. -/
theorem component_includeLeft_genElem (i j : Fin n) (h : i ≠ j) :
    GradedCompletion.component (squarePart R n) 1 (completedIncludeLeft R n (genElem R i j h)) =
      ι R (gen R i j h) ⊗ₜ[R] 1 := by
  rw [completedIncludeLeft, GradedCompletion.component_map,
    GradedCompletion.component_ofHomogeneous_self]
  rfl

/-- The right inclusion sends a generator to `1 ⊗ t`. -/
theorem component_includeRight_genElem (i j : Fin n) (h : i ≠ j) :
    GradedCompletion.component (squarePart R n) 1 (completedIncludeRight R n (genElem R i j h)) =
      1 ⊗ₜ[R] ι R (gen R i j h) := by
  rw [completedIncludeRight, GradedCompletion.component_map,
    GradedCompletion.component_ofHomogeneous_self]
  rfl

/-- The two inclusions differ. -/
theorem includeLeft_ne_includeRight :
    GradedCompletion.component (squarePart ℚ 2) 1
        (completedIncludeLeft ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) ≠
      GradedCompletion.component (squarePart ℚ 2) 1
        (completedIncludeRight ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) := by
  intro h
  rw [component_includeLeft_genElem, component_includeRight_genElem] at h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  let Φ := Algebra.TensorProduct.productMap φ
    ((Algebra.ofId ℚ (Polynomial ℚ)).comp (hopfAlgebra.counit ℚ (DrinfeldKohnoLieAlgebra ℚ 2)))
  have h2 := congrArg Φ h
  rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    map_one, map_one, mul_one, one_mul, AlgHom.comp_apply, hopfAlgebra.counit_ι, map_zero, gen,
    hφ] at h2
  exact Polynomial.X_ne_zero h2

/-- The comultiplication is not the left inclusion. -/
theorem completedComul_ne_includeLeft :
    GradedCompletion.component (squarePart ℚ 2) 1
        (completedComul ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) ≠
      GradedCompletion.component (squarePart ℚ 2) 1
        (completedIncludeLeft ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) := by
  intro h
  rw [completedComul_genElem, map_add, add_eq_left, component_includeRight_genElem] at h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  have h2 := congrArg (Algebra.TensorProduct.productMap φ φ) h
  rw [map_zero, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, gen, hφ] at h2
  exact Polynomial.X_ne_zero h2

/-- The comultiplication is not the right inclusion. -/
theorem completedComul_ne_includeRight :
    GradedCompletion.component (squarePart ℚ 2) 1
        (completedComul ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) ≠
      GradedCompletion.component (squarePart ℚ 2) 1
        (completedIncludeRight ℚ 2 (genElem ℚ (0 : Fin 2) 1 (by decide))) := by
  intro h
  rw [completedComul_genElem, map_add, add_eq_right, component_includeLeft_genElem] at h
  obtain ⟨φ, hφ⟩ := exists_degreeHom ℚ (n := 2)
  have h2 := congrArg (Algebra.TensorProduct.productMap φ φ) h
  rw [map_zero, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, gen, hφ] at h2
  exact Polynomial.X_ne_zero h2

end

end ChordDiagram.DrinfeldKohnoLieAlgebra.EnvelopingSanity
