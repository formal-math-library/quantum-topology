import Canon.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Drinfeld–Kohno Lie algebra

The two families of relations hold, the generators are symmetric in their strands and linearly
independent, the brackets of two chords with a common strand do not vanish, and the parts of low
degree are as expected.
-/

namespace ChordDiagram.DrinfeldKohnoLieAlgebra.Sanity

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Two chords on four distinct strands commute. -/
theorem lie_gen_gen_of_disjoint (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) : ⁅gen R i j hij, gen R l m hlm⁆ = 0 := by
  rw [gen, gen, genChord, genChord, ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R n)).mpr
    (LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, l, m, hij, hlm, hil, him, hjl, hjm, rfl⟩))

/-- The bracket of `t_ij` with `t_il + t_jl` vanishes. -/
theorem lie_gen_add_gen (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⁅gen R i j hij, gen R i l hil + gen R j l hjl⁆ = 0 := by
  simp only [gen, genChord]
  rw [← map_add, ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R n)).mpr
    (LieSubmodule.subset_lieSpan (Or.inr ⟨i, j, l, hij, hil, hjl, rfl⟩))

/-- The generator does not depend on the order of the two strands: `t_ji = t_ij`. -/
theorem gen_symm (i j : Fin n) (h : i ≠ j) : gen R j i h.symm = gen R i j h := by
  rw [gen, gen]
  exact congrArg (genChord R) (Subtype.ext Sym2.eq_swap)

/-- The generators have degree one. -/
theorem gen_mem_gradedPart_one (i j : Fin n) (h : i ≠ j) :
    gen R i j h ∈ gradedPart R n 1 :=
  ⟨_, FreeLieAlgebra.of_mem_gradedPart_one _, rfl⟩

/-- The bracket adds degrees. -/
theorem lie_mem_gradedPart {p q : ℕ} {a b : DrinfeldKohnoLieAlgebra R n}
    (ha : a ∈ gradedPart R n p) (hb : b ∈ gradedPart R n q) :
    ⁅a, b⁆ ∈ gradedPart R n (p + q) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨⁅x, y⁆, FreeLieAlgebra.lie_mem_gradedPart hx hy, LieHom.map_lie _ _ _⟩

/-- The parts together span the Lie algebra. -/
theorem iSup_gradedPart : ⨆ d, gradedPart R n d = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  induction a using Submodule.Quotient.induction_on with | _ a => ?_
  have hmul : ∀ u v, u ∈ ⨆ d, gradedPart R n d → v ∈ ⨆ d, gradedPart R n d →
      ⁅u, v⁆ ∈ ⨆ d, gradedPart R n d := by
    intro u v hu hv
    induction hu using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hv using Submodule.iSup_induction' with
      | mem j y hy => exact Submodule.mem_iSup_of_mem _ (lie_mem_gradedPart R hx hy)
      | zero => rw [lie_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [lie_add]; exact add_mem h h'
    | zero => rw [zero_lie]; exact zero_mem _
    | add x x' _ _ h h' => rw [add_lie]; exact add_mem h h'
  let S : LieSubalgebra R (FreeLieAlgebra R (Chord n)) :=
    { toSubmodule := (⨆ d, gradedPart R n d).comap (mk R).toLinearMap
      lie_mem' := fun {u v} hu hv => by
        simp only [Submodule.mem_carrier, SetLike.mem_coe, Submodule.mem_comap,
          LieHom.coe_toLinearMap] at hu hv ⊢
        rw [LieHom.map_lie]
        exact hmul _ _ hu hv }
  let e : FreeLieAlgebra R (Chord n) →ₗ⁅R⁆ S := FreeLieAlgebra.lift R fun c =>
    ⟨FreeLieAlgebra.of R c, Submodule.mem_iSup_of_mem 1
      ⟨_, FreeLieAlgebra.of_mem_gradedPart_one _, rfl⟩⟩
  have he : S.incl.comp e = LieHom.id := FreeLieAlgebra.hom_ext fun c => by
    simp [e, FreeLieAlgebra.lift_of_apply]
  have ha := (e a).2
  rwa [show ((e a : S) : FreeLieAlgebra R (Chord n)) = a from LieHom.congr_fun he a] at ha

/-- The part of degree zero vanishes. -/
theorem gradedPart_zero : gradedPart R n 0 = ⊥ := by
  rw [gradedPart, FreeLieAlgebra.gradedPart_zero, Submodule.map_bot]

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- A family of values that satisfies the relations extends to the Drinfeld–Kohno Lie algebra,
with the given value on the class of every chord. -/
theorem exists_hom (f : Chord n → L)
    (hc : ∀ (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      ⁅f (Chord.mk i j hij), f (Chord.mk l m hlm)⁆ = 0)
    (h4T : ∀ (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      ⁅f (Chord.mk i j hij), f (Chord.mk i l hil) + f (Chord.mk j l hjl)⁆ = 0) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ L, ∀ c, φ (genChord R c) = f c := by
  have hker : relationIdeal R n ≤ (FreeLieAlgebra.lift R f).ker := by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro x (⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl⟩ | ⟨i, j, l, hij, hil, hjl, rfl⟩)
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa using hc i j l m hij hlm h1 h2 h3 h4
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa using h4T i j l hij hil hjl
  refine ⟨{ toLinearMap := (relationIdeal R n).toSubmodule.liftQ
              (FreeLieAlgebra.lift R f).toLinearMap hker,
            map_lie' := fun {x y} => ?_ }, fun c => FreeLieAlgebra.lift_of_apply f c⟩
  induction x using Submodule.Quotient.induction_on with | _ a => ?_
  induction y using Submodule.Quotient.induction_on with | _ b => ?_
  exact (FreeLieAlgebra.lift R f).map_lie a b

end General

/-- The generators are linearly independent. -/
theorem linearIndependent_genChord (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (genChord R : Chord n → DrinfeldKohnoLieAlgebra R n) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_hom R (fun c : Chord n => (Pi.single c 1 : Chord n → R))
    (fun i j l m _ _ _ _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
    (fun i j l _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
  refine LinearIndependent.of_comp φ.toLinearMap ?_
  rw [show φ.toLinearMap ∘ genChord R = fun c : Chord n => (Pi.single c 1 : Chord n → R) from
    funext hφ]
  exact Pi.linearIndependent_single_one _ _

/-- On two strands every bracket vanishes. -/
theorem lie_eq_zero_two (a b : DrinfeldKohnoLieAlgebra ℚ 2) (ha : a ∈ gradedPart ℚ 2 1)
    (hb : b ∈ gradedPart ℚ 2 1) : ⁅a, b⁆ = 0 := by
  have key : ∀ c : Chord 2, c = Chord.mk 0 1 (by decide) := by decide
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [SetLike.mem_coe, FreeLieAlgebra.gradedPart_one] at hx hy
  have hr : Set.range (FreeLieAlgebra.of ℚ : Chord 2 → _) =
      {FreeLieAlgebra.of ℚ (Chord.mk (0 : Fin 2) 1 (by decide))} :=
    Set.ext fun z => ⟨fun ⟨c, hc⟩ => by rw [← hc, key c]; rfl, fun hz => ⟨_, hz.symm⟩⟩
  rw [hr, Submodule.mem_span_singleton] at hx hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  simp

/-- On two strands the part of degree two vanishes. -/
theorem gradedPart_two_two : gradedPart ℚ 2 2 = ⊥ := by
  have key : ∀ c : Chord 2, c = Chord.mk 0 1 (by decide) := by decide
  rw [gradedPart, FreeLieAlgebra.gradedPart_two, Submodule.map_span, Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  simp [key p.1, key p.2]

/-- On two strands the generator is not homogeneous of degree two. -/
theorem gen_notMem_gradedPart_two :
    gen ℚ (0 : Fin 2) 1 (by decide) ∉ gradedPart ℚ 2 2 := by
  rw [gradedPart_two_two, Submodule.mem_bot]
  exact (linearIndependent_genChord ℚ 2).ne_zero _

/-- The values of the three chords on three strands in two-by-two matrices: two nilpotent
matrices and minus their sum. -/
def matrixValue : Chord 3 → Matrix (Fin 2) (Fin 2) ℚ := fun c =>
  if c = Chord.mk 0 1 (by decide) then !![0, 1; 0, 0]
  else if c = Chord.mk 0 2 (by decide) then !![0, 0; 1, 0] else !![0, -1; -1, 0]

/-- On three strands two chords with a common strand do not commute. -/
theorem lie_gen_gen_ne_zero :
    ⁅gen ℚ (0 : Fin 3) 1 (by decide), gen ℚ (0 : Fin 3) 2 (by decide)⁆ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_hom ℚ matrixValue
    (fun i j l m hij hlm h1 h2 h3 h4 => by omega)
    (fun i j l hij hil hjl => by
      rw [LieRing.of_associative_ring_bracket]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hil
        | exact absurd rfl hjl
        | (ext a b; fin_cases a <;> fin_cases b <;>
            simp [matrixValue, Chord.mk]))
  intro h
  have h2 := congrArg φ h
  rw [LieHom.map_lie, map_zero, gen, gen, hφ, hφ, LieRing.of_associative_ring_bracket] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [matrixValue, Chord.mk] at h3

/-- On three strands the part of degree two is not zero. -/
theorem gradedPart_three_two_ne_bot : gradedPart ℚ 3 2 ≠ ⊥ := fun h => by
  have hm := lie_mem_gradedPart ℚ (gen_mem_gradedPart_one ℚ (0 : Fin 3) 1 (by decide))
    (gen_mem_gradedPart_one ℚ (0 : Fin 3) 2 (by decide))
  rw [h, Submodule.mem_bot] at hm
  exact lie_gen_gen_ne_zero hm

/-- On three strands the bracket of two chords with a common strand does not have degree one. -/
theorem lie_gen_gen_notMem_gradedPart_one :
    ⁅gen ℚ (0 : Fin 3) 1 (by decide), gen ℚ (0 : Fin 3) 2 (by decide)⁆ ∉ gradedPart ℚ 3 1 := by
  obtain ⟨φ, hφ⟩ := exists_hom ℚ matrixValue
    (fun i j l m hij hlm h1 h2 h3 h4 => by omega)
    (fun i j l hij hil hjl => by
      rw [LieRing.of_associative_ring_bracket]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hil
        | exact absurd rfl hjl
        | (ext a b; fin_cases a <;> fin_cases b <;>
            simp [matrixValue, Chord.mk]))
  intro h
  have hle : gradedPart ℚ 3 1 ≤ LinearMap.ker
      ((Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)) ∘ₗ φ.toLinearMap) := by
    rw [gradedPart, FreeLieAlgebra.gradedPart_one, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap]
    change (φ (genChord ℚ c)) 0 0 = 0
    rw [hφ]
    unfold matrixValue
    split_ifs <;> simp
  have h2 := hle h
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap] at h2
  change (φ ⁅_, _⁆) 0 0 = 0 at h2
  rw [LieHom.map_lie, gen, gen, hφ, hφ, LieRing.of_associative_ring_bracket] at h2
  simp [matrixValue, Chord.mk] at h2

end ChordDiagram.DrinfeldKohnoLieAlgebra.Sanity
