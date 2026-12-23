/-
Transport of framings along a constant family, and the two orientations of the zero map.
-/
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Transport along a constant family

Along a constant family the transported sign of two framings is their relative sign.  Over the
zero map of the zero space the border with one unknown, one equation and the matrix `1`, and
that border with its equation reversed, are framings of the two orientations.

## Main results

* `FarFloer.Taubes.transportSign_const`, `FarFloer.Taubes.transportSign_const_iff`.
* `FarFloer.Taubes.NullMap.relSign_reversedUnit`.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- Along a constant family a framing is reached from any border with their relative sign. -/
theorem transportSign_const (hD : IsLinearMap ℝ fun u : U0 => D u) {b c : Border U T}
    (hc : c.IsFraming D U0 T0 Q0) :
    TransportSign (fun _ => D) (U0 : Set U) T0 Q0 b c (relSign D (U0 : Set U) T0 Q0 b c) := by
  refine ⟨fun _ _ => ⟨⟨U0, rfl, hD⟩, T0, rfl⟩, 0, ![0, 1], fun _ => c, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ _ _ => hc, fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩, ?_⟩
  rw [relSign_self hc U0.zero_mem T0.zero_mem hD.map_zero]
  simp

/-- Along a constant family a non-zero transported sign is the relative sign of its two ends. -/
theorem transportSign_const_iff (hD : IsLinearMap ℝ fun u : U0 => D u) {b c : Border U T} {s : ℤ}
    (hs : s ≠ 0) :
    TransportSign (fun _ => D) (U0 : Set U) T0 Q0 b c s ↔ relSign D (U0 : Set U) T0 Q0 b c = s := by
  constructor
  · intro h
    obtain ⟨-, N, r, g, -, -, -, -, -, hp⟩ := id h
    rw [← hp, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    obtain ⟨hb, -, h1'⟩ := isFraming_of_relSign_ne_zero h1
    obtain ⟨-, hc, h3'⟩ := isFraming_of_relSign_ne_zero h3
    have hidx : ∀ i : Fin (N + 1), b.n + (g i).m = (g i).n + b.m := fun i => by
      induction i using Fin.induction with
      | zero => exact h1'
      | succ k hk =>
        have := (isFraming_of_relSign_ne_zero (h2 k (Finset.mem_univ k))).2.2
        omega
    have h0 := hidx (Fin.last N)
    refine TransportSign.unique (fun _ _ => hD) (transportSign_const hD hc) h
      (relSign_ne_zero hD hb hc (by omega)) ?_
    rw [← hp]
    exact mul_ne_zero (mul_ne_zero h1 (Finset.prod_ne_zero_iff.2 h2)) h3
  · intro h
    obtain ⟨-, hc, -⟩ := isFraming_of_relSign_ne_zero (h.trans_ne hs)
    exact h ▸ transportSign_const hD hc

namespace NullMap

/-- The zero space. -/
abbrev Null : Type := Fin 0 → ℝ

/-- The border without unknowns and equations of the zero map. -/
def empty : Border Null Null :=
  Border.ofComplex id 0 0 Fin.elim0 (fun _ => Fin.elim0) 0

/-- The complex border with one complex unknown, one complex equation and the matrix `1`. -/
def unit : Border Null Null :=
  Border.ofComplex id 1 1 0 0 1

/-- The border `unit` with its first equation reversed. -/
def reversedUnit : Border Null Null :=
  unit.negRow ⟨0, Nat.two_pos⟩

theorem isLinearMap_zero : IsLinearMap ℝ fun u : (⊤ : Submodule ℝ Null) => (id : Null → Null) u :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem isFraming_empty :
    empty.IsFraming (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null)
      univ := by
  refine ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f _ y => ?_⟩
  exact ⟨(f, Fin.elim0), ⟨trivial, Prod.ext (Subsingleton.elim _ _) (funext fun i => i.elim0)⟩,
    fun x _ => Prod.ext (Subsingleton.elim _ _) (funext fun i => i.elim0)⟩

theorem isFraming_unit :
    unit.IsFraming (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null)
      univ := by
  have hM : unit.M = (1 : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ) := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [unit, Border.ofComplex, Border.M, Fin.divNat, Fin.modNat, Matrix.one_apply] <;> rfl
  have hQ : ∀ u, unit.Q u = 0 := fun u => funext fun i => by
    simp [unit, Border.ofComplex, Border.Q]; exact ite_self _
  refine ⟨fun _ => trivial, fun _ => trivial, fun u _ v _ => by simp [hQ],
    fun r u _ => by simp [hQ], fun f _ y => ⟨(0, y), ⟨trivial, ?_⟩, fun x hx => ?_⟩⟩
  · refine Prod.ext (Subsingleton.elim _ _) ?_
    show unit.Q 0 + unit.M.mulVec y = y
    rw [hQ, hM, zero_add]
    exact Matrix.one_mulVec _
  · refine Prod.ext (Subsingleton.elim _ _) ?_
    have h := congrArg Prod.snd hx.2
    simp only [Border.extend, hQ, hM, zero_add] at h
    exact (Matrix.one_mulVec _).symm.trans h

/-- The reversed border has the other orientation. -/
theorem relSign_reversedUnit :
    relSign (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null) univ
      reversedUnit unit = -1 :=
  relSign_negRow isFraming_unit (fun _ _ => trivial) trivial trivial rfl _

theorem bijOn_id :
    Set.BijOn (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null)
      ((⊤ : Submodule ℝ Null) : Set Null) :=
  Set.bijOn_id _

theorem isComplexFraming_empty :
    empty.IsComplexFraming (id : Null → Null) id id ((⊤ : Submodule ℝ Null) : Set Null)
      (⊤ : Submodule ℝ Null) univ :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, rfl, fun _ _ i => i.elim0, isFraming_empty⟩

/-- So it is not the orientation of the empty border. -/
theorem relSign_reversedUnit_empty :
    relSign (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null) univ
      reversedUnit empty = -1 := by
  have h : relSign (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null)
      univ unit empty = 1 :=
    relSign_ofComplex_of_bijOn isLinearMap_zero (fun _ _ => trivial) (fun _ _ => rfl) bijOn_id
      (fun u _ i => by simp) isFraming_unit isFraming_empty ⟨rfl, rfl⟩
  have h' := relSign_mul isLinearMap_zero (f := reversedUnit)
    (isFraming_unit.negRow (fun _ _ => trivial) _) isFraming_unit isFraming_empty rfl rfl
  rw [← h', relSign_reversedUnit, h, mul_one]

end NullMap

end FarFloer.Taubes

end
