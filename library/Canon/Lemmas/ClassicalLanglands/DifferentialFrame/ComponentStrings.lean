import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Coisotropic
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FieldBracket
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.Lie.RootStrings.ShortStrings

/-!
# Short strings and components of the characteristic variety

Let `e`, `f` and `h` be vector fields with the relations of an `sl₂`-triple whose action on the
operators is integrable, and let a module over the operators have a good filtration stable under `e`
and `h`. On a component of the characteristic variety on which the symbol of `f` vanishes, vectors
with very short strings under `e` have vanishing symbols, as the component is stable under `f`.

## Main result

* `DifferentialFrame.Filtration.IsGood.exists_forall_string_smul_eq_zero`
-/

noncomputable section

open MvPolynomial RootStrings

namespace DifferentialFrame

variable {R D M : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [AddCommGroup M] [Module D M]

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Filtration

variable (G : Φ.Filtration M)

/-- The operation on the graded module of an operator that preserves the filtration. -/
def action (P : D) (hP : ∀ j, ∀ m ∈ G.level j, P • m ∈ G.level j) : AddMonoid.End G.Gr :=
  show G.Gr →+ G.Gr from DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    ((G.cls j).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
      (⟨P • (x : M), hP _ _ x.2⟩ : G.level (j + 1))) fun _ _ => Subtype.ext (smul_add P _ _)))
    fun _ hx => (G.cls_eq_zero_iff _).2 (hP _ _ (AddSubgroup.mem_addSubgroupOf.1 hx))

variable {G} {P : D} (hP : ∀ j, ∀ m ∈ G.level j, P • m ∈ G.level j)

theorem action_cls (j : ℕ) (x : G.level (j + 1)) :
    G.action P hP (G.cls j x) = G.cls j ⟨P • (x : M), hP _ _ x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem pow_action_cls (k : ℕ) (j : ℕ) (x : G.level (j + 1)) :
    ∃ h, (G.action P hP ^ k) (G.cls j x) = G.cls j ⟨P ^ k • (x : M), h⟩ := by
  induction k generalizing x with
  | zero => exact ⟨by simp, G.cls_congr rfl (by simp)⟩
  | succ k ih =>
    obtain ⟨h, e⟩ := ih ⟨P • (x : M), hP _ _ x.2⟩
    refine ⟨by rw [pow_succ, mul_smul]; exact h, ?_⟩
    rw [pow_succ_apply, action_cls, e]
    exact G.cls_congr rfl ((mul_smul _ _ _).symm.trans
      (congrArg (fun Q : D => Q • (x : M)) (pow_succ P k).symm))

theorem isOver_action (hP2 : P ∈ Φ.orderLT 2) : IsOver (Φ.bracket P) (G.action P hP) := by
  intro s y
  induction y using G.gr_induction with
  | zero => simp
  | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add, smul_add]; abel
  | cls j x =>
    induction s using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
    | zero => simp
    | add s t hs ht => rw [add_smul, map_add, hs, ht, map_add, add_smul, add_smul]; abel
    | @homogeneous a s =>
      obtain ⟨s, hs⟩ := s
      rw [mem_homogeneousSubmodule] at hs
      have h1 := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs)
      rw [Φ.bracket_apply P hs, G.symbol_smul_cls (Φ.ad_mem_orderLT hP2 h1), action_cls,
        G.smul_cls hs, G.smul_cls hs, action_cls, ← map_add]
      refine G.cls_congr rfl ?_
      show P • Φ.nf s • (x : M) = ad P (Φ.nf s) • (x : M) + Φ.nf s • P • (x : M)
      rw [ad_apply, sub_smul, mul_smul, mul_smul, sub_add_cancel]

end Filtration

/-- A subgroup stable under the functions has no torsion in the quotient. -/
theorem mem_of_zsmul_mem [Algebra ℚ R] {p : AddSubgroup M}
    (hp : ∀ (r : R), ∀ m ∈ p, Φ.coeff r • m ∈ p) {a : ℤ} {m : M} (ha : a ≠ 0)
    (h : a • m ∈ p) : m ∈ p := by
  have h1 := hp (algebraMap ℚ R (a : ℚ)⁻¹) _ h
  rwa [← Int.cast_smul_eq_zsmul D a m, smul_smul, ← map_intCast Φ.coeff,
    ← map_intCast (algebraMap ℚ R), ← map_mul, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 ha),
    map_one, map_one, one_smul] at h1

/-- The bracket with an operator that is diagonalisable is diagonalisable on symbols. -/
theorem closure_bracket_eq_top [Algebra ℚ R] {h : D} (hh : h ∈ Φ.orderLT 2)
    (hhD : AddSubgroup.closure {Q | ∃ c : ℤ, ad h Q = c • Q} = ⊤) :
    AddSubgroup.closure {s | ∃ c : ℤ, Φ.bracket h s = c • s} = ⊤ := by
  refine eq_top_iff.2 fun s _ => ?_
  induction s using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
  | zero => exact zero_mem _
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  | @homogeneous a s =>
    have hs := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT ((mem_homogeneousSubmodule _ _).1 s.2))
    rw [← Φ.symbol_nf ((mem_homogeneousSubmodule _ _).1 s.2)]
    obtain ⟨F, y, hy, -, e⟩ := exists_sum_eq (η := ad h) (x := Φ.nf s) (hhD ▸ trivial)
    rw [e] at hs ⊢
    rw [map_sum]
    refine sum_mem fun c hc => AddSubgroup.subset_closure ⟨c, ?_⟩
    have h1 := mem_of_sum_mem (η := ad h) (fun _ _ => mem_of_zsmul_mem (Φ := Φ) (M := D)
      fun r Q hQ => Φ.coeff_mul_mem_orderLT hQ r) (fun Q hQ => Φ.ad_mem_orderLT hh hQ) F y
      (fun c _ => hy c) hs c hc
    rw [Φ.bracket_symbol hh h1, hy, map_zsmul]

/-- A component of the characteristic variety on which the symbol of a vector field vanishes is
stable under the bracket with it. -/
theorem Filtration.IsGood.bracket_mem [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) {f : D}
    (hf : f ∈ Φ.orderLT 2) (hfp : Φ.symbol 1 f ∈ p) {s : MvPolynomial (Fin n) R} (hs : s ∈ p) :
    Φ.bracket f s ∈ p := by
  have h1 : (p.homogeneousCore (homogeneousSubmodule (Fin n) R)).toIdeal = p :=
    (p.toIdeal_homogeneousCore_le _).antisymm (hp.2 ⟨hp.1.1.homogeneousCore,
      G.isHomogeneous_annihilator.toIdeal_homogeneousCore_eq_self.symm.trans_le
        (Ideal.homogeneousCore_mono _ hp.1.2)⟩ (p.toIdeal_homogeneousCore_le _))
  have h2 (b : ℕ) : homogeneousComponent b s ∈ p := by
    have h3 := (p.homogeneousCore (homogeneousSubmodule (Fin n) R)).isHomogeneous b (h1.ge hs)
    exact h1.le (decomposition.decompose'_apply s b ▸ h3)
  rw [← sum_homogeneousComponent s, map_sum]
  refine sum_mem fun b _ => ?_
  have h3 := homogeneousComponent_isHomogeneous b s
  have h4 := hG.symbol_commutator_mem hp hf (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT h3)) hfp (by
    rw [Φ.symbol_nf h3]
    exact h2 b)
  rwa [Nat.add_sub_cancel_left, ← ad_apply, ← Φ.bracket_apply f h3] at h4

/-- **Short strings and components**: on a component of the characteristic variety on which the
symbol of the lowering operator vanishes, the classes of vectors with very short strings vanish. -/
theorem Filtration.IsGood.exists_forall_string_smul_eq_zero [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {e f h : D} (he : e ∈ Φ.orderLT 2) (hf : f ∈ Φ.orderLT 2)
    (hh : h ∈ Φ.orderLT 2) (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : ℤ) • e)
    (hhf : h * f - f * h = (-2 : ℤ) • f) (heD : ∀ Q, ∃ k : ℕ, (ad e ^ k) Q = 0)
    (hfD : ∀ Q, ∃ k : ℕ, (ad f ^ k) Q = 0)
    (hhD : AddSubgroup.closure {Q | ∃ c : ℤ, ad h Q = c • Q} = ⊤)
    (heG : ∀ j, ∀ m ∈ G.level j, e • m ∈ G.level j) (hhG : ∀ j, ∀ m ∈ G.level j, h • m ∈ G.level j)
    (heM : ∀ m : M, ∃ k : ℕ, e ^ k • m = 0)
    (hhM : AddSubgroup.closure {m : M | ∃ c : ℤ, h • m = c • m} = ⊤)
    {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes)
    (hfp : Φ.symbol 1 f ∈ p) :
    ∃ r : ℕ, ∀ (j : ℕ) (x : G.level (j + 1)) (c : ℤ), h • (x : M) = c • (x : M) →
      (∀ k : ℕ, -r < c + k → e ^ k • (x : M) = 0) → ∃ s ∉ p, s • G.cls j x = 0 := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have hnil {P : D} (hP : P ∈ Φ.orderLT 2) (hPD : ∀ Q, ∃ k : ℕ, (ad P ^ k) Q = 0)
      (s : MvPolynomial (Fin n) R) : ∃ k : ℕ, (Φ.bracket P ^ k) s = 0 := by
    induction s using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
    | zero => exact ⟨0, rfl⟩
    | add s t hs ht => exact exists_pow_add_eq_zero hs ht
    | @homogeneous a s =>
      have hs := (mem_homogeneousSubmodule _ _).1 s.2
      obtain ⟨k, hk⟩ := hPD (Φ.nf s)
      refine ⟨k, ?_⟩
      rw [← Φ.symbol_nf hs,
        Φ.pow_bracket_symbol hP (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs)), hk, map_zero]
  obtain ⟨r, hr⟩ := RootStrings.exists_forall_string_smul_eq_zero (Φ.isOver_bracket he)
    (Φ.isOver_bracket hh) (G.isOver_action heG he) (G.isOver_action hhG hh) (φ := Φ.bracket f)
    (by rw [Φ.bracket_commutator he hf, hef])
    (by rw [Φ.bracket_commutator hh he, hhe, map_zsmul])
    (by rw [Φ.bracket_commutator hh hf, hhf, map_zsmul])
    (G.end_ext fun j x => by
      rw [commutator_apply]
      show _ = (2 : ℤ) • G.action e heG _
      rw [G.action_cls, G.action_cls, G.action_cls, G.action_cls, ← map_sub, ← map_zsmul]
      refine G.cls_congr rfl ?_
      show h • e • (x : M) - e • h • (x : M) = (2 : ℤ) • e • (x : M)
      rw [← mul_smul, ← mul_smul, ← sub_smul, hhe, smul_assoc])
    (hnil he heD) (hnil hf hfD) (fun y => by
      induction y using G.gr_induction with
      | zero => exact ⟨0, rfl⟩
      | add y z hy hz => exact exists_pow_add_eq_zero hy hz
      | cls j x =>
        obtain ⟨k, hk⟩ := heM x
        obtain ⟨_, hk'⟩ := G.pow_action_cls heG k j x
        exact ⟨k, hk'.trans ((G.cls_eq_zero_iff _).2 (by
          show e ^ k • (x : M) ∈ _
          rw [hk]
          exact zero_mem _))⟩)
    (Φ.closure_bracket_eq_top hh hhD) (eq_top_iff.2 fun y _ => by
      induction y using G.gr_induction with
      | zero => exact zero_mem _
      | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
      | cls j x =>
        obtain ⟨x, hx⟩ := x
        obtain ⟨F, y, hy, -, rfl⟩ := exists_sum_eq (η := Module.toAddMonoidEnd D M h) (x := x)
          (hhM ▸ trivial)
        have h1 := mem_of_sum_mem (η := Module.toAddMonoidEnd D M h) (p := G.level (j + 1))
          (fun _ _ => mem_of_zsmul_mem (Φ := Φ) fun r m hm => by
            simpa using G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT r) hm) (hhG (j + 1)) F y
          (fun c _ => hy c) hx
        have h2 : (⟨∑ c ∈ F, y c, hx⟩ : G.level (j + 1)) = ∑ c : F, ⟨y c, h1 c c.2⟩ :=
          Subtype.ext (by simpa using (Finset.sum_attach F y).symm)
        rw [h2, map_sum]
        refine sum_mem fun c _ => AddSubgroup.subset_closure ⟨c, ?_⟩
        rw [G.action_cls, ← map_zsmul]
        exact G.cls_congr rfl (hy c)) hp (fun s => hG.bracket_mem hp hf hfp)
  refine ⟨r, fun j x c hc hk => hr _ c ?_ fun k hrk => ?_⟩
  · rw [G.action_cls, ← map_zsmul]
    exact G.cls_congr rfl hc
  · obtain ⟨_, hk'⟩ := G.pow_action_cls heG k j x
    exact hk'.trans ((G.cls_eq_zero_iff _).2 (by
      show _ • (x : M) ∈ _
      rw [hk k hrk]
      exact zero_mem _))

end DifferentialFrame
