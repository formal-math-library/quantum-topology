import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamModule
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The derivations of a frame as regular sequences

Some of the derivations of a differential frame act on the operators from the right, and on an
induced module from the left, by shifting exponents of monomials, so they form regular sequences.
Hence `Ext^q(D / ∑ D ∂ᵢ, M)` vanishes for `q ≠ d` for an induced module `M`, and
`Ext^d = M / ∑ ∂ᵢ M`: on a product these are the relative derivations and `D / ∑ D ∂ᵢ` is the
transfer module of the projection.

## Main results

* `RightQuotient.isRightRegular_op`, `RightQuotient.isLeftRegular_op`.
-/

noncomputable section

universe u

open CategoryTheory

namespace ClassicalLanglands.SixOperations.RightQuotient

section Shift

variable {n d : ℕ} {e : Fin d → Fin n} {N P : Type*} [AddCommGroup N] [AddCommGroup P]

/-- The exponents involving one of the first `j` chosen directions. -/
def touched (e : Fin d → Fin n) (j : ℕ) : Set (Fin n →₀ ℕ) :=
  {α | ∃ l : Fin d, l.1 < j ∧ α (e l) ≠ 0}

variable (b : ((Fin n →₀ ℕ) →₀ N) ≃+ P) (f : Fin d → P →+ P)
  (hf : ∀ l α m, f l (b (Finsupp.single α m)) = b (Finsupp.single (α + Finsupp.single (e l) 1) m))

include hf in
theorem apply_shift (l : Fin d) (x : (Fin n →₀ ℕ) →₀ N) :
    f l (b x) = b (Finsupp.mapDomain (· + Finsupp.single (e l) 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapDomain_add, map_add]
  | single α m => rw [Finsupp.mapDomain_single, hf]

include hf in
/-- The images of the first shifts are the sums supported on the exponents they touch. -/
theorem iSup_range_shift (j : ℕ) :
    (⨆ l : {l : Fin d // l.1 < j}, (f l).range) =
      (Finsupp.supported N ℤ (touched e j)).toAddSubgroup.map (b : _ →+ P) := by
  classical
  refine le_antisymm (iSup_le fun l => ?_) ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨x, rfl⟩ := b.surjective p
    refine ⟨_, ?_, (apply_shift b f hf l x).symm⟩
    intro α hα
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hα)
    exact ⟨l, l.2, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← Finsupp.sum_single x, map_finsuppSum]
    refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun α hα => ?_
    obtain ⟨l, hl, hne⟩ := hx (Finsupp.mem_support_iff.2 hα)
    refine AddSubgroup.mem_iSup_of_mem ⟨l, hl⟩
      ⟨b (Finsupp.single (α - Finsupp.single (e l) 1) (x α)), ?_⟩
    rw [hf, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))]
    rfl

include hf in
/-- Shifts in distinct directions form a regular sequence. -/
theorem regular_shift (he : Function.Injective e) (i : Fin d) (p : P)
    (hp : f i p ∈ ⨆ l : {l : Fin d // l.1 < i.1}, (f l).range) :
    p ∈ ⨆ l : {l : Fin d // l.1 < i.1}, (f l).range := by
  classical
  rw [iSup_range_shift b f hf] at hp ⊢
  obtain ⟨x, rfl⟩ := b.surjective p
  obtain ⟨y, hy, hxy⟩ := hp
  rw [apply_shift b f hf] at hxy
  rw [show y = _ from b.injective hxy] at hy
  refine ⟨x, fun α hα => ?_, rfl⟩
  have hα' : α + Finsupp.single (e i) 1 ∈
      (Finsupp.mapDomain (· + Finsupp.single (e i) 1) x).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (add_left_injective _)]
    exact Finsupp.mem_support_iff.1 hα
  obtain ⟨l, hl, hne⟩ := hy hα'
  have hli : e l ≠ e i := fun h => absurd (congrArg Fin.val (he h)) hl.ne
  exact ⟨l, hl, by simpa [Finsupp.single_eq_of_ne hli] using hne⟩

end Shift

variable {R D : Type u} [CommRing R] [Ring D] {n d : ℕ} (Φ : DifferentialFrame R D n)
  (e : Fin d → Fin n)

/-- The chosen derivations of the frame. -/
abbrev ops : Fin d → D := fun l => Φ.op (e l)

theorem commute_ops (l l' : Fin d) : Commute (ops Φ e l) (ops Φ e l') :=
  Φ.op_commute _ _

/-- The left ideal of the chosen derivations is spanned by their right multiples. -/
theorem leftIdeal_toAddSubgroup (j : ℕ) : (leftIdeal (ops Φ e) j).toAddSubgroup =
    ⨆ l : {l : Fin d // l.1 < j}, (AddMonoidHom.mulRight (ops Φ e l)).range := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun l => ?_)
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact AddSubgroup.mem_iSup_of_mem ⟨l, hl⟩ ⟨1, one_mul _⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx =>
      refine (iSup_le fun l => ?_ : _ ≤ (⨆ l : {l : Fin d // l.1 < j},
        (AddMonoidHom.mulRight (ops Φ e l)).range).comap (AddMonoidHom.mulLeft c)) hx
      rintro _ ⟨y, rfl⟩
      exact AddSubgroup.mem_iSup_of_mem l ⟨c * y, mul_assoc _ _ _⟩
  · rintro _ ⟨y, rfl⟩
    exact Submodule.smul_mem _ y (Submodule.subset_span ⟨l, l.2, rfl⟩)

/-- The chosen derivations form a regular sequence on the right of the operators. -/
theorem isRightRegular_op (he : Function.Injective e) : IsRightRegular (ops Φ e) := by
  intro i x hx
  rw [← Submodule.mem_toAddSubgroup, leftIdeal_toAddSubgroup] at hx ⊢
  refine regular_shift ((MvPolynomial.basisMonomials (Fin n) R).repr.symm.toAddEquiv.trans Φ.nf)
    (fun l => AddMonoidHom.mulRight (ops Φ e l)) (fun l α m => ?_) he i x hx
  have h : ∀ β : Fin n →₀ ℕ, (MvPolynomial.basisMonomials (Fin n) R).repr.symm
      (Finsupp.single β m) = MvPolynomial.monomial β m := fun β => by
    rw [Module.Basis.repr_symm_single, MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  change Φ.nf ((MvPolynomial.basisMonomials (Fin n) R).repr.symm (Finsupp.single α m)) *
    ops Φ e l = Φ.nf ((MvPolynomial.basisMonomials (Fin n) R).repr.symm
      (Finsupp.single (α + Finsupp.single (e l) 1) m))
  rw [h, h]
  rw [DifferentialFrame.nf_monomial, DifferentialFrame.nf_monomial,
    DifferentialFrame.opMonomial_add, DifferentialFrame.opMonomial_single]
  exact mul_assoc _ _ _

/-- The chosen derivations form a regular sequence on the left of an induced module. -/
theorem isLeftRegular_op (he : Function.Injective e) (N : Type u) [AddCommGroup N] [Module R N] :
    IsLeftRegular (ops Φ e) (ModuleCat.of D (Φ.Induced N)) := by
  intro i x hx
  refine regular_shift (AddEquiv.ofBijective _ (Φ.bijective_tmul_opMonomial N))
    (fun l => DistribSMul.toAddMonoidHom (Φ.Induced N) (ops Φ e l)) (fun l α m => ?_) he i x hx
  simp only [AddEquiv.ofBijective_apply, Finsupp.liftAddHom_apply_single]
  rw [add_comm α, DifferentialFrame.opMonomial_add, DifferentialFrame.opMonomial_single]
  rfl

/-- A module isomorphic to one on which the elements are regular has this property. -/
theorem IsLeftRegular.of_iso {a : Fin d → D} {M M' : ModuleCat.{u} D} (φ : M ≅ M')
    (h : IsLeftRegular a M) : IsLeftRegular a M' := fun i m hm => by
  have key : φ.inv.hom (a i • m) ∈ imageSpan a M i := imageSpan_map a φ.inv i hm
  rw [map_smul] at key
  have := imageSpan_map a φ.hom i (h i _ key)
  simpa using this

end ClassicalLanglands.SixOperations.RightQuotient

end
