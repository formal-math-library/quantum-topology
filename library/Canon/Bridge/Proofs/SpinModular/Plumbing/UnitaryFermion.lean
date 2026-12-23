import Canon.Bridge.Proofs.SpinModular.Plumbing.SignRow
import Canon.Lemmas.ChernSimons.UnitaryCategory.KirbySum

/-!
# The fermion of `U(N)` at even level

A modular category whose simple classes are the colours of `U(N)` at even level `k`, with their
twists and S-matrix, has a fermion: the colour `1^N ⊗ k`.  Its double braiding with a colour of
degree `t` is `(-1)^t`.

## Main results

* `Canon.SpinModular.exists_unitary_fermion`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Canon.SpinModular

open ChernSimons FurtherTheory.UnitaryPlumbing

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] {N k : ℕ}

/-- **The fermion of `U(N)`.** -/
theorem exists_unitary_fermion (hN : 0 < N) (hk : Even k) (hu : IsUnit (sMatrix ℂ C))
    {e : SimpleClass C ≃ ↥(⋃ t, unitaryColours N k t)}
    (hdim : ∀ s, qdim ℂ s.rep = unitaryDimension N k (e s))
    (htwist : ∀ s, twistScalar ℂ s.rep = unitaryTwist N k (e s))
    (hS : ∀ s t, conj (sMatrix ℂ C s t) =
      unitarySMatrix N k (e s) (e t) / unitarySMatrix N k (weylVector N) (weylVector N))
    {ε : SimpleClass C → ℤˣ}
    (hε : ∀ s t, (e s : Fin N → ℝ) ∈ unitaryColours N k t → ε s = (-1) ^ t) :
    ∃ f : SimpleClass C, Nonempty (f.rep ⊗ f.rep ≅ 𝟙_ C) ∧ twistScalar ℂ f.rep = -1 ∧
      ∀ s, (β_ f.rep s.rep).hom ≫ (β_ s.rep f.rep).hom =
        ((ε s : ℤ) : ℂ) • 𝟙 (f.rep ⊗ s.rep) := by
  have hS0 : unitarySMatrix N k (weylVector N) (weylVector N) ≠ 0 := vacuum_ne_zero (by omega)
  let f : SimpleClass C :=
    e.symm ⟨fermion N k, Set.mem_iUnion.2 ⟨0, fermion_mem_unitaryColours_zero hN hk⟩⟩
  have hef : (e f : Fin N → ℝ) = fermion N k := congrArg Subtype.val (e.apply_symm_apply _)
  have hf : qdim ℂ f.rep = 1 := by
    rw [hdim, hef, unitaryDimension, unitarySMatrix_symm,
      unitarySMatrix_fermion hN (s := 0) fun i => ⟨0, by simp⟩, mul_zero, zpow_zero, one_mul,
      div_self hS0]
  have hrow : ∀ s, sMatrix ℂ C f s = ((ε s : ℤ) : ℂ) * qdim ℂ s.rep := fun s => by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (e s).2
    have h := hS f s
    have hodd : (-1 : ℂ) ^ (((k : ℤ) + 1) * t) = (-1) ^ t := by
      rw [add_mul, one_mul, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
        (((Int.even_coe_nat k).2 hk).mul_right t).neg_one_zpow, one_mul]
    rw [hef, unitarySMatrix_fermion hN ht.2.2.1, hodd, mul_div_assoc] at h
    rw [← Complex.conj_conj (sMatrix ℂ C f s), h, map_mul, hdim, hε s t ht]
    refine congrArg₂ (· * ·) ?_ (conj_unitaryDimension _ _ _)
    rcases Int.even_or_odd' t with ⟨z, rfl | rfl⟩ <;> simp [zpow_add₀, zpow_add, zpow_mul]
  refine ⟨f, nonempty_tensor_self_iso_of_sMatrix_eq_sign hu hf hrow, ?_,
    braiding_comp_braiding_of_sMatrix_eq_sign hu hf hrow⟩
  rw [htwist, hef, unitaryTwist_fermion hN, hk.add_one.neg_one_pow]

end Canon.SpinModular

end
