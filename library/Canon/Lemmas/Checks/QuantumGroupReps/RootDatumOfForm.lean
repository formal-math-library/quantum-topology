/-
The root datum that a form gives to the weight representations of an h-adic quantum group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.ReductiveForm
import Canon.Lemmas.QuantumGroup.HadicDatumChange
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration

/-!
# The root datum of an admitted form

The weight representations of an h-adic quantum group are defined for any group `Λ` of linear
forms, any form `B` and any simple roots `α` with a symmetrized Cartan matrix.  If `Λ` is finitely
generated and the form takes the values `α_i · α_j = d_i a_ij` of a normalised Cartan matrix of
finite type on the simple roots, then they have the root datum of a reductive group: its weights
are those in `Λ` that are integral for the coroots of `B`.

* `Checks.QuantumGroupReps.integralWeights`: the weights.
* `Checks.QuantumGroupReps.exists_hasRootDatum`: the root datum.
* `Checks.QuantumGroupReps.hasRootDatum_weightForm`: the forms on the torus of a reductive group
  have its root datum.
-/

open QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The linear forms in `Λ` with integer values on the simple coroots of the form `B`. -/
def integralWeights (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) :
    AddSubgroup (Module.Dual ℂ 𝔥) where
  carrier := {l | l ∈ Λ ∧ ∀ i, ∃ z : ℤ, corootForm B α i l = z}
  zero_mem' := ⟨zero_mem _, fun i => ⟨0, by simp⟩⟩
  add_mem' {l m} hl hm := ⟨add_mem hl.1 hm.1, fun i => by
    obtain ⟨a, ha⟩ := hl.2 i
    obtain ⟨b, hb⟩ := hm.2 i
    exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩⟩
  neg_mem' {l} hl := ⟨neg_mem hl.1, fun i => by
    obtain ⟨a, ha⟩ := hl.2 i
    exact ⟨-a, by rw [map_neg, ha, Int.cast_neg]⟩⟩

/-- **Every admitted form has the root datum of a reductive group**: the weights are those of `Λ`
that are integral for the coroots of the form. -/
theorem exists_hasRootDatum (hΛ : Λ.FG) {D : CartanDatum ι} (hD : D.IsFiniteType)
    (hn : D.IsNormalized) (hB : ∀ i j, B (α i) (α j) = D.pairing i j) :
    ∃ (_ : Module.Free ℤ (integralWeights Λ B α)) (_ : Module.Finite ℤ (integralWeights Λ B α))
      (G : ReductiveDatum ι (integralWeights Λ B α)), G.cartan = D ∧
        HasRootDatum Λ B α (integralWeights Λ B α).subtype G.root fun i x => G.rootPairing i x := by
  have hfin : Module.Finite ℤ (integralWeights Λ B α) := by
    have : Module.Finite ℤ Λ :=
      Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg Λ).2 hΛ)
    have hle : integralWeights Λ B α ≤ Λ := fun l hl => hl.1
    exact Module.Finite.of_injective (AddSubgroup.inclusion hle).toIntLinearMap
      (AddSubgroup.inclusion_injective hle)
  have htf : Module.IsTorsionFree ℤ (integralWeights Λ B α) :=
    Function.Injective.moduleIsTorsionFree _ Subtype.val_injective fun _ _ => rfl
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (D.d_pos i).ne'
  have hself : ∀ i, B (α i) (α i) = 2 * D.d i := fun i => by
    rw [hB, CartanDatum.pairing, D.cartan_diag]
    push_cast
    ring
  have hform : ∀ i l, B (α i) l = D.d i * corootForm B α i l := fun i l => by
    rw [corootForm, LinearMap.smul_apply, smul_eq_mul, hself]
    field_simp [hd i]
  have hroot : ∀ i j, corootForm B α i (α j) = D.cartan i j := fun i j => by
    have h := (hform i (α j)).symm.trans (hB i j)
    rw [CartanDatum.pairing, Int.cast_mul, Int.cast_natCast] at h
    exact mul_left_cancel₀ (hd i) h
  choose c hc using fun (i : ι) (l : integralWeights Λ B α) => l.2.2 i
  let G : ReductiveDatum ι (integralWeights Λ B α) :=
    { cartan := D
      isFiniteType := hD
      isNormalized := hn
      root := fun i => ⟨α i, (Fact.out : ∀ i, α i ∈ Λ) i, fun j => ⟨D.cartan j i, hroot j i⟩⟩
      coroot := fun i => AddMonoidHom.mk' (c i) fun l m => by
        have h := hc i (l + m)
        rw [AddSubgroup.coe_add, map_add, hc, hc, ← Int.cast_add] at h
        exact (Int.cast_injective h).symm
      coroot_root := fun i j => Int.cast_injective ((hc i _).symm.trans (hroot i j)) }
  refine ⟨Module.free_of_finite_type_torsion_free', hfin, G, rfl, Subtype.val_injective,
    fun x => x.2.1, fun i => rfl, fun i x => ?_, fun M l hl => ?_⟩
  · refine (hform i x).trans ?_
    rw [hc]
    exact (Int.cast_mul _ _).symm
  · exact ⟨⟨l, M.mem_of_weightSpace_ne_bot l hl, fun i =>
      (exists_int_reflect M i hl).imp fun _ h => h.1⟩, rfl⟩

section Standard

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (G : ReductiveDatum ι X) (B' : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ))) [IsRootForm G B']

/-- The weight representations for the torus of a reductive group have its root datum. -/
theorem hasRootDatum_weightForm :
    HasRootDatum (weightForm (Λ := X)).range B' (simpleRoot G) weightForm G.root
      fun i x => G.rootPairing i x where
  injective := weightForm_injective
  mem x := ⟨x, rfl⟩
  apply_root _ := rfl
  form_root := IsRootForm.root_apply
  mem_range := mem_of_weightSpace_ne_bot

end Standard

end Checks.QuantumGroupReps
