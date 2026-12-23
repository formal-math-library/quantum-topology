/-
The grading of the representations of a finite group by the characters of its centre.
-/
import Canon.Lemmas.Checks.RepNilpotent.CentralKernel

/-!
# The grading by the characters of the centre

Let `k` be an algebraically closed field and `G` a finite group whose order is not zero in `k`. The
centre of `G` acts on an irreducible representation by a character. So the category of
finite-dimensional representations of `G` is graded by the characters of the centre, faithfully, and
the representations of degree `1` are those on which the centre acts as the identity.

* `Checks.RepNilpotent.centralGrading`, `Checks.RepNilpotent.centralGrading_isFaithful`
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Limits

namespace Checks.RepNilpotent

universe u

variable {k G : Type u} [Field k] [Group G]

/-- The representations on which the centre acts by a given character. -/
def centralComponent (χ : Subgroup.center G →* kˣ) : ObjectProperty (FDRep k G) :=
  fun V => ∀ z : Subgroup.center G, V.ρ z = (χ z : k) • 1

/-- The tensor product of representations with central characters `χ` and `ψ` has the central
character `χ ψ`. -/
theorem centralComponent_tensor {χ ψ : Subgroup.center G →* kˣ} {V W : FDRep k G}
    (hV : centralComponent χ V) (hW : centralComponent ψ W) :
    centralComponent (χ * ψ) (V ⊗ W) := by
  intro z
  change TensorProduct.map (V.ρ z) (W.ρ z) = _
  rw [hV, hW, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
    TensorProduct.map_one]
  rfl

/-- A vector on which the centre acts by two different characters is zero. -/
theorem eq_zero_of_ne {χ ψ : Subgroup.center G →* kˣ} (h : χ ≠ ψ) {V : Type*} [AddCommGroup V]
    [Module k V] {v : V} (hv : ∀ z, (χ z : k) • v = (ψ z : k) • v) : v = 0 := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 h
  have h₁ : ((χ z : k) - ψ z) • v = 0 := by rw [sub_smul, hv, sub_self]
  exact (smul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 fun h => hz (Units.ext h))

/-- A direct sum of representations with one central character has this character. -/
theorem centralComponent_biproduct {χ : Subgroup.center G →* kˣ} {n : ℕ} {Y : Fin n → FDRep k G}
    (b : Bicone Y) (hb : b.IsBilimit) (hY : ∀ i, centralComponent χ (Y i)) :
    centralComponent χ b.pt := by
  intro z
  refine LinearMap.ext fun v => ?_
  have key : ∀ v : b.pt, ∑ i, fdRepLin (b.ι i) (fdRepLin (b.π i) v) = v := fun v => by
    have := congrArg (fun f => fdRepLin f v) (IsBilimit.total hb)
    rw [fdRepLin_sum, LinearMap.sum_apply] at this
    exact this
  conv_lhs => rw [← key v, map_sum]
  conv_rhs => rw [← key v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fdRepLin_ρ, hY i z]
  exact map_smul (fdRepLin (b.ι i)) _ _

variable [IsAlgClosed k]

/-- The centre acts on an irreducible representation by a character. -/
theorem exists_centralComponent (S : FDRep k G) [Simple S] : ∃ χ, centralComponent χ S := by
  have h : ∀ z : Subgroup.center G, ∃ c : k, S.ρ z = c • 1 := by
    intro z
    let f : S ⟶ S := ⟨Action.ρ S z, fun g => by
      rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 z.2 g]⟩
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, (congrArg fdRepLin hc).symm⟩
  choose c hc using h
  obtain ⟨v, hv⟩ : ∃ v : S, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 (fdRep_finrank_pos S (Simple.not_isZero S))
  have hinj : ∀ a b : k, a • (1 : S →ₗ[k] S) = b • 1 → a = b := fun a b hab =>
    smul_left_injective k hv (congrArg (fun l : S →ₗ[k] S => l v) hab)
  refine ⟨MonoidHom.toHomUnits
    { toFun := c
      map_one' := hinj _ _ (by rw [← hc, Subgroup.coe_one, map_one, one_smul])
      map_mul' := fun a b => hinj _ _ (by
        rw [← hc, Subgroup.coe_mul, map_mul, hc, hc, smul_mul_smul_comm, one_mul]) }, hc⟩

variable (k G) [Finite G] [NeZero (Nat.card G : k)]

/-- The grading of the representations of a finite group by the characters of its centre. -/
noncomputable def centralGrading : Grading (Subgroup.center G →* kˣ) (FDRep k G) :=
  Grading.ofTensorAdditive centralComponent centralComponent_tensor
    (fun h X Y hX hY f => fdRepLin_injective (LinearMap.ext fun v =>
      eq_zero_of_ne h fun z => by
        have hf := fdRepLin_ρ f (z : G) v
        rw [hX z, hY z] at hf
        exact (map_smul (fdRepLin f) _ _).symm.trans hf))
    (fun V => by
      obtain ⟨n, S, b, hS, hb, e⟩ := (fdRep_isSemisimpleObject V).exists_bicone
      choose χ hχ using fun i =>
        have := hS i
        exists_centralComponent (S i)
      exact ⟨n, χ, S, b, hχ, hb, e⟩)
    fun _ _ _ => centralComponent_biproduct

/-- The representations of degree `1` are those on which the centre acts as the identity. -/
theorem centralGrading_component_one_iff (V : FDRep k G) :
    (centralGrading k G).component 1 V ↔ ∀ z ∈ Subgroup.center G, V.ρ z = 1 := by
  change (∀ z : Subgroup.center G, V.ρ z = (1 : k) • 1) ↔ _
  simp_rw [one_smul]
  exact Subtype.forall

/-- Every character of the centre occurs in some representation. -/
theorem centralGrading_isFaithful : (centralGrading k G).IsFaithful := by
  classical
  intro χ
  by_contra! hχ
  let f : functionRep k G := fun g : G =>
    if h : g ∈ Subgroup.center G then (χ ⟨g, h⟩ : k) else 0
  have hf : ∀ z : Subgroup.center G, (functionRep k G).ρ z f = (χ z : k) • f := by
    refine fun z => funext fun g : G => ?_
    change (if h : g * z ∈ Subgroup.center G then (χ ⟨g * z, h⟩ : k) else 0) =
      (χ z : k) * if h : g ∈ Subgroup.center G then (χ ⟨g, h⟩ : k) else 0
    by_cases hg : g ∈ Subgroup.center G
    · rw [dif_pos hg, dif_pos (mul_mem hg z.2), mul_comm, ← Units.val_mul, ← map_mul]
      rfl
    · rw [dif_neg hg, dif_neg fun h => hg ((Subgroup.mul_mem_cancel_right _ z.2).1 h), mul_zero]
  obtain ⟨n, ψ, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := (centralGrading k G).exists_decomposition (functionRep k G)
  have key : ∑ i, fdRepLin (b.ι i ≫ e.inv) (fdRepLin (e.hom ≫ b.π i) f) = f := by
    have := congrArg (fun t => fdRepLin t f) (Grading.sum_bicone_idem hb e)
    rw [fdRepLin_sum, LinearMap.sum_apply] at this
    exact this
  have h0 : ∀ i, fdRepLin (e.hom ≫ b.π i) f = 0 := by
    intro i
    by_cases hi : χ = ψ i
    · rw [(hχ (Y i) (hi ▸ hY i)).eq_of_tgt (e.hom ≫ b.π i) 0]
      rfl
    · refine eq_zero_of_ne hi fun z => ?_
      have h := fdRepLin_ρ (e.hom ≫ b.π i) (z : G) f
      rw [hf z, hY i z] at h
      exact (map_smul (fdRepLin (e.hom ≫ b.π i)) _ _).symm.trans h
  rw [Finset.sum_eq_zero fun i _ => by rw [h0 i, map_zero]] at key
  have h₁ : f 1 = 1 := by
    change (if h : (1 : G) ∈ Subgroup.center G then (χ ⟨1, h⟩ : k) else 0) = 1
    rw [dif_pos (one_mem _)]
    exact congrArg Units.val (map_one χ)
  rw [← key] at h₁
  exact zero_ne_one h₁

end Checks.RepNilpotent
