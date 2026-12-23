import Canon.AltlandZirnbauer.MomentumPhases
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Direct sums of gapped Hamiltonians

* `AltlandZirnbauer.MomentumPair.isDirectSum_iff_exists_linearIsometry`: a direct sum of two pairs
  splits orthogonally into copies of them.
-/

noncomputable section

open WithLp

namespace AltlandZirnbauer.MomentumPair

section

variable {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup A]
  [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- An isometry with an orthogonal sum is a pair of isometric embeddings onto orthogonal
complements. -/
theorem exists_linearIsometryEquiv_iff [FiniteDimensional ℂ E] {p : (A → E) → (B → E) → Prop} :
    (∃ e : E ≃ₗᵢ[ℂ] WithLp 2 (A × B),
      p (fun a => e.symm (toLp 2 (a, 0))) fun b => e.symm (toLp 2 (0, b))) ↔
    ∃ (i : A →ₗᵢ[ℂ] E) (j : B →ₗᵢ[ℂ] E), i.range = j.rangeᗮ ∧ p i j := by
  constructor
  · rintro ⟨e, he⟩
    let i : A →ₗᵢ[ℂ] E :=
      { toFun := fun a => e.symm (toLp 2 (a, 0))
        map_add' := fun a b => by rw [← map_add, ← toLp_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun c a => by simp [← map_smul, ← toLp_smul]
        norm_map' := fun a => by simp }
    let j : B →ₗᵢ[ℂ] E :=
      { toFun := fun b => e.symm (toLp 2 (0, b))
        map_add' := fun a b => by rw [← map_add, ← toLp_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun c a => by simp [← map_smul, ← toLp_smul]
        norm_map' := fun a => by simp }
    have key : ∀ b v, inner ℂ (j b) v = inner ℂ b (e v).snd := fun b v => by
      have h := e.inner_map_map (j b) v
      rw [← h, show e (j b) = toLp 2 (0, b) from e.apply_symm_apply _, prod_inner_apply]
      simp
    refine ⟨i, j, Submodule.ext fun v => ⟨?_, fun hv => ?_⟩, he⟩
    · rintro ⟨a, rfl⟩
      rintro _ ⟨b, rfl⟩
      refine (key b _).trans ?_
      rw [show e (i.toLinearMap a) = toLp 2 (a, 0) from e.apply_symm_apply _]
      exact inner_zero_right b
    · have h0 : (e v).snd = 0 := inner_self_eq_zero.1 ((key _ v).symm.trans (hv _ ⟨_, rfl⟩))
      exact ⟨(e v).fst, e.symm_apply_eq.2 (ofLp_injective 2 (Prod.ext rfl h0.symm))⟩
  · rintro ⟨i, j, hij, hp⟩
    have h0 : ∀ a b, inner ℂ (i a) (j b) = 0 := fun a b =>
      Submodule.inner_left_of_mem_orthogonal (K := j.range) ⟨b, rfl⟩ (hij ▸ ⟨a, rfl⟩)
    let g : WithLp 2 (A × B) →ₗᵢ[ℂ] E :=
      { toFun := fun w => i w.fst + j w.snd
        map_add' := fun v w => by simp only [WithLp.add_fst, WithLp.add_snd, map_add]; abel
        map_smul' := fun c w => by simp
        norm_map' := fun w => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [prod_norm_sq_eq_of_L2, sq, ← i.norm_map w.fst, ← j.norm_map w.snd, sq, sq]
          exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (h0 _ _) }
    have hg : Function.Surjective g := fun v => by
      obtain ⟨_, ⟨b, rfl⟩, z, hz, rfl⟩ := j.range.exists_add_mem_mem_orthogonal v
      obtain ⟨a, rfl⟩ := hij ▸ hz
      exact ⟨toLp 2 (a, b), add_comm _ _⟩
    refine ⟨(LinearIsometryEquiv.ofSurjective g hg).symm, ?_⟩
    convert hp using 1
    · exact funext fun a => (congrArg (i a + ·) (map_zero j)).trans (add_zero _)
    · exact funext fun b => (congrArg (· + j b) (map_zero i)).trans (zero_add _)

/-- A map of an orthogonal sum is the sum of two maps exactly when it restricts to them. -/
theorem forall_apply_eq_toLp_iff (e : E ≃ₗᵢ[ℂ] WithLp 2 (A × B)) {F : E → E}
    (hF : ∀ v w, F (v + w) = F v + F w) {G : A → A} (hG : G 0 = 0) {K : B → B} (hK : K 0 = 0) :
    (∀ v, e (F v) = toLp 2 (G (e v).fst, K (e v).snd)) ↔
      (∀ a, F (e.symm (toLp 2 (a, 0))) = e.symm (toLp 2 (G a, 0))) ∧
        ∀ b, F (e.symm (toLp 2 (0, b))) = e.symm (toLp 2 (0, K b)) := by
  refine ⟨fun h => ⟨fun a => e.eq_symm_apply.2 ?_, fun b => e.eq_symm_apply.2 ?_⟩,
    fun ⟨ha, hb⟩ v => ?_⟩
  · rw [h, e.apply_symm_apply]
    exact congrArg (fun z => toLp 2 (G a, z)) hK
  · rw [h, e.apply_symm_apply]
    exact congrArg (fun z => toLp 2 (z, K b)) hG
  · have hv : v = e.symm (toLp 2 ((e v).fst, 0)) + e.symm (toLp 2 (0, (e v).snd)) := by
      rw [← map_add, ← toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      exact (e.symm_apply_apply v).symm
    conv_lhs => rw [hv, hF, ha, hb, ← map_add, e.apply_symm_apply, ← toLp_add, Prod.mk_add_mk,
      add_zero, zero_add]

end

/-- **A direct sum of two pairs splits orthogonally into copies of them**: their spaces embed
isometrically as orthogonal complements, and every symmetry and both operators restrict to those of
the two pairs. -/
theorem isDirectSum_iff_exists_linearIsometry {L : CartanLabel} {d : ℕ} (P Q R : MomentumPair L d) :
    P.IsDirectSum Q R ↔ ∃ (i : Q.space.carrier →ₗᵢ[ℂ] P.space.carrier)
      (j : R.space.carrier →ₗᵢ[ℂ] P.space.carrier), i.range = j.rangeᗮ ∧
      (∀ ε h, (∀ a, P.space.timeReversalOp ε h (i a) = i (Q.space.timeReversalOp ε h a)) ∧
        ∀ b, P.space.timeReversalOp ε h (j b) = j (R.space.timeReversalOp ε h b)) ∧
      (∀ ε h, (∀ a, P.space.particleHoleOp ε h (i a) = i (Q.space.particleHoleOp ε h a)) ∧
        ∀ b, P.space.particleHoleOp ε h (j b) = j (R.space.particleHoleOp ε h b)) ∧
      (∀ h, (∀ a, P.space.chiralOp h (i a) = i (Q.space.chiralOp h a)) ∧
        ∀ b, P.space.chiralOp h (j b) = j (R.space.chiralOp h b)) ∧
      (∀ k, (∀ a, P.hamiltonian k (i a) = i (Q.hamiltonian k a)) ∧
        ∀ b, P.hamiltonian k (j b) = j (R.hamiltonian k b)) ∧
      (∀ a, P.atInfinity (i a) = i (Q.atInfinity a)) ∧
        ∀ b, P.atInfinity (j b) = j (R.atInfinity b) := by
  have := P.space.finiteDimensional
  refine Iff.trans (exists_congr fun e => ?_) (exists_linearIsometryEquiv_iff
    (p := fun (i : Q.space.carrier → P.space.carrier) (j : R.space.carrier → P.space.carrier) =>
      (∀ ε h, (∀ a, P.space.timeReversalOp ε h (i a) = i (Q.space.timeReversalOp ε h a)) ∧
        ∀ b, P.space.timeReversalOp ε h (j b) = j (R.space.timeReversalOp ε h b)) ∧
      (∀ ε h, (∀ a, P.space.particleHoleOp ε h (i a) = i (Q.space.particleHoleOp ε h a)) ∧
        ∀ b, P.space.particleHoleOp ε h (j b) = j (R.space.particleHoleOp ε h b)) ∧
      (∀ h, (∀ a, P.space.chiralOp h (i a) = i (Q.space.chiralOp h a)) ∧
        ∀ b, P.space.chiralOp h (j b) = j (R.space.chiralOp h b)) ∧
      (∀ k, (∀ a, P.hamiltonian k (i a) = i (Q.hamiltonian k a)) ∧
        ∀ b, P.hamiltonian k (j b) = j (R.hamiltonian k b)) ∧
      (∀ a, P.atInfinity (i a) = i (Q.atInfinity a)) ∧
        ∀ b, P.atInfinity (j b) = j (R.atInfinity b)))
  refine and_congr (forall₂_congr fun _ _ => ?_) (and_congr (forall₂_congr fun _ _ => ?_)
    (and_congr (forall_congr' fun _ => ?_) (and_congr (forall_congr' fun _ => ?_) ?_))) <;>
    exact forall_apply_eq_toLp_iff e (map_add _) (map_zero _) (map_zero _)

end AltlandZirnbauer.MomentumPair
