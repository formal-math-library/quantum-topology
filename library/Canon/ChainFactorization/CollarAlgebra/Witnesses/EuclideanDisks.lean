import Canon.FactorizationHomology.Models.CubeEmbeddings
import Canon.Lemmas.ChainFactorization.FramedDisks
import Canon.Lemmas.FactorizationHomology.FramedEmbedding

/-!
# Which framed manifolds are unions of framed disks

A family of framed manifolds belongs to the framed disks exactly when onto each of its members there
is a framed embedding of a union of cubes.  Euclidean space is the image of one cube.

## Main results

* `RefinedNotions.vertex_mem_framedDisks_iff`.
* `RefinedNotions.exists_surjective_emb1_lin`.
-/

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology Topology
open scoped ContDiff unitInterval

noncomputable section

namespace RefinedNotions

variable {n : ℕ}

/-- An embedding with a smooth inverse onto a piece has an inverse. -/
theorem exists_inverse_of_surjective {P Q : Piece n} {e : Emb1 P Q} (he : e.HasSmoothInverse)
    (hs : Function.Surjective e.map) :
    ∃ e' : Emb1 Q P, e.comp e' = Emb1.id Q ∧ e'.comp e = Emb1.id P := by
  have h := Emb1.comp_lift he (Emb1.id Q) fun q _ => hs q
  refine ⟨_, h, e.comp_left_injective ?_⟩
  rw [← Emb1.comp_assoc, h, Emb1.id_comp, Emb1.comp_id]

/-- Families of pieces that are isomorphic member by member are isomorphic. -/
def isoOfMembers {m : ℕ} {P Q : Fin m → Piece n} (a : ∀ i, Emb1 (P i) (Q i))
    (b : ∀ i, Emb1 (Q i) (P i)) (hab : ∀ i, (a i).comp (b i) = Emb1.id _)
    (hba : ∀ i, (b i).comp (a i) = Emb1.id _) : FrFam.of.{1} P ≅ FrFam.of Q where
  hom := ⟨fun i => Sum.inr ⟨i, a i⟩, fun _ _ _ _ _ h h₁ h₂ => (h ((congrArg Sigma.fst
    (Sum.inr.inj h₁)).trans (congrArg Sigma.fst (Sum.inr.inj h₂)).symm)).elim⟩
  inv := ⟨fun i => Sum.inr ⟨i, b i⟩, fun _ _ _ _ _ h h₁ h₂ => (h ((congrArg Sigma.fst
    (Sum.inr.inj h₁)).trans (congrArg Sigma.fst (Sum.inr.inj h₂)).symm)).elim⟩
  hom_inv_id := Subtype.ext (funext fun i =>
    congrArg (fun e => (Sum.inr ⟨i, e⟩ : FrFam.Slot (P i) (FrFam.of.{1} P))) (hba i))
  inv_hom_id := Subtype.ext (funext fun i =>
    congrArg (fun e => (Sum.inr ⟨i, e⟩ : FrFam.Slot (Q i) (FrFam.of.{1} Q))) (hab i))

/-- A family of framed manifolds is one of unions of framed disks exactly when onto each member
there is a framed embedding of a union of cubes. -/
theorem vertex_mem_framedDisks_iff (X : FrFam.{1} n) :
    FrOp.vertex X ∈ (framedDisks n).obj (op ⦋0⦌) ↔
      ∀ i, ∃ (k : ℕ) (e : Emb1 (Sum.inl k) (X.piece i)), Function.Surjective e.map := by
  refine (vertex_mem_fullSubcomplex_iff _).trans ?_
  rw [Set.mem_ofPred_eq, FrOp.family_vertex]
  refine ⟨fun ⟨m, k, ⟨a⟩⟩ i => ?_, fun h => ?_⟩
  · obtain ⟨j, f, e, -, -, he⟩ :=
      FrFam.Slot.comp_eq_inr (congrFun (congrArg Subtype.val a.hom_inv_id) i)
    exact ⟨k j, e, fun q => ⟨f.map q, (DFunLike.congr_fun (congrArg Emb1.map he) q).symm⟩⟩
  · have key : ∀ i, ∃ (k : ℕ) (a : Emb1 (X.piece i) (Sum.inl k)) (b : Emb1 (Sum.inl k) (X.piece i)),
        a.comp b = Emb1.id _ ∧ b.comp a = Emb1.id _ := fun i => by
      obtain ⟨k, e, he⟩ := h i
      revert e
      rcases X.piece i with l | M
      · exact fun _ _ => ⟨l, Emb1.id _, Emb1.id _, Emb1.id_comp _, Emb1.id_comp _⟩
      · intro e he
        obtain ⟨e', h₁, h₂⟩ := exists_inverse_of_surjective e.hasSmoothInverse_cubes he
        exact ⟨k, e', e, h₂, h₁⟩
    choose k a b hab hba using key
    exact ⟨X.card, k, ⟨isoOfMembers a b hab hba⟩⟩

/-- One cube is embedded onto Euclidean space. -/
theorem exists_surjective_emb1_lin (n : ℕ) :
    ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.lin 1)),
      Function.Surjective e.map := by
  let s : ℝ → ℝ := fun t => t / √(1 - t ^ 2)
  have hpos : ∀ t : ℝ, abs t < 1 → 0 < 1 - t ^ 2 := fun t ht =>
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 ht)
  have hleft : ∀ t : ℝ, abs t < 1 → s t * invSqrt (s t) = t := fun t ht =>
    congrFun (congrArg Subtype.val ((squashHomeomorph 1).apply_symm_apply
      ⟨fun _ => t, fun _ => ht⟩)) 0
  have hs : ∀ t : ℝ, abs t < 1 → HasDerivAt s (invSqrt (s t) ^ 3)⁻¹ t := fun t ht => by
    refine HasDerivAt.of_local_left_inverse ?_ (hasDerivAt_mul_invSqrt (s t))
      (pow_pos (invSqrt_pos _) 3).ne' ?_
    · exact continuousAt_id.div (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
        (Real.sqrt_pos.2 (hpos t ht)).ne'
    · filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht] with u hu
      exact hleft u hu
  let E : Fin 1 × Cube n ≃ₜ (FramedManifold.lin (1 : GLn n)).support :=
    (Homeomorph.uniqueProd (Fin 1) _).trans
      ((squashHomeomorph n).symm.trans (FrGraph.linHomeomorph _))
  let γ : C((Fin 1 × Cube n) × I, GLn n) :=
    ⟨fun p => ((squashScale ((squashHomeomorph n).symm p.1.2)).twist p.2)⁻¹,
      (RectMap.continuous_twist.comp ((continuous_squashScale.comp
        ((squashHomeomorph n).symm.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd))).inv⟩
  refine ⟨⟨((E : C(Fin 1 × Cube n, (FramedManifold.lin (1 : GLn n)).support)), γ),
    isEmb1_inl_iff.2 ⟨E.isOpenEmbedding, fun p => ?_, fun c => ?_⟩⟩, E.surjective⟩
  · exact inv_eq_one.2 (RectMap.twist_zero _)
  · have hd : ∀ y : Cube n, HasFDerivAt (fun z : Fin n → ℝ => ((0 : Fin 0 → ℝ), fun i => s (z i)))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
          (RectMap.diagCLM fun i => (invSqrt (s (y.1 i)) ^ 3)⁻¹)) y.1 := fun y => by
      refine (hasFDerivAt_const _ _).prodMk (hasFDerivAt_pi'.2 fun i => ?_)
      have hi : HasFDerivAt (fun z : Fin n → ℝ => z i)
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) y.1 := hasFDerivAt_apply i y.1
      refine ((hs (y.1 i) (y.2 i)).comp_hasFDerivAt y.1 hi).congr_fderiv ?_
      ext v
      simp
    refine ⟨0, fun z => (0, fun i => s (z i)), ?_, fun y => ⟨?_, fun v => ?_⟩⟩
    · refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun i => ?_)
      refine (contDiff_apply ℝ ℝ i).contDiffOn.div (ContDiffOn.sqrt (contDiff_const.sub
        ((contDiff_apply ℝ ℝ i).pow 2)).contDiffOn fun z hz => (hpos _ (hz i)).ne') fun z hz =>
          (Real.sqrt_pos.2 (hpos _ (hz i))).ne'
    · rw [toInf_zero]
      rfl
    · rw [(hd y).fderiv, toInf_zero]
      refine ⟨rfl, rfl, funext fun i => ?_⟩
      change (invSqrt (s (y.1 i)) ^ 3) ^ (-((1 : I) : ℝ)) * v i = (invSqrt (s (y.1 i)) ^ 3)⁻¹ * v i
      rw [Set.Icc.coe_one, Real.rpow_neg_one]

end RefinedNotions
