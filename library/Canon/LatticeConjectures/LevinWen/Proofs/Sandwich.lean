/-
The ground projection between local operators of the Levin–Wen model.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.GroundState
import Canon.LatticeConjectures.LevinWen.Proofs.StateSpace
import Canon.LatticeConjectures.LevinWen.Witnesses.WholeSpace
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LabelKeeping
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionAlgebra

/-!
# From the projection of a region to the product of all terms

The product of all terms of the Hamiltonian absorbs the projection of every region, so what that
projection compresses to a multiple of itself, the product of all terms does too.

## Main results

* `LatticeConjectures.LevinWenNet.exists_termProduct_mul_mul_eq_smul`: if the
  projection of a region compresses an operator inside it to a scalar, so does the product of all
  terms.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB
open scoped Matrix

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}

/-- The plaquette operators commute with the projection onto the admissible configurations. -/
theorem commute_admissibleProj_plaquetteOp (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F) :
    Commute (admissibleProj T Γ b.1)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p)) := by
  classical
  refine Matrix.ext fun c' c => ?_
  rw [admissibleProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' c = 0
  · rw [h, mul_zero, zero_mul]
  · rw [if_congr (forall_congr' (isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b h).1) rfl rfl, mul_comm]

/-- On the embedded configurations the projection of a region is the product of its plaquette
operators followed by the projection onto the admissible configurations. -/
theorem regionProjection_mul_embed (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (H : Finset F) :
    regionProjection T Γ b.1 H * embed T Γ b.1 = embed T Γ b.1 *
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (H.toList.map (T.plaquetteOp Γ b)).prod *
        admissibleProj T Γ b.1 := by
  classical
  have hQ : loopNet T Γ b.1 (regionVerts Γ H) (regionDarts Γ H) (fun _ => T.one) *
      embed T Γ b.1 = embed T Γ b.1 := by
    ext y c
    rw [mul_embed_apply hΓ b.2, embed_apply hΓ b.2,
      loopNet_vacuum_apply b.2 hΓ (isRegion_of_faces Γ H), ← ite_and]
    refine if_congr ⟨fun h => ⟨h.1, h.2.1.symm⟩, fun h => ⟨h.1, h.2.symm, ?_⟩⟩ rfl rfl
    exact fun d _ => h.2 ▸ agreesOn_stateOf hΓ b.2 h.1 d (Finset.mem_univ d)
  have hX : embed T Γ b.1 * admissibleProj T Γ b.1 = embed T Γ b.1 := by
    ext y c
    rw [admissibleProj, Matrix.mul_diagonal, embed_apply hΓ b.2]
    split_ifs with h h' <;> first | (exact absurd h.1 h') | simp
  have hlist : ∀ l : List F, (∀ p ∈ l, p ∈ H) →
      (l.map (netPlaquette T Γ b.1 (regionVerts Γ H) (regionDarts Γ H))).prod * embed T Γ b.1 =
        embed T Γ b.1 * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (l.map (T.plaquetteOp Γ b)).prod *
          admissibleProj T Γ b.1 := by
    intro l
    induction l with
    | nil => intro _; simp [hX]
    | cons p l ih =>
      intro hl
      have hcomm : Commute (admissibleProj T Γ b.1)
          ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (l.map (T.plaquetteOp Γ b)).prod) := by
        rw [map_list_prod, List.map_map]
        refine Commute.list_prod_right _ _ fun a ha => ?_
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
        exact commute_admissibleProj_plaquetteOp hΓ b q
      have hAdm : admissibleProj T Γ b.1 * admissibleProj T Γ b.1 = admissibleProj T Γ b.1 := by
        rw [admissibleProj, Matrix.diagonal_mul_diagonal]
        congr 1
        funext c
        simp
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [Matrix.mul_assoc, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, netPlaquette_mul_embed hΓ b.2 (hl p (List.mem_cons_self ..)) b rfl]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (admissibleProj T Γ b.1) _ (admissibleProj T Γ b.1), hcomm.eq,
        Matrix.mul_assoc, hAdm]
  rw [regionProjection, Matrix.mul_assoc, hQ, hlist _ fun p hp => Finset.mem_toList.1 hp]

/-- The projection of a region, followed by the adjoint of the embedding, factors through the
admissible configurations: its entries at a family that agrees on every edge come from such
families. -/
theorem conjTranspose_embed_mul_regionProjection (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (H : Finset F) :
    (embed T Γ b.1)ᴴ * regionProjection T Γ b.1 H =
      (embed T Γ b.1)ᴴ * regionProjection T Γ b.1 H * embed T Γ b.1 * (embed T Γ b.1)ᴴ := by
  classical
  rw [Matrix.mul_assoc _ (embed T Γ b.1), embed_mul_conjTranspose_embed hΓ b.2]
  refine Matrix.ext fun c y => ?_
  rw [Matrix.mul_diagonal, conjTranspose_embed_mul_apply hΓ b.2]
  split_ifs with hc hy <;> try simp only [mul_one, mul_zero]
  by_contra hne
  obtain ⟨hloc, hkeep⟩ := regionProjection_local_keeps (T := T) hΓ b.2 H
  refine hy fun d _ => ?_
  have hkept : ∀ e, e ∉ regionDarts Γ H →
      stateLabel Γ b.1 (stateOf T Γ b.1 c (Γ.vert e)) e = stateLabel Γ b.1 (y (Γ.vert e)) e :=
    fun e he => by
      by_cases hW : Γ.vert e ∈ regionVerts Γ H
      · exact hkeep _ _ hne e ⟨hW, he⟩
      · rw [hloc.1 _ _ hne _ hW]
  by_cases hd : d ∈ regionDarts Γ H
  · exact by_contra fun h =>
      hne (regionProjection_apply_eq_zero_of_disagree hΓ b.2 hd h _)
  · rw [← hkept d hd, ← hkept _ fun h => hd (Γ.flip_flip d ▸
      (isRegion_of_faces Γ H).flip_mem _ h)]
    exact agreesOn_stateOf hΓ b.2 hc d (Finset.mem_univ d)

variable [Fintype F]

/-- An operator that the projection of a region compresses to a multiple of itself, lifted to
families of states, is compressed by the product of all terms to a multiple of itself. -/
theorem exists_termProduct_mul_mul_eq_smul (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) {H : Finset F} {A : Set (E ⊕ V)}
    {O : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hO : Quantum.support O ⊆ A) {I : Finset V}
    (hE : ∀ d, Sum.inl (Γ.edge d) ∈ A → Γ.vert d ∈ I) (hV : ∀ v, Sum.inr v ∈ A → v ∈ I) {c : ℂ}
    (hc : regionProjection T Γ b.1 H *
        liftMatrix T Γ b.1 I ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O) *
        regionProjection T Γ b.1 H = c • regionProjection T Γ b.1 H) :
    LevinWen.termProduct T Γ b * O * LevinWen.termProduct T Γ b =
      c • LevinWen.termProduct T Γ b := by
  classical
  obtain ⟨hQv, hQp, hTT⟩ := LevinWen.termProduct_absorb (T := T) b hΓ
  set TP := LevinWen.termProduct T Γ b with hTP
  set e := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := (x : E ⊕ V) → T.SiteBasis Γ x)).symm with he
  set S := e (H.toList.map (T.plaquetteOp Γ b)).prod with hS
  set Adm := admissibleProj T Γ b.1 with hAdm
  have hTS : e TP * S = e TP ∧ S * e TP = e TP := by
    rw [hS, ← map_mul, ← map_mul]
    suffices h : ∀ l : List F, TP * (l.map (T.plaquetteOp Γ b)).prod = TP ∧
        (l.map (T.plaquetteOp Γ b)).prod * TP = TP by rw [(h _).1, (h _).2]; exact ⟨rfl, rfl⟩
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      exact ⟨by rw [← mul_assoc, (hQp p).2, ih.1], by rw [mul_assoc, ih.2, (hQp p).1]⟩
  have hTv : ∀ v, e TP * e (T.vertexProj Γ b v) = e TP ∧ e (T.vertexProj Γ b v) * e TP = e TP :=
    fun v => by rw [← map_mul, ← map_mul, (hQv v).1, (hQv v).2]; exact ⟨rfl, rfl⟩
  have hdiag : ∀ v, e (T.vertexProj Γ b v) =
      Matrix.diagonal fun c => if T.IsAdmissibleAt Γ b.1 c v then 1 else 0 := fun v =>
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply _
  have hTAdm : e TP * Adm = e TP ∧ Adm * e TP = e TP := by
    constructor <;> refine Matrix.ext fun i j => ?_
    · rw [hAdm, admissibleProj, Matrix.mul_diagonal]
      split_ifs with h
      · rw [mul_one]
      · obtain ⟨v, hv⟩ := not_forall.1 h
        rw [mul_zero]
        conv_rhs => rw [← (hTv v).1]
        rw [hdiag, Matrix.mul_diagonal, if_neg hv, mul_zero]
    · rw [hAdm, admissibleProj, Matrix.diagonal_mul]
      split_ifs with h
      · rw [one_mul]
      · obtain ⟨v, hv⟩ := not_forall.1 h
        rw [zero_mul]
        conv_rhs => rw [← (hTv v).2]
        rw [hdiag, Matrix.diagonal_mul, if_neg hv, zero_mul]
  have hPX := regionProjection_mul_embed (T := T) hΓ b H
  have hXPX : (embed T Γ b.1)ᴴ * regionProjection T Γ b.1 H * embed T Γ b.1 = Adm * S * Adm := by
    rw [Matrix.mul_assoc, hPX, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      conjTranspose_embed_mul_embed hΓ b.2]
  have key : Adm * S * Adm * (Adm * e O * Adm) * (S * Adm) = c • (Adm * S * Adm) := by
    rw [← hXPX, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hc,
      ← conjTranspose_embed_mul_liftMatrix_mul_embed hΓ b.2 hO hE hV]
    have hXP := conjTranspose_embed_mul_regionProjection (T := T) hΓ b H
    calc _ = ((embed T Γ b.1)ᴴ * regionProjection T Γ b.1 H * embed T Γ b.1 *
          (embed T Γ b.1)ᴴ) * liftMatrix T Γ b.1 I (e O) *
          (embed T Γ b.1 * S * Adm) := by simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [← hXP, ← hPX]; simp only [Matrix.mul_assoc]
  refine EquivLike.injective e ?_
  rw [map_mul, map_mul, map_smul e]
  obtain ⟨hT1, hT2⟩ := hTAdm
  obtain ⟨hS1, hS2⟩ := hTS
  calc e TP * e O * e TP
      = e TP * (Adm * S * Adm * (Adm * e O * Adm) * (S * Adm)) * e TP := by
        simp only [← mul_assoc, hT1, hS1]
        simp only [mul_assoc, hT2, hS2]
    _ = c • e TP := by
        rw [key, Matrix.mul_smul, Matrix.smul_mul]
        simp only [← mul_assoc, hT1, hS1]
        rw [← map_mul, hTT]

end LatticeConjectures.LevinWenNet
