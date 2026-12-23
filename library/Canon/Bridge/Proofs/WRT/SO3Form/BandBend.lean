/-
The band of a row of petals under turns and reflection.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombReflect
import Canon.Bridge.Proofs.GilmerMasbaum.BlockRow
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTurns

/-!
# The band under turns and reflection

A new innermost strand below a bundle of a petal is carried by the band to an innermost cap above
it, and the band turned over is the band of the two colourings exchanged: the inverse Gram
matrices weighting the band are unchanged by turning the row of a bend round or over.

## Main results

* `Canon.TL.stableOf_petalBand_mul_sh_cup`: a cup moves through the band to a cap;
* `Canon.TL.antiMap_petalBand`: the reflected band;
* `Canon.TL.petalBand_mem_integralHoms`: the band is integral over a subring with inverses.
-/

noncomputable section

open CategoryTheory Finset Function Sum
open Canon.PlanarMatching (petalSize petalMatching rightBend leftBend rightPlace leftPlace rowMap
  capAt)
open Canon.StrandShift (rowOffset)

namespace Canon

namespace PlanarMatching

variable {n m : ℕ}

/-- The boundary points when the last top point is turned down to the right. -/
def turnLastEquiv (n m : ℕ) : Fin n ⊕ Fin (m + 1) ≃ Fin (n + 1) ⊕ Fin m where
  toFun := Sum.elim (fun i => inl i.castSucc) (Fin.lastCases (inl (Fin.last n)) inr)
  invFun := Sum.elim (Fin.lastCases (inr (Fin.last m)) inl) fun j => inr j.castSucc
  left_inv := by
    rintro (i | j)
    · simp
    · induction j using Fin.lastCases <;> simp
  right_inv := by
    rintro (i | j)
    · induction i using Fin.lastCases <;> simp
    · simp

/-- The boundary points when the first top point is turned down to the left. -/
def turnFirstEquiv (n m : ℕ) : Fin n ⊕ Fin (m + 1) ≃ Fin (n + 1) ⊕ Fin m where
  toFun := Sum.elim (fun i => inl i.succ) (Fin.cases (inl 0) inr)
  invFun := Sum.elim (Fin.cases (inr 0) inl) fun j => inr j.succ
  left_inv := by
    rintro (i | j)
    · simp
    · induction j using Fin.cases <;> simp
  right_inv := by
    rintro (i | j)
    · induction i using Fin.cases <;> simp
    · simp

/-- The last top point of a diagram turned down to the right. -/
def turnLast (P : PlanarMatching n (m + 1)) : PlanarMatching (n + 1) m :=
  (P.tensor (PlanarMatching.id 1)).comp (capAt (Fin.last m))

/-- The first top point of a diagram turned down to the left. -/
def turnFirst (P : PlanarMatching n (m + 1)) : PlanarMatching (n + 1) m :=
  (((PlanarMatching.id 1).tensor P).cast (add_comm 1 n) (add_comm 1 (m + 1))).comp (capAt 0)

/-- The partners after the last top point is turned down, and no loop is closed. -/
theorem turnLast_spec (P : PlanarMatching n (m + 1)) :
    (∀ z, (turnLast P).partner (turnLastEquiv n m z) = turnLastEquiv n m (P.partner z)) ∧
      loopCount (P.tensor (PlanarMatching.id 1)) (capAt (Fin.last m)) = 0 := by
  set D := P.tensor (PlanarMatching.id 1)
  set E := capAt (Fin.last m)
  let ι : Fin n ⊕ Fin (m + 1) → Fin (n + 1) ⊕ (Fin (m + 2) ⊕ Fin m) :=
    Sum.map Fin.castSucc fun j => inl j.castSucc
  have hlow : ∀ w, (stackSetoid D E).r (ι w) (ι (P.partner w)) := fun w => by
    have h := stackSetoid_rel_lower D E (w.map Fin.castSucc Fin.castSucc)
    have e := tensor_partner P (PlanarMatching.id 1) (inl w)
    have hm : ∀ v : Fin n ⊕ Fin (m + 1), tensorEquiv n (m + 1) 1 1 (inl v) =
        v.map Fin.castSucc Fin.castSucc := by rintro (i | j) <;> rfl
    rw [Sum.map_inl, hm, hm] at e
    rw [e, Sum.map_map, Sum.map_map] at h
    exact h
  have hstrand : (stackSetoid D E).r (inl (Fin.last n))
      (inr (inl (Fin.last (m + 1)))) := by
    have h := stackSetoid_rel_lower D E (inl (Fin.last n))
    have e := tensor_partner P (PlanarMatching.id 1) (inr (inl 0))
    rw [show (tensorEquiv n (m + 1) 1 1 (inr (inl 0))) = inl (Fin.last n) from
      congrArg inl (Fin.ext rfl)] at e
    rw [e] at h
    exact h
  have hout : ∀ z, (stackSetoid D E).r (outer (turnLastEquiv n m z)) (ι z) := by
    rintro (i | j)
    · exact .refl _
    · induction j using Fin.lastCases with
      | last =>
        refine .trans _ _ _ ?_ (.trans _ _ _ hstrand ?_)
        · simp [turnLastEquiv, outer]
          exact .refl _
        · have h := stackSetoid_rel_upper D E
            (inl (skipEquiv (Fin.last m) (inl 1)))
          rw [show E.partner (inl (skipEquiv (Fin.last m) (inl 1))) =
            inl (skipEquiv (Fin.last m) (inl (Fin.rev 1))) from insertCap_partner_inl _ _ _,
            show skipEquiv (Fin.last m) (inl 1) = Fin.last (m + 1) from Fin.ext (by simp),
            show skipEquiv (Fin.last m) (inl (Fin.rev 1)) = (Fin.last m).castSucc from
              Fin.ext (by simp)] at h
          exact h
      | cast j =>
        have h := stackSetoid_rel_upper D E (inr j)
        rw [show E.partner (inr j) = inl (skipEquiv (Fin.last m) (inr j)) from
          capAt_partner_inr _ _] at h
        convert h using 1
        · simp [turnLastEquiv, outer]
        · refine congrArg (fun x => inr (inl x)) (Fin.ext ?_)
          simp
  refine ⟨fun z => (stackPartner_eq_iff D E).2
    ⟨fun e => P.partner_ne z ((turnLastEquiv n m).injective e),
      .trans _ _ _ (hout z) (.trans _ _ _ (hlow z) (.symm _ _ (hout _)))⟩, ?_⟩
  refine loopCount_eq_zero fun j => ?_
  induction j using Fin.lastCases with
  | last => exact ⟨inl (Fin.last n), .symm _ _ hstrand⟩
  | cast j => exact ⟨_, .symm _ _ (hout (inr j))⟩

/-- The partners after the first top point is turned down, and no loop is closed. -/
theorem turnFirst_spec (P : PlanarMatching n (m + 1)) :
    (∀ z, (turnFirst P).partner (turnFirstEquiv n m z) = turnFirstEquiv n m (P.partner z)) ∧
      loopCount (((PlanarMatching.id 1).tensor P).cast (add_comm 1 n) (add_comm 1 (m + 1)))
        (capAt (0 : Fin (m + 1))) = 0 := by
  set D := ((PlanarMatching.id 1).tensor P).cast (add_comm 1 n) (add_comm 1 (m + 1))
  set E := capAt (0 : Fin (m + 1))
  let ι : Fin n ⊕ Fin (m + 1) → Fin (n + 1) ⊕ (Fin (m + 2) ⊕ Fin m) :=
    Sum.map Fin.succ fun j => inl j.succ
  have hcast : ∀ y, D.partner ((tensorEquiv 1 1 n (m + 1) y).map (Fin.cast (add_comm 1 n))
      (Fin.cast (add_comm 1 (m + 1)))) = ((tensorEquiv 1 1 n (m + 1)
        (y.map (PlanarMatching.id 1).partner P.partner))).map (Fin.cast (add_comm 1 n))
          (Fin.cast (add_comm 1 (m + 1))) := fun y => by
    rw [cast_partner, tensor_partner]
  have hlow : ∀ w, (stackSetoid D E).r (ι w) (ι (P.partner w)) := fun w => by
    have h := stackSetoid_rel_lower D E (w.map Fin.succ Fin.succ)
    have hm : ∀ v : Fin n ⊕ Fin (m + 1), (tensorEquiv 1 1 n (m + 1) (inr v)).map
        (Fin.cast (add_comm 1 n)) (Fin.cast (add_comm 1 (m + 1))) = v.map Fin.succ Fin.succ := by
      rintro (i | j)
      · exact congrArg inl (Fin.ext (add_comm 1 _))
      · exact congrArg inr (Fin.ext (add_comm 1 _))
    have e := hcast (inr w)
    rw [Sum.map_inr, hm, hm] at e
    rw [e, Sum.map_map, Sum.map_map] at h
    exact h
  have hstrand : (stackSetoid D E).r (inl 0) (inr (inl 0)) := by
    have h := stackSetoid_rel_lower D E (inl 0)
    have e := hcast (inl (inl 0))
    rw [show ((tensorEquiv 1 1 n (m + 1) (inl (inl 0)))).map (Fin.cast (add_comm 1 n))
      (Fin.cast (add_comm 1 (m + 1))) = inl 0 from congrArg inl (Fin.ext rfl)] at e
    rw [e] at h
    exact h
  have hout : ∀ z, (stackSetoid D E).r (outer (turnFirstEquiv n m z)) (ι z) := by
    rintro (i | j)
    · exact .refl _
    · induction j using Fin.cases with
      | zero =>
        refine .trans _ _ _ ?_ (.trans _ _ _ hstrand ?_)
        · simp [turnFirstEquiv, outer]
          exact .refl _
        · have h := stackSetoid_rel_upper D E
            (inl (skipEquiv (0 : Fin (m + 1)) (inl 0)))
          rw [show E.partner (inl (skipEquiv (0 : Fin (m + 1)) (inl 0))) =
            inl (skipEquiv (0 : Fin (m + 1)) (inl (Fin.rev 0))) from
              insertCap_partner_inl _ _ _,
            show skipEquiv (0 : Fin (m + 1)) (inl 0) = 0 from Fin.ext (by simp),
            show skipEquiv (0 : Fin (m + 1)) (inl (Fin.rev 0)) = (0 : Fin (m + 1)).succ from
              Fin.ext (by simp)] at h
          exact h
      | succ j =>
        have h := stackSetoid_rel_upper D E (inr j)
        rw [show E.partner (inr j) = inl (skipEquiv (0 : Fin (m + 1)) (inr j)) from
          capAt_partner_inr _ _] at h
        convert h using 1
        · simp [turnFirstEquiv, outer]
        · refine congrArg (fun x => inr (inl x)) (Fin.ext ?_)
          simp
  refine ⟨fun z => (stackPartner_eq_iff D E).2
    ⟨fun e => P.partner_ne z ((turnFirstEquiv n m).injective e),
      .trans _ _ _ (hout z) (.trans _ _ _ (hlow z) (.symm _ _ (hout _)))⟩, ?_⟩
  refine loopCount_eq_zero fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨inl 0, .symm _ _ hstrand⟩
  | succ j => exact ⟨_, .symm _ _ (hout (inr j))⟩

/-- A map of diagrams that renumbers the boundary is one to one. -/
theorem bijective_of_partner {n' m' : ℕ} (hN : n + m = n' + m')
    (σ : Fin n ⊕ Fin m ≃ Fin n' ⊕ Fin m')
    (t : PlanarMatching n m → PlanarMatching n' m')
    (ht : ∀ P z, (t P).partner (σ z) = σ (P.partner z)) : Bijective t := by
  refine (Fintype.bijective_iff_injective_and_card t).2 ⟨fun P Q e => PlanarMatching.ext
    (funext fun z => σ.injective (by rw [← ht, ← ht, e])), ?_⟩
  exact Fintype.card_congr (leftBend.trans
    ((Equiv.cast (congrArg (PlanarMatching 0) hN)).trans leftBend.symm))

end PlanarMatching

namespace TL

variable {K : Type*} [Field K] {δ : K}

/-- **Renumbering bends.**  If renumberings of diagrams agree as renumberings of their bent rows,
the inverse Gram matrix at the bends is kept. -/
theorem gramMatrix_inv_bend_congr {n m n' m' : ℕ}
    (t u : PlanarMatching n m ≃ PlanarMatching n' m') (σ τ : Fin n ⊕ Fin m ≃ Fin n' ⊕ Fin m')
    (ht : ∀ P z, (t P).partner (σ z) = σ (P.partner z))
    (hu : ∀ P z, (u P).partner (τ z) = τ (P.partner z))
    (hρ : ∀ z w, (rightPlace n m z : ℕ) = leftPlace n m w →
      (rightPlace n' m' (τ z) : ℕ) = leftPlace n' m' (σ w))
    (P Q : PlanarMatching n m) :
    (gramMatrix δ (n' + m'))⁻¹ (rightBend (u Q)) (leftBend (t P)) =
      (gramMatrix δ (n + m))⁻¹ (rightBend Q) (leftBend P) := by
  classical
  set ρ : Fin (n + m) ≃ Fin (n' + m') :=
    ((leftPlace n m).symm.trans σ).trans (leftPlace n' m')
  set e : PlanarMatching 0 (n + m) ≃ PlanarMatching 0 (n' + m') :=
    (leftBend.symm.trans t).trans leftBend
  have he : ∀ F x, rowMap (e F) (ρ x) = ρ (rowMap F x) := fun F x => by
    obtain ⟨P, rfl⟩ := (leftBend (a := n) (b := m)).surjective F
    obtain ⟨w, rfl⟩ := (leftPlace n m).surjective x
    simp [e, ρ, PlanarMatching.rowMap_leftBend, ht]
  have hR : ∀ z, ρ (rightPlace n m z) = rightPlace n' m' (τ z) := fun z => by
    obtain ⟨w, hw⟩ := (leftPlace n m).surjective (rightPlace n m z)
    refine Fin.ext ?_
    rw [hρ z w (congrArg Fin.val hw).symm, ← hw]
    simp [ρ]
  have hu' : rightBend (u Q) = e (rightBend Q) :=
      PlanarMatching.rowMap_injective (funext fun x => by
    obtain ⟨x, rfl⟩ := ρ.surjective x
    rw [he]
    obtain ⟨z, rfl⟩ := (rightPlace n m).surjective x
    rw [PlanarMatching.rowMap_rightBend, hR, hR, PlanarMatching.rowMap_rightBend, hu])
  have hsub : (gramMatrix δ (n' + m')).submatrix e e = gramMatrix δ (n + m) := by
    ext F F'
    simp only [Matrix.submatrix_apply, gramMatrix, Matrix.of_apply]
    rw [Gluing.loops_conj ρ (he F) (he F')]
  rw [hu', show leftBend (t P) = e (leftBend P) by simp [e], ← hsub, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_apply]

/-- **A cup moves through a block of the band to a cap.** -/
theorem petalBlock_mul_sh_cup (n m : ℕ) :
    petalBlock δ (n + 1) m * (stableStrands δ).sh n (stableStrands δ).cup =
      (stableStrands δ).sh m (stableStrands δ).cap * petalBlock δ n (m + 1) := by
  classical
  set S := stableStrands δ
  set t : PlanarMatching n (m + 1) ≃ PlanarMatching (n + 1) m :=
    Equiv.ofBijective PlanarMatching.turnLast (PlanarMatching.bijective_of_partner (by omega) _ _
      fun P => (PlanarMatching.turnLast_spec P).1)
  set u : PlanarMatching n (m + 1) ≃ PlanarMatching (n + 1) m :=
    Equiv.ofBijective PlanarMatching.turnFirst (PlanarMatching.bijective_of_partner (by omega) _ _
      fun P => (PlanarMatching.turnFirst_spec P).1)
  have ht : ∀ P, stableOf (diagram δ (t P)) = S.sh m S.cap * stableOf (diagram δ P) := fun P => by
    have h := diagram_comp (δ := δ) (P.tensor (PlanarMatching.id 1)) (capAt (Fin.last m))
    rw [(PlanarMatching.turnLast_spec P).2, pow_zero, one_smul] at h
    show stableOf (diagram δ (PlanarMatching.turnLast P)) = _
    rw [PlanarMatching.turnLast, ← h, ← stableOf_mul, ← tensorHom_diagram, stableOf_tensorHom,
      diagram_id, stableOf_id, map_one, one_mul,
      sh_cap_stableStrands (n := m) (by omega : m < m + 1)]
    rfl
  have hu : ∀ P, stableOf (diagram δ (u P)) = S.cap * S.sh 1 (stableOf (diagram δ P)) := fun P => by
    have h := diagram_comp (δ := δ) (((PlanarMatching.id 1).tensor P).cast (add_comm 1 n)
      (add_comm 1 (m + 1))) (capAt (0 : Fin (m + 1)))
    rw [(PlanarMatching.turnFirst_spec P).2, pow_zero, one_smul] at h
    show stableOf (diagram δ (PlanarMatching.turnFirst P)) = _
    rw [PlanarMatching.turnFirst, ← h, ← stableOf_mul, ← castHom_diagram, stableOf_castHom,
      ← tensorHom_diagram, stableOf_tensorHom, diagram_id, stableOf_id, mul_one,
      show stableOf (diagram δ (capAt (0 : Fin (m + 1)))) = S.cap from
        (sh_cap_stableStrands (n := m) m.succ_pos).symm]
  have hG : ∀ P Q, (gramMatrix δ (n + 1 + m))⁻¹ (rightBend (u Q)) (leftBend (t P)) =
      (gramMatrix δ (n + (m + 1)))⁻¹ (rightBend Q) (leftBend P) := by
    refine gramMatrix_inv_bend_congr t u _ _ (fun P => (PlanarMatching.turnLast_spec P).1)
      (fun P => (PlanarMatching.turnFirst_spec P).1) fun z w h => ?_
    rcases z with i | j <;> rcases w with i' | j'
    case inl.inl => simp [PlanarMatching.turnLastEquiv, PlanarMatching.turnFirstEquiv,
        PlanarMatching.rightPlace_inl, PlanarMatching.leftPlace_inl] at h ⊢; omega
    case inl.inr =>
      induction j' using Fin.lastCases <;>
        simp [PlanarMatching.turnLastEquiv, PlanarMatching.turnFirstEquiv,
          PlanarMatching.rightPlace_inl, PlanarMatching.leftPlace_inl,
          PlanarMatching.leftPlace_inr] at h ⊢ <;> omega
    case inr.inl =>
      induction j using Fin.cases <;>
        simp [PlanarMatching.turnLastEquiv, PlanarMatching.turnFirstEquiv,
          PlanarMatching.rightPlace_inr, PlanarMatching.rightPlace_inl,
          PlanarMatching.leftPlace_inl] at h ⊢ <;> omega
    case inr.inr =>
      induction j using Fin.cases <;> induction j' using Fin.lastCases <;>
        simp [PlanarMatching.turnLastEquiv, PlanarMatching.turnFirstEquiv,
          PlanarMatching.rightPlace_inr, PlanarMatching.rightPlace_inl,
          PlanarMatching.leftPlace_inl, PlanarMatching.leftPlace_inr] at h ⊢ <;> omega
  have hstack : ∀ (a b : ℕ) (X Y : PlanarMatching a b),
      stableOf (diagram δ (X.tensor Y)) =
        S.sh b (stableOf (diagram δ Y)) * stableOf (diagram δ X) :=
    fun a b X Y => by rw [← tensorHom_diagram, stableOf_tensorHom]
  have hcup : ∀ P : PlanarMatching n (m + 1), stableOf (diagram δ P) * S.sh n S.cup =
      S.sh (m + 1) S.cup * stableOf (diagram δ P) := fun P =>
    (sh_mul_of_mem_stableHoms (stableOf_mem _) _).symm
  rw [petalBlock, petalBlock, ← (Equiv.prodCongr t u).sum_comp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  rw [hG, smul_mul_assoc, mul_smul_comm]
  refine congrArg _ ?_
  rw [hstack, hstack, ht, hu, map_mul]
  simp only [mul_assoc]
  rw [hcup, ← mul_assoc (S.sh m S.cap) (S.sh (m + 1) S.cup), S.sh_cap_mul_sh_cup_succ, one_mul,
    S.sh_sh (show m + 1 = m + 1 from rfl)]

/-- A block turned over is the block of the colours exchanged. -/
theorem antiMap_petalBlock {τ : StableTangle δ →ₗ[K] StableTangle δ}
    (hτ : ∀ i j (D : PlanarMatching i j),
      τ (stableOf (diagram δ D)) = stableOf (diagram δ D.reflect)) (n m : ℕ) :
    τ (petalBlock δ n m) = petalBlock δ m n := by
  classical
  let t : PlanarMatching n m ≃ PlanarMatching m n :=
    ⟨PlanarMatching.reflect, PlanarMatching.reflect,
      fun D => PlanarMatching.reflect_reflect (D₁ := D),
      fun D => PlanarMatching.reflect_reflect (D₁ := D)⟩
  have hG : ∀ P Q : PlanarMatching n m, (gramMatrix δ (m + n))⁻¹ (rightBend (t Q)) (leftBend (t P))
      = (gramMatrix δ (n + m))⁻¹ (rightBend Q) (leftBend P) := by
    refine gramMatrix_inv_bend_congr t t (Equiv.sumComm _ _) (Equiv.sumComm _ _)
      (fun P z => by simp [t]) (fun P z => by simp [t]) fun z w h => ?_
    rcases z with i | j <;> rcases w with i' | j' <;>
      simp [PlanarMatching.rightPlace_inl, PlanarMatching.rightPlace_inr,
        PlanarMatching.leftPlace_inl, PlanarMatching.leftPlace_inr] at h ⊢ <;> omega
  rw [petalBlock, petalBlock, map_sum, ← (Equiv.prodCongr t t).sum_comp]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [map_smul, hτ, PlanarMatching.reflect_tensor, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, hG]
  rfl

/-- A row turned over is the row of the blocks turned over. -/
theorem antiMap_blockRow {τ : StableTangle δ →ₗ[K] StableTangle δ}
    (hmul : ∀ x y, τ (x * y) = τ y * τ x) (hone : τ 1 = 1)
    (hsh : ∀ x, τ ((stableStrands δ).shift x) = (stableStrands δ).shift (τ x)) {v w : ℕ → ℕ}
    {L : ℕ → StableTangle δ} : ∀ {N : ℕ},
    (∀ t < N, τ (L t) ∈ stableHoms δ (w t) (v t)) →
    τ ((stableStrands δ).blockRow w L N) = (stableStrands δ).blockRow v (fun t => τ (L t)) N
  | 0, _ => hone
  | N + 1, h => by
    rw [StrandShift.blockRow, hmul, StrandShift.antiMap_sh (stableStrands δ) hsh,
      antiMap_blockRow hmul hone hsh (N := N) fun t ht => h t (by omega), StrandShift.blockRow]
    obtain ⟨f, hf⟩ := h N (by omega)
    have hrow : (stableStrands δ).blockRow v (fun t => τ (L t)) N ∈
        stableHoms δ (∑ t ∈ range N, w t) (∑ t ∈ range N, v t) :=
      blockRow_mem_stableHoms fun t ht => h t (by omega)
    rw [← hf]
    exact (sh_mul_of_mem_stableHoms hrow _).symm

/-- **The band turned over.** -/
theorem antiMap_petalBand {τ : StableTangle δ →ₗ[K] StableTangle δ}
    (hτ : ∀ i j (D : PlanarMatching i j),
      τ (stableOf (diagram δ D)) = stableOf (diagram δ D.reflect))
    (hmul : ∀ x y, τ (x * y) = τ y * τ x) (hone : τ 1 = 1)
    (hsh : ∀ x, τ ((stableStrands δ).shift x) = (stableStrands δ).shift (τ x))
    {g : ℕ} (a b : Fin g → ℕ) :
    τ (stableOf (petalBand δ a b)) = stableOf (petalBand δ b a) := by
  set a' : ℕ → ℕ := fun t => if h : t < g then a ⟨t, h⟩ else 0
  set b' : ℕ → ℕ := fun t => if h : t < g then b ⟨t, h⟩ else 0
  have ha : ∀ j : Fin g, a' j = a j := fun j => by simp [a']
  have hb : ∀ j : Fin g, b' j = b j := fun j => by simp [b']
  rw [stableOf_petalBand a b ha hb, stableOf_petalBand b a hb ha,
    antiMap_blockRow hmul hone hsh (v := fun t => a' t + a' t) fun t _ => by
      rw [antiMap_petalBlock hτ]; exact petalBlock_mem_stableHoms _ _]
  simp only [antiMap_petalBlock hτ]

/-- **A cup moves through the band to a cap.** -/
theorem stableOf_petalBand_mul_sh_cup {g : ℕ} (a b : Fin g → ℕ) (k : Fin g) :
    stableOf (petalBand δ (update a k (a k + 1)) b) *
        (stableStrands δ).sh (rowOffset a k + a k) (stableStrands δ).cup =
      (stableStrands δ).sh (rowOffset b k + b k) (stableStrands δ).cap *
        stableOf (petalBand δ a (update b k (b k + 1))) := by
  set S := stableStrands δ
  set a' : ℕ → ℕ := fun t => if h : t < g then a ⟨t, h⟩ else 0
  set b' : ℕ → ℕ := fun t => if h : t < g then b ⟨t, h⟩ else 0
  have ha : ∀ j : Fin g, a' j = a j := fun j => by simp [a']
  have hb : ∀ j : Fin g, b' j = b j := fun j => by simp [b']
  set a₁ : ℕ → ℕ := update a' k (a' k + 1)
  set b₁ : ℕ → ℕ := update b' k (b' k + 1)
  have hupd : ∀ (c : Fin g → ℕ) (c' : ℕ → ℕ), (∀ j : Fin g, c' j = c j) →
      ∀ j : Fin g, update c' (k : ℕ) (c' k + 1) j = update c k (c k + 1) j := fun c c' hc j => by
    rcases eq_or_ne j k with rfl | h
    · simp [hc]
    · simp [update_of_ne h, update_of_ne (Fin.val_ne_of_ne h), hc]
  set L : ℕ → StableTangle δ := fun t => if t = k then S.sh (a' k) S.cup else 1
  set L' : ℕ → StableTangle δ := fun t => if t = k then S.sh (b' k) S.cap else 1
  have hcup : S.cup ∈ stableHoms δ 0 2 := ⟨_, rfl⟩
  have hcap : S.cap ∈ stableHoms δ 2 0 := ⟨_, rfl⟩
  have hL : ∀ t < g, L t ∈ stableHoms δ (a' t + a' t) (a₁ t + a₁ t) := fun t _ => by
    simp only [L, a₁]
    split_ifs with h
    · subst h
      exact pad_mem_stableHoms (k := a' k) (by omega) (by rw [update_self]; omega)
        (sh_mem_stableHoms _ hcup)
    · rw [update_of_ne h]
      exact ⟨𝟙 _, stableOf_id _⟩
  have hL' : ∀ t < g, L' t ∈ stableHoms δ (b₁ t + b₁ t) (b' t + b' t) := fun t _ => by
    simp only [L', b₁]
    split_ifs with h
    · subst h
      exact pad_mem_stableHoms (k := b' k) (by rw [update_self]; omega) (by omega)
        (sh_mem_stableHoms _ hcap)
    · rw [update_of_ne h]
      exact ⟨𝟙 _, stableOf_id _⟩
  have hsum : ∀ c : ℕ → ℕ, ∑ t ∈ range k, (update c (k : ℕ) (c k + 1) t +
      update c (k : ℕ) (c k + 1) t) = ∑ t ∈ range k, (c t + c t) := fun c =>
    sum_congr rfl fun t ht => by rw [update_of_ne (mem_range.1 ht).ne]
  have e₁ : S.sh (rowOffset a k + a k) S.cup = S.blockRow (fun t => a₁ t + a₁ t) L g := by
    rw [StrandShift.blockRow_single S (j := (k : ℕ)) fun t _ ht => if_neg ht, if_pos k.isLt,
      hsum a', sum_range_add_self_eq_rowOffset a ha k.isLt.le]
    simp only [if_true, ha]
    exact (S.sh_sh rfl _).symm
  have e₂ : S.sh (rowOffset b k + b k) S.cap = S.blockRow (fun t => b' t + b' t) L' g := by
    rw [StrandShift.blockRow_single S (j := (k : ℕ)) fun t _ ht => if_neg ht, if_pos k.isLt,
      sum_range_add_self_eq_rowOffset b hb k.isLt.le]
    simp only [if_true, hb]
    exact (S.sh_sh rfl _).symm
  rw [stableOf_petalBand _ b (hupd a a' ha) hb, stableOf_petalBand a _ ha (hupd b b' hb), e₁, e₂,
    blockRow_mul (fun t _ => petalBlock_mem_stableHoms _ _) hL,
    blockRow_mul hL' fun t _ => petalBlock_mem_stableHoms _ _]
  refine S.blockRow_congr (fun _ _ => rfl) fun t _ => ?_
  simp only [L, L']
  split_ifs with h
  · subst h
    simp only [a₁, b₁, update_self]
    exact petalBlock_mul_sh_cup _ _
  · simp only [a₁, b₁, update_of_ne h, mul_one, one_mul]

/-- The band is integral over a subring with inverses. -/
theorem petalBand_mem_integralHoms {R : Subring K} (hδR : δ ∈ R) (hinv : ∀ x ∈ R, x⁻¹ ∈ R)
    {g : ℕ} (a b : Fin g → ℕ) :
    petalBand δ a b ∈ integralHoms R δ (petalSize a) (petalSize b) := by
  classical
  have hentry : ∀ N (E F : PlanarMatching 0 N), (gramMatrix δ N)⁻¹ E F ∈ R := fun N E F => by
    have hmap : ∃ G₀ : Matrix (PlanarMatching 0 N) (PlanarMatching 0 N) R,
        gramMatrix δ N = R.subtype.mapMatrix G₀ :=
      ⟨Matrix.of fun D D' => ⟨_, pow_mem hδR (Gluing.loops (rowMap D) (rowMap D'))⟩, rfl⟩
    obtain ⟨G₀, hG₀⟩ := hmap
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, hG₀,
      ← R.subtype.map_det, ← R.subtype.map_adjugate]
    exact mul_mem (hinv _ (G₀.det).2) ((G₀.adjugate E F)).2
  refine Submodule.sum_mem _ fun X _ => smul_mem_integralHoms ?_ (diagram_mem_integralHoms _)
  exact prod_mem fun j _ => hentry _ _ _

end TL

end Canon

end
