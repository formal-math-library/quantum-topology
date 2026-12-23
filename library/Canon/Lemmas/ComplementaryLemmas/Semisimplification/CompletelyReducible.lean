import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Flag
import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Projection
import Mathlib.RepresentationTheory.Semisimple

/-!
# The image of a semisimplification is completely reducible

Let `P(c)` be the parabolic subgroup of a cocharacter of `GL_n(k)`, minimal among those that contain
the image of a homomorphism `s`. The projection of `P(c)` to its Levi subgroup keeps the blocks of
equal weight. After this projection the spaces of equal weight are simple, because `P(c)` is
minimal. So `kⁿ` becomes a semisimple representation, and the image of the projected homomorphism is
completely reducible.

## Main results

* `ComplementaryLemmas.isSemisimpleRepresentation_of_graded`: a representation on the simple quotients of a
  filtration is semisimple.
* `ComplementaryLemmas.mem_levi_of_forall`: an element that keeps the spaces of equal weight lies in the
  Levi subgroup.
* `ComplementaryLemmas.isCompletelyReducibleSubgroup_of_isCompl`: a subgroup of `GL_n(k)` is completely
  reducible if each stable subspace has a stable complement.
* `ComplementaryLemmas.isCompletelyReducibleSubgroup_semisimplification`: the image of the
  semisimplification is completely reducible.
-/

open Matrix Matrix.GeneralLinearGroup Topology

namespace ComplementaryLemmas

section Graded

variable {k Γ V : Type*} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V]

/-- Let `r` be a representation with a stable increasing filtration `F`, and let `r'` act on
complements `D i` of `F i` in `F (i + 1)` as `r` acts on `F (i + 1) / F i`. If these quotients are
simple or zero, then `r'` is semisimple. -/
theorem isSemisimpleRepresentation_of_graded {r r' : Representation k Γ V}
    (F D : ℕ → Submodule k V) (h0 : F 0 = ⊥) {l : ℕ} (hl : F l = ⊤)
    (hDr : ∀ i g, ∀ v ∈ D i, r' g v ∈ D i)
    (hdisj : ∀ i, Disjoint (F i) (D i)) (hsup : ∀ i, F i ⊔ D i = F (i + 1))
    (hF : ∀ i g, ∀ v ∈ F i, r g v ∈ F i) (hr : ∀ i g, ∀ v ∈ D i, r g v - r' g v ∈ F i)
    (hs : ∀ i W, F i ≤ W → W ≤ F (i + 1) → (∀ g, ∀ v ∈ W, r g v ∈ W) → W = F i ∨ W = F (i + 1)) :
    r'.IsSemisimpleRepresentation := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have hD : ∀ i, F i ≤ ⨆ i, D i := fun i => by
    induction i with
    | zero => exact h0.trans_le bot_le
    | succ i ih => exact (hsup i).ge.trans (sup_le ih (le_iSup D i))
  let D' : ℕ → Subrepresentation r' := fun w => ⟨D w, fun g v hv => hDr w g v hv⟩
  have hatom : ∀ i, D i ≠ ⊥ → IsAtom (D' i) := fun i hi => by
    refine ⟨fun h => hi (congrArg Subrepresentation.toSubmodule h), fun U hU => ?_⟩
    have hUD : U.toSubmodule ≤ D i := hU.le
    have hst : ∀ g, ∀ v ∈ F i ⊔ U.toSubmodule, r g v ∈ F i ⊔ U.toSubmodule := by
      intro g v hv
      obtain ⟨f, hf, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      refine add_mem (Submodule.mem_sup_left (hF i g f hf)) ?_
      rw [← sub_add_cancel (r g u) (r' g u)]
      exact Submodule.add_mem_sup (hr i g u (hUD hu)) (U.apply_mem_toSubmodule g hu)
    rcases hs i _ le_sup_left ((sup_le_sup_left hUD _).trans (hsup i).le) hst with h | h
    · refine Subrepresentation.toSubmodule_injective (le_bot_iff.1 ?_)
      exact (hdisj i).le_bot.trans' (le_inf (le_sup_right.trans h.le) hUD)
    · refine absurd (le_antisymm hU.le fun v hv => ?_) hU.ne
      have h1 : v ∈ F i ⊔ U.toSubmodule := h.ge ((hsup i).le (Submodule.mem_sup_right hv))
      obtain ⟨f, hf, u, hu, huf⟩ := Submodule.mem_sup.1 h1
      have h2 : f = 0 := Submodule.disjoint_def.1 (hdisj i) f hf
        (by rw [eq_sub_of_add_eq huf]; exact sub_mem hv (hUD hu))
      rw [h2, zero_add] at huf
      rwa [← huf]
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := r')
  refine isSemisimpleModule_of_isSemisimpleModule_submodule (s := {w | D w ≠ ⊥})
    (p := fun w => e (D' w)) (fun w hw => ?_) (eq_top_iff.2 fun v _ => ?_)
  · have := isSimpleModule_iff_isAtom.2 ((e.isAtom_iff (D' w)).2 (hatom w hw))
    infer_instance
  · refine Submodule.iSup_induction D
      (motive := fun v => r'.asModuleEquiv.symm v ∈ ⨆ w ∈ {w | D w ≠ ⊥}, e (D' w))
      (hD l (hl.ge (Submodule.mem_top (x := r'.asModuleEquiv v)))) (fun w v hv => ?_) (zero_mem _)
      fun x y hx hy => add_mem hx hy
    by_cases hw : D w = ⊥
    · rw [hw, Submodule.mem_bot] at hv
      rw [hv]
      exact zero_mem _
    · exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw hv)

end Graded

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k]

/-- An element lies in the Levi subgroup of a cocharacter if it keeps the spaces of equal weight. -/
theorem mem_levi_of_forall {G : Subgroup (GL n k)} (c : Cocharacter G) {x : G}
    (h : ∀ i j, c.weight i ≠ c.weight j →
      ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k) i j = 0) : x ∈ c.levi := by
  rw [Cocharacter.levi, Subgroup.mem_centralizer_iff]
  rintro _ ⟨t, rfl⟩
  refine Subtype.ext ?_
  change c.conj * diagonalPow c.weight t * c.conj⁻¹ * (x : GL n k) =
    x * (c.conj * diagonalPow c.weight t * c.conj⁻¹)
  have h1 : diagonalPow c.weight t * (c.conj⁻¹ * x * c.conj) =
      c.conj⁻¹ * x * c.conj * diagonalPow c.weight t := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [Units.val_mul, Units.val_mul _ (diagonalPow c.weight t), coe_diagonalPow,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : c.weight i = c.weight j
    · rw [hij, mul_comm]
    · rw [h i j hij, mul_zero, zero_mul]
  calc c.conj * diagonalPow c.weight t * c.conj⁻¹ * x =
      c.conj * (diagonalPow c.weight t * (c.conj⁻¹ * x * c.conj)) * c.conj⁻¹ := by group
    _ = x * (c.conj * diagonalPow c.weight t * c.conj⁻¹) := by rw [h1]; group

/-- A subgroup of `GL_n(k)` is completely reducible if each stable subspace has a stable
complement. -/
theorem isCompletelyReducibleSubgroup_of_isCompl {H : Subgroup (⊤ : Subgroup (GL n k))}
    (h : ∀ U : Submodule k (n → k), (∀ x ∈ H, ∀ v ∈ U, (x : GL n k).1 *ᵥ v ∈ U) →
      ∃ U' : Submodule k (n → k), (∀ x ∈ H, ∀ v ∈ U', (x : GL n k).1 *ᵥ v ∈ U') ∧ IsCompl U U') :
    IsCompletelyReducibleSubgroup H := by
  intro c hc
  obtain ⟨r, p, hp, hpr, -⟩ := exists_rank c.weight
  have hst : ∀ i, ∀ x ∈ H, ∀ v ∈ flag c.conj p i, (x : GL n k).1 *ᵥ v ∈ flag c.conj p i :=
    fun i x hx => (mem_parabolic_iff_flag c hp).1 (hc hx) i
  choose E hE hFE using fun i => h (flag c.conj p i) (hst i)
  obtain ⟨μ, q, hq, hqr, hqF, hqE⟩ := exists_cocharacter r (flag c.conj p)
    (fun i => E i ⊓ flag c.conj p (i + 1)) (flag_zero _ _) (flag_eq_top _ hpr)
    (fun i _ => (hFE i).disjoint.mono_right inf_le_left) fun i _ => by
      rw [← sup_inf_assoc_of_le _ (flag_mono _ _ i.le_succ), (hFE i).sup_eq_top, top_inf_eq]
  refine ⟨μ, ?_, fun x hx => mem_levi_of_forall μ fun i j hij => ?_⟩
  · ext x
    rw [mem_parabolic_iff_flag μ hq, mem_parabolic_iff_flag c hp]
    refine forall_congr' fun i => ?_
    rcases le_or_gt i r with hi | hi
    · rw [hqF i hi]
    · rw [flag_eq_top _ fun j => (hqr j).trans hi, flag_eq_top _ fun j => (hpr j).trans hi]
  · have h1 : q i ≠ q j := fun h1 => hij (le_antisymm (not_lt.1 fun h2 => (((hq i j).2 h2).ne h1))
      (not_lt.1 fun h2 => (((hq j i).2 h2).ne' h1)))
    have h2 := (hqE (q j) (hqr j) (μ.conj.1 *ᵥ Pi.single j 1)).2 fun l hl => by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      exact Pi.single_eq_of_ne (fun h => hl (congrArg q h)) _
    have h3 := (hqE (q j) (hqr j) _).1 ⟨hE _ x hx _ h2.1, hst _ x hx _ h2.2⟩ i h1
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mulVec_single_one] at h3
    exact h3

/-- The representation on `kⁿ` of a group mapped to `GL_n(k)`. -/
def vectorRepresentation {Γ : Type*} [Group Γ] (s : Γ →* (⊤ : Subgroup (GL n k))) :
    Representation k Γ (n → k) :=
  (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
    ((Units.coeHom (Matrix n n k)).comp ((Subgroup.subtype _).comp s))

/-- Let the parabolic subgroup of `c` be minimal among those that contain the image of `s`, and let
`s'` be `s` followed by the projection to the Levi subgroup, which keeps the blocks of equal weight.
Then the image of `s'` is completely reducible. -/
theorem isCompletelyReducibleSubgroup_range {Γ : Type*} [Group Γ]
    {s s' : Γ →* (⊤ : Subgroup (GL n k))} {c : Cocharacter (⊤ : Subgroup (GL n k))}
    (hc : s.range ≤ c.parabolic)
    (hmin : ∀ μ : Cocharacter (⊤ : Subgroup (GL n k)), s.range ≤ μ.parabolic →
      μ.parabolic ≤ c.parabolic → μ.parabolic = c.parabolic)
    (hs' : ∀ g i j, (c.conj⁻¹ * (s' g : GL n k) * c.conj).1 i j =
      if c.weight i = c.weight j then (c.conj⁻¹ * (s g : GL n k) * c.conj).1 i j else 0) :
    IsCompletelyReducibleSubgroup s'.range := by
  obtain ⟨r, p, hp, hpr, -⟩ := exists_rank c.weight
  let D : ℕ → Submodule k (n → k) := fun i =>
    { carrier := {v | ∀ j, p j ≠ i → (c.conj⁻¹.1 *ᵥ v) j = 0}
      add_mem' := fun hv hw j hj => by
        rw [mulVec_add, Pi.add_apply, hv j hj, hw j hj, add_zero]
      zero_mem' := fun j _ => by rw [mulVec_zero, Pi.zero_apply]
      smul_mem' := fun a v hv j hj => by rw [mulVec_smul, Pi.smul_apply, hv j hj, smul_zero] }
  have hpw : ∀ i j, c.weight i = c.weight j ↔ p i = p j := fun i j => by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, hp, hp, and_comm]
  have hcoord : ∀ (x : GL n k) (v : n → k), c.conj⁻¹.1 *ᵥ (x.1 *ᵥ v) =
      (c.conj⁻¹ * x * c.conj).1 *ᵥ (c.conj⁻¹.1 *ᵥ v) := fun x v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]
  have hinv : ∀ v : n → k, c.conj⁻¹.1 *ᵥ (c.conj.1 *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have h : (vectorRepresentation s').IsSemisimpleRepresentation := by
    refine isSemisimpleRepresentation_of_graded (r := vectorRepresentation s) (flag c.conj p) D
      (flag_zero _ _) (flag_eq_top _ hpr) (fun i g v hv j hj => ?_) (fun i => ?_) (fun i => ?_)
      (fun i g => (mem_parabolic_iff_flag c hp).1 (hc ⟨g, rfl⟩) i) (fun i g v hv j hj => ?_)
      fun i W h1 h2 hW => eq_or_eq_of_minimal hc hmin hp (fun x hx => ?_) h1 h2
    · refine (congrFun (hcoord (s' g) v) j).trans (Finset.sum_eq_zero fun l _ => ?_)
      rcases eq_or_ne (p l) i with hl | hl
      · exact mul_eq_zero_of_left ((hs' g j l).trans (if_neg ((hpw j l).not.2 (hl ▸ hj)))) _
      · exact mul_eq_zero_of_right _ (hv l hl)
    · refine Submodule.disjoint_def.2 fun v hv hv' => ?_
      have h1 : c.conj⁻¹.1 *ᵥ v = 0 := funext fun j => by
        rcases eq_or_ne (p j) i with hj | hj
        · exact hv j hj.ge
        · exact hv' j hj
      rw [← one_mulVec v, ← Units.val_one, ← mul_inv_cancel c.conj, Units.val_mul, ← mulVec_mulVec,
        h1, mulVec_zero]
    · refine le_antisymm (sup_le (flag_mono _ _ i.le_succ) fun v hv j hj => hv j (by lia))
        fun v hv => ?_
      let u : n → k := fun j => if p j = i then (c.conj⁻¹.1 *ᵥ v) j else 0
      refine Submodule.mem_sup.2 ⟨v - c.conj.1 *ᵥ u, fun j hj => ?_, c.conj.1 *ᵥ u, fun j hj => ?_,
        sub_add_cancel _ _⟩
      · rw [mulVec_sub, hinv, Pi.sub_apply]
        rcases hj.eq_or_lt with hj | hj
        · exact sub_eq_zero.2 (if_pos hj.symm).symm
        · exact (congrArg₂ (· - ·) (hv j hj) (if_neg hj.ne')).trans (sub_zero 0)
      · rw [hinv]
        exact if_neg hj
    · refine (congrFun (mulVec_sub c.conj⁻¹.1 _ _) j).trans (sub_eq_zero.2 ?_)
      refine (congrFun (hcoord (s g) v) j).trans (Eq.trans ?_ (congrFun (hcoord (s' g) v) j).symm)
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases eq_or_ne (p l) i with hl | hl
      · refine congrArg (· * _) (Eq.trans ?_ (hs' g j l).symm)
        split_ifs with hw
        · rfl
        · have h1 : p l < p j := (hl.trans_le hj).lt_of_ne fun h => hw ((hpw j l).2 h.symm)
          exact hc ⟨g, rfl⟩ (neg_lt_neg_iff.2 ((hp l j).1 h1))
      · exact (mul_eq_zero_of_right _ (hv l hl)).trans (mul_eq_zero_of_right _ (hv l hl)).symm
    · obtain ⟨g, rfl⟩ := hx
      exact hW g
  refine isCompletelyReducibleSubgroup_of_isCompl fun U hU => ?_
  obtain ⟨U', hU'⟩ := h.exists_isCompl ⟨U, fun g v hv => hU _ ⟨g, rfl⟩ v hv⟩
  refine ⟨U'.toSubmodule, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩ v hv
    exact U'.apply_mem_toSubmodule g hv
  · exact ⟨disjoint_iff.2 (congrArg Subrepresentation.toSubmodule hU'.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subrepresentation.toSubmodule hU'.sup_eq_top)⟩

/-- The semisimplification of a homomorphism `s : Γ → GL_n(k)`, which is `s` followed by the
projection of a minimal parabolic subgroup containing its image to the Levi subgroup, has completely
reducible image. -/
theorem isCompletelyReducibleSubgroup_semisimplification {Γ : Type*} [Group Γ]
    (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k]
      ((⊤ : Subgroup (GL n k)) : Set (GL n k)))
    (s : Γ →* (⊤ : Subgroup (GL n k))) (c : Cocharacter (⊤ : Subgroup (GL n k)))
    (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, s g ∈ Q) c.parabolic) :
    IsCompletelyReducibleSubgroup ((c.levi.subtype.comp (Cocharacter.leviProjection c hL)).comp
      (s.codRestrict c.parabolic hc.1.2)).range := by
  refine isCompletelyReducibleSubgroup_range (s := s) (c := c) ?_ (fun μ h1 h2 => ?_)
    fun g i j => ?_
  · rintro _ ⟨g, rfl⟩
    exact hc.1.2 g
  · exact le_antisymm h2 (hc.2 ⟨⟨μ, rfl⟩, fun g => h1 ⟨g, rfl⟩⟩ h2)
  · have h1 : (c.conj⁻¹ * Cocharacter.limit c ⟨s g, hc.1.2 g⟩ * c.conj).1 =
        weightBlocks c.weight (c.conj⁻¹ * (s g : GL n k) * c.conj).1 := by
      rw [Units.val_mul, Units.val_mul, Cocharacter.coe_limit, Matrix.mul_assoc, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]
    exact congrFun (congrFun h1 i) j

end ComplementaryLemmas
