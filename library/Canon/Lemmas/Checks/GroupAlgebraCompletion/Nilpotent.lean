import Canon.GroupTheory.GroupAlgebraCompletion
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RepresentationTheory.Basic

/-!
# The completed group algebra acts on nilpotent representations

A representation is nilpotent when it has a finite filtration on whose steps the group acts
trivially; this is so exactly when a power of the augmentation ideal acts as zero. So the
completed group algebra acts on every nilpotent representation.

## Main results

* `Checks.MalcevCompletion.hasLength_iff`.
* `Checks.MalcevCompletion.action`: the action of the completed group algebra.
* `Checks.MalcevCompletion.HasLength.tprod`: tensor products of nilpotent representations.
* `Checks.MalcevCompletion.finite_level`: for a finitely generated group the quotients by the powers
  of the augmentation ideal are finite-dimensional.
-/

noncomputable section

namespace Checks.MalcevCompletion

open Group Group.GroupAlgebraCompletion TensorProduct
open scoped TensorProduct

variable {k : Type*} [CommRing k] {G H : Type*} [Group G] [Group H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A representation has **nilpotent length at most `m`**: there is a filtration with `m` steps on
whose quotients the group acts trivially. -/
def HasLength (ρ : Representation k G V) (m : ℕ) : Prop :=
  ∃ F : ℕ → Submodule k V, Monotone F ∧ F 0 = ⊥ ∧ F m = ⊤ ∧
    ∀ i g, ∀ v ∈ F (i + 1), ρ g v - v ∈ F i

/-- An element `a` of the group algebra acts on a step as its augmentation, up to the step
before. -/
theorem asAlgebraHom_sub_mem {ρ : Representation k G V} {E F : Submodule k V}
    (h : ∀ g, ∀ v ∈ F, ρ g v - v ∈ E) (a : MonoidAlgebra k G) {v : V} (hv : v ∈ F) :
    ρ.asAlgebraHom a v - MonoidAlgebra.lift k k G (1 : G →* k) a • v ∈ E := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have e : ρ.asAlgebraHom (a + b) v - MonoidAlgebra.lift k k G (1 : G →* k) (a + b) • v =
        (ρ.asAlgebraHom a v - MonoidAlgebra.lift k k G (1 : G →* k) a • v) +
          (ρ.asAlgebraHom b v - MonoidAlgebra.lift k k G (1 : G →* k) b • v) := by
      rw [map_add, map_add, LinearMap.add_apply, add_smul]
      abel
    rw [e]
    exact add_mem ha hb
  | single g r =>
    have e : ρ.asAlgebraHom (MonoidAlgebra.single g r) v -
        MonoidAlgebra.lift k k G (1 : G →* k) (MonoidAlgebra.single g r) • v =
          r • (ρ g v - v) := by
      rw [Representation.asAlgebraHom_single, MonoidAlgebra.lift_single]
      simp [smul_sub]
    rw [e]
    exact E.smul_mem r (h g v hv)

/-- The element `g - 1` lies in the augmentation ideal. -/
theorem of_sub_one_mem (g : G) : MonoidAlgebra.of k G g - 1 ∈ augIdeal k G := by
  have h : MonoidAlgebra.lift k k G (1 : G →* k) (MonoidAlgebra.of k G g - 1) = 0 := by
    rw [map_sub, map_one (MonoidAlgebra.lift k k G (1 : G →* k)), MonoidAlgebra.lift_of]
    simp
  exact h

/-- The powers of the augmentation ideal decrease. -/
theorem augIdeal_pow_le {m n : ℕ} (h : m ≤ n) : augIdeal k G ^ n ≤ augIdeal k G ^ m :=
  Ideal.pow_le_pow_right h

/-- The vectors on which the `i`-th power of the augmentation ideal acts as zero. -/
def killed (ρ : Representation k G V) (i : ℕ) : Submodule k V where
  carrier := {v | ∀ a ∈ augIdeal k G ^ i, ρ.asAlgebraHom a v = 0}
  add_mem' {v w} hv hw a ha := by rw [map_add, hv a ha, hw a ha, add_zero]
  zero_mem' a _ := map_zero _
  smul_mem' c v hv a ha := by rw [map_smul, hv a ha, smul_zero]

/-- **A representation has nilpotent length at most `m` exactly when the `m`-th power of the
augmentation ideal acts as zero.** -/
theorem hasLength_iff {ρ : Representation k G V} {m : ℕ} :
    HasLength ρ m ↔ ∀ a ∈ augIdeal k G ^ m, ρ.asAlgebraHom a = 0 := by
  constructor
  · rintro ⟨F, hF', h0, hm, hF⟩ a ha
    have key : ∀ j i, ∀ a ∈ augIdeal k G ^ j, ∀ v ∈ F (i + j), ρ.asAlgebraHom a v ∈ F i := by
      intro j
      induction j with
      | zero =>
        intro i a _ v hv
        have hv' : v ∈ F i := hv
        refine (Submodule.sub_mem_iff_left _ ((F i).smul_mem _ hv')).1
          (asAlgebraHom_sub_mem (E := F i) (F := F i) (fun g w hw => ?_) a hv')
        cases i with
        | zero =>
          rw [h0, Submodule.mem_bot] at hw
          simp [hw]
        | succ i => exact hF' i.le_succ (hF i g w hw)
      | succ j ih =>
        intro i a ha v hv
        rw [Submodule.pow_succ] at ha
        induction ha using Submodule.mul_induction_on' with
        | mem_mul_mem x hx y hy =>
          rw [map_mul]
          refine ih i x hx _ ?_
          have h := asAlgebraHom_sub_mem (fun g w hw => hF (i + j) g w hw) y
            (show v ∈ F (i + j + 1) from hv)
          rwa [RingHom.mem_ker.1 hy, zero_smul, sub_zero] at h
        | add x _ y _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
    refine LinearMap.ext fun v => ?_
    have h := key m 0 a ha v (by rw [zero_add, hm]; exact Submodule.mem_top)
    rwa [h0, Submodule.mem_bot] at h
  · intro h
    refine ⟨killed ρ, fun i j hij v hv a ha => hv a (augIdeal_pow_le hij ha), ?_, ?_,
      fun i g v hv a ha => ?_⟩
    · refine eq_bot_iff.2 fun v hv => ?_
      have := hv 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      rwa [map_one] at this
    · exact eq_top_iff.2 fun v _ a ha => by rw [h a ha, LinearMap.zero_apply]
    · have := hv (a * (MonoidAlgebra.of k G g - 1)) (by
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul ha (of_sub_one_mem g))
      rw [map_mul, map_sub, map_one] at this
      simpa using this

/-- A nilpotent representation is nilpotent for every group that acts through it. -/
theorem HasLength.comp {ρ : Representation k H V} {m : ℕ} (h : HasLength ρ m) (f : G →* H) :
    HasLength (ρ.comp f : Representation k G V) m := by
  obtain ⟨F, hF', h0, hm, hF⟩ := h
  exact ⟨F, hF', h0, hm, fun i g => hF i (f g)⟩

/-- **The action of the completed group algebra** on a representation of nilpotent length at most
`m`. -/
def action (ρ : Representation k G V) {m : ℕ} (h : HasLength ρ m) :
    GroupAlgebraCompletion k G →ₐ[k] Module.End k V :=
  (Ideal.Quotient.liftₐ (augIdeal k G ^ m) ρ.asAlgebraHom (hasLength_iff.1 h)).comp (proj k G m)

/-- A representative modulo a power represents modulo every smaller power. -/
theorem proj_eq_mk_of_le {x : GroupAlgebraCompletion k G} {a : MonoidAlgebra k G} {m n : ℕ}
    (hmn : m ≤ n) (ha : proj k G n x = Ideal.Quotient.mk _ a) :
    proj k G m x = Ideal.Quotient.mk _ a := by
  induction hmn with
  | refl => exact ha
  | @step j _ ih =>
    refine ih ?_
    rw [show proj k G j x = transition k G j (proj k G (j + 1) x) from (x.2 j).symm, ha]
    rfl

/-- **An element acts as every element of the group algebra that represents it** modulo a power of
the augmentation ideal that is high enough. -/
theorem action_eq {ρ : Representation k G V} {m n : ℕ} (h : HasLength ρ m)
    {x : GroupAlgebraCompletion k G} {a : MonoidAlgebra k G} (hmn : m ≤ n)
    (ha : proj k G n x = Ideal.Quotient.mk _ a) : action ρ h x = ρ.asAlgebraHom a := by
  rw [action, AlgHom.comp_apply, proj_eq_mk_of_le hmn ha]
  rfl

/-- Elements of the group act as they do. -/
theorem action_of {ρ : Representation k G V} {m : ℕ} (h : HasLength ρ m) (a : MonoidAlgebra k G) :
    action ρ h (of k G a) = ρ.asAlgebraHom a :=
  action_eq h le_rfl rfl

/-- The action does not depend on the bound of the length. -/
theorem action_congr {ρ : Representation k G V} {m n : ℕ} (h : HasLength ρ m) (h' : HasLength ρ n) :
    action ρ h = action ρ h' := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G (max m n) x)
  rw [action_eq h (le_max_left m n) ha.symm, action_eq h' (le_max_right m n) ha.symm]

/-- Equivariant maps commute with the group algebra. -/
theorem asAlgebraHom_comm {ρ : Representation k G V} {σ : Representation k G W} {f : V →ₗ[k] W}
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (a : MonoidAlgebra k G) (v : V) :
    f (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g r =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf]

/-- Equivariant maps commute with the completed group algebra. -/
theorem action_comm {ρ : Representation k G V} {σ : Representation k G W} {f : V →ₗ[k] W}
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) {m n : ℕ} (h : HasLength ρ m) (h' : HasLength σ n)
    (x : GroupAlgebraCompletion k G) (v : V) : f (action ρ h x v) = action σ h' x (f v) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G (max m n) x)
  rw [action_eq h (le_max_left m n) ha.symm, action_eq h' (le_max_right m n) ha.symm,
    asAlgebraHom_comm hf]

/-- The group algebra acts through a homomorphism of groups. -/
theorem asAlgebraHom_mapDomain (ρ : Representation k H V) (f : G →* H) (a : MonoidAlgebra k G) :
    ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom k k f a) =
      Representation.asAlgebraHom (ρ.comp f : Representation k G V) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g r => simp [MonoidAlgebra.mapDomainAlgHom_apply, Representation.asAlgebraHom_single]

/-- A homomorphism of groups carries actions to actions. -/
theorem action_map {ρ : Representation k H V} {m : ℕ} (h : HasLength ρ m) (f : G →* H)
    (x : GroupAlgebraCompletion k G) :
    action ρ h (map k f x) = action (ρ.comp f : Representation k G V) (h.comp f) x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  have hf : proj k H m (map k f x) =
      Ideal.Quotient.mk _ (MonoidAlgebra.mapDomainAlgHom k k f a) := by
    change levelMap k f m (proj k G m x) = _
    rw [← ha]
    rfl
  rw [action_eq h le_rfl hf, action_eq (h.comp f) le_rfl ha.symm, asAlgebraHom_mapDomain]

/-- **Tensor products of nilpotent representations are nilpotent.** -/
theorem HasLength.tprod {ρ : Representation k G V} {σ : Representation k G W} {m n : ℕ}
    (h : HasLength ρ m) (h' : HasLength σ n) : HasLength (ρ.tprod σ) (m + n) := by
  obtain ⟨F, hF', h0, hm, hF⟩ := h
  obtain ⟨E, hE', h0', hn, hE⟩ := h'
  refine ⟨fun i => ⨆ p : {p : ℕ × ℕ // p.1 + p.2 ≤ i + 1},
    Submodule.map₂ (TensorProduct.mk k V W) (F p.1.1) (E p.1.2), fun i j hij => ?_, ?_, ?_,
    fun i g z hz => ?_⟩
  · exact iSup_le fun p => le_iSup_of_le ⟨p.1, p.2.trans (by omega)⟩ le_rfl
  · refine eq_bot_iff.2 (iSup_le fun p => Submodule.map₂_le.2 fun v hv w hw => ?_)
    have hp := p.2
    rcases Nat.eq_zero_or_pos p.1.1 with h | h
    · rw [h, h0, Submodule.mem_bot] at hv
      simp [hv]
    · rw [show p.1.2 = 0 by omega, h0', Submodule.mem_bot] at hw
      simp [hw]
  · refine eq_top_iff.2 (le_iSup_of_le ⟨(m, n), Nat.le_succ _⟩ ?_)
    rw [hm, hn, TensorProduct.map₂_mk_top_top_eq_top]
  · suffices H : (⨆ p : {p : ℕ × ℕ // p.1 + p.2 ≤ i + 1 + 1},
        Submodule.map₂ (TensorProduct.mk k V W) (F p.1.1) (E p.1.2)) ≤
        (⨆ p : {p : ℕ × ℕ // p.1 + p.2 ≤ i + 1},
          Submodule.map₂ (TensorProduct.mk k V W) (F p.1.1) (E p.1.2)).comap
            ((ρ.tprod σ) g - LinearMap.id) from H hz
    refine iSup_le fun p => Submodule.map₂_le.2 fun v hv w hw => ?_
    have hp := p.2
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.mk_apply,
      Representation.tprod_apply, TensorProduct.map_tmul]
    have e : ρ g v ⊗ₜ[k] σ g w - v ⊗ₜ[k] w =
        (ρ g v - v) ⊗ₜ[k] σ g w + v ⊗ₜ[k] (σ g w - w) := by
      rw [sub_tmul, tmul_sub]
      abel
    rw [e]
    refine add_mem ?_ ?_
    · rcases Nat.eq_zero_or_eq_succ_pred p.1.1 with h | h
      · rw [h, h0, Submodule.mem_bot] at hv
        simp [hv]
      · have hw' : σ g w ∈ E p.1.2 := by
          rcases Nat.eq_zero_or_eq_succ_pred p.1.2 with h' | h'
          · rw [h', h0', Submodule.mem_bot] at hw
            simp [hw]
          · rw [h'] at hw ⊢
            exact (Submodule.sub_mem_iff_left _ hw).1 (hE' (Nat.le_succ _) (hE _ g w hw))
        rw [h] at hv
        exact Submodule.mem_iSup_of_mem ⟨(p.1.1.pred, p.1.2), by simp only; omega⟩
          (Submodule.apply_mem_map₂ _ (hF _ g v hv) hw')
    · rcases Nat.eq_zero_or_eq_succ_pred p.1.2 with h | h
      · rw [h, h0', Submodule.mem_bot] at hw
        simp [hw]
      · rw [h] at hw
        exact Submodule.mem_iSup_of_mem ⟨(p.1.1, p.1.2.pred), by simp only; omega⟩
          (Submodule.apply_mem_map₂ _ hv (hE _ g w hw))

/-- Over a finitely generated group finitely many elements represent everything modulo a power of
the augmentation ideal. -/
theorem exists_fg_sup_eq_top (k : Type*) [CommRing k] (G : Type*) [Group G] [Group.FG G] (m : ℕ) :
    ∃ N : Submodule k (MonoidAlgebra k G), N.FG ∧
      N ⊔ (augIdeal k G ^ m).restrictScalars k = ⊤ := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := G)
  induction m with
  | zero =>
    refine ⟨⊥, Submodule.fg_bot, ?_⟩
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top, sup_top_eq]
  | succ m ih =>
    obtain ⟨N, hN, h⟩ := ih
    set Q : Submodule k (MonoidAlgebra k G) := (Submodule.span k {1} ⊔
      ⨆ s ∈ S, N.map (LinearMap.mulRight k (MonoidAlgebra.of k G s - 1))) with hQ
    have one : ∀ b : MonoidAlgebra k G, ∀ s ∈ S, b * (MonoidAlgebra.of k G s - 1) ∈
        Q ⊔ (augIdeal k G ^ (m + 1)).restrictScalars k := by
      intro b s hs
      obtain ⟨n, hn, j, hj, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : b ∈ _)
      rw [add_mul]
      refine Submodule.add_mem_sup (Submodule.mem_sup_right ?_) ?_
      · exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨n, hn, rfl⟩)
      · rw [Submodule.restrictScalars_mem, Submodule.pow_succ]
        exact Ideal.mul_mem_mul hj (of_sub_one_mem s)
    have all : ∀ g : G, ∀ b : MonoidAlgebra k G, b * (MonoidAlgebra.of k G g - 1) ∈
        Q ⊔ (augIdeal k G ^ (m + 1)).restrictScalars k := by
      intro g
      have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact fun b => one b s hs
      | one => exact fun b => by rw [map_one, sub_self, mul_zero]; exact zero_mem _
      | mul g g' _ _ hg hg' =>
        intro b
        have e : b * (MonoidAlgebra.of k G (g * g') - 1) =
            b * MonoidAlgebra.of k G g * (MonoidAlgebra.of k G g' - 1) +
              b * (MonoidAlgebra.of k G g - 1) := by
          rw [map_mul, mul_sub, mul_sub, mul_sub, mul_one, mul_one, mul_assoc]
          abel
        rw [e]
        exact add_mem (hg' _) (hg b)
      | inv g _ hg =>
        intro b
        have e : b * (MonoidAlgebra.of k G g⁻¹ - 1) =
            -(b * MonoidAlgebra.of k G g⁻¹ * (MonoidAlgebra.of k G g - 1)) := by
          rw [mul_sub, mul_sub, mul_assoc, ← map_mul, inv_mul_cancel, map_one, neg_sub,
            mul_one, mul_one]
        rw [e]
        exact neg_mem (hg _)
    refine ⟨Q, ?_, eq_top_iff.2 fun a _ => ?_⟩
    · exact (Submodule.fg_span_singleton 1).sup
        (Submodule.fg_biSup S _ fun s _ => hN.map _)
    · induction a using MonoidAlgebra.induction_linear with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
      | single g r =>
        have e : MonoidAlgebra.single g r =
            r • (1 * (MonoidAlgebra.of k G g - 1)) + r • (1 : MonoidAlgebra k G) := by
          rw [one_mul, smul_sub, sub_add_cancel]
          simp
        rw [e]
        refine add_mem (Submodule.smul_mem _ r (all g 1)) (Submodule.smul_mem _ r ?_)
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))

/-- **For a finitely generated group the quotients by the powers of the augmentation ideal are
finitely generated.** -/
theorem finite_level (k : Type*) [CommRing k] (G : Type*) [Group G] [Group.FG G] (m : ℕ) :
    Module.Finite k (Level k G m) := by
  obtain ⟨N, hN, h⟩ := exists_fg_sup_eq_top k G m
  refine ⟨?_⟩
  have e : (⊤ : Submodule k (Level k G m)) =
      N.map (Ideal.Quotient.mkₐ k (augIdeal k G ^ m)).toLinearMap := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn, j, hj, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : a ∈ _)
    refine ⟨n, hn, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, add_zero]
    rfl
  rw [e]
  exact hN.map _

end Checks.MalcevCompletion
