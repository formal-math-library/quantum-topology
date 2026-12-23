import Canon.Bridge.Proofs.Clasper.SlabCommutator.Sides
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Event
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Base
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Levels
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SideMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transfer
import Canon.Other.Proofs.Lemmas.GroupTheory.CentralLevels
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# The groups of tangles up to congruence

Stacking makes a group of the classes of slab tangles modulo box moves of weight at least `N`.
The classes congruent to the straight tangle modulo weight `a` form the `a`-th level, a normal
subgroup; everything commutes with the `a`-th level up to the next one.

## Main definitions

* `Canon.SlabTangle.Classes`, `Canon.SlabTangle.cls`, `Canon.SlabTangle.project`;
* `Canon.SlabTangle.level`: the classes congruent to the straight tangle modulo a weight.

## Main results

* `Canon.SlabTangle.IsCongruent.stackOn_comm`: a tangle trivial modulo weight `a` commutes with
  every tangle modulo weight `a + 1`;
* `Canon.SlabTangle.commutator_top_level_le`: the same for the levels.
-/

noncomputable section

open Set

namespace Canon.SlabTangle

variable {n h : ℕ}

/-- A box move of a weight is one of every smaller weight. -/
theorem IsBoxMove.of_le {v w : ℕ} (hvw : v ≤ w) {γ γ' : SlabTangle n h}
    (hm : IsBoxMove w γ γ') : IsBoxMove v γ γ' := by
  obtain ⟨N, t, obst, X, e, ht, ho, hw, hX, hI⟩ := hm
  exact ⟨N, t, obst, X, e, ht, ho, hvw.trans hw, hX, hI⟩

/-- Congruence modulo a weight implies congruence modulo every smaller weight. -/
theorem IsCongruent.of_le {v w : ℕ} (hvw : v ≤ w) {γ γ' : SlabTangle n h}
    (hc : IsCongruent w γ γ') : IsCongruent v γ γ' :=
  Relation.EqvGen.mono (fun _ _ hr => hr.imp_left (IsBoxMove.of_le hvw)) _ _ hc

/-- Congruence modulo a weight, as a setoid. -/
def congruenceSetoid (n h N : ℕ) : Setoid (SlabTangle n h) :=
  ⟨IsCongruent N, Relation.EqvGen.is_equivalence _⟩

/-- The tangles up to congruence modulo weight `N`. -/
def Classes (n h N : ℕ) : Type := Quotient (congruenceSetoid n h N)

/-- The class of a tangle. -/
def cls (N : ℕ) (γ : SlabTangle n h) : Classes n h N := Quotient.mk (congruenceSetoid n h N) γ

theorem cls_eq_iff {N : ℕ} {γ γ' : SlabTangle n h} :
    cls N γ = cls N γ' ↔ IsCongruent N γ γ' :=
  ⟨Quotient.exact, fun hc => Quotient.sound (s := congruenceSetoid n h N) hc⟩

theorem cls_surjective (N : ℕ) : Function.Surjective (cls (n := n) (h := h) N) :=
  fun q => Quotient.inductionOn q fun γ => ⟨γ, rfl⟩

theorem IsIsotopic.cls_congr {N : ℕ} {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') :
    cls N γ = cls N γ' :=
  cls_eq_iff.2 (hi.isCongruent N)

/-- Stacking makes the classes a monoid. -/
instance instMonoidClasses (N : ℕ) : Monoid (Classes n h N) where
  mul := Quotient.map₂ (sa := congruenceSetoid n h N) (sb := congruenceSetoid n h N)
    (sc := congruenceSetoid n h N) SlabTangle.stackOn fun _ _ ha _ _ hb => ha.stackOn hb
  one := cls N (straight n h)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact (stackOn_assoc a b c).cls_congr
  one_mul := by
    rintro ⟨a⟩
    exact (straight_stackOn a).cls_congr
  mul_one := by
    rintro ⟨a⟩
    exact (stackOn_straight a).cls_congr

theorem cls_stackOn (N : ℕ) (γ γ' : SlabTangle n h) :
    cls N (γ.stackOn γ') = cls N γ * cls N γ' := rfl

theorem cls_straight (N : ℕ) : cls N (straight n h) = 1 := rfl

theorem IsStraight.isIsotopic {σ : SlabTangle n h} (hσ : σ.IsStraight) :
    σ.IsIsotopic (straight n h) :=
  isIsotopic_of_image_eq fun i => image_congr fun t ht => (hσ i t ht).symm

/-- A move with given data multiplies the class on the left by one class, up to heavier moves. -/
theorem exists_left_factor {N : ℕ} (d : MoveData n h N) :
    ∃ c : SlabTangle n h, ∀ γ γ', IsDataMove d γ γ' →
      IsCongruent (d.weight + 1) γ' (c.stackOn γ) := by
  obtain ⟨s, hs⟩ := exists_isGlue_stackOn_right n h
  by_cases hd : ∃ γw γw' : SlabTangle n h, IsDataMove d γw γw'
  · obtain ⟨γw, γw', hw⟩ := hd
    obtain ⟨c, hc⟩ := exists_glued_move s hw
    refine ⟨c, fun γ γ' hγ => ?_⟩
    obtain ⟨γ₀, δ₀, hi, hd₀, hcg⟩ := hc _ γ (hs γ) fun σ hσ =>
      .trans _ _ _ (hσ.isIsotopic.stackOn (.refl γ)) (straight_stackOn γ)
    exact .trans _ _ _ (hγ.isCongruent hd₀ (.symm _ _ hi)) hcg
  · exact ⟨straight n h, fun γ γ' hγ => absurd ⟨γ, γ', hγ⟩ hd⟩

/-- A move with given data multiplies the class on the right by one class, up to heavier moves. -/
theorem exists_right_factor {N : ℕ} (d : MoveData n h N) :
    ∃ c : SlabTangle n h, ∀ γ γ', IsDataMove d γ γ' →
      IsCongruent (d.weight + 1) γ' (γ.stackOn c) := by
  obtain ⟨s, hs⟩ := exists_isGlue_stackOn_left n h
  by_cases hd : ∃ γw γw' : SlabTangle n h, IsDataMove d γw γw'
  · obtain ⟨γw, γw', hw⟩ := hd
    obtain ⟨c, hc⟩ := exists_glued_move s hw
    refine ⟨c, fun γ γ' hγ => ?_⟩
    obtain ⟨γ₀, δ₀, hi, hd₀, hcg⟩ := hc _ γ (hs γ) fun σ hσ =>
      .trans _ _ _ ((IsIsotopic.stackOn (.refl γ) hσ.isIsotopic)) (stackOn_straight γ)
    exact .trans _ _ _ (hγ.isCongruent hd₀ (.symm _ _ hi)) hcg
  · exact ⟨straight n h, fun γ γ' hγ => absurd ⟨γ, γ', hγ⟩ hd⟩

theorem isUnit_classes {N : ℕ} (x : Classes n h N) : IsUnit x := by
  obtain ⟨C, -, -, hgen, hinv, -⟩ := exists_central_levels (cls := cls (n := n) (h := h) N)
    (k := N) (cls_surjective N) (fun w hw γ γ' hc => cls_eq_iff.2 (hc.of_le hw))
    (fun w _ _ hm => hm.symm) isCongruent_one (fun _ _ _ _ hm δ => hm.transfer δ)
    (fun M d => by
      obtain ⟨c, hc⟩ := exists_right_factor d
      exact ⟨cls N c, fun γ γ' hγ => ⟨_, hc γ γ' hγ, cls_stackOn N γ c⟩⟩)
    fun M d => by
      obtain ⟨c, hc⟩ := exists_left_factor d
      exact ⟨cls N c, fun γ γ' hγ => ⟨_, hc γ γ' hγ, cls_stackOn N c γ⟩⟩
  exact isUnit_of_closure_eq_top hgen
    (fun c hc => let ⟨u, hu⟩ := mem_iUnion.1 hc; hinv u c hu) x

/-- The classes form a group. -/
instance instGroupClasses (N : ℕ) : Group (Classes n h N) := groupOfIsUnit isUnit_classes

/-- The projection to the classes modulo a smaller weight. -/
def project {v N : ℕ} (hv : v ≤ N) : Classes n h N →* Classes n h v where
  toFun := Quotient.map (sa := congruenceSetoid n h N) (sb := congruenceSetoid n h v) id
    fun _ _ hc => IsCongruent.of_le hv hc
  map_one' := rfl
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    rfl

@[simp] theorem project_cls {v N : ℕ} (hv : v ≤ N) (γ : SlabTangle n h) :
    project hv (cls N γ) = cls v γ := rfl

/-- The classes congruent to the straight tangle modulo weight `a`. -/
def level (n h N a : ℕ) : Subgroup (Classes n h N) :=
  (project (n := n) (h := h) (min_le_right a N)).ker

instance level_normal (N a : ℕ) : (level n h N a).Normal := MonoidHom.normal_ker _

theorem cls_mem_level_iff {N a : ℕ} (ha : a ≤ N) {γ : SlabTangle n h} :
    cls N γ ∈ level n h N a ↔ IsCongruent a γ (straight n h) := by
  rw [level, MonoidHom.mem_ker, project_cls, ← cls_straight, cls_eq_iff, min_eq_left ha]

theorem level_eq_bot {N a : ℕ} (ha : N ≤ a) : level n h N a = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun q hq => ?_
  obtain ⟨γ, rfl⟩ := cls_surjective N q
  rw [level, MonoidHom.mem_ker, project_cls, ← cls_straight, cls_eq_iff, min_eq_right ha,
    ← cls_eq_iff] at hq
  exact hq

theorem level_one (N : ℕ) : level n h N 1 = ⊤ := by
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨γ, rfl⟩ := cls_surjective N q
  rw [level, MonoidHom.mem_ker, project_cls, ← cls_straight, cls_eq_iff]
  exact (isCongruent_one γ (straight n h)).of_le (min_le_left 1 N)

theorem level_antitone (N : ℕ) : Antitone (level n h N) := fun a b hab q hq => by
  obtain ⟨γ, rfl⟩ := cls_surjective N q
  rw [level, MonoidHom.mem_ker, project_cls, ← cls_straight, cls_eq_iff] at hq ⊢
  exact hq.of_le (min_le_min_right N hab)

/-- Tangles congruent modulo weight `a` differ by a central class modulo weight `a + 1`. -/
theorem IsCongruent.div_mem_center {a : ℕ} {γ γ' : SlabTangle n h} (hc : IsCongruent a γ γ') :
    cls (a + 1) γ' * (cls (a + 1) γ)⁻¹ ∈ Subgroup.center (Classes n h (a + 1)) := by
  induction hc with
  | rel γ γ' hr =>
    rcases hr with hr | hr
    · obtain ⟨M, d, hwd, hd⟩ := hr.exists_isDataMove
      obtain ⟨c, hc⟩ := exists_left_factor d
      obtain ⟨c', hc'⟩ := exists_right_factor d
      have key : ∀ ξ ξ' : SlabTangle n h, IsDataMove d ξ ξ' →
          cls (a + 1) ξ' = cls (a + 1) c * cls (a + 1) ξ ∧
            cls (a + 1) ξ' = cls (a + 1) ξ * cls (a + 1) c' := fun ξ ξ' hξ =>
        ⟨cls_eq_iff.2 ((hc ξ ξ' hξ).of_le (by omega)),
          cls_eq_iff.2 ((hc' ξ ξ' hξ).of_le (by omega))⟩
      obtain ⟨η, hη⟩ := hd.transfer (straight n h)
      have hcc : cls (a + 1) c = cls (a + 1) c' := by
        obtain ⟨h1, h2⟩ := key _ _ hη
        rw [h1, cls_straight, mul_one, one_mul] at h2
        exact h2
      rw [(key γ γ' hd).1, mul_inv_cancel_right]
      refine Subgroup.mem_center_iff.2 fun g => ?_
      obtain ⟨ξ, rfl⟩ := cls_surjective (a + 1) g
      obtain ⟨ξ', hξ'⟩ := hd.transfer ξ
      obtain ⟨h1, h2⟩ := key _ _ hξ'
      rw [h1, ← hcc] at h2
      exact h2.symm
    · rw [IsIsotopic.cls_congr (.rel _ _ hr), mul_inv_cancel]
      exact one_mem _
  | refl γ => rw [mul_inv_cancel]; exact one_mem _
  | symm γ γ' _ ih => simpa using inv_mem ih
  | trans γ γ' γ'' _ _ ih ih' => simpa [mul_assoc] using mul_mem ih' ih

/-- A tangle trivial modulo weight `a` commutes with every tangle modulo weight `a + 1`. -/
theorem IsCongruent.stackOn_comm {a : ℕ} {X : SlabTangle n h}
    (hX : IsCongruent a X (straight n h)) (Y : SlabTangle n h) :
    IsCongruent (a + 1) (X.stackOn Y) (Y.stackOn X) := by
  have hz := IsCongruent.div_mem_center (.symm _ _ hX)
  rw [cls_straight, inv_one, mul_one] at hz
  rw [← cls_eq_iff, cls_stackOn, cls_stackOn]
  exact ((Subgroup.mem_center_iff.1 hz) _).symm

/-- A commutator with a level lies in the next one. -/
theorem commutator_top_level_le (N a : ℕ) :
    ⁅(⊤ : Subgroup (Classes n h N)), level n h N a⁆ ≤ level n h N (a + 1) := by
  rcases le_or_gt N a with hN | hN
  · simp [level_eq_bot hN]
  refine Subgroup.commutator_le.2 fun x _ y hy => ?_
  obtain ⟨X, rfl⟩ := cls_surjective N x
  obtain ⟨Y, rfl⟩ := cls_surjective N y
  have hc := (cls_mem_level_iff hN.le).1 hy
  rw [level, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
    project_cls, project_cls, ← cls_stackOn, ← cls_stackOn, cls_eq_iff,
    min_eq_left (show a + 1 ≤ N from hN)]
  exact .symm _ _ (hc.stackOn_comm X)

/-- The three subgroup lemma modulo a normal subgroup. -/
theorem commutator_commutator_le_of_rotate {G : Type*} [Group G] {H₁ H₂ H₃ K : Subgroup G}
    [K.Normal] (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ K) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ K) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ K := by
  rw [← QuotientGroup.ker_mk' K, ← Subgroup.map_eq_bot_iff] at h1 h2 ⊢
  simp only [Subgroup.map_commutator] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

variable {G : Type*} [Group G]

end Canon.SlabTangle
