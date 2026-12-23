import Canon.Jacobi.Union
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueLoops
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.LMO.UnionGraft

/-!
# Contraction in stages

Contracting legs in two stages is contracting them at once, whatever the value of a circle.
Contracting each side of a disjoint union by itself is contracting the union.

## Main results

* `FiniteTypeFoundations.contract_contract`.
* `FiniteTypeFoundations.contract_union`.
* `FiniteTypeFoundations.contract_id`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] (δ : R)

section stages

variable {L : Type*} [DecidableEq L] (m₁ : L → L) (m₂ : {l : L // m₁ l = l} → {l : L // m₁ l = l})

/-- The map of legs that acts as `m₁` on the legs that it moves and as `m₂` on the others. -/
def joinInv (l : L) : L :=
  if h : m₁ l = l then (m₂ ⟨l, h⟩).1 else m₁ l

/-- On a leg left alone by the first map the joined map is the second one. -/
theorem joinInv_of_fixed (x : {l : L // m₁ l = l}) : joinInv m₁ m₂ x.1 = (m₂ x).1 :=
  dif_pos x.2

/-- On a leg moved by the first map the joined map is the first one. -/
theorem joinInv_of_ne {l : L} (h : m₁ l ≠ l) : joinInv m₁ m₂ l = m₁ l :=
  dif_neg h

variable {m₁ m₂}

/-- The join of two involutions is an involution. -/
theorem joinInv_joinInv (h₁ : ∀ l, m₁ (m₁ l) = l) (h₂ : ∀ x, m₂ (m₂ x) = x) (l : L) :
    joinInv m₁ m₂ (joinInv m₁ m₂ l) = l := by
  by_cases h : m₁ l = l
  · rw [show l = (⟨l, h⟩ : {l : L // m₁ l = l}).1 from rfl, joinInv_of_fixed, joinInv_of_fixed, h₂]
  · rw [joinInv_of_ne m₁ m₂ h, joinInv_of_ne m₁ m₂ (by rw [h₁]; exact fun e => h e.symm), h₁]

/-- The legs fixed by the join are the legs that both maps fix. -/
def joinInvFixed : {l : L // joinInv m₁ m₂ l = l} ≃ {x : {l : L // m₁ l = l} // m₂ x = x} where
  toFun l := ⟨⟨l.1, by
      by_contra h
      exact h ((joinInv_of_ne m₁ m₂ h).symm.trans l.2)⟩,
    Subtype.ext ((joinInv_of_fixed m₁ m₂ _).symm.trans l.2)⟩
  invFun x := ⟨x.1.1, (joinInv_of_fixed m₁ m₂ x.1).trans (congrArg Subtype.val x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Type*} [DecidableEq V] [Finite V] [Fintype L]
  (h₁ : ∀ l, m₁ (m₁ l) = l) (h₂ : ∀ x, m₂ (m₂ x) = x)

include h₁ h₂

/-- The circles of the joined gluing. -/
theorem glueLoops_joinInv (G : Diagram V L) :
    G.glueLoops (joinInv m₁ m₂) =
      G.glueLoops m₁ + (G.glue m₁ (G.glueValid_of_involutive h₁)).glueLoops m₂ := by
  refine glueLoops_two_stage G (G.glue m₁ (G.glueValid_of_involutive h₁))
    (joinInv_joinInv h₁ h₂) h₁ h₂ (fun l => ?_) (glueIncl m₁) (glueIncl_injective m₁)
    (legMap_glueIncl m₁) (fun z hz => ⟨glueRestrict m₁ z hz, glueIncl_glueRestrict m₁ z hz⟩)
    (fun a => glueIncl_glue_pair G _ a) ?_
  · by_cases h : m₁ l = l
    · exact Or.inl h
    · exact Or.inr (joinInv_of_ne m₁ m₂ h).symm
  · rintro (q | x)
    · rfl
    · exact congrArg Sum.inr (joinInv_of_fixed m₁ m₂ x).symm

/-- The graph of the joined gluing. -/
theorem glue_joinInv (G : Diagram V L) :
    G.glue (joinInv m₁ m₂) (G.glueValid_of_involutive (joinInv_joinInv h₁ h₂)) =
      ((G.glue m₁ (G.glueValid_of_involutive h₁)).glue m₂
        ((G.glue m₁ _).glueValid_of_involutive h₂)).relabelLegs joinInvFixed.symm := by
  refine G.glue_eq_map_of_reach (joinInv_joinInv h₁ h₂) _ _ _ fun a => ?_
  have hincl : ∀ b : HalfEdge V {x // m₂ x = x},
      glueIncl (joinInv m₁ m₂) (legEquiv V joinInvFixed.symm b) =
        glueIncl m₁ (glueIncl m₂ b) := by
    rintro (q | x) <;> rfl
  rw [hincl, hincl, glueIncl_glue_pair]
  refine reach_two_stage G (G.glue m₁ (G.glueValid_of_involutive h₁)) (m₂ := m₁) (m' := m₂) ?_
    (glueIncl m₁) (fun b => glueIncl_glue_pair G _ b) ?_ (reach_glueEnd _ m₂ _)
  · intro l
    by_cases h : m₁ l = l
    · exact Or.inl h
    · exact Or.inr (joinInv_of_ne m₁ m₂ h).symm
  · rintro (q | x)
    · rfl
    · exact congrArg Sum.inr (joinInv_of_fixed m₁ m₂ x).symm

omit [DecidableEq V] [Finite V] in
/-- **Contracting in two stages is contracting at once.** -/
theorem contract_contract (x : Space R L) :
    Space.contract R δ m₂ h₂ (Space.contract R δ m₁ h₁ x) =
      Space.relabelLegs R joinInvFixed
        (Space.contract R δ (joinInv m₁ m₂) (joinInv_joinInv h₁ h₂) x) := by
  refine LinearMap.congr_fun (f := (Space.contract R δ m₂ h₂).comp (Space.contract R δ m₁ h₁))
    (g := (Space.relabelLegs R joinInvFixed).comp
      (Space.contract R δ (joinInv m₁ m₂) (joinInv_joinInv h₁ h₂)))
    (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.contract_of, Space.contract_of,
    map_smul, map_smul, Space.contract_cls, smul_smul, ← pow_add, glueLoops_joinInv h₁ h₂,
    glue_joinInv h₁ h₂ G, ← Space.relabelLegs_cls, Space.relabelLegs_relabelLegs,
    Equiv.symm_trans_self, LMO.relabelLegs_refl]

end stages

section union

variable {L M : Type*} [DecidableEq L] [DecidableEq M] {m : L → L} {n : M → M}

/-- The legs left alone side by side. -/
def sumInvFixed : {l // m l = l} ⊕ {l // n l = l} ≃ {z : L ⊕ M // Sum.map m n z = z} where
  toFun := Sum.elim (fun x => ⟨Sum.inl x.1, congrArg Sum.inl x.2⟩)
    fun y => ⟨Sum.inr y.1, congrArg Sum.inr y.2⟩
  invFun
    | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, Sum.inl_injective h⟩
    | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, Sum.inr_injective h⟩
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by rintro ⟨x | y, h⟩ <;> rfl

omit [DecidableEq L] [DecidableEq M] in
/-- Maps side by side of two involutions are an involution. -/
theorem sumMap_sumMap (hm : ∀ l, m (m l) = l) (hn : ∀ l, n (n l) = l) (z : L ⊕ M) :
    Sum.map m n (Sum.map m n z) = z := by
  rcases z with l | l <;> simp [hm, hn]

variable [Fintype L] [Fintype M] (hm : ∀ l, m (m l) = l) (hn : ∀ l, n (n l) = l)

include hm hn

/-- The glued disjoint union. -/
theorem glue_sum {V W : Type*} [DecidableEq V] [DecidableEq W] [Finite V] [Finite W]
    (D : Diagram V L) (E : Diagram W M) :
    (D.sum E).glue (Sum.map m n) ((D.sum E).glueValid_of_involutive (sumMap_sumMap hm hn)) =
      ((D.glue m (D.glueValid_of_involutive hm)).sum
        (E.glue n (E.glueValid_of_involutive hn))).relabelLegs sumInvFixed := by
  refine (D.sum E).glue_eq_map_of_reach (sumMap_sumMap hm hn) _ _ _ fun a => ?_
  obtain ⟨x | y, rfl⟩ := (sumEquiv V W _ _).surjective a
  · have hincl : ∀ z : HalfEdge V {l // m l = l},
        glueIncl (Sum.map m n) (legEquiv (V ⊕ W) sumInvFixed (sumEquiv V W _ _ (Sum.inl z))) =
          sumEquiv V W L M (Sum.inl (glueIncl m z)) := by
      rintro (q | l) <;> rfl
    rw [sum_pair_inl, hincl, hincl, glueIncl_glue_pair]
    exact (reach_sum_inl_iff D E m n _ _).mpr ⟨_, rfl, reach_glueEnd _ _ _⟩
  · have hincl : ∀ z : HalfEdge W {l // n l = l},
        glueIncl (Sum.map m n) (legEquiv (V ⊕ W) sumInvFixed (sumEquiv V W _ _ (Sum.inr z))) =
          sumEquiv V W L M (Sum.inr (glueIncl n z)) := by
      rintro (q | l) <;> rfl
    rw [sum_pair_inr, hincl, hincl, glueIncl_glue_pair]
    exact (reach_sum_inr_iff D E m n _ _).mpr ⟨_, rfl, reach_glueEnd _ _ _⟩

/-- **Contracting each side of a disjoint union by itself.** -/
theorem contract_union (x : Space R L) (y : Space R M) :
    Space.contract R δ (Sum.map m n) (sumMap_sumMap hm hn) (Space.union R x y) =
      Space.relabelLegs R sumInvFixed
        (Space.union R (Space.contract R δ m hm x) (Space.contract R δ n hn y)) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof a D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd p q hp hq => simp only [map_add, hp, hq]
    | hsmul r p hp => simp only [map_smul, hp]
    | hof b E =>
      rw [← cls_fin a D, ← cls_fin b E, Space.union_cls_cls, Space.contract_cls,
        Space.contract_cls, Space.contract_cls, glueLoops_sum D E m n hm hn, glue_sum hm hn,
        ← Space.relabelLegs_cls]
      simp only [map_smul, LinearMap.smul_apply, Space.union_cls_cls, smul_smul, pow_add]
      rw [mul_comm]

end union

/-- Contracting along the identity only renames. -/
theorem contract_id {L : Type*} [DecidableEq L] [Fintype L] (x : Space R L) :
    Space.contract R δ id (fun _ => rfl) x =
      Space.relabelLegs R (Equiv.subtypeUnivEquiv fun _ => rfl).symm x := by
  refine LinearMap.congr_fun (f := Space.contract R δ (id : L → L) fun _ => rfl)
    (g := Space.relabelLegs R (Equiv.subtypeUnivEquiv fun _ => rfl).symm)
    (Space.hom_ext fun n G => ?_) x
  have hloops : G.glueLoops (id : L → L) = 0 := by
    rw [glueLoops_eq_ncard_loopClasses fun _ => rfl]
    suffices h : loopClasses G (id : L → L) = ∅ by rw [h, Set.ncard_empty]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz z (Reach.refl G _ z) (by rcases z with a | l <;> rfl)
  rw [Space.contract_of, Space.relabelLegs_of, hloops, pow_zero, one_smul, ← cls_fin]
  refine congrArg (fun D : Diagram (Fin n) _ => D.cls R) ?_
  refine G.glue_eq_map_of_reach (fun _ => rfl) _ _ _ fun a => ?_
  have hincl : ∀ b : HalfEdge (Fin n) L, glueIncl (id : L → L)
      (legEquiv (Fin n) (Equiv.subtypeUnivEquiv fun _ => rfl).symm b) = b := by
    rintro (q | l) <;> rfl
  rw [hincl, hincl]
  exact reach_pair G _ a

end FiniteTypeFoundations

end
