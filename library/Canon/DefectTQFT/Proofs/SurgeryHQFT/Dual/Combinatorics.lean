/-
The dual ribbon graph of a system of tetrahedra, without its embedding.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System

/-!
# The dual graph of a system

Every tetrahedron gives a coupon with its two incoming faces below and its two outgoing faces
above; every pair of glued faces and every free face gives a ribbon, directed from the
tetrahedron it leaves to the one it enters.

## Main definitions

* `DefectTQFT.TetraSystem.Arc`, `DefectTQFT.TetraSystem.arcOf`: the ribbons.
* `DefectTQFT.TetraSystem.dualGraph`: the ribbon graph.
* `DefectTQFT.TetraSystem.DualData`: objects at the faces and morphisms at the tetrahedra, with
  the colouring of the graph that they give.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- A face carries a ribbon when the strand leaves by it or it is free. -/
def IsArc (a : Fin T.card × Fin 4) : Prop :=
  T.outgoing a = true ∨ T.mate a = none

/-- The ribbons: outgoing faces and free faces. -/
abbrev Arc : Type := {a : Fin T.card × Fin 4 // T.IsArc a}

theorem isArc_getD {a : Fin T.card × Fin 4} (h : ¬ T.IsArc a) :
    T.IsArc ((T.mate a).getD a) := by
  simp only [IsArc, not_or] at h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h.2
  rw [hb, Option.getD_some]
  refine Or.inl ?_
  have := T.outgoing_mate hb
  cases hb' : T.outgoing b <;> simp_all

open Classical in
/-- The ribbon at a face. -/
def arcOf (a : Fin T.card × Fin 4) : T.Arc :=
  if h : T.IsArc a then ⟨a, h⟩ else ⟨(T.mate a).getD a, T.isArc_getD h⟩

theorem arcOf_of_isArc {a : Fin T.card × Fin 4} (h : T.IsArc a) : T.arcOf a = ⟨a, h⟩ :=
  dif_pos h

theorem arcOf_val_of_not {a b : Fin T.card × Fin 4} (h : ¬ T.IsArc a) (hb : T.mate a = some b) :
    (T.arcOf a).1 = b := by
  rw [arcOf, dif_neg h]
  simp [hb]

/-- A face is known from its ribbon and the end of the ribbon there. -/
theorem arcOf_injective {a b : Fin T.card × Fin 4} (h : T.arcOf a = T.arcOf b)
    (ho : T.outgoing a = T.outgoing b) : a = b := by
  by_cases ha : T.IsArc a <;> by_cases hb : T.IsArc b
  · exact congrArg Subtype.val ((T.arcOf_of_isArc ha).symm.trans (h.trans (T.arcOf_of_isArc hb)))
  · obtain ⟨hb₁, hb₂⟩ := not_or.1 hb
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hb₂
    have e : a = b' := by
      rw [← T.arcOf_val_of_not hb hb', ← h, T.arcOf_of_isArc ha]
    subst e
    exact absurd (T.mate_symm _ _ hb') fun hn => by
      rcases ha with ha | ha
      · exact hb₁ (ho ▸ ha)
      · simp [ha] at hn
  · obtain ⟨ha₁, ha₂⟩ := not_or.1 ha
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 ha₂
    have e : b = a' := by
      rw [← T.arcOf_val_of_not ha ha', h, T.arcOf_of_isArc hb]
    subst e
    exact absurd (T.mate_symm _ _ ha') fun hn => by
      rcases hb with hb | hb
      · exact ha₁ (ho.symm ▸ hb)
      · simp [hb] at hn
  · obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (not_or.1 ha).2
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hb).2
    have e : a' = b' := by rw [← T.arcOf_val_of_not ha ha', h, T.arcOf_val_of_not hb hb']
    have h₁ := T.mate_symm _ _ ha'
    rw [e, T.mate_symm _ _ hb'] at h₁
    exact (Option.some.inj h₁).symm

/-- The numbering of the ribbons. -/
def arcEquiv : T.Arc ≃ Fin (Nat.card T.Arc) :=
  Finite.equivFin _

/-- The face on the side `top` of the coupon of a tetrahedron, left for `0` and right for `1`:
incoming faces below, outgoing ones above. -/
def port (t : Fin T.card) (top : Bool) (i : Fin 2) : Fin 4 :=
  if T.positive t == top then ![1, 3] i else ![2, 0] i

theorem outgoing_port (t : Fin T.card) (top : Bool) (i : Fin 2) :
    T.outgoing (t, T.port t top i) = top := by
  cases hp : T.positive t <;> cases top <;> fin_cases i <;>
    simp [outgoing, port, hp, DualModel.isUpper]

theorem port_injective {t : Fin T.card} {top top' : Bool} {i i' : Fin 2}
    (h : T.port t top i = T.port t top' i') : top = top' ∧ i = i' := by
  cases hp : T.positive t <;> cases top <;> cases top' <;> fin_cases i <;> fin_cases i' <;>
    simp [port, hp] at h ⊢

theorem exists_port (a : Fin T.card × Fin 4) :
    ∃ i, T.port a.1 (T.outgoing a) i = a.2 := by
  obtain ⟨t, j⟩ := a
  cases hp : T.positive t <;> fin_cases j <;>
    simp [Fin.exists_fin_two, port, outgoing, hp, DualModel.isUpper]

/-- The end of its ribbon at a face on the side `top` of a coupon: ribbons run upwards. -/
def baseAt (t : Fin T.card) (top : Bool) (i : Fin 2) : Fin (Nat.card T.Arc) × Bool :=
  (T.arcEquiv (T.arcOf (t, T.port t top i)), !top)

theorem baseAt_injective {t t' : Fin T.card} {top top' : Bool} {i i' : Fin 2}
    (h : T.baseAt t top i = T.baseAt t' top' i') : t = t' ∧ top = top' ∧ i = i' := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have htop : top = top' := by simpa [baseAt] using h₂
  subst htop
  have := T.arcOf_injective (T.arcEquiv.injective h₁) (by rw [T.outgoing_port, T.outgoing_port])
  obtain ⟨rfl, hp⟩ := Prod.ext_iff.1 this
  exact ⟨rfl, rfl, (T.port_injective hp).2⟩

/-- The dual ribbon graph. -/
def dualGraph : RibbonGraphB where
  ribbons := Nat.card T.Arc
  coupons := T.card
  dir _ := true
  annular _ := false
  legs t top := [T.baseAt t top 0, T.baseAt t top 1]
  legs_nodup t top := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    exact fun h => absurd (T.baseAt_injective h).2.2 (by decide)
  legs_disjoint t top t' top' hne := by
    intro b hb hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    rcases hb with rfl | rfl <;> rcases hb' with hb' | hb' <;>
      exact hne (Prod.ext (T.baseAt_injective hb').1 (T.baseAt_injective hb').2.1)
  annular_not_leg := by simp

theorem mem_legs_iff {b : Fin T.dualGraph.ribbons × Bool} {t : Fin T.dualGraph.coupons}
    {top : Bool} : b ∈ T.dualGraph.legs t top ↔ ∃ i, b = T.baseAt t top i := by
  rw [Fin.exists_fin_two]
  exact List.mem_cons.trans (or_congr Iff.rfl List.mem_singleton)

/-- The free bases are the ends at the free faces. -/
theorem isFree_iff {b : Fin T.dualGraph.ribbons × Bool} :
    T.dualGraph.IsFree b ↔
      ∃ a, T.mate a = none ∧ b = (T.arcEquiv (T.arcOf a), T.outgoing a) := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨⟨a, ha⟩, hr⟩ := T.arcEquiv.surjective b.1
    cases hm : T.mate a with
    | none =>
      refine ⟨a, hm, Prod.ext (by rw [T.arcOf_of_isArc ha, hr]) ?_⟩
      by_contra hne
      obtain ⟨i, hi⟩ := T.exists_port a
      refine h a.1 (T.outgoing a) (T.mem_legs_iff.2 ⟨i, Prod.ext ?_ ?_⟩)
      · show b.1 = T.arcEquiv (T.arcOf (a.1, _))
        rw [hi, Prod.mk.eta, T.arcOf_of_isArc ha, hr]
      · show b.2 = !T.outgoing a
        revert hne
        cases b.2 <;> cases T.outgoing a <;> simp
    | some a' =>
      exfalso
      have hout : T.outgoing a = true := ha.resolve_right (by simp [hm])
      have hout' : T.outgoing a' = false := by simpa [hout] using T.outgoing_mate hm
      have hna' : ¬ T.IsArc a' := by
        simp [IsArc, hout', T.mate_symm _ _ hm]
      have he : T.arcOf a' = ⟨a, ha⟩ :=
        Subtype.ext (T.arcOf_val_of_not hna' (T.mate_symm _ _ hm))
      cases hb : b.2
      · obtain ⟨i, hi⟩ := T.exists_port a
        refine h a.1 true (T.mem_legs_iff.2 ⟨i, Prod.ext ?_ (by simp [baseAt, hb])⟩)
        show b.1 = T.arcEquiv (T.arcOf (a.1, _))
        rw [← hout, hi, Prod.mk.eta, T.arcOf_of_isArc ha, hr]
      · obtain ⟨i, hi⟩ := T.exists_port a'
        refine h a'.1 false (T.mem_legs_iff.2 ⟨i, Prod.ext ?_ (by simp [baseAt, hb])⟩)
        show b.1 = T.arcEquiv (T.arcOf (a'.1, _))
        rw [← hout', hi, Prod.mk.eta, he, hr]
  · rintro ⟨a, hm, rfl⟩
    refine ⟨rfl, fun t top hmem => ?_⟩
    obtain ⟨i, hi⟩ := T.mem_legs_iff.1 hmem
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hi
    have htop : T.outgoing a = !top := h₂
    have e := T.arcEquiv.injective h₁
    rw [T.arcOf_of_isArc (Or.inr hm)] at e
    by_cases hs : T.IsArc (t, T.port t top i)
    · rw [T.arcOf_of_isArc hs] at e
      have h₃ := T.outgoing_port t top i
      rw [← Subtype.mk.inj e, htop] at h₃
      simp at h₃
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hs).2
      have e' := congrArg Subtype.val e
      rw [T.arcOf_val_of_not hs hc] at e'
      have h₄ : T.mate a = some (t, T.port t top i) := T.mate_symm _ _ (hc.trans (congrArg some e'.symm))
      simp [hm] at h₄

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Objects at the faces, equal on glued faces, and a morphism at every tetrahedron from the two
incoming to the two outgoing faces. -/
structure DualData where
  /-- The object at a face. -/
  obj : Fin T.card × Fin 4 → C
  obj_mate : ∀ a b, T.mate a = some b → obj a = obj b
  /-- The morphism at a tetrahedron. -/
  coupon : ∀ t, obj (t, T.port t false 0) ⊗ obj (t, T.port t false 1) ⟶
    obj (t, T.port t true 0) ⊗ obj (t, T.port t true 1)

variable {T C} [RightRigidCategory C]

omit [RightRigidCategory C] in
theorem DualData.obj_arcOf (d : T.DualData C) (a : Fin T.card × Fin 4) :
    d.obj (T.arcOf a).1 = d.obj a := by
  by_cases h : T.IsArc a
  · rw [T.arcOf_of_isArc h]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (not_or.1 h).2
    rw [T.arcOf_val_of_not h hb, d.obj_mate a b hb]

/-- The object of the ribbon at a base of a coupon is the object of the face. -/
theorem DualData.baseColour_eq (d : T.DualData C) (t : Fin T.card) (top : Bool) :
    T.dualGraph.baseColour (fun r => d.obj (T.arcEquiv.symm r).1) t top =
      d.obj (t, T.port t top 0) ⊗ d.obj (t, T.port t top 1) := by
  cases top <;>
    simp [RibbonGraphB.baseColour, dualGraph, tensorList, legColour, upward, baseAt, obj_arcOf]

/-- The colouring of the dual graph. -/
def DualData.colouring (d : T.DualData C) : T.dualGraph.Colouring C where
  ribbon r := d.obj (T.arcEquiv.symm r).1
  coupon t := eqToHom (d.baseColour_eq t false) ≫ d.coupon t ≫ eqToHom (d.baseColour_eq t true).symm

end DefectTQFT.TetraSystem

end
