/-
The configurations of a diagram on a knot as embeddings of its vertices.
-/
import Canon.Lemmas.Jacobi.Convergence.Form
import Mathlib.Order.Circular.ZMod
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Configurations of a diagram on a knot

A configuration on a knot `K : S¹ → ℝ³` is an injection of the vertices of a diagram into space
whose restriction to the univalent vertices factors through `K`, the cyclic order of the univalent
vertices being the one of their points on the circle.  With the circle cut at one point these are
the elements of `Jacobi.Diagram.knotConfigurationDomain`.

## Main results

* `Checks.KnotIntegral.bijOn_knotPosition`: the two descriptions agree.
* `Checks.KnotIntegral.isOpen_circleConfigurations`: the configurations form an open subset of the
  product of the circles and of the copies of space.
-/

open Set

noncomputable section

namespace Checks.KnotIntegral

open Jacobi.Convergence (Space)

/-- The circle of length `2π`. -/
abbrev Circle : Type := AddCircle (2 * Real.pi)

/-- A turn is positive. -/
local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {t s : ℕ}

/-- Three points of the circle with parameters in one period are in cyclic order exactly when a
rotation of the three parameters increases. -/
theorem sbtw_coe_iff {a b c : ℝ} (ha : a ∈ Ico 0 (2 * Real.pi)) (hb : b ∈ Ico 0 (2 * Real.pi))
    (hc : c ∈ Ico 0 (2 * Real.pi)) :
    sbtw (a : Circle) b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  have h1 : toIcoMod Real.two_pi_pos c b = if c ≤ b then b else b + 2 * Real.pi := by
    rw [toIcoMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨h, by linarith⟩, 0, by simp⟩
    · exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have h2 : toIocMod Real.two_pi_pos c a = if c < a then a else a + 2 * Real.pi := by
    rw [toIocMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨h, by linarith⟩, 0, by simp⟩
    · exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  rw [sbtw_iff_not_btw, QuotientAddGroup.btw_coe_iff, not_le, h1, h2]
  split_ifs with h3 h4 h4 <;> constructor <;> intro h
  all_goals first
    | linarith
    | exact Or.inr (Or.inr ⟨h3, h⟩)
    | exact Or.inr (Or.inl ⟨by linarith, h3⟩)
    | exact Or.inl ⟨by linarith, by linarith⟩
    | (rcases h with h | h | h <;> linarith [h.1, h.2])

/-- Numbers increase in the order of a rotation of their names exactly when any three of them are,
up to a rotation, in the order of their names. -/
theorem exists_isRotated_iff {u : Fin s → ℝ} (hu : Function.Injective u) :
    (∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => u a < u b) ↔
      ∀ i j k : Fin s, i < j → j < k →
        u i < u j ∧ u j < u k ∨ u j < u k ∧ u k < u i ∨ u k < u i ∧ u i < u j := by
  have hsort : (List.finRange s).Pairwise (· < ·) := List.pairwise_lt_finRange s
  have hmem : ∀ m, m ≤ s → ∀ a : Fin s,
      (a ∈ (List.finRange s).drop m ↔ m ≤ a) ∧ (a ∈ (List.finRange s).take m ↔ a < m) := by
    intro m hm a
    constructor
    · rw [List.mem_drop_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp
      · intro h
        exact ⟨a - m, by simp; omega, by ext; simp; omega⟩
    · rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp at hi ⊢
        omega
      · intro h
        exact ⟨a, by simp; omega, by ext; simp⟩
  have hrel : ∀ l : List (Fin s), l.Pairwise (· < ·) → l.Pairwise (fun a b => u a < u b) →
      ∀ a ∈ l, ∀ b ∈ l, a < b → u a < u b := by
    intro l h1 h2 a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [List.pairwise_iff_getElem] at h1 h2
    rcases lt_trichotomy i j with h | rfl | h
    · exact h2 i j hi hj h
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (h1 j i hj hi h).not_gt
  constructor
  · rintro ⟨r, hr, hp⟩ i j k hij hjk
    obtain ⟨m, hm, rfl⟩ := List.isRotated_iff_mod.1 hr.symm
    rw [List.length_finRange] at hm
    rw [List.rotate_eq_drop_append_take (by simpa using hm), List.pairwise_append] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have d1 := hrel _ (hsort.drop (i := m)) h1
    have d2 := hrel _ (hsort.take (i := m)) h2
    simp only [hmem m hm] at d1 d2 h3
    have hij' : (i : ℕ) < j := hij
    have hjk' : (j : ℕ) < k := hjk
    rcases lt_or_ge (k : ℕ) m with hk | hk
    · exact Or.inl ⟨d2 i (by omega) j (by omega) hij, d2 j (by omega) k (by omega) hjk⟩
    · rcases lt_or_ge (j : ℕ) m with hj | hj
      · exact Or.inr (Or.inr ⟨h3 k (by omega) i (by omega), d2 i (by omega) j (by omega) hij⟩)
      · rcases lt_or_ge (i : ℕ) m with hi | hi
        · exact Or.inr (Or.inl ⟨d1 j (by omega) k (by omega) hjk, h3 k (by omega) i (by omega)⟩)
        · exact Or.inl ⟨d1 i (by omega) j (by omega) hij, d1 j (by omega) k (by omega) hjk⟩
  · intro h
    rcases isEmpty_or_nonempty (Fin s) with he | he
    · exact ⟨List.finRange s, List.IsRotated.refl _,
        List.Pairwise.imp_of_mem (fun {a} _ _ _ _ => he.elim a) hsort⟩
    · obtain ⟨m, hm⟩ := Finite.exists_min u
      have hm' : ∀ a, a ≠ m → u m < u a := fun a ha =>
        lt_of_le_of_ne (hm a) fun e => ha (hu e).symm
      have hs : (m : ℕ) ≤ s := m.2.le
      refine ⟨(List.finRange s).rotate m, (List.IsRotated.refl _).symm.trans
        (List.IsRotated.forall _ _), ?_⟩
      rw [List.rotate_eq_drop_append_take (by simp), List.pairwise_append]
      refine ⟨List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsort.drop,
        List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsort.take, fun a ha b hb => ?_⟩
      · rw [(hmem m hs _).1] at ha hb
        rcases eq_or_lt_of_le (show m ≤ a from ha) with rfl | ha'
        · exact hm' b hab.ne'
        · have h1 := hm' a ha'.ne'
          have h2 := hm' b (ha'.trans hab).ne'
          rcases h m a b ha' hab with h | h | h
          · exact h.2
          · exact absurd h2 h.2.not_gt
          · exact absurd h2 h.1.not_gt
      · rw [(hmem m hs _).2] at ha hb
        have hb' : b < m := hb
        have h1 := hm' a (hab.trans hb').ne
        have h2 := hm' b hb'.ne
        rcases h a b m hab hb' with h | h | h
        · exact absurd h2 h.2.not_gt
        · exact absurd h2 h.1.not_gt
        · exact h.2
      · rw [(hmem m hs _).1] at ha
        rw [(hmem m hs _).2] at hb
        have hb' : b < m := hb
        have h2 := hm' b hb'.ne
        rcases eq_or_lt_of_le (show m ≤ a from ha) with rfl | ha'
        · exact h2
        · have h1 := hm' a ha'.ne'
          rcases h b m a hb' ha' with h | h | h
          · exact absurd h2 h.1.not_gt
          · exact h.2
          · exact absurd (h.1.trans h.2) h1.not_gt

/-- A map that carries triples in cyclic order to such triples carries no other triple to one. -/
theorem sbtw_iff_of_imp {α β : Type*} [CircularOrder α] [CircularOrder β] {f : α → β}
    (h : ∀ i j k, sbtw i j k → sbtw (f i) (f j) (f k)) (i j k : α) :
    sbtw i j k ↔ sbtw (f i) (f j) (f k) := by
  refine ⟨h i j k, fun hs => ?_⟩
  by_contra hn
  by_cases h' : sbtw k j i
  · exact (h _ _ _ h').not_sbtw hs
  · rcases (btw_iff_not_sbtw.2 h').antisymm (btw_iff_not_sbtw.2 hn) with rfl | rfl | rfl
    exacts [sbtw_irrefl_left hs, sbtw_irrefl_right hs, sbtw_irrefl_left_right hs]

/-- Points of the circle with parameters in one period have the cyclic order of their names exactly
when the parameters increase in the order of a rotation of the names. -/
theorem forall_sbtw_iff {u : Fin s → ℝ} (hu : ∀ l, u l ∈ Ico 0 (2 * Real.pi))
    (hinj : Function.Injective u) :
    (∀ i j k : Fin s, sbtw i j k ↔ sbtw (u i : Circle) (u j) (u k)) ↔
      ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => u a < u b := by
  rw [exists_isRotated_iff hinj]
  constructor
  · intro h i j k hij hjk
    exact (sbtw_coe_iff (hu i) (hu j) (hu k)).1 ((h i j k).1 (Fin.sbtw_iff.2 (Or.inl ⟨hij, hjk⟩)))
  · intro h
    have key : ∀ i j k : Fin s, sbtw i j k → sbtw (u i : Circle) (u j) (u k) := by
      intro i j k hs
      rw [sbtw_coe_iff (hu i) (hu j) (hu k)]
      rcases Fin.sbtw_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h i j k h1 h2
      · have := h j k i h1 h2
        tauto
      · have := h k i j h1 h2
        tauto
    exact sbtw_iff_of_imp key

/-- A configuration on a knot `K : S¹ → ℝ³`: an injection of the vertices into space whose
restriction to the univalent vertices factors through `K`, by points of the circle whose cyclic
order is that of the univalent vertices. -/
def IsConfiguration (K : Circle → Space) (p : Fin t ⊕ Fin s → Space) : Prop :=
  Function.Injective p ∧ ∃ f : Fin s → Circle, (∀ l, p (Sum.inr l) = K (f l)) ∧
    ∀ i j k, sbtw i j k ↔ sbtw (f i) (f j) (f k)

/-- The points in space of the vertices, of which the univalent ones have the points `c.1` of the
circle and the trivalent ones the points `c.2` of space. -/
def positions (K : Circle → Space) (c : (Fin s → Circle) × (Fin t → Space)) :
    Fin t ⊕ Fin s → Space :=
  Sum.elim c.2 (K ∘ c.1)

/-- The configurations as a subset of the product of circles and of copies of space. -/
def circleConfigurations (t s : ℕ) (K : Circle → Space) :
    Set ((Fin s → Circle) × (Fin t → Space)) :=
  {c | Function.Injective (positions K c) ∧ ∀ i j k, sbtw i j k ↔ sbtw (c.1 i) (c.1 j) (c.1 k)}

/-- The points of the circle with given parameters. -/
def toCircle (c : (Fin s → ℝ) × (Fin t → Space)) : (Fin s → Circle) × (Fin t → Space) :=
  (fun l => (c.1 l : Circle), c.2)

/-- Cutting the circle at one point identifies the configurations with parameters in one period
with those on the circle. -/
theorem bijOn_toCircle (D : Jacobi.Diagram (Fin t) (Fin s)) (K : Circle → Space) :
    BijOn toCircle (D.knotConfigurationDomain fun u => K u) (circleConfigurations t s K) := by
  have hpos : ∀ c : (Fin s → ℝ) × (Fin t → Space),
      positions K (toCircle c) = Jacobi.Diagram.knotPosition (fun u => K u) c := fun c => rfl
  have hinj : ∀ c : (Fin s → ℝ) × (Fin t → Space),
      Function.Injective (positions K (toCircle c)) → Function.Injective c.1 := by
    intro c h a b e
    refine Sum.inr_injective (h ?_)
    simp [positions, toCircle, e]
  refine ⟨fun c hc => ?_, fun c hc c' hc' e => ?_, fun c hc => ?_⟩
  · have h : Function.Injective (positions K (toCircle c)) := hc.2.2
    exact ⟨h, (forall_sbtw_iff hc.1 (hinj c h)).2 hc.2.1⟩
  · refine Prod.ext (funext fun l => ?_) (congrArg Prod.snd e :)
    have h := congrFun (congrArg Prod.fst e) l
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hc.1 l)
      (by simpa using hc'.1 l)).1 h
  · refine ⟨(fun l => AddCircle.equivIco (2 * Real.pi) 0 (c.1 l), c.2), ?_, ?_⟩
    · have he : toCircle (fun l => ((AddCircle.equivIco (2 * Real.pi) 0 (c.1 l) : ℝ)), c.2) = c :=
        Prod.ext (funext fun l => AddCircle.coe_equivIco) rfl
      have hu : ∀ l, (AddCircle.equivIco (2 * Real.pi) 0 (c.1 l) : ℝ) ∈ Ico 0 (2 * Real.pi) :=
        fun l => by simpa using (AddCircle.equivIco (2 * Real.pi) 0 (c.1 l)).2
      have h1 : Function.Injective (positions K (toCircle
        (fun l => ((AddCircle.equivIco (2 * Real.pi) 0 (c.1 l) : ℝ)), c.2))) := by
        rw [he]
        exact hc.1
      refine ⟨hu, (forall_sbtw_iff hu (hinj _ h1)).1 ?_, h1⟩
      simpa only [AddCircle.coe_equivIco] using hc.2
    · exact Prod.ext (funext fun l => AddCircle.coe_equivIco) rfl

/-- On a knot the configurations are given by the points of their vertices in space, which are the
configurations of the page. -/
theorem bijOn_positions {K : Circle → Space} (hK : Function.Injective K) :
    BijOn (positions K) (circleConfigurations t s K) {p | IsConfiguration K p} := by
  refine ⟨fun c hc => ⟨hc.1, c.1, fun l => rfl, hc.2⟩, fun c _ c' _ e => ?_, ?_⟩
  · exact Prod.ext (funext fun l => hK (congrFun e (Sum.inr l)))
      (funext fun v => congrFun e (Sum.inl v))
  · rintro p ⟨hp, f, hf, hs⟩
    have he : positions K (f, fun v => p (Sum.inl v)) = p := by
      funext a
      rcases a with v | l
      exacts [rfl, (hf l).symm]
    exact ⟨(f, fun v => p (Sum.inl v)), ⟨by rwa [he], hs⟩, he⟩

/-- **The configurations of a diagram on a knot** in the definition are the injections of its
vertices into space whose restriction to the univalent vertices factors through the knot and
induces their cyclic order. -/
theorem bijOn_knotPosition (D : Jacobi.Diagram (Fin t) (Fin s)) {K : Circle → Space}
    (hK : Function.Injective K) :
    BijOn (Jacobi.Diagram.knotPosition fun u => K u) (D.knotConfigurationDomain fun u => K u)
      {p | IsConfiguration K p} :=
  (bijOn_positions hK).comp (bijOn_toCircle D K)

/-- Being in cyclic order is an open condition on three points of the circle. -/
theorem isOpen_sbtw : IsOpen {x : Circle × Circle × Circle | sbtw x.1 x.2.1 x.2.2} := by
  have hiff : ∀ a b c : Circle, sbtw a b c ↔
      (AddCircle.equivIoc (2 * Real.pi) 0 (b - a) : ℝ) <
        AddCircle.equivIco (2 * Real.pi) 0 (c - a) := fun a b c => by
    rw [sbtw_iff_not_btw, btw_cyclic]
    exact not_le
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hx' : sbtw x.1 x.2.1 x.2.2 := hx
  have h1 : x.2.1 - x.1 ≠ ((0 : ℝ) : Circle) := fun e =>
    sbtw_irrefl_left (show sbtw x.1 x.1 x.2.2 by rwa [sub_eq_zero.1 e] at hx')
  have h2 : x.2.2 - x.1 ≠ ((0 : ℝ) : Circle) := fun e =>
    sbtw_irrefl_left_right (show sbtw x.1 x.2.1 x.1 by rwa [sub_eq_zero.1 e] at hx')
  have c1 : ContinuousAt (fun y : Circle × Circle × Circle =>
      (AddCircle.equivIoc (2 * Real.pi) 0 (y.2.1 - y.1) : ℝ)) x :=
    continuousAt_subtype_val.comp ((AddCircle.continuousAt_equivIoc _ _ h1).comp
      (f := fun y : Circle × Circle × Circle => y.2.1 - y.1) (by fun_prop))
  have c2 : ContinuousAt (fun y : Circle × Circle × Circle =>
      (AddCircle.equivIco (2 * Real.pi) 0 (y.2.2 - y.1) : ℝ)) x :=
    continuousAt_subtype_val.comp ((AddCircle.continuousAt_equivIco _ _ h2).comp
      (f := fun y : Circle × Circle × Circle => y.2.2 - y.1) (by fun_prop))
  filter_upwards [c1.eventually_lt c2 ((hiff _ _ _).1 hx)] with y hy
  exact (hiff _ _ _).2 hy

/-- The configurations on a knot form an open subset of `(S¹)^U × (ℝ³)^T`. -/
theorem isOpen_circleConfigurations {K : Circle → Space} (hK : Continuous K) :
    IsOpen (circleConfigurations t s K) := by
  have hp : ∀ a : Fin t ⊕ Fin s,
      Continuous fun c : (Fin s → Circle) × (Fin t → Space) => positions K c a := by
    rintro (v | l)
    · exact (continuous_apply v).comp continuous_snd
    · exact hK.comp ((continuous_apply l).comp continuous_fst)
  have e : circleConfigurations t s K =
      (⋂ a : {a : (Fin t ⊕ Fin s) × (Fin t ⊕ Fin s) // a.1 ≠ a.2},
        {c | positions K c a.1.1 ≠ positions K c a.1.2}) ∩
      ⋂ a : {a : Fin s × Fin s × Fin s // sbtw a.1 a.2.1 a.2.2},
        {c | sbtw (c.1 a.1.1) (c.1 a.1.2.1) (c.1 a.1.2.2)} := by
    ext c
    simp only [circleConfigurations, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall,
      Prod.forall]
    refine and_congr ⟨fun h a b hab e => hab (h e), fun h a b e => ?_⟩
      ⟨fun h i j k => (h i j k).1, fun h => sbtw_iff_of_imp h⟩
    by_contra hab
    exact h a b hab e
  rw [e]
  refine (isOpen_iInter_of_finite fun a => isOpen_ne_fun (hp _) (hp _)).inter
    (isOpen_iInter_of_finite fun a => isOpen_sbtw.preimage
      (f := fun c : (Fin s → Circle) × (Fin t → Space) =>
        (c.1 a.1.1, c.1 a.1.2.1, c.1 a.1.2.2)) (by fun_prop))

end Checks.KnotIntegral

end
