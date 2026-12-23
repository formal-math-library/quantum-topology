import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Canon.Lemmas.SurfaceSubgroups.Pocset.Action
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The halfspace system of a pocset

The orientations of a pocset that differ finitely from the base orientation are the vertices of a
halfspace system, whose hyperplanes are the walls, each named by its base side. A group acting on
the pocset and moving the base orientation only finitely acts on the system. With bounded
dimension, finitely many orbits of maximal crossing families and finite vertex stabilisers, the
system has finitely many orbits of vertices and is locally finite.

## Main results

* `SurfaceSubgroups.Pocset.halfspaceSystem`: the system.
* `SurfaceSubgroups.Pocset.step_smul`: the action carries steps to steps.
* `SurfaceSubgroups.Pocset.crosses_halfspaceSystem_iff`: crossing in the system and in the pocset.
* `SurfaceSubgroups.Pocset.finite_orbits_vertices`, `SurfaceSubgroups.Pocset.finite_next`.
-/

open MulAction
open scoped Pointwise

namespace SurfaceSubgroups.Pocset

variable {P : Type*} [PartialOrder P] [Compl P]

/-- A vertex: a cube without free walls. -/
abbrev Vertex (o : Base P) : Type _ :=
  {ω : Set P // IsCube o ω ∧ free o ω = ∅}

/-- A wall, named by its side in the base orientation. -/
abbrev Wall (o : Base P) : Type _ :=
  {a : P // a ∈ o.carrier}

variable [IsPocset P] {o : Base P}

/-- A vertex is an orientation. -/
theorem Vertex.isOrientation (v : Vertex o) : IsOrientation v.1 :=
  v.2.1.isOrientation v.2.2

omit [IsPocset P] in
/-- An orientation that differs finitely from the base orientation is a vertex. -/
theorem isCube_and_free_eq_empty {ω : Set P} (h : IsOrientation ω)
    (hdiff : (ω \ o.carrier).Finite) : IsCube o ω ∧ free o ω = ∅ := by
  have hfree : free o ω = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => ha.2.1 ((h.mem_iff a).2 ha.2.2)
  exact ⟨⟨fun a => (h.mem_iff a).1, h.up, hfree ▸ Set.finite_empty, hdiff,
    fun a ha => absurd ha (hfree ▸ Set.notMem_empty a)⟩, hfree⟩

/-- The base sides that a vertex does not choose are finitely many. -/
theorem Vertex.finite_base_diff (v : Vertex o) : (o.carrier \ v.1).Finite :=
  (v.2.1.finite_diff.image (·ᶜ)).subset fun a ha =>
    ⟨aᶜ, ⟨(v.isOrientation.compl_mem_iff a).2 ha.2, (o.isOrientation.mem_iff a).1 ha.1⟩,
      compl_compl' a⟩

open Classical in
/-- The wall of a halfspace. -/
noncomputable def Wall.of (a : P) : Wall o :=
  if h : a ∈ o.carrier then ⟨a, h⟩ else ⟨aᶜ, (o.isOrientation.compl_mem_iff a).2 h⟩

omit [IsPocset P] in
/-- The base side of the wall of a halfspace is the halfspace or its complement. -/
theorem Wall.of_eq_or (a : P) :
    (Wall.of a : Wall o).1 = a ∨ (Wall.of a : Wall o).1 = aᶜ := by
  unfold Wall.of
  split <;> simp

omit [IsPocset P] in
/-- A wall is the wall of its base side. -/
@[simp]
theorem Wall.of_val (p : Wall o) : Wall.of p.1 = p := by
  unfold Wall.of
  rw [dif_pos p.2]

/-- The two sides of a wall have the same wall. -/
@[simp]
theorem Wall.of_compl (a : P) : (Wall.of aᶜ : Wall o) = Wall.of a := by
  unfold Wall.of
  by_cases h : a ∈ o.carrier
  · rw [dif_pos h, dif_neg ((o.isOrientation.mem_iff a).1 h)]
    exact Subtype.ext (compl_compl' a)
  · rw [dif_neg h, dif_pos ((o.isOrientation.compl_mem_iff a).2 h)]

/-- Two halfspaces with the same wall are equal or complementary. -/
theorem Wall.of_eq_of_iff {a b : P} :
    (Wall.of a : Wall o) = Wall.of b ↔ a = b ∨ a = bᶜ := by
  constructor
  · intro h
    rcases Wall.of_eq_or (o := o) a with ha | ha <;> rcases Wall.of_eq_or (o := o) b with hb | hb <;>
      rw [h, hb] at ha
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
    · exact Or.inr (by rw [ha, compl_compl'])
    · exact Or.inl (compl_injective' ha).symm
  · rintro (rfl | rfl) <;> simp

omit [IsPocset P] in
/-- Whether two orientations agree on a halfspace depends only on its wall. -/
theorem mem_iff_mem_of_wall {v w : Set P} (hv : IsOrientation v) (hw : IsOrientation w) (a : P) :
    ((Wall.of a : Wall o).1 ∈ v ↔ (Wall.of a : Wall o).1 ∈ w) ↔ (a ∈ v ↔ a ∈ w) := by
  rcases Wall.of_eq_or (o := o) a with h | h <;> rw [h]
  rw [hv.compl_mem_iff, hw.compl_mem_iff, not_iff_not]

/-- Replacing a minimal halfspace of an orientation by its complement gives an orientation. -/
theorem IsOrientation.flip {ω : Set P} (h : IsOrientation ω) {k : P} (hk : k ∈ ω)
    (hmin : ∀ b ∈ ω, b ≤ k → b = k) : IsOrientation (insert kᶜ (ω \ {k})) := by
  have hiff : ∀ a, a ∈ insert kᶜ (ω \ {k}) ↔ a = kᶜ ∨ a ∈ ω ∧ a ≠ k := fun a => Iff.rfl
  refine ⟨fun a => ?_, fun a b ha hab => ?_⟩
  · simp only [hiff, h.compl_mem_iff]
    by_cases hak : a = k
    · subst hak
      simp [(compl_ne a).symm]
    by_cases hak' : a = kᶜ
    · subst hak'
      simp [compl_compl', (compl_ne k).symm, (h.mem_iff k).1 hk]
    · have h1 : aᶜ ≠ kᶜ := fun e => hak (compl_injective' e)
      have h2 : aᶜ ≠ k := fun e => hak' (by rw [← e, compl_compl'])
      simp [hak, hak', h1, h2]
  · rw [hiff] at ha ⊢
    by_cases hb : b = kᶜ
    · exact Or.inl hb
    refine Or.inr ?_
    rcases ha with rfl | ⟨ha, hak⟩
    · have hbk : bᶜ ≤ k := compl_le_iff.1 hab
      refine ⟨?_, fun e => not_compl_le k (e ▸ hab)⟩
      by_contra hbn
      exact hb (by rw [← hmin bᶜ ((h.compl_mem_iff b).2 hbn) hbk, compl_compl'])
    · refine ⟨h.up ha hab, ?_⟩
      rintro rfl
      exact hak (hmin a ha hab)

/-- Flipping a minimal halfspace changes exactly the sides of its wall. -/
theorem mem_flip_iff {ω : Set P} (h : IsOrientation ω) {k : P} (hk : k ∈ ω) (p : Wall o) :
    ¬(p.1 ∈ ω ↔ p.1 ∈ insert kᶜ (ω \ {k})) ↔ p = Wall.of k := by
  rw [← Wall.of_val p, Wall.of_eq_of_iff, Wall.of_val]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hp : p.1 = k
  · simp [hp, hk, (compl_ne k).symm]
  by_cases hp' : p.1 = kᶜ
  · simp [hp', (h.mem_iff k).1 hk]
  · simp [hp, hp']

/-- A vertex with a minimal halfspace flipped. -/
def Vertex.flip (v : Vertex o) {k : P} (hk : k ∈ v.1) (hmin : ∀ b ∈ v.1, b ≤ k → b = k) :
    Vertex o :=
  ⟨insert kᶜ (v.1 \ {k}), isCube_and_free_eq_empty (v.isOrientation.flip hk hmin)
    ((v.2.1.finite_diff.insert kᶜ).subset fun _ ha =>
      ha.1.elim Or.inl fun h => Or.inr ⟨h.1, ha.2⟩)⟩

/-- Two vertices that differ at one wall only, and the halfspace of the first one on it. -/
theorem exists_mem_of_forall_side {v w : Vertex o} {p : Wall o}
    (h : ∀ q : Wall o, ¬(q.1 ∈ v.1 ↔ q.1 ∈ w.1) ↔ q = p) :
    ∃ k, Wall.of k = p ∧ k ∈ v.1 ∧ k ∉ w.1 ∧ ∀ a, a ≠ k → a ≠ kᶜ → (a ∈ v.1 ↔ a ∈ w.1) := by
  have hne : ¬(p.1 ∈ v.1 ↔ p.1 ∈ w.1) := (h p).2 rfl
  have hrest : ∀ k, Wall.of k = p → ∀ a, a ≠ k → a ≠ kᶜ → (a ∈ v.1 ↔ a ∈ w.1) := by
    intro k hk a h₁ h₂
    rw [← mem_iff_mem_of_wall (o := o) v.isOrientation w.isOrientation]
    by_contra hq
    rcases Wall.of_eq_of_iff.1 (((h _).1 hq).trans hk.symm) with e | e
    · exact h₁ e
    · exact h₂ e
  by_cases hp : p.1 ∈ v.1
  · exact ⟨p.1, Wall.of_val p, hp, fun h' => hne (iff_of_true hp h'), hrest _ (Wall.of_val p)⟩
  · exact ⟨p.1ᶜ, by simp, (v.isOrientation.compl_mem_iff _).2 hp, fun h' =>
      hne (iff_of_false hp ((w.isOrientation.compl_mem_iff _).1 h')), hrest _ (by simp)⟩

variable (o) in
open Classical in
/-- The halfspace system of a pocset with a base orientation. -/
noncomputable def halfspaceSystem : CubeComplex.HalfspaceSystem (Vertex o) (Wall o) where
  side p v := decide (p.1 ∈ v.1)
  ext_side v w h := Subtype.ext <| Set.ext fun a => by
    have := h (Wall.of a)
    rw [decide_eq_decide, mem_iff_mem_of_wall v.isOrientation w.isOrientation] at this
    exact this
  finite_separating v w := by
    refine ((v.finite_base_diff.union w.finite_base_diff).preimage
      Subtype.val_injective.injOn).subset fun p hp => ?_
    simp only [ne_eq, decide_eq_decide, Set.mem_ofPred_eq] at hp
    by_cases h : p.1 ∈ v.1
    · exact Or.inr ⟨p.2, fun h' => hp (iff_of_true h h')⟩
    · exact Or.inl ⟨p.2, h⟩
  exists_step v w hvw := by
    have hne : (v.1 \ w.1).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      refine hvw (Subtype.ext (Set.Subset.antisymm hemp fun a ha => ?_))
      rw [v.isOrientation.mem_iff]
      exact fun h => (w.isOrientation.mem_iff a).1 ha (hemp h)
    have hfin : (v.1 \ w.1).Finite :=
      (v.2.1.finite_diff.union w.finite_base_diff).subset fun a ha => by
        by_cases h : a ∈ o.carrier
        · exact Or.inr ⟨h, ha.2⟩
        · exact Or.inl ⟨ha.1, h⟩
    obtain ⟨k, hk⟩ := hfin.exists_minimal hne
    have hmin : ∀ b ∈ v.1, b ≤ k → b = k := fun b hb hbk => le_antisymm hbk
      (hk.2 ⟨hb, fun h => hk.1.2 (w.isOrientation.up h hbk)⟩ hbk)
    refine ⟨v.flip hk.1.1 hmin, Wall.of k, ?_, fun q => ?_⟩
    · rw [ne_eq, decide_eq_decide, mem_iff_mem_of_wall v.isOrientation w.isOrientation]
      exact fun h => hk.1.2 (h.1 hk.1.1)
    · rw [ne_eq, decide_eq_decide]
      exact mem_flip_iff v.isOrientation hk.1.1 q
  exists_square u v w p q huv hvw hcross := by
    simp only [ne_eq, decide_eq_decide] at huv hvw ⊢
    obtain ⟨a, hap, hau, hav, hrest⟩ := exists_mem_of_forall_side huv
    obtain ⟨b, hbq, hbv, hbw, hrest'⟩ := exists_mem_of_forall_side hvw
    obtain ⟨x, hxp, hxq⟩ := hcross (decide (p.1 ∈ u.1)) (decide (q.1 ∈ w.1))
    simp only [decide_eq_decide] at hxp hxq
    have hax : a ∈ x.1 := ((mem_iff_mem_of_wall (o := o) x.isOrientation u.isOrientation a).1
      (by rw [hap]; exact hxp)).2 hau
    have hbx : b ∉ x.1 := fun h => hbw (((mem_iff_mem_of_wall (o := o) x.isOrientation
      w.isOrientation b).1 (by rw [hbq]; exact hxq)).1 h)
    have hpq : Wall.of a ≠ (Wall.of b : Wall o) := by
      intro e
      obtain ⟨y, hy, hy'⟩ := hcross true false
      rw [← hap, e, hbq] at hy
      simp [hy] at hy'
    rw [ne_eq, Wall.of_eq_of_iff, not_or] at hpq
    have hne : b ≠ aᶜ := fun e => hpq.2 (by rw [e, compl_compl'])
    have hbu : b ∈ u.1 := (hrest b (Ne.symm hpq.1) hne).2 hbv
    have hmin : ∀ c ∈ u.1, c ≤ b → c = b := by
      intro c hc hcb
      by_contra hcne
      by_cases hca : c = a
      · exact hbx (x.isOrientation.up hax (hca ▸ hcb))
      have hca' : c ≠ aᶜ := fun e =>
        (u.isOrientation.compl_mem_iff a).1 (e ▸ hc) hau
      have hcv : c ∈ v.1 := (hrest c hca hca').1 hc
      refine hbw (w.isOrientation.up ((hrest' c hcne ?_).1 hcv) hcb)
      exact fun e => not_compl_le b (e ▸ hcb)
    exact ⟨u.flip hbu hmin, fun r => hbq ▸ mem_flip_iff u.isOrientation hbu r⟩

/-- The side of a vertex. -/
theorem side_eq_true_iff {p : Wall o} {v : Vertex o} :
    (halfspaceSystem o).side p v = true ↔ p.1 ∈ v.1 := by
  simp [halfspaceSystem]

/-- A step changes exactly the sides of its wall. -/
theorem step_iff {v w : Vertex o} {p : Wall o} :
    (halfspaceSystem o).Step v p w ↔ ∀ q : Wall o, ¬(q.1 ∈ v.1 ↔ q.1 ∈ w.1) ↔ q = p := by
  classical
  refine forall_congr' fun q => ?_
  simp [halfspaceSystem]

/-- Two halfspaces lie in a common vertex unless one is below the complement of the other. -/
theorem exists_vertex_mem {a b : P} (h : ¬a ≤ bᶜ) : ∃ v : Vertex o, a ∈ v.1 ∧ b ∈ v.1 := by
  have hb : ¬b ≤ aᶜ := fun e => h (le_compl_iff.1 e)
  let ω : Set P := {c | a ≤ c ∨ b ≤ c ∨ c ∈ o.carrier ∧ ¬a ≤ cᶜ ∧ ¬b ≤ cᶜ}
  have hor : IsOrientation ω := by
    refine ⟨fun c => ⟨?_, fun hc => ?_⟩, ?_⟩
    · rintro (hc | hc | ⟨hc, h₁, h₂⟩) (hc' | hc' | ⟨hc', h₁', h₂'⟩)
      · exact IsPocset.not_le_compl a (hc.trans (le_compl_iff.1 hc'))
      · exact h (hc.trans (le_compl_iff.1 hc'))
      · exact h₁' (by rwa [compl_compl'])
      · exact hb (hc.trans (le_compl_iff.1 hc'))
      · exact IsPocset.not_le_compl b (hc.trans (le_compl_iff.1 hc'))
      · exact h₂' (by rwa [compl_compl'])
      · exact h₁ hc'
      · exact h₂ hc'
      · exact (o.isOrientation.mem_iff c).1 hc hc'
    · simp only [ω, Set.mem_ofPred_eq, compl_compl', o.isOrientation.compl_mem_iff] at hc ⊢
      tauto
    · rintro c d (hc | hc | ⟨hc, h₁, h₂⟩) hcd
      · exact Or.inl (hc.trans hcd)
      · exact Or.inr (Or.inl (hc.trans hcd))
      · exact Or.inr (Or.inr ⟨o.isOrientation.up hc hcd,
          fun e => h₁ (e.trans (compl_le_compl_iff'.2 hcd)),
          fun e => h₂ (e.trans (compl_le_compl_iff'.2 hcd))⟩)
  refine ⟨⟨ω, isCube_and_free_eq_empty hor ?_⟩, Or.inl le_rfl, Or.inr (Or.inl le_rfl)⟩
  refine (((o.finite_below aᶜ).union (o.finite_below bᶜ)).image (·ᶜ)).subset fun c hc => ?_
  refine ⟨cᶜ, ?_, compl_compl' c⟩
  rcases hc.1 with h' | h' | h'
  · exact Or.inl ⟨(o.isOrientation.compl_mem_iff c).2 hc.2, compl_le_compl_iff'.2 h'⟩
  · exact Or.inr ⟨(o.isOrientation.compl_mem_iff c).2 hc.2, compl_le_compl_iff'.2 h'⟩
  · exact absurd h'.1 hc.2

/-- The vertices are not empty. -/
instance : Nonempty (Vertex o) :=
  ⟨⟨o.carrier, isCube_and_free_eq_empty o.isOrientation (by simp)⟩⟩

/-- Two walls cross in the system exactly when their base sides cross. -/
theorem crosses_walls_iff (p q : Wall o) :
    (halfspaceSystem o).Crosses p q ↔ Crosses p.1 q.1 := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · obtain ⟨v, hp, hq⟩ := h true false
      rw [side_eq_true_iff] at hp
      have := side_eq_true_iff.2 (v.isOrientation.up hp e)
      simp [hq] at this
    · obtain ⟨v, hp, hq⟩ := h true true
      rw [side_eq_true_iff] at hp hq
      exact (v.isOrientation.compl_mem_iff _).1 (v.isOrientation.up hp e) hq
    · obtain ⟨v, hp, hq⟩ := h false false
      rw [← Bool.not_eq_true, side_eq_true_iff, ← v.isOrientation.compl_mem_iff] at hp hq
      exact (v.isOrientation.compl_mem_iff _).1 hq (v.isOrientation.up hp e)
    · obtain ⟨v, hp, hq⟩ := h false true
      rw [← Bool.not_eq_true, side_eq_true_iff, ← v.isOrientation.compl_mem_iff] at hp
      rw [side_eq_true_iff] at hq
      exact (v.isOrientation.compl_mem_iff _).1 (v.isOrientation.up hp e) hq
  · rintro ⟨h₁, h₂, h₃, h₄⟩ s t
    have aux : ∀ x y : P, ¬x ≤ yᶜ → ∃ v : Vertex o, x ∈ v.1 ∧ y ∈ v.1 :=
      fun x y h => exists_vertex_mem h
    cases s <;> cases t
    · obtain ⟨v, hp, hq⟩ := aux p.1ᶜ q.1ᶜ (by rwa [compl_compl'])
      rw [v.isOrientation.compl_mem_iff, ← side_eq_true_iff, Bool.not_eq_true] at hp hq
      exact ⟨v, hp, hq⟩
    · obtain ⟨v, hp, hq⟩ := aux p.1ᶜ q.1 h₄
      rw [v.isOrientation.compl_mem_iff, ← side_eq_true_iff, Bool.not_eq_true] at hp
      exact ⟨v, hp, side_eq_true_iff.2 hq⟩
    · obtain ⟨v, hp, hq⟩ := aux p.1 q.1ᶜ (by rwa [compl_compl'])
      rw [v.isOrientation.compl_mem_iff, ← side_eq_true_iff, Bool.not_eq_true] at hq
      exact ⟨v, side_eq_true_iff.2 hp, hq⟩
    · obtain ⟨v, hp, hq⟩ := aux p.1 q.1 h₂
      exact ⟨v, side_eq_true_iff.2 hp, side_eq_true_iff.2 hq⟩

/-- Two walls cross in the system exactly when their halfspaces cross. -/
theorem crosses_halfspaceSystem_iff {a b : P} :
    (halfspaceSystem o).Crosses (Wall.of a) (Wall.of b) ↔ Crosses a b := by
  rw [crosses_walls_iff]
  have hl : ∀ x y : P, Crosses xᶜ y ↔ Crosses x y := fun x y =>
    ⟨fun h => by simpa only [compl_compl'] using h.compl_left, Crosses.compl_left⟩
  have hr : ∀ x y : P, Crosses x yᶜ ↔ Crosses x y := fun x y =>
    ⟨fun h => by simpa only [compl_compl'] using h.compl_right, Crosses.compl_right⟩
  rcases Wall.of_eq_or (o := o) a with ha | ha <;>
    rcases Wall.of_eq_or (o := o) b with hb | hb <;> simp only [ha, hb, hl, hr]

/-- A cube is contained in a cube with a maximal family of crossing walls undecided. -/
theorem IsCube.exists_maximal (hb : Bounded o) {σ : Set P} (hσ : IsCube o σ) :
    ∃ τ, IsCube o τ ∧ τ ⊆ σ ∧ IsMaxCrossing (undecided τ) := by
  classical
  let f : P → ℝ := fun a => if a ∈ σ then 1 else if aᶜ ∈ σ then 0 else 1 / 2
  have hf : {a | f a = 1} = σ := by
    ext a
    by_cases h : a ∈ σ
    · simp [f, h]
    · by_cases h' : aᶜ ∈ σ <;> simp [f, h, h']
  let x : Point o :=
    { toFun := f
      mem_Icc := fun a => by
        simp only [f, Set.mem_Icc]
        split_ifs <;> norm_num
      compl_eq := fun a => by
        by_cases h : a ∈ σ
        · simp [f, h, hσ.compl_notMem h, compl_compl']
        · by_cases h' : aᶜ ∈ σ <;> (simp [f, h, h', compl_compl']; try norm_num)
      isCube := by rw [hf]; exact hσ }
  obtain ⟨n, d, hd, y, hy⟩ := exists_maximal_cell hb x
  refine ⟨d.carrier, d.isCube, fun a ha => ?_, hd⟩
  rw [← hf]
  exact (congrArg (fun z : Point o => z.toFun a) hy).symm.trans (d.coord_of_mem y ha)

variable {G : Type*} [Group G] [MulAction G P] [hG : IsBaseAction G o]

/-- Translation of vertices. -/
instance : MulAction G (Vertex o) where
  smul g v := ⟨g • v.1, v.2.1.smul g, Set.eq_empty_iff_forall_notMem.2 fun a ha => by
    have h : a ∈ undecided (g • v.1) := ha.2
    rw [undecided_smul (o := o), Set.mem_smul_set_iff_inv_smul_mem] at h
    exact h.1 ((v.isOrientation.mem_iff _).2 h.2)⟩
  one_smul v := Subtype.ext (one_smul G v.1)
  mul_smul g h v := Subtype.ext (mul_smul g h v.1)

include hG in
/-- The wall of a translate depends only on the wall. -/
theorem Wall.of_smul (g : G) (a : P) :
    (Wall.of (g • (Wall.of a : Wall o).1) : Wall o) = Wall.of (g • a) := by
  rcases Wall.of_eq_or (o := o) a with h | h <;> rw [h]
  rw [IsBaseAction.smul_compl (o := o), Wall.of_compl]

/-- Translation of walls. -/
noncomputable instance : MulAction G (Wall o) where
  smul g p := Wall.of (g • p.1)
  one_smul p := by
    show Wall.of ((1 : G) • p.1) = p
    rw [one_smul, Wall.of_val]
  mul_smul g h p := by
    show Wall.of ((g * h) • p.1) = Wall.of (g • (Wall.of (h • p.1) : Wall o).1)
    rw [Wall.of_smul, mul_smul]

/-- The set of a translated vertex. -/
theorem Vertex.smul_val (g : G) (v : Vertex o) : (g • v).1 = g • v.1 :=
  rfl

/-- The wall of a translated halfspace. -/
theorem Wall.smul_of (g : G) (a : P) : g • (Wall.of a : Wall o) = Wall.of (g • a) :=
  Wall.of_smul g a

/-- The action carries steps to steps. -/
theorem step_smul (g : G) {v w : Vertex o} {p : Wall o} (h : (halfspaceSystem o).Step v p w) :
    (halfspaceSystem o).Step (g • v) (g • p) (g • w) := by
  rw [step_iff] at h ⊢
  intro q
  have key : g⁻¹ • q = p ↔ q = g • p := inv_smul_eq_iff
  rw [← key, ← h (g⁻¹ • q)]
  conv_rhs => rw [← Wall.of_val q, Wall.smul_of,
    mem_iff_mem_of_wall v.isOrientation w.isOrientation]
  simp only [Vertex.smul_val, Set.mem_smul_set_iff_inv_smul_mem]

include hG in
omit [IsPocset P] in
/-- Translates of crossing halfspaces cross. -/
theorem Crosses.smul (g : G) {a b : P} (h : Crosses a b) : Crosses (g • a) (g • b) := by
  have hrefl : ∀ {x y : P}, g • x ≤ g • y → x ≤ y := fun hxy => by
    simpa using IsBaseAction.smul_le_smul (o := o) g⁻¹ hxy
  simp only [Crosses, ← IsBaseAction.smul_compl (o := o)]
  exact ⟨fun e => h.1 (hrefl e), fun e => h.2.1 (hrefl e), fun e => h.2.2.1 (hrefl e),
    fun e => h.2.2.2 (hrefl e)⟩

include hG in
omit [IsPocset P] in
/-- A translate of a maximal crossing family is one. -/
theorem IsMaxCrossing.smul (g : G) {T : Set P} (h : IsMaxCrossing T) : IsMaxCrossing (g • T) := by
  refine ⟨h.finite.smul_set, fun a ha => ?_, ?_, fun c hc => ?_⟩
  · rw [compl_mem_smul (o := o)]
    exact h.compl_mem _ (Set.mem_smul_set_iff_inv_smul_mem.1 ha)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hne'
    exact (h.crosses a ha b hb (fun e => hne (by rw [e]))
      (fun e => hne' (by simp only [e, IsBaseAction.smul_compl (o := o)]))).smul (o := o) g
  · obtain ⟨t, ht, hnc⟩ := h.maximal _ fun hh => hc (Set.mem_smul_set_iff_inv_smul_mem.2 hh)
    exact ⟨g • t, Set.smul_mem_smul_set ht, fun e => hnc (by simpa using e.smul (o := o) g⁻¹)⟩

variable (hb : Bounded o)
  (hfin : ∃ 𝒯 : Set (Set P), 𝒯.Finite ∧ ∀ T : Set P, IsMaxCrossing T → ∃ g : G, g • T ∈ 𝒯)

omit [MulAction G P] hG in
/-- The vertices above one of finitely many maximal cubes are finitely many. -/
theorem finite_vertices_above {S : Set (Set P)} (hS : S.Finite) (hcube : ∀ τ ∈ S, IsCube o τ) :
    {v : Vertex o | ∃ τ ∈ S, τ ⊆ v.1}.Finite := by
  refine (hS.biUnion fun τ hτ => (?_ : {v : Vertex o | τ ⊆ v.1}.Finite)).subset
    fun v ⟨τ, hτ, hsub⟩ => Set.mem_iUnion₂.2 ⟨τ, hτ, hsub⟩
  refine Set.Finite.of_finite_image (f := fun v : Vertex o => v.1 \ τ) ?_ ?_
  · refine (hcube τ hτ).finite_undecided.finite_subsets.subset ?_
    rintro _ ⟨v, hv, rfl⟩ a ⟨hav, haτ⟩
    exact ⟨haτ, fun h => (v.isOrientation.mem_iff a).1 hav (hv h)⟩
  · intro v hv w hw e
    refine Subtype.ext ?_
    rw [← Set.union_sdiff_cancel hv, ← Set.union_sdiff_cancel hw]
    exact congrArg (τ ∪ ·) e

include hG hfin in
/-- Finitely many cubes represent all cubes with a maximal family of crossing walls. -/
theorem exists_finite_maximal_cubes :
    ∃ S : Set (Set P), S.Finite ∧ (∀ τ ∈ S, IsCube o τ) ∧
      ∀ τ, IsCube o τ → IsMaxCrossing (undecided τ) → ∃ g : G, g • τ ∈ S := by
  obtain ⟨𝒯, h𝒯, hfin⟩ := hfin
  refine ⟨{τ | IsCube o τ ∧ IsMaxCrossing (undecided τ) ∧ undecided τ ∈ 𝒯}, ?_,
    fun τ h => h.1, fun τ hτ hmax => ?_⟩
  · refine Set.Finite.of_finite_image (h𝒯.subset (by rintro _ ⟨τ, h, rfl⟩; exact h.2.2)) ?_
    exact fun σ hσ τ hτ h => Set.Subset.antisymm (hσ.1.subset_of_undecided_eq hτ.1 h hσ.2.1)
      (hτ.1.subset_of_undecided_eq hσ.1 h.symm hτ.2.1)
  · obtain ⟨g, hg⟩ := hfin _ hmax
    refine ⟨g, hτ.smul g, ?_, ?_⟩ <;> rw [undecided_smul (o := o)]
    · exact hmax.smul (o := o) g
    · exact hg

include hG hb hfin in
/-- There are finitely many orbits of vertices. -/
theorem finite_orbits_vertices : Finite (orbitRel.Quotient G (Vertex o)) := by
  obtain ⟨S, hS, hcube, hrep⟩ := exists_finite_maximal_cubes (o := o) hfin
  have := (finite_vertices_above hS hcube).to_subtype
  refine Finite.of_surjective (α := {v : Vertex o | ∃ τ ∈ S, τ ⊆ v.1})
    (fun v => Quotient.mk'' v.1) fun x => ?_
  obtain ⟨v, rfl⟩ := Quotient.mk''_surjective x
  obtain ⟨τ, hτ, hsub, hmax⟩ := v.2.1.exists_maximal hb
  obtain ⟨g, hg⟩ := hrep τ hτ hmax
  exact ⟨⟨g • v, g • τ, hg, Set.smul_set_mono hsub⟩,
    Quotient.sound' (orbitRel_apply.2 (mem_orbit v g))⟩

include hG hb hfin in
/-- Every vertex has finitely many walls next to it when it has a finite stabiliser. -/
theorem finite_next (v : Vertex o) (hstab : {g : G | g • v = v}.Finite) :
    {p : Wall o | ∃ w, (halfspaceSystem o).Step v p w}.Finite := by
  obtain ⟨S, hS, hcube, hrep⟩ := exists_finite_maximal_cubes (o := o) hfin
  have hmove : {g : G | ∃ τ ∈ S, τ ⊆ (g • v).1}.Finite := by
    refine ((finite_vertices_above hS hcube).biUnion fun w _ =>
      (?_ : {g : G | g • v = w}.Finite)).subset fun g hg => Set.mem_iUnion₂.2 ⟨g • v, hg, rfl⟩
    rcases Set.eq_empty_or_nonempty {g : G | g • v = w} with h | ⟨g₀, hg₀⟩
    · rw [h]; exact Set.finite_empty
    refine (hstab.image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    simp only [Set.mem_ofPred_eq] at hg hg₀ ⊢
    rw [mul_smul, hg, ← hg₀, inv_smul_smul]
  have hτfin : {τ | IsCube o τ ∧ τ ⊆ v.1 ∧ IsMaxCrossing (undecided τ)}.Finite := by
    refine (hmove.biUnion fun g _ => hS.image fun τ => g⁻¹ • τ).subset fun τ ⟨h₁, h₂, h₃⟩ => ?_
    obtain ⟨g, hg⟩ := hrep τ h₁ h₃
    exact Set.mem_iUnion₂.2 ⟨g, ⟨g • τ, hg, Set.smul_set_mono h₂⟩, g • τ, hg, inv_smul_smul g τ⟩
  refine ((hτfin.biUnion fun τ h => h.1.finite_undecided).image Wall.of).subset ?_
  rintro p ⟨w, hvw⟩
  obtain ⟨k, hkp, hkv, hkw, hrest⟩ := exists_mem_of_forall_side (step_iff.1 hvw)
  have hup : ∀ b ∈ v.1, b ≤ k → b = k := by
    intro b hb' hbk
    by_contra hne
    refine hkw (w.isOrientation.up ((hrest b hne fun e => ?_).1 hb') hbk)
    exact (v.isOrientation.mem_iff k).1 hkv (e ▸ hb')
  have hσ : IsCube o (v.1 \ {k}) := by
    have hfree : free o (v.1 \ {k}) ⊆ {k, kᶜ} := by
      intro a ha
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      refine ha.2.1 ⟨(v.isOrientation.mem_iff a).2 fun h => ha.2.2 ⟨h, fun e => ?_⟩, hne.1⟩
      exact hne.2 (by rw [← (Set.mem_singleton_iff.1 e), compl_compl'])
    refine ⟨fun a ha ha' => (v.isOrientation.mem_iff a).1 ha.1 ha'.1,
      fun a c ha hac => ⟨v.isOrientation.up ha.1 hac, ?_⟩,
      (Set.toFinite _).subset hfree, v.2.1.finite_diff.subset fun a ha => ⟨ha.1.1, ha.2⟩, ?_⟩
    · rintro rfl
      exact ha.2 (hup a ha.1 hac)
    · intro a ha c hc hne
      rcases hfree ha with rfl | rfl <;> rcases hfree hc with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hc.1 ((o.isOrientation.mem_iff _).1 ha.1)
      · exact absurd ha.1 ((o.isOrientation.mem_iff _).1 hc.1)
      · exact absurd rfl hne
  obtain ⟨τ, hτ, hsub, hmax⟩ := hσ.exists_maximal hb
  refine ⟨k, Set.mem_iUnion₂.2 ⟨τ, ⟨hτ, fun a ha => (hsub ha).1, hmax⟩,
    fun h => (hsub h).2 rfl, fun h => ?_⟩, hkp⟩
  exact (v.isOrientation.mem_iff k).1 hkv (hsub h).1

end SurfaceSubgroups.Pocset
