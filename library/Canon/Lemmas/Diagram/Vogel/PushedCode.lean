/-
The code after one Vogel move: its Seifert circles, face functions and pieces.
-/
import Canon.Lemmas.Diagram.Vogel.Potential

/-!
# The code after a Vogel move

At a defect `x`, `e` the arc of `x` is pushed across the arc of `e`.  The two Seifert circles `i`
and `j` through them merge, and the middle of the new bigon with the two small smoothing arcs
bounds a new circle.  Labelling the merged circle `i` and the new one `j` identifies the circles
of the two codes (`Diagram.PD.IsDefectPair.circleEquiv`).

A face function of the old code with a value `M` for the bigon is a face function of the new one
(`Diagram.PD.IsDefectPair.pushPotential`); along the arcs through the old darts it jumps as
before.

## Main results

* `Diagram.PD.IsDefectPair.numCircles_push`: the number of Seifert circles is kept.
* `Diagram.PD.IsDefectPair.dartsJoined_push_iff`: the pieces are kept.
* `Diagram.PD.IsDefectPair.isSeifertPotential_push`: the potentials of the new circles.
-/

namespace Diagram

namespace PD

/-- A function defined by the first dart of a circle, evaluated at the circle of a dart. -/
theorem elim_dartCircle {K : Type*} (E : PD) (s : E.State) (f : E.Dart → K)
    (g : Fin E.loops → K) (z : E.Dart) :
    (Sum.elim (fun w => f w.1) g : E.Circle s → K) (E.dartCircle s z) = f (E.circleRoot s z) :=
  rfl

namespace IsDefectPair

variable {D : PD} {o : D.Orientation} {x e : D.Dart}

/-- The code with the arc of `x` pushed across the arc of `e`. -/
def push (h : D.IsDefectPair o x e) (ov : Bool) : PD :=
  D.insertBigon x (D.edge e) ov h.ne_edge h.face_eq

/-- The orientation of the pushed code. -/
def pushOrientation (h : D.IsDefectPair o x e) (ov : Bool) : (h.push ov).Orientation :=
  D.insertBigonOrientation x (D.edge e) ov h.ne_edge h.face_eq o

variable (h : D.IsDefectPair o x e) (ov : Bool)

/-- An old dart in the pushed code. -/
def old (d : D.Dart) : (h.push ov).Dart := liftDart (liftDart d)

/-- A dart of the new crossing next to the two leaving ends. -/
def near (i : ZMod 4) : (h.push ov).Dart := (Fin.last (D.numCrossings + 1), i)

/-- A dart of the other new crossing. -/
def far (i : ZMod 4) : (h.push ov).Dart := liftDart (Fin.last D.numCrossings, i)

/-- Every dart of the pushed code is old or at one of the two new crossings. -/
theorem dart_cases (z : (h.push ov).Dart) :
    (∃ d, z = h.old ov d) ∨ (∃ i, z = h.near ov i) ∨ ∃ i, z = h.far ov i := by
  rcases exists_liftDart_or_last z with ⟨z, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last z with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · exact Or.inr (Or.inl ⟨i, rfl⟩)

/-- The rotation around an old crossing is the old one. -/
theorem rot_old (d : D.Dart) : (h.push ov).rot (h.old ov d) = h.old ov (D.rot d) := rfl

/-- The rotation around the near new crossing. -/
theorem rot_near (i : ZMod 4) : (h.push ov).rot (h.near ov i) = h.near ov (i + 1) := rfl

/-- The rotation around the far new crossing. -/
theorem rot_far (i : ZMod 4) : (h.push ov).rot (h.far ov i) = h.far ov (i + 1) := rfl

include h in
/-- The two darts of a defect are different. -/
theorem left_ne_right : x ≠ e := fun hx => h.2.2 (hx ▸ Equiv.Perm.SameCycle.refl _ _)

include h in
/-- The two arcs of a defect lie on different Seifert circles. -/
theorem dartCircle_ne :
    D.dartCircle (D.seifertResolution o) x ≠ D.dartCircle (D.seifertResolution o) e := by
  intro hc
  rcases (D.dartCircle_eq_iff _ x e).1 hc with hs | hs
  · exact h.2.2 hs
  · have := D.out_eq_of_sameCycle o (d := x) (d' := D.edge e) hs
    rw [h.2.1, o.out_edge] at this
    simp at this

include h in
/-- Partners of the two darts of a defect. -/
theorem edge_left_ne : D.edge x ≠ D.edge e :=
  fun hx => h.left_ne_right (by rw [← D.edge_edge x, hx, D.edge_edge])

/-! ### The arcs -/

/-- The arc at `x` ends at the near crossing. -/
theorem edge_old_left : (h.push ov).edge (h.old ov x) = h.near ov 0 :=
  insertBigon_edge_left _ _ _ _ _ _

/-- The arc at the arriving end of the second arc ends at the near crossing. -/
theorem edge_old_right : (h.push ov).edge (h.old ov (D.edge e)) = h.near ov 1 :=
  insertBigon_edge_right _ _ _ _ _ _

/-- The arc at the partner of `x` ends at the far crossing. -/
theorem edge_old_left' : (h.push ov).edge (h.old ov (D.edge x)) = h.far ov 3 := by
  refine (insertBigon_edge_liftDart _ _ _ _ _ _ (D.edge_ne x) h.edge_left_ne).trans ?_
  rw [if_pos (D.edge_edge x)]
  rfl

/-- The arc at `e` ends at the far crossing. -/
theorem edge_old_right' : (h.push ov).edge (h.old ov e) = h.far ov 2 := by
  refine (insertBigon_edge_liftDart _ _ _ _ _ _ h.left_ne_right.symm (D.edge_ne e).symm).trans ?_
  rw [if_neg h.ne_edge.symm, if_pos rfl]
  rfl

/-- The other arcs of old darts are the old ones. -/
theorem edge_old {d : D.Dart} (h1 : d ≠ x) (h2 : d ≠ D.edge x) (h3 : d ≠ e)
    (h4 : d ≠ D.edge e) : (h.push ov).edge (h.old ov d) = h.old ov (D.edge d) :=
  insertBigon_edge_liftDart_of_ne _ _ _ _ _ _ h1 h4
    (fun he => h2 (by rw [← he, D.edge_edge]))
    fun he => h3 (by rw [← D.edge_edge d, he, D.edge_edge])

/-- The arcs at the near crossing. -/
theorem edge_near : (h.push ov).edge (h.near ov 0) = h.old ov x ∧
    (h.push ov).edge (h.near ov 1) = h.old ov (D.edge e) ∧
    (h.push ov).edge (h.near ov 2) = h.far ov 1 ∧ (h.push ov).edge (h.near ov 3) = h.far ov 0 :=
  ⟨insertBigon_edge_last_zero _ _ _ _ _ _, insertBigon_edge_last_one _ _ _ _ _ _,
    insertBigon_edge_last_two _ _ _ _ _ _, insertBigon_edge_last_three _ _ _ _ _ _⟩

/-- The arcs at the far crossing. -/
theorem edge_far : (h.push ov).edge (h.far ov 0) = h.near ov 3 ∧
    (h.push ov).edge (h.far ov 1) = h.near ov 2 ∧ (h.push ov).edge (h.far ov 2) = h.old ov e ∧
    (h.push ov).edge (h.far ov 3) = h.old ov (D.edge x) := by
  refine ⟨insertBigon_edge_inner_zero _ _ _ _ _ _, insertBigon_edge_inner_one _ _ _ _ _ _, ?_, ?_⟩
  · rw [← h.edge_old_right' ov, (h.push ov).edge_edge]
  · rw [← h.edge_old_left' ov, (h.push ov).edge_edge]

/-! ### Functions on the darts -/

/-- A function on the darts of the pushed code from its values on the three kinds of darts. -/
def extend {α : Type*} (G : D.Dart → α) (N F : ZMod 4 → α) (z : (h.push ov).Dart) : α :=
  Fin.lastCases (motive := fun _ => α) (N z.2)
    (fun c => Fin.lastCases (motive := fun _ => α) (F z.2) (fun c' => G (c', z.2)) c) z.1

variable {α : Type*} (G : D.Dart → α) (N F : ZMod 4 → α)

/-- An extended function at an old dart. -/
@[simp] theorem extend_old (d : D.Dart) : h.extend ov G N F (h.old ov d) = G d := by
  unfold extend old liftDart
  rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- An extended function at the near crossing. -/
@[simp] theorem extend_near (i : ZMod 4) : h.extend ov G N F (h.near ov i) = N i := by
  unfold extend near
  rw [Fin.lastCases_last]

/-- An extended function at the far crossing. -/
@[simp] theorem extend_far (i : ZMod 4) : h.extend ov G N F (h.far ov i) = F i := by
  unfold extend far liftDart
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- The old darts keep their directions. -/
theorem out_old (d : D.Dart) : (h.pushOrientation ov).out (h.old ov d) = o.out d :=
  insertBigonOrientation_out o d

/-- The directions at the near crossing. -/
theorem out_near (i : ZMod 4) :
    (h.pushOrientation ov).out (h.near ov i) = bigonOut (o.out x) (!o.out x) i := by
  refine (insertBigonOut_last D x (D.edge e) o.out i).trans ?_
  rw [o.out_edge, h.2.1]

/-- The directions at the far crossing. -/
theorem out_far (i : ZMod 4) :
    (h.pushOrientation ov).out (h.far ov i) = bigonOut (!o.out x) (o.out x) i := by
  refine (insertBigonOut_inner D x (D.edge e) o.out i).trans ?_
  rw [o.out_edge, h.2.1]

/-- The oriented smoothing at an old crossing is the old one. -/
theorem smooth_old (d : D.Dart) :
    (h.push ov).smooth ((h.push ov).seifertResolution (h.pushOrientation ov)) (h.old ov d) =
      h.old ov (D.smooth (D.seifertResolution o) d) := by
  rw [smooth_seifert_eq, smooth_seifert_eq, h.rot_old, h.out_old, h.out_old]
  split_ifs <;> rfl

/-- The oriented smoothing at the near crossing pairs its darts `0`, `1` and `2`, `3`. -/
theorem smooth_near (i : ZMod 4) :
    (h.push ov).smooth ((h.push ov).seifertResolution (h.pushOrientation ov)) (h.near ov i) =
      h.near ov (if i = 0 ∨ i = 2 then i + 1 else i - 1) := by
  have key : ∀ (s : Bool) (i : ZMod 4), bigonOut s (!s) (i + 1) = !bigonOut s (!s) i ↔
      i = 0 ∨ i = 2 := by decide
  rw [smooth_seifert_eq, h.rot_near, h.out_near, h.out_near]
  simp only [key]
  split_ifs <;> rfl

/-- The oriented smoothing at the far crossing pairs its darts `0`, `1` and `2`, `3`. -/
theorem smooth_far (i : ZMod 4) :
    (h.push ov).smooth ((h.push ov).seifertResolution (h.pushOrientation ov)) (h.far ov i) =
      h.far ov (if i = 0 ∨ i = 2 then i + 1 else i - 1) := by
  have key : ∀ (s : Bool) (i : ZMod 4), bigonOut (!s) s (i + 1) = !bigonOut (!s) s i ↔
      i = 0 ∨ i = 2 := by decide
  rw [smooth_seifert_eq, h.rot_far, h.out_far, h.out_far]
  simp only [key]
  split_ifs <;> rfl

/-! ### Face functions and pieces -/

/-- A face function of the code, extended by the value `M` on the bigon. -/
def pushPotential (G : D.Dart → ℚ) (M : ℚ) : (h.push ov).Dart → ℚ :=
  h.extend ov G
    (fun i => if i = 0 then G (D.edge x) else if i = 1 then G x
      else if i = 2 then G (D.edge e) else M)
    fun i => if i = 0 then G (D.edge x) else if i = 1 then M
      else if i = 2 then G (D.edge e) else G e

variable {g : D.Dart → ℚ}

/-- The extension has the values of the function at the old darts. -/
@[simp] theorem pushPotential_old (M : ℚ) (d : D.Dart) :
    h.pushPotential ov g M (h.old ov d) = g d := h.extend_old ov _ _ _ d

/-- At the other end of the arc of an old dart, too, the extension has the old value. -/
theorem pushPotential_edge_old (hg : ∀ d, g (D.rot (D.edge d)) = g d) (M : ℚ) (d : D.Dart) :
    h.pushPotential ov g M ((h.push ov).edge (h.old ov d)) = g (D.edge d) := by
  have hface : g x = g (D.edge (D.edge e)) := h.face_eq g hg
  rw [D.edge_edge] at hface
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  by_cases h1 : d = x
  · subst h1
    simp [h.edge_old_left, pushPotential]
  by_cases h4 : d = D.edge e
  · subst h4
    simp [h.edge_old_right, pushPotential, D.edge_edge, hface, h10]
  by_cases h2 : d = D.edge x
  · subst h2
    simp [h.edge_old_left', pushPotential, D.edge_edge, hface, h30, h31, h32]
  by_cases h3 : d = e
  · subst h3
    simp [h.edge_old_right', pushPotential, h20, h21]
  rw [h.edge_old ov h1 h2 h3 h4, pushPotential_old]

/-- The extension of a face function is a face function. -/
theorem pushPotential_rot (hg : ∀ d, g (D.rot (D.edge d)) = g d) (M : ℚ)
    (z : (h.push ov).Dart) :
    h.pushPotential ov g M ((h.push ov).rot z) =
      h.pushPotential ov g M ((h.push ov).edge z) := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e21 : (2 : ZMod 4) + 1 = 3 := by decide
  have e31 : (3 : ZMod 4) + 1 = 0 := by decide
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [h.pushPotential_edge_old ov hg, h.rot_old, pushPotential_old]
    have := hg (D.edge d)
    rwa [D.edge_edge] at this
  · rw [h.rot_near]
    rcases h4 i with rfl | rfl | rfl | rfl
    · simp [n0, e01, pushPotential, h10]
    · simp [n1, e11, pushPotential, h20, h21]
    · simp [n2, e21, pushPotential, h10, h30, h31, h32]
    · simp [n3, e31, pushPotential]
  · rw [h.rot_far]
    rcases h4 i with rfl | rfl | rfl | rfl
    · simp [f0, e01, pushPotential, h10, h30, h31, h32]
    · simp [f1, e11, pushPotential, h20, h21]
    · simp [f2, e21, pushPotential, h30, h31, h32]
    · simp [f3, e31, pushPotential]

/-- A value at the leaving end of an old arc is kept. -/
theorem sideValue_pushPotential (hg : ∀ d, g (D.rot (D.edge d)) = g d) (M : ℚ) (d : D.Dart) :
    (h.push ov).sideValue (h.pushOrientation ov) (h.pushPotential ov g M) (h.old ov d) =
      D.sideValue o g d := by
  simp [sideValue, h.out_old, h.pushPotential_edge_old ov hg]

include h in
/-- The two darts of a defect lie in one piece. -/
theorem dartsJoined : D.DartsJoined x e := fun f h1 h2 => by
  have := h.face_eq f fun d => (h2 _).trans (h1 d)
  rwa [D.edge_edge] at this

/-- The move keeps the pieces. -/
theorem dartsJoined_push_iff {a b : D.Dart} :
    (h.push ov).DartsJoined (h.old ov a) (h.old ov b) ↔ D.DartsJoined a b := by
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
  constructor
  · intro hj f h1 h2
    have hg : ∀ d, f (D.rot (D.edge d)) = f d := fun d => (h2 _).trans (h1 d)
    have hex : f x = f e := h.dartsJoined f h1 h2
    have hsym : ∀ z, h.pushPotential ov f (f x) ((h.push ov).edge z) =
        h.pushPotential ov f (f x) z := by
      have hold : ∀ d, h.pushPotential ov f (f x) ((h.push ov).edge (h.old ov d)) =
          h.pushPotential ov f (f x) (h.old ov d) := fun d => by
        rw [h.pushPotential_edge_old ov hg, h1, pushPotential_old]
      intro z
      rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hold d
      · have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases h4 i with rfl | rfl | rfl | rfl
        all_goals simp [n0, n1, n2, n3, pushPotential, h1, hex]
      · have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases h4 i with rfl | rfl | rfl | rfl
        all_goals simp [f0, f1, f2, f3, pushPotential, h1, hex]
    have := hj (h.pushPotential ov f (f x)) hsym fun z =>
      (h.pushPotential_rot ov hg (f x) z).trans (hsym z)
    simpa using this
  · intro hj f h1 h2
    have hn : ∀ i, f (h.near ov (i + 1)) = f (h.near ov i) := fun i => h2 (h.near ov i)
    have hf : ∀ i, f (h.far ov (i + 1)) = f (h.far ov i) := fun i => h2 (h.far ov i)
    have a1 : f (h.near ov 1) = f (h.near ov 0) := hn 0
    have a2 : f (h.near ov 2) = f (h.near ov 1) := hn 1
    have b2 : f (h.far ov 2) = f (h.far ov 1) := hf 1
    have b3 : f (h.far ov 3) = f (h.far ov 2) := hf 2
    have c0 := h1 (h.near ov 0)
    have c1 := h1 (h.near ov 1)
    have c2 := h1 (h.near ov 2)
    have d2 := h1 (h.far ov 2)
    have d3 := h1 (h.far ov 3)
    rw [n0] at c0
    rw [n1] at c1
    rw [n2] at c2
    rw [f2] at d2
    rw [f3] at d3
    refine hj (fun d => f (h.old ov d)) (fun d => ?_) fun d => h2 (h.old ov d)
    by_cases k1 : d = x
    · subst k1
      linarith
    by_cases k2 : d = D.edge x
    · subst k2
      rw [D.edge_edge]
      linarith
    by_cases k3 : d = e
    · subst k3
      linarith
    by_cases k4 : d = D.edge e
    · subst k4
      rw [D.edge_edge]
      linarith
    rw [← h.edge_old ov k1 k2 k3 k4]
    exact h1 _

/-- The pieces at the near crossing are that of the defect. -/
theorem dartsJoined_near_two : (h.push ov).DartsJoined (h.old ov x) (h.near ov 2) := by
  refine (dartsJoined_edge _).trans ?_
  rw [h.edge_old_left]
  exact (dartsJoined_rot (h.near ov 0)).trans (dartsJoined_rot (h.near ov 1))

/-! ### The circles -/

/-- The label of an old circle in the pushed code: the second circle of the defect joins the
first. -/
def merged (_h : D.IsDefectPair o x e) (k : D.Circle (D.seifertResolution o)) :
    D.Circle (D.seifertResolution o) :=
  if k = D.dartCircle (D.seifertResolution o) e then D.dartCircle (D.seifertResolution o) x else k

/-- The old circle that labels the circle of a dart of the pushed code. -/
def label : (h.push ov).Dart → D.Circle (D.seifertResolution o) :=
  h.extend ov (fun d => h.merged (D.dartCircle (D.seifertResolution o) d))
    (fun i => if i = 0 ∨ i = 1 then D.dartCircle (D.seifertResolution o) x
      else D.dartCircle (D.seifertResolution o) e)
    fun i => if i = 0 ∨ i = 1 then D.dartCircle (D.seifertResolution o) e
      else D.dartCircle (D.seifertResolution o) x

/-- The labels of the first circle and of the second. -/
theorem merged_eq : h.merged (D.dartCircle (D.seifertResolution o) x) =
      D.dartCircle (D.seifertResolution o) x ∧
    h.merged (D.dartCircle (D.seifertResolution o) e) =
      D.dartCircle (D.seifertResolution o) x := by
  simp [merged]

/-- No old dart has the label of the new circle. -/
theorem merged_ne (k : D.Circle (D.seifertResolution o)) :
    h.merged k ≠ D.dartCircle (D.seifertResolution o) e := by
  unfold merged
  split_ifs with hk
  · exact h.dartCircle_ne
  · exact hk

/-- The label is constant along the arcs. -/
theorem label_edge (z : (h.push ov).Dart) :
    h.label ov ((h.push ov).edge z) = h.label ov z := by
  have hold : ∀ d, h.label ov ((h.push ov).edge (h.old ov d)) = h.label ov (h.old ov d) := by
    intro d
    by_cases h1 : d = x
    · subst h1
      simp [h.edge_old_left, label, h.merged_eq]
    by_cases h2 : d = D.edge x
    · subst h2
      simp [h.edge_old_left', label, h.merged_eq, D.dartCircle_edge,
        (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1)]
    by_cases h3 : d = e
    · subst h3
      simp [h.edge_old_right', label, h.merged_eq, (by decide : (2 : ZMod 4) ≠ 0),
        (by decide : (2 : ZMod 4) ≠ 1)]
    by_cases h4 : d = D.edge e
    · subst h4
      simp [h.edge_old_right, label, h.merged_eq, D.dartCircle_edge]
    simp [h.edge_old ov h1 h2 h3 h4, label, D.dartCircle_edge]
  have hinv : ∀ w z, (h.push ov).edge w = z → h.label ov w = h.label ov z →
      h.label ov ((h.push ov).edge z) = h.label ov z := fun w z hw hl => by
    rw [← hw, (h.push ov).edge_edge, hw, hl]
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hold d
  · rcases h4 i with rfl | rfl | rfl | rfl
    · exact hinv _ _ (h.edge_old_left ov) (by rw [← hold x, h.edge_old_left])
    · exact hinv _ _ (h.edge_old_right ov) (by rw [← hold (D.edge e), h.edge_old_right])
    · simp [n2, label, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]
    · simp [n3, label, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1)]
  · rcases h4 i with rfl | rfl | rfl | rfl
    · simp [f0, label, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1)]
    · simp [f1, label, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]
    · exact hinv _ _ (h.edge_old_right' ov) (by rw [← hold e, h.edge_old_right'])
    · exact hinv _ _ (h.edge_old_left' ov) (by rw [← hold (D.edge x), h.edge_old_left'])

/-- The label is constant along the oriented smoothings. -/
theorem label_smooth (z : (h.push ov).Dart) :
    h.label ov ((h.push ov).smooth
        ((h.push ov).seifertResolution (h.pushOrientation ov)) z) = h.label ov z := by
  have h4 : ∀ i : ZMod 4, ((if i = 0 ∨ i = 2 then i + 1 else i - 1) = 0 ∨
      (if i = 0 ∨ i = 2 then i + 1 else i - 1) = 1) ↔ (i = 0 ∨ i = 1) := by decide
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [h.smooth_old, label, D.dartCircle_smooth]
  · rw [h.smooth_near]
    simp only [label, extend_near, h4]
  · rw [h.smooth_far]
    simp only [label, extend_far, h4]

section Circles

/-- The Seifert resolution of the pushed code. -/
abbrev pushState : (h.push ov).State :=
  (h.push ov).seifertResolution (h.pushOrientation ov)

/-- An arc on an old circle that holds no other arc of the defect still has both ends on one
circle: the rest of the old circle joins them. -/
theorem dartCircle_old_edge_aux (u : D.Dart)
    (hu : ∀ d, D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) u →
      d ≠ u → d ≠ D.edge u → (h.push ov).edge (h.old ov d) = h.old ov (D.edge d)) :
    (h.push ov).dartCircle (h.pushState ov) (h.old ov u) = (h.push ov).dartCircle (h.pushState ov)
        (h.old ov (D.edge u)) := by
  obtain ⟨n, hn, hnu⟩ : ∃ n, 0 < n ∧ (D.seifertPerm o ^ n) u = u :=
    ⟨orderOf (D.seifertPerm o), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  classical
  have hex : ∃ n, 0 < n ∧ (D.seifertPerm o ^ n) u = u := ⟨n, hn, hnu⟩
  have step : ∀ d, (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.seifertPerm o d)) =
      (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.edge d)) := fun d => by
    rw [D.seifertPerm_apply, ← h.smooth_old, dartCircle_smooth]
  have main : ∀ k, 1 ≤ k → k ≤ Nat.find hex →
      (h.push ov).dartCircle (h.pushState ov) (h.old ov ((D.seifertPerm o ^ k) u)) =
          (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.edge u)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hk
      rw [pow_succ', Equiv.Perm.mul_apply, step]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rfl
      have hmin : (D.seifertPerm o ^ k) u ≠ u := fun he =>
        Nat.find_min hex (by omega : k < Nat.find hex) ⟨hk0, he⟩
      have hsame : (D.seifertPerm o).SameCycle u ((D.seifertPerm o ^ k) u) :=
        ⟨(k : ℤ), by rw [zpow_natCast]⟩
      have hne : (D.seifertPerm o ^ k) u ≠ D.edge u := fun he => by
        have := D.out_eq_of_sameCycle o hsame
        rw [he, o.out_edge] at this
        simp at this
      have hc := ((D.dartCircle_eq_iff _ _ _).2 (Or.inl hsame)).symm
      rw [← hu _ hc hmin hne, dartCircle_edge]
      exact ih hk0 (by omega)
  have := main (Nat.find hex) (Nat.find_spec hex).1 le_rfl
  rwa [(Nat.find_spec hex).2] at this

/-- The two ends of every old arc still lie on one circle. -/
theorem dartCircle_old_edge (d : D.Dart) : (h.push ov).dartCircle (h.pushState ov) (h.old ov d) =
    (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.edge d)) := by
  have hc := h.dartCircle_ne
  have hx : (h.push ov).dartCircle (h.pushState ov) (h.old ov x) =
      (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.edge x)) := by
    refine h.dartCircle_old_edge_aux ov x fun d hd h1 h2 => h.edge_old ov h1 h2 ?_ ?_
    · rintro rfl
      exact hc hd.symm
    · rintro rfl
      rw [D.dartCircle_edge] at hd
      exact hc hd.symm
  have he : (h.push ov).dartCircle (h.pushState ov) (h.old ov e) =
      (h.push ov).dartCircle (h.pushState ov) (h.old ov (D.edge e)) := by
    refine h.dartCircle_old_edge_aux ov e fun d hd h3 h4 => h.edge_old ov ?_ ?_ h3 h4
    · rintro rfl
      exact hc hd
    · rintro rfl
      rw [D.dartCircle_edge] at hd
      exact hc hd
  by_cases h1 : d = x
  · subst h1; exact hx
  by_cases h2 : d = D.edge x
  · subst h2; rw [D.edge_edge]; exact hx.symm
  by_cases h3 : d = e
  · subst h3; exact he
  by_cases h4 : d = D.edge e
  · subst h4; rw [D.edge_edge]; exact he.symm
  rw [← h.edge_old ov h1 h2 h3 h4, dartCircle_edge]

/-- The two circles of the defect merge. -/
theorem dartCircle_old_merge : (h.push ov).dartCircle (h.pushState ov) (h.old ov x) =
    (h.push ov).dartCircle (h.pushState ov) (h.old ov e) := by
  rw [h.dartCircle_old_edge ov e, ← dartCircle_edge _ _ (h.old ov x), h.edge_old_left,
    ← dartCircle_edge _ _ (h.old ov (D.edge e)), h.edge_old_right,
    ← dartCircle_smooth _ _ (h.near ov 0), h.smooth_near]
  rfl

/-- Old darts with one label lie on one circle. -/
theorem dartCircle_old_eq {a b : D.Dart}
    (hab : h.merged (D.dartCircle (D.seifertResolution o) a) =
      h.merged (D.dartCircle (D.seifertResolution o) b)) :
    (h.push ov).dartCircle (h.pushState ov) (h.old ov a) = (h.push ov).dartCircle (h.pushState ov)
        (h.old ov b) := by
  have same : ∀ a b, D.dartCircle (D.seifertResolution o) a =
      D.dartCircle (D.seifertResolution o) b → (h.push ov).dartCircle (h.pushState ov)
          (h.old ov a) = (h.push ov).dartCircle (h.pushState ov) (h.old ov b) :=
    fun a b hab => circle_induction hab (r := fun a b => (h.push ov).dartCircle (h.pushState ov)
        (h.old ov a) = (h.push ov).dartCircle (h.pushState ov) (h.old ov b))
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (h.dartCircle_old_edge ov)
      fun d => by rw [← h.smooth_old, dartCircle_smooth]
  unfold merged at hab
  split_ifs at hab with ha hb hb
  · exact same a b (ha.trans hb.symm)
  · exact (same a e ha).trans ((h.dartCircle_old_merge ov).symm.trans (same x b hab))
  · exact (same a x hab).trans ((h.dartCircle_old_merge ov).trans (same e b hb.symm))
  · exact same a b hab

/-- A dart of the pushed code lies on the new small circle or on the circle of an old dart with
the same label. -/
theorem exists_rep (z : (h.push ov).Dart) :
    (h.label ov z = D.dartCircle (D.seifertResolution o) e ∧
        (h.push ov).dartCircle (h.pushState ov) z = (h.push ov).dartCircle (h.pushState ov)
        (h.near ov 2)) ∨
      ∃ d, h.label ov z = h.label ov (h.old ov d) ∧ (h.push ov).dartCircle (h.pushState ov) z =
          (h.push ov).dartCircle (h.pushState ov) (h.old ov d) := by
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  obtain ⟨f0, f1, f2, f3⟩ := h.edge_far ov
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have small : ∀ z, (h.push ov).dartCircle (h.pushState ov) z =
      (h.push ov).dartCircle (h.pushState ov) (h.near ov 2) →
      h.label ov z = D.dartCircle (D.seifertResolution o) e ∧
          (h.push ov).dartCircle (h.pushState ov) z = (h.push ov).dartCircle (h.pushState ov)
          (h.near ov 2) := fun z hz =>
    ⟨(circle_induction hz (r := fun a b => h.label ov a = h.label ov b)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun a => (h.label_edge ov a).symm)
      fun a => (h.label_smooth ov a).symm).trans (by simp [label,
        (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]), hz⟩
  have big : ∀ z d, (h.push ov).edge z = h.old ov d →
      ∃ d, h.label ov z = h.label ov (h.old ov d) ∧ (h.push ov).dartCircle (h.pushState ov) z =
          (h.push ov).dartCircle (h.pushState ov) (h.old ov d) := fun z d hz =>
    ⟨d, by rw [← hz, h.label_edge], by rw [← hz, dartCircle_edge]⟩
  have hn3 : (h.push ov).dartCircle (h.pushState ov) (h.near ov 3) =
      (h.push ov).dartCircle (h.pushState ov) (h.near ov 2) := by
    rw [← dartCircle_smooth _ _ (h.near ov 2), h.smooth_near]
    rfl
  have hf0 : (h.push ov).dartCircle (h.pushState ov) (h.far ov 0) =
      (h.push ov).dartCircle (h.pushState ov) (h.near ov 2) := by
    rw [← n3, dartCircle_edge, hn3]
  have hf1 : (h.push ov).dartCircle (h.pushState ov) (h.far ov 1) =
      (h.push ov).dartCircle (h.pushState ov) (h.near ov 2) := by
    rw [← n2, dartCircle_edge]
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr ⟨d, rfl, rfl⟩
  · rcases h4 i with rfl | rfl | rfl | rfl
    · exact Or.inr (big _ _ n0)
    · exact Or.inr (big _ _ n1)
    · exact Or.inl (small _ rfl)
    · exact Or.inl (small _ hn3)
  · rcases h4 i with rfl | rfl | rfl | rfl
    · exact Or.inl (small _ hf0)
    · exact Or.inl (small _ hf1)
    · exact Or.inr (big _ _ f2)
    · exact Or.inr (big _ _ f3)

/-- Two darts of the pushed code lie on one circle exactly when they have one label. -/
theorem dartCircle_push_eq_iff (z w : (h.push ov).Dart) :
    (h.push ov).dartCircle (h.pushState ov) z = (h.push ov).dartCircle (h.pushState ov) w ↔
        h.label ov z = h.label ov w := by
  constructor
  · exact fun hz => circle_induction hz (r := fun a b => h.label ov a = h.label ov b)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun a => (h.label_edge ov a).symm)
      fun a => (h.label_smooth ov a).symm
  · intro hl
    have hne : ∀ d, h.label ov (h.old ov d) ≠ D.dartCircle (D.seifertResolution o) e := fun d => by
      simpa [label] using h.merged_ne _
    rcases h.exists_rep ov z with ⟨hz, hzc⟩ | ⟨a, hz, hzc⟩ <;>
      rcases h.exists_rep ov w with ⟨hw, hwc⟩ | ⟨b, hw, hwc⟩
    · rw [hzc, hwc]
    · exact absurd (hw.symm.trans (hl.symm.trans hz)) (hne b)
    · exact absurd (hz.symm.trans (hl.trans hw)) (hne a)
    · rw [hzc, hwc]
      exact h.dartCircle_old_eq ov (by simpa [label] using hz.symm.trans (hl.trans hw))

/-- The map from the circles of the pushed code to those of the code. -/
def circleMap : (h.push ov).Circle ((h.push ov).seifertResolution (h.pushOrientation ov)) →
    D.Circle (D.seifertResolution o) :=
  Sum.elim (fun z => h.label ov z.1) (D.loopCircle (D.seifertResolution o))

/-- The map on the circle of a dart is the label. -/
theorem circleMap_dartCircle (z : (h.push ov).Dart) :
    h.circleMap ov ((h.push ov).dartCircle (h.pushState ov) z) = h.label ov z := by
  have hz := ((h.push ov).dartCircle_eq_iff_circleSetoid _ _ _).2
    ((h.push ov).circleSetoid_circleRoot
      ((h.push ov).seifertResolution (h.pushOrientation ov)) z)
  have hl := (h.dartCircle_push_eq_iff ov _ _).1 hz
  refine Eq.trans ?_ hl.symm
  exact elim_dartCircle _ _ (h.label ov) _ z

/-- The circles of the pushed code correspond to the old ones. -/
theorem circleMap_bijective : Function.Bijective (h.circleMap ov) := by
  have hlabel : ∀ z l, h.label ov z ≠ D.loopCircle (D.seifertResolution o) l := fun z l => by
    rcases h.exists_rep ov z with ⟨hz, -⟩ | ⟨d, hz, -⟩ <;> rw [hz]
    · exact D.dartCircle_ne_loopCircle _ e l
    · simp only [label, extend_old, merged]
      split_ifs <;> exact D.dartCircle_ne_loopCircle _ _ l
  constructor
  · intro A B hAB
    rcases exists_eq_dartCircle_or_eq_loopCircle _ _ A with ⟨z, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases exists_eq_dartCircle_or_eq_loopCircle _ _ B with ⟨w, rfl⟩ | ⟨m, rfl⟩
    · rw [circleMap_dartCircle, circleMap_dartCircle] at hAB
      exact (h.dartCircle_push_eq_iff ov z w).2 hAB
    · rw [circleMap_dartCircle] at hAB
      exact absurd hAB (hlabel z m)
    · rw [circleMap_dartCircle] at hAB
      exact absurd hAB.symm (hlabel w l)
    · rw [show l = m from D.loopCircle_injective (D.seifertResolution o) hAB]
  · intro k
    rcases exists_eq_dartCircle_or_eq_loopCircle _ _ k with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · by_cases hd : D.dartCircle (D.seifertResolution o) d =
        D.dartCircle (D.seifertResolution o) e
      · refine ⟨(h.push ov).dartCircle (h.pushState ov) (h.near ov 2), ?_⟩
        simp [circleMap_dartCircle, label, hd, (by decide : (2 : ZMod 4) ≠ 0),
          (by decide : (2 : ZMod 4) ≠ 1)]
      · exact ⟨(h.push ov).dartCircle (h.pushState ov) (h.old ov d), by simp [circleMap_dartCircle,
          label, merged, hd]⟩
    · exact ⟨(h.push ov).loopCircle _ l, rfl⟩

/-- The identification of the Seifert circles before and after the move. -/
noncomputable def circleEquiv :
    (h.push ov).Circle ((h.push ov).seifertResolution (h.pushOrientation ov)) ≃
      D.Circle (D.seifertResolution o) :=
  Equiv.ofBijective _ (h.circleMap_bijective ov)

/-- The identification takes the circle of a dart to its label. -/
theorem circleEquiv_dartCircle (z : (h.push ov).Dart) :
    h.circleEquiv ov ((h.push ov).dartCircle (h.pushState ov) z) = h.label ov z := by
  unfold circleEquiv
  rw [Equiv.ofBijective_apply]
  exact h.circleMap_dartCircle ov z

/-- A Vogel move keeps the number of Seifert circles. -/
theorem numCircles_push :
    (h.push ov).numCircles ((h.push ov).seifertResolution (h.pushOrientation ov)) =
      D.numCircles (D.seifertResolution o) := by
  rw [← card_circle, ← card_circle]
  exact Fintype.card_congr (h.circleEquiv ov)

/-! ### Potentials -/

/-- A face function of the code, with the value `M` on the bigon, is a potential of a new circle
when it jumps by the flow of that circle at the old darts and at the two sides of the bigon. -/
theorem isSeifertPotential_push {g : D.Dart → ℚ} {M : ℚ}
    {k : (h.push ov).Circle ((h.push ov).seifertResolution (h.pushOrientation ov))}
    (hg : ∀ d, g (D.rot (D.edge d)) = g d)
    (hold : ∀ d, ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.old ov d) : ℚ) =
      g d - g (D.edge d))
    (h3 : ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.near ov 3) : ℚ) =
      M - g (D.edge x))
    (h2 : ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.near ov 2) : ℚ) =
      g (D.edge e) - M) :
    (h.push ov).IsSeifertPotential (h.pushOrientation ov) k (h.pushPotential ov g M) := by
  have hzero : ∀ a b, (h.push ov).edge a = b →
      ((h.push ov).seifertFlow (h.pushOrientation ov) k b : ℚ) =
        -((h.push ov).seifertFlow (h.pushOrientation ov) k a : ℚ) := by
    rintro a _ rfl
    unfold seifertFlow
    rw [dartCircle_edge, (h.pushOrientation ov).out_edge]
    split_ifs with u1 u2 <;> simp_all
  refine ⟨fun z => ?_, ?_⟩
  · rw [h.pushPotential_rot ov hg, (h.push ov).edge_edge]
  have back : ∀ a b, (h.push ov).edge a = b →
      ((h.push ov).seifertFlow (h.pushOrientation ov) k a : ℚ) =
        h.pushPotential ov g M a - h.pushPotential ov g M ((h.push ov).edge a) →
      ((h.push ov).seifertFlow (h.pushOrientation ov) k b : ℚ) =
        h.pushPotential ov g M b - h.pushPotential ov g M ((h.push ov).edge b) := by
    intro a b hab ha
    rw [hzero a b hab, ← hab, (h.push ov).edge_edge, ha]
    ring
  have old' : ∀ d, ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.old ov d) : ℚ) =
      h.pushPotential ov g M (h.old ov d) -
        h.pushPotential ov g M ((h.push ov).edge (h.old ov d)) := fun d => by
    rw [hold, h.pushPotential_edge_old ov hg, pushPotential_old]
  obtain ⟨n0, n1, n2, n3⟩ := h.edge_near ov
  have n3' : ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.near ov 3) : ℚ) =
      h.pushPotential ov g M (h.near ov 3) -
        h.pushPotential ov g M ((h.push ov).edge (h.near ov 3)) := by
    rw [h3, n3]
    simp [pushPotential, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1),
      (by decide : (3 : ZMod 4) ≠ 2)]
  have n2' : ((h.push ov).seifertFlow (h.pushOrientation ov) k (h.near ov 2) : ℚ) =
      h.pushPotential ov g M (h.near ov 2) -
        h.pushPotential ov g M ((h.push ov).edge (h.near ov 2)) := by
    rw [h2, n2]
    simp [pushPotential, (by decide : (1 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 0),
      (by decide : (2 : ZMod 4) ≠ 1)]
  intro z
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h.dart_cases ov z with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact old' d
  · rcases h4 i with rfl | rfl | rfl | rfl
    · exact back _ _ (h.edge_old_left ov) (old' x)
    · exact back _ _ (h.edge_old_right ov) (old' (D.edge e))
    · exact n2'
    · exact n3'
  · rcases h4 i with rfl | rfl | rfl | rfl
    · exact back _ _ n3 n3'
    · exact back _ _ n2 n2'
    · exact back _ _ (h.edge_old_right' ov) (old' e)
    · exact back _ _ (h.edge_old_left' ov) (old' (D.edge x))

end Circles

end IsDefectPair

end PD

end Diagram
