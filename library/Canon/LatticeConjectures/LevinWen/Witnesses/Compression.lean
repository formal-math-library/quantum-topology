/-
The loop operators of the Levin–Wen model as nets.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region
import Canon.Lemmas.LatticeConjectures.LevinWen.General.VertexFactor
import Canon.FusionTheory.LevinWen.Witnesses.Bridge
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# The loop operators of the Levin–Wen model as nets

A configuration that is admissible at a vertex shows a state there. Between configurations that
are admissible at the vertices of a region `W` containing those of a face `p`, whatever they are
elsewhere, the operator `B_p^s` keeps what is outside and has the entry of the loop net of `W`
whose corners in `p` carry `s`, all other corners the vacuum, between these states.

## Main definitions

* `LatticeConjectures.LevinWenNet.stateOf`: the state of a configuration at each vertex.
* `LatticeConjectures.LevinWenNet.fillBonds`: the bonds of strands that may be absent.

## Main results

* `LatticeConjectures.LevinWenNet.loopOp_apply_eq_loopNet`: on a region.
* `LatticeConjectures.LevinWenNet.loopOp_apply_eq_net`: on the whole map.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- A junction that is filled in: the one of the string on the left of an edge if it is there, and
of the vacuum string at the label `x` otherwise. -/
def fillLeft (s : M) (o : Option (Σ x x', T.V s x x')) (x : M) : State T :=
  o.elim (unitBond T x).1 fun ψ => ⟨s, ψ⟩

/-- A junction that is filled in, on the right of an edge. -/
def fillRight (s : M) (o : Option (Σ x x', T.V x (T.dual s) x')) (x : M) : State T :=
  o.elim (unitBond T x).2 (rightJunction T s)

/-- The label of a string that may be absent: the vacuum if it is. -/
def strandLabel {α : Type*} (s : M) (o : Option α) : M :=
  o.elim T.one fun _ => s

/-- The label in the middle of an edge, after the string on its left. -/
def midLabel (s : M) (o : Option (Σ x x', T.V s x x')) (x : M) : M :=
  o.elim x fun ψ => ψ.2.1

variable {T}

/-- A junction on the left of an edge determines the string with its junction. -/
theorem leftJunction_inj {s : M} {ψ ψ' : Σ x x', T.V s x x'} :
    (⟨s, ψ⟩ : State T) = ⟨s, ψ'⟩ ↔ ψ = ψ' := by
  simp

/-- A junction on the right of an edge determines the string with its junction. -/
theorem rightJunction_inj {s : M} {χ χ' : Σ x x', T.V x (T.dual s) x'} :
    rightJunction T s χ = rightJunction T s χ' ↔ χ = χ' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨x, x', χ⟩ := χ
  obtain ⟨z, z', χ'⟩ := χ'
  simp only [rightJunction, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

/-- The corner of two junctions of strings on the left is the move of their strands. -/
theorem cornerL_eq_moveL (s : M) (ψa ψc : Σ x x', T.V s x x') :
    cornerL T s ⟨s, ψa⟩ ⟨s, ψc⟩ = T.moveL s (some ψa) (some ψc) := by
  unfold cornerL
  rw [Finset.sum_eq_single ψa, Finset.sum_eq_single ψc]
  · rw [if_pos ⟨rfl, rfl⟩]
  · exact fun ψ _ h => if_neg fun he => h (leftJunction_inj.1 he.2).symm
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun ψ _ h => Finset.sum_eq_zero fun _ _ =>
      if_neg fun he => h (leftJunction_inj.1 he.1).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The corner of the two legs is the move of their strands. -/
theorem cornerMid_eq_moveMid (s : M) (χa : Σ x x', T.V x (T.dual s) x')
    (ψb : Σ x x', T.V s x x') :
    cornerMid T s (rightJunction T s χa) ⟨s, ψb⟩ = T.moveMid s (some χa) (some ψb) := by
  unfold cornerMid
  rw [Finset.sum_eq_single χa, Finset.sum_eq_single ψb]
  · rw [if_pos ⟨rfl, rfl⟩]
  · exact fun ψ _ h => if_neg fun he => h (leftJunction_inj.1 he.2).symm
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun ψ _ h => Finset.sum_eq_zero fun _ _ =>
      if_neg fun he => h (rightJunction_inj.1 he.1).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The corner of two junctions of strings on the right is the move of their strands. -/
theorem cornerR_eq_moveR (s : M) (χb χc : Σ x x', T.V x (T.dual s) x') :
    cornerR T s (rightJunction T s χb) (rightJunction T s χc) =
      T.moveR s (some χb) (some χc) := by
  unfold cornerR
  rw [Finset.sum_eq_single χb, Finset.sum_eq_single χc]
  · rw [if_pos ⟨rfl, rfl⟩]
  · exact fun ψ _ h => if_neg fun he => h (rightJunction_inj.1 he.2).symm
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun ψ _ h => Finset.sum_eq_zero fun _ _ =>
      if_neg fun he => h (rightJunction_inj.1 he.1).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A junction of a vacuum string on the left is the unit one. -/
theorem eq_unit_left {j : State T} {x : M} (h : j.1 = T.one) (hx : j.2.1 = x) :
    j = (unitBond T x).1 ∧ j.2.2.1 = x := by
  obtain ⟨a, b, c, ψ⟩ := j
  dsimp only at h hx
  subst h hx
  obtain rfl := T.vacuum_left b c ψ
  obtain rfl := T.unitR_unique b ψ
  exact ⟨rfl, rfl⟩

/-- A junction of a vacuum string on the right is the unit one. -/
theorem eq_unit_right {j : State T} {x' : M} (h : j.2.1 = T.dual T.one) (hx : j.2.2.1 = x') :
    j = (unitBond T x').2 ∧ j.1 = x' := by
  obtain ⟨a, b, c, χ⟩ := j
  dsimp only at h hx
  rw [BasicTest.dual_one] at h
  subst h hx
  obtain rfl := T.vacuum_right a c χ
  obtain rfl := T.unitL_unique a χ
  exact ⟨rfl, rfl⟩

/-- The units of the vacuum strings on the right are junctions of the string `dual one`. -/
theorem exists_rightJunction_unit (x : M) :
    ∃ χ : T.V x (T.dual T.one) x, rightJunction T T.one ⟨x, x, χ⟩ = (unitBond T x).2 := by
  have key : ∀ o, o = T.one → ∃ χ : T.V x o x, (⟨x, o, x, χ⟩ : State T) = (unitBond T x).2 := by
    rintro o rfl
    exact ⟨T.unitL x, rfl⟩
  exact key _ (BasicTest.dual_one T)

/-- A corner with vacuum strings on the left keeps a state with the labels of its edges. -/
theorem cornerL_fill {s : M} {o₁ o₂ : Option (Σ x x', T.V s x x')} {y' y : State T} {a c : M}
    (h : o₁.isSome = o₂.isSome) (ha : o₁ = none → y.1 = a ∧ y.2.2.1 = c) :
    cornerL T (strandLabel T s o₁) (fillLeft T s o₁ a) (fillLeft T s o₂ c) y' y =
      T.moveL s o₁ o₂ y' y := by
  rcases o₁ with _ | ψa <;> rcases o₂ with _ | ψc <;> simp only [Option.isSome] at h
  · obtain ⟨rfl, rfl⟩ := ha rfl
    change cornerL T T.one ⟨T.one, y.1, y.1, T.unitR y.1⟩
      ⟨T.one, y.2.2.1, y.2.2.1, T.unitR y.2.2.1⟩ y' y = (1 : Matrix (State T) (State T) ℂ) y' y
    rw [cornerL_eq_moveL, FullRegister.moveL_one, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hy : y' = y
    · subst hy
      simp
    · simp [hy]
  · exact absurd h Bool.false_ne_true
  · exact absurd h.symm Bool.false_ne_true
  · exact congrFun (congrFun (cornerL_eq_moveL s ψa ψc) y') y

/-- A corner of vacuum strings between the two legs keeps a state with the labels of its
edges. -/
theorem cornerMid_fill {s : M} {o₁ : Option (Σ x x', T.V x (T.dual s) x')}
    {o₂ : Option (Σ x x', T.V s x x')} {y' y : State T} {a b : M}
    (h : o₁.isSome = o₂.isSome) (ha : o₁ = none → y.1 = a ∧ y.2.1 = b) :
    cornerMid T (strandLabel T s o₁) (fillRight T s o₁ a) (fillLeft T s o₂ b) y' y =
      T.moveMid s o₁ o₂ y' y := by
  rcases o₁ with _ | χa <;> rcases o₂ with _ | ψb <;> simp only [Option.isSome] at h
  · obtain ⟨rfl, rfl⟩ := ha rfl
    obtain ⟨χ, hχ⟩ := exists_rightJunction_unit (T := T) y.1
    change cornerMid T T.one (unitBond T y.1).2
      ⟨T.one, y.2.1, y.2.1, T.unitR y.2.1⟩ y' y = (1 : Matrix (State T) (State T) ℂ) y' y
    rw [← hχ, cornerMid_eq_moveMid, FullRegister.moveMid_one, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hy : y' = y
    · subst hy
      simp
    · simp [hy]
  · exact absurd h Bool.false_ne_true
  · exact absurd h.symm Bool.false_ne_true
  · exact congrFun (congrFun (cornerMid_eq_moveMid s χa ψb) y') y

/-- A corner with vacuum strings on the right keeps a state with the labels of its edges. -/
theorem cornerR_fill {s : M} {o₁ o₂ : Option (Σ x x', T.V x (T.dual s) x')} {y' y : State T}
    {b c : M} (h : o₁.isSome = o₂.isSome) (ha : o₁ = none → y.2.1 = b ∧ y.2.2.1 = c) :
    cornerR T (strandLabel T s o₁) (fillRight T s o₁ b) (fillRight T s o₂ c) y' y =
      T.moveR s o₁ o₂ y' y := by
  rcases o₁ with _ | χb <;> rcases o₂ with _ | χc <;> simp only [Option.isSome] at h
  · obtain ⟨rfl, rfl⟩ := ha rfl
    obtain ⟨χb, hb⟩ := exists_rightJunction_unit (T := T) y.2.1
    obtain ⟨χc, hc⟩ := exists_rightJunction_unit (T := T) y.2.2.1
    change cornerR T T.one (unitBond T y.2.1).2 (unitBond T y.2.2.1).2 y' y =
      (1 : Matrix (State T) (State T) ℂ) y' y
    rw [← hb, ← hc, cornerR_eq_moveR, FullRegister.moveR_one, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hy : y' = y
    · subst hy
      simp
    · simp [hy]
  · exact absurd h Bool.false_ne_true
  · exact absurd h.symm Bool.false_ne_true
  · exact congrFun (congrFun (cornerR_eq_moveR s χb χc) y') y

/-- A fusion on the left takes a label to the middle label of its edge. -/
theorem eq_midLabel_of_fusesTo {s x x' l : M} {o : Option (Σ x x', T.V s x x')}
    (h : T.FusesTo s o none x x') (hx : x = l) : x' = midLabel T s o l := by
  subst hx
  rcases o with _ | ψ
  · exact Eq.symm h
  · exact h.2.symm

/-- The vertex factor of strands that may be absent, with the absent ones filled in by vacuum
strings, is the product of their three moves, at a state with the labels `la`, `lb`, `lc` of the
edges. -/
theorem vertexCore_fill {s : M} {La Lb Lc : Option (Σ x x', T.V s x x')}
    {Ra Rb Rc : Option (Σ x x', T.V x (T.dual s) x')} {y' y : State T} {la lb lc : M}
    (h₁ : La.isSome = Lc.isSome) (h₂ : Ra.isSome = Lb.isSome) (h₃ : Rb.isSome = Rc.isSome)
    (ha : y.1 = la) (hb : y.2.1 = lb) (hc : y.2.2.1 = lc) :
    vertexCore T (strandLabel T s La, strandLabel T s Ra, strandLabel T s Rb)
        (fillLeft T s La la, fillRight T s Ra (midLabel T s La la))
        (fillLeft T s Lb lb, fillRight T s Rb (midLabel T s Lb lb))
        (fillLeft T s Lc lc, fillRight T s Rc (midLabel T s Lc lc)) y' y =
      (T.moveR s Rb Rc * T.moveMid s Ra Lb * T.moveL s La Lc) y' y := by
  rw [vertexCore, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  dsimp only
  rw [cornerL_fill h₁ fun _ => ⟨ha, hc⟩]
  by_cases hL : T.moveL s La Lc y₁ y = 0
  · rw [hL, mul_zero, mul_zero]
  obtain ⟨hL₁, hL₂, hL₃⟩ := FullRegister.moveL_apply_ne_zero T hL
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [cornerMid_fill h₂ fun _ => ⟨eq_midLabel_of_fusesTo hL₁ ha, hL₂.trans hb⟩]
  by_cases hM : T.moveMid s Ra Lb y₂ y₁ = 0
  · rw [hM, mul_zero, mul_zero]
  obtain ⟨-, hM₂, hM₃⟩ := FullRegister.moveMid_apply_ne_zero T hM
  rw [cornerR_fill h₃ fun _ => ⟨eq_midLabel_of_fusesTo hM₂ (hL₂.trans hb),
    hM₃.trans (eq_midLabel_of_fusesTo hL₃ hc)⟩]

/-- A bond that fits an edge on whose sides a string of `s` runs or not is filled in from
junctions of exactly the strands that run there, which take the old label to the new one. -/
theorem exists_fill_of_edgeFits {s l l' : M} {P Q : Prop} [Decidable P] [Decidable Q]
    {g : Bond T} (h : EdgeFits T (if P then s else T.one) (if Q then s else T.one) l l' g) :
    ∃ o : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (o.1.isSome ↔ P) ∧ (o.2.isSome ↔ Q) ∧ T.FusesTo s o.1 o.2 l l' ∧
        g = (fillLeft T s o.1 l, fillRight T s o.2 (midLabel T s o.1 l)) := by
  obtain ⟨⟨a, x₁, x₂, ψ⟩, ⟨b, b', b'', χ⟩⟩ := g
  obtain ⟨c₁, c₄, c₂, c₃, c₅⟩ := h
  dsimp only at c₁ c₂ c₃ c₄ c₅
  subst c₂ c₃ c₅
  by_cases hp₁ : P <;> by_cases hp₂ : Q <;> simp only [hp₁, hp₂, if_true, if_false] at c₁ c₄
  · subst c₁ c₄
    exact ⟨(some ⟨x₁, x₂, ψ⟩, some ⟨x₂, b'', χ⟩), by simp [hp₁], by simp [hp₂],
      ⟨rfl, rfl, rfl⟩, rfl⟩
  · subst c₁
    obtain ⟨hj, hx⟩ := eq_unit_right (j := ⟨x₂, b', b'', χ⟩) c₄ rfl
    rw [hj]
    obtain rfl : x₂ = b'' := hx
    exact ⟨(some ⟨x₁, x₂, ψ⟩, none), by simp [hp₁], by simp [hp₂], ⟨rfl, rfl⟩, rfl⟩
  · subst c₄
    obtain ⟨hj, hm⟩ := eq_unit_left (j := ⟨a, x₁, x₂, ψ⟩) c₁ rfl
    rw [hj]
    obtain rfl : x₂ = x₁ := hm
    exact ⟨(none, some ⟨x₂, b'', χ⟩), by simp [hp₁], by simp [hp₂], ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨hj, hm⟩ := eq_unit_left (j := ⟨a, x₁, x₂, ψ⟩) c₁ rfl
    obtain ⟨hj', hx⟩ := eq_unit_right (j := ⟨x₂, b', b'', χ⟩) c₄ rfl
    rw [hj, hj']
    obtain rfl : x₂ = x₁ := hm
    obtain rfl : x₂ = b'' := hx
    exact ⟨(none, none), by simp [hp₁], by simp [hp₂], rfl, rfl⟩

section Map

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

variable (T Γ dir) in
/-- The state that a configuration shows at a vertex where it is admissible; the vacuum state at
the other vertices. -/
noncomputable def stateOf (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) : State T :=
  open scoped Classical in
  if h : ∃ x, localConfig Γ dir c v = stateConfig Γ dir v x then h.choose
  else ⟨T.one, T.one, T.one, T.unitL T.one⟩

variable (T Γ dir) in
/-- The bond at each dart of the junctions of strands of `s` that may be absent along the edges,
the absent ones filled in by vacuum strings. -/
def fillBonds (s : M) (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')) (d : D) :
    Bond T :=
  (fillLeft T s (Ψ (Γ.edge d)).1 (T.dartLabel Γ c (dir (Γ.edge d))),
    fillRight T s (Ψ (Γ.edge d)).2
      (midLabel T s (Ψ (Γ.edge d)).1 (T.dartLabel Γ c (dir (Γ.edge d)))))

variable (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
include hΓ hdir

/-- The state of an admissible configuration has its local configuration. -/
theorem localConfig_eq_stateConfig_stateOf {c : (x : E ⊕ V) → T.SiteBasis Γ x} {v : V}
    (h : T.IsAdmissibleAt Γ dir c v) :
    localConfig Γ dir c v = stateConfig Γ dir v (stateOf T Γ dir c v) := by
  classical
  have h' := (isAdmissibleAt_iff_exists_stateConfig hdir hΓ c v).1 h
  rw [stateOf, dif_pos h']
  exact h'.choose_spec

/-- The state at a root of an admissible configuration is its only state there. -/
theorem isStateAt_iff_eq_stateOf {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    (hr : Γ.IsRoot dir r) (h : T.IsAdmissibleAt Γ dir c (Γ.vert r)) (x : State T) :
    T.IsStateAt Γ dir c r x ↔ x = stateOf T Γ dir c (Γ.vert r) := by
  rw [isStateAt_iff_localConfig_eq hdir hΓ hr, localConfig_eq_stateConfig_stateOf hΓ hdir h]
  exact ⟨fun e => (stateConfig_injective hdir hΓ _ e).symm, fun e => e ▸ rfl⟩

/-- The labels of the state of an admissible configuration are those of the edges at its root. -/
theorem stateOf_labels {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    (hr : Γ.IsRoot dir r) (h : T.IsAdmissibleAt Γ dir c (Γ.vert r)) :
    (stateOf T Γ dir c (Γ.vert r)).1 =
        T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))) ∧
      (stateOf T Γ dir c (Γ.vert r)).2.1 =
        T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r))) ∧
      (stateOf T Γ dir c (Γ.vert r)).2.2.1 = T.dartLabel Γ c (dir (Γ.edge r)) := by
  have hx := ((isStateAt_iff_eq_stateOf hΓ hdir hr h _).2 rfl).1
  rw [FullRegister.stateLabels_of_isRoot T Γ dir hdir.1 c hr] at hx
  exact ⟨congrArg Prod.fst hx, congrArg (fun t => t.2.1) hx, congrArg (fun t => t.2.2) hx⟩

/-- A state of an admissible configuration shows the labels of the edges along the branching. -/
theorem stateLabel_stateOf {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D}
    (h : T.IsAdmissibleAt Γ dir c (Γ.vert d)) :
    stateLabel Γ dir (stateOf T Γ dir c (Γ.vert d)) d = T.dartLabel Γ c (dir (Γ.edge d)) :=
  (congrFun (congrArg Prod.fst (localConfig_eq_stateConfig_stateOf hΓ hdir h)) ⟨d, rfl⟩).symm

omit [Fintype M] [DecidableEq M] in
/-- The corner labels at a root of a function of the faces: the faces left of the root, left of
the second leg and right of the root. -/
theorem cornerLabels_comp_face (g : F → M) {r : D} (hr : Γ.IsRoot dir r) :
    cornerLabels Γ dir (fun d => g (Γ.face d)) r =
      (g (Γ.face (dir (Γ.edge r))), g (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))),
        g (Γ.face (Γ.flip (dir (Γ.edge r))))) := by
  have hface : ∀ d, Γ.face (Γ.flip (Γ.rot d)) = Γ.face d := fun d => by
    rw [face_flip_eq, Equiv.symm_apply_apply]
  have hr2 : Γ.face (Γ.flip r) = Γ.face (Γ.rot (Γ.rot r)) := by
    rw [← hface (Γ.rot (Γ.rot r)), hΓ.rot_rot_rot]
  obtain ⟨hA, hB⟩ := hr
  unfold cornerLabels firstLeg secondLeg
  by_cases h : dir (Γ.edge r) = r
  · rw [if_pos h, if_pos h, if_pos h, h, hr2, hdir.dir_edge_eq_flip (hB.1 h), hface]
  · have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by_contra fun h' => h (hA.2 h')
    rw [if_neg h, if_neg h, if_neg h, hdir.dir_edge_eq_flip h, hr2, Γ.flip_flip, h1]

variable [Fintype V] [DecidableEq V]

omit hΓ hdir in
/-- An entry of a loop net, as one sum over the bonds: the free darts have unit bonds. -/
theorem loopNet_apply (W : Finset V) {gl : Finset D} (σ : D → M) {y' y : V → State T}
    (hgl : ∀ d ∈ gl, Γ.vert d ∈ W) (h : ∀ v, v ∉ W → y' v = y v) :
    loopNet T Γ dir W gl σ y' y =
      ∑ g : D → Bond T,
        if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧
            (∀ d, Γ.vert d ∈ W → d ∉ gl → ∃ x, g d = unitBond T x) ∧
            (∀ d, Γ.vert d ∉ W → g d = unitBond T T.one) then
          ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
            rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))
        else 0 := by
  classical
  have hpull : ∀ (P : Prop) [Decidable P] (f : (D → Bond T) → ℂ),
      (if P then ∑ g, f g else 0) = ∑ g, if P then f g else 0 := fun P _ f => by
    split_ifs <;> simp
  rw [loopNet, Matrix.sum_apply]
  simp only [net]
  rw [Finset.sum_congr rfl fun β _ => apply_ite (fun A : Matrix _ _ ℂ => A y' y) _ _ _]
  simp only [Matrix.of_apply, if_pos h, Matrix.zero_apply, hpull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single fun d => if d ∈ gl then unitBond T T.one else g d]
  · simp only [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      refine ⟨h3, fun d hd hd' => ?_, fun d hd => ?_⟩
      · simpa [hd'] using h1 d ⟨hd, hd'⟩
      · simpa [show d ∉ gl from fun h' => hd (hgl d h')] using h2 d fun h' => hd h'.1
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun d hd => by simpa [hd.2] using h2 d hd.1 hd.2, fun d hd => ?_⟩, h1,
        fun d hd => by simp [hd]⟩
      by_cases hd' : d ∈ gl
      · simp [hd']
      · simpa [hd'] using h3 d fun hv => hd ⟨hv, hd'⟩
  · intro β hβ
    simp only [← ite_and]
    refine if_neg fun h' => hβ (funext fun d => ?_)
    obtain ⟨⟨-, h2⟩, -, h4⟩ := h'
    split_ifs with hd
    · exact h2 d (by simp [freeDarts, hd])
    · exact (h4 d hd).symm

variable [DecidableEq F]

omit [Fintype V] [DecidableEq V] in
/-- For strands that are present exactly along the face `p`, the root matrix of the filled-in
junctions is the product of the moves of the strands, at the states at the root. -/
theorem rootMatrix_fillBonds_eq_vertexMove {p : F} {s : M}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
    (hΨ : ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
      ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e)))
    {r : D} (hr : Γ.IsRoot dir r) (hc : T.IsAdmissibleAt Γ dir c (Γ.vert r)) :
    rootMatrix T Γ dir (faceLabel T Γ p s) (fillBonds T Γ dir s c Ψ) r
        (stateOf T Γ dir c' (Γ.vert r)) (stateOf T Γ dir c (Γ.vert r)) =
      T.vertexMove s Γ dir Ψ r (stateOf T Γ dir c' (Γ.vert r))
        (stateOf T Γ dir c (Γ.vert r)) := by
  classical
  obtain ⟨f₁, f₂, f₃⟩ := FullRegister.face_legs_of_isRoot Γ dir hΓ hdir r hr
  obtain ⟨ha, hb, hcc⟩ := stateOf_labels hΓ hdir hr hc
  have hσ : cornerLabels Γ dir (faceLabel T Γ p s) r =
      (strandLabel T s (Ψ (Γ.edge (Γ.firstLeg dir r))).1,
        strandLabel T s (Ψ (Γ.edge (Γ.firstLeg dir r))).2,
        strandLabel T s (Ψ (Γ.edge (Γ.secondLeg dir r))).2) := by
    have hside : ∀ {α : Type u} (o : Option α) (f : F), (o.isSome ↔ f = p) →
        strandLabel T s o = if f = p then s else T.one := by
      intro α o f h
      rcases o with _ | o
      · rw [if_neg fun e => Bool.false_ne_true (h.2 e)]
        rfl
      · rw [if_pos (h.1 rfl)]
        rfl
    rw [show faceLabel T Γ p s = fun d => (fun f => if f = p then s else T.one) (Γ.face d)
      from rfl, cornerLabels_comp_face hΓ hdir (fun f => if f = p then s else T.one) hr,
      hside _ _ (hΨ _).1, hside _ _ (hΨ _).2.1, hside _ _ (hΨ _).2.1, f₁, f₂, f₃]
  have hsome : ∀ {α β : Type u} (o : Option α) (o' : Option β) (f : F),
      (o.isSome ↔ f = p) → (o'.isSome ↔ f = p) → o.isSome = o'.isSome :=
    fun _ _ f h h' => Bool.eq_iff_iff.2 (h.trans h'.symm)
  have hcorners := vertexCore_fill (y' := stateOf T Γ dir c' (Γ.vert r))
    (hsome _ _ _ (f₁ ▸ (hΨ (Γ.edge (Γ.firstLeg dir r))).1) (hΨ (Γ.edge r)).1)
    (hsome _ _ _ (f₂ ▸ (hΨ (Γ.edge (Γ.firstLeg dir r))).2.1)
      (hΨ (Γ.edge (Γ.secondLeg dir r))).1)
    (hsome _ _ _ (f₃ ▸ (hΨ (Γ.edge (Γ.secondLeg dir r))).2.1) (hΨ (Γ.edge r)).2.1)
    ha hb hcc
  unfold rootMatrix vertexMove
  rw [hσ]
  split_ifs
  · rw [Matrix.map_apply, Matrix.map_apply]
    exact congrArg Star.star hcorners
  · exact hcorners

omit [Fintype V] in
open scoped Classical in
/-- For strands that are present exactly along the face `p`, the factor of `B_p^s` at a root has
the entry of the root matrix of the filled-in junctions, between the states at the root. -/
theorem rootFactor_eq_rootMatrix_fillBonds {p : F} {s : M}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
    (hΨ : ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
      ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e)))
    {r : D} (hr : Γ.IsRoot dir r) (hc' : T.IsAdmissibleAt Γ dir c' (Γ.vert r))
    (hc : T.IsAdmissibleAt Γ dir c (Γ.vert r)) :
    (if ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r then
        ∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
          if T.IsStateAt Γ dir c' r x' ∧ T.IsStateAt Γ dir c r x then
            T.vertexMove s Γ dir Ψ r x' x
          else 0
      else if c' (Sum.inr (Γ.vert r)) = c (Sum.inr (Γ.vert r)) then 1 else 0) =
      rootMatrix T Γ dir (faceLabel T Γ p s) (fillBonds T Γ dir s c Ψ) r
        (stateOf T Γ dir c' (Γ.vert r)) (stateOf T Γ dir c (Γ.vert r)) := by
  classical
  obtain ⟨f₁, f₂, f₃⟩ := FullRegister.face_legs_of_isRoot Γ dir hΓ hdir r hr
  rw [rootMatrix_fillBonds_eq_vertexMove hΓ hdir hΨ hr hc]
  by_cases hon : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
  · rw [if_pos hon, Finset.sum_eq_single (stateOf T Γ dir c' (Γ.vert r)),
        Finset.sum_eq_single (stateOf T Γ dir c (Γ.vert r))]
    · rw [if_pos ⟨(isStateAt_iff_eq_stateOf hΓ hdir hr hc' _).2 rfl,
        (isStateAt_iff_eq_stateOf hΓ hdir hr hc _).2 rfl⟩]
    · exact fun x _ hx => if_neg fun h =>
        hx ((isStateAt_iff_eq_stateOf hΓ hdir hr hc _).1 h.2)
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg fun h =>
        hx ((isStateAt_iff_eq_stateOf hΓ hdir hr hc' _).1 h.1)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hon]
    obtain ⟨⟨dL, hvL, hfL⟩, ⟨dR, hvR, hfR⟩, ⟨dM, hvM, hfM⟩⟩ :=
      FullRegister.exists_face_eq_of_isRoot Γ dir hΓ hdir hr
    have hnone₁ : ∀ e, Γ.face (dir e) = Γ.face (dir (Γ.edge r)) ∨
        Γ.face (dir e) = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) → (Ψ e).1 = none := by
      intro e he
      by_contra hne
      have hp := (hΨ e).1.1 (Option.isSome_iff_ne_none.2 hne)
      rcases he with he | he
      · exact hon ⟨dL, hfL.trans (he.symm.trans hp), hvL⟩
      · exact hon ⟨dM, hfM.trans (he.symm.trans hp), hvM⟩
    have hnone₂ : ∀ e, Γ.face (Γ.flip (dir e)) = Γ.face (Γ.flip (dir (Γ.edge r))) ∨
        Γ.face (Γ.flip (dir e)) = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) →
          (Ψ e).2 = none := by
      intro e he
      by_contra hne
      have hp := (hΨ e).2.1.1 (Option.isSome_iff_ne_none.2 hne)
      rcases he with he | he
      · exact hon ⟨dR, hfR.trans (he.symm.trans hp), hvR⟩
      · exact hon ⟨dM, hfM.trans (he.symm.trans hp), hvM⟩
    have n1 := hnone₁ _ (Or.inl f₁)
    have n2 := hnone₂ _ (Or.inr f₂)
    have n3 := hnone₁ (Γ.edge (Γ.secondLeg dir r)) (Or.inr rfl)
    have n4 := hnone₂ _ (Or.inl f₃)
    have n5 := hnone₁ (Γ.edge r) (Or.inl rfl)
    have n6 := hnone₂ (Γ.edge r) (Or.inl rfl)
    have hmove : T.vertexMove s Γ dir Ψ r = 1 := by
      unfold vertexMove
      simp only [n1, n2, n3, n4, n5, n6, moveL, moveR, moveMid, mul_one]
      rw [Matrix.map_one Star.star (star_zero ℂ) (star_one ℂ), ite_self]
    rw [hmove, Matrix.one_apply]
    refine if_congr ⟨fun hreg => stateConfig_injective hdir hΓ (Γ.vert r) ?_, fun e => ?_⟩
      rfl rfl
    · rw [← localConfig_eq_stateConfig_stateOf hΓ hdir hc',
        ← localConfig_eq_stateConfig_stateOf hΓ hdir hc]
      refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) hreg
      change T.dartLabel Γ c' (dir (Γ.edge d)) = T.dartLabel Γ c (dir (Γ.edge d))
      have hl : ∀ e, (Ψ e).1 = none → (Ψ e).2 = none →
          T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e) := fun e h1 h2 => by
        have h := (hΨ e).2.2
        rw [h1, h2] at h
        exact h.symm
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
      · exact hl _ n5 n6
      all_goals
        unfold firstLeg at n1 n2
        unfold secondLeg at n3 n4
        by_cases h : dir (Γ.edge r) = r
        · simp only [if_pos h] at n1 n2 n3 n4
          first
            | exact hl _ n1 n2
            | exact hl _ n3 n4
        · simp only [if_neg h] at n1 n2 n3 n4
          first
            | exact hl _ n1 n2
            | exact hl _ n3 n4
    · exact congrArg (fun t : T.LocalConfig Γ (Γ.vert r) => t.2)
        (((localConfig_eq_stateConfig_stateOf hΓ hdir hc').trans
            (congrArg (stateConfig Γ dir (Γ.vert r)) e)).trans
          (localConfig_eq_stateConfig_stateOf hΓ hdir hc).symm)

variable [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq F] [Fintype E] [DecidableEq E]
  hΓ hdir in
/-- A fusion along the face `p` at an edge with neither side on `p` is empty and keeps the
label. -/
theorem eq_none_of_fusesTo {p : F} {s x x' : M} {e : E}
    {o : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
    (h₁ : o.1.isSome ↔ Γ.face (dir e) = p) (h₂ : o.2.isSome ↔ Γ.face (Γ.flip (dir e)) = p)
    (hf : T.FusesTo s o.1 o.2 x x') (hl : Γ.face (dir e) ≠ p)
    (hr : Γ.face (Γ.flip (dir e)) ≠ p) : o = (none, none) ∧ x = x' := by
  obtain ⟨o₁, o₂⟩ := o
  cases o₁ with
  | some _ => exact absurd (h₁.1 rfl) hl
  | none =>
    cases o₂ with
    | some _ => exact absurd (h₂.1 rfl) hr
    | none => exact ⟨rfl, hf⟩

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq F] [Fintype E] [DecidableEq E]
  hΓ in
/-- The bonds filled in along an edge determine the fusions there, given which are present. -/
theorem eq_of_fillBonds_eq {s : M} {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {Ψ₁ Ψ₂ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')} {e : E}
    (h₁ : (Ψ₁ e).1.isSome ↔ (Ψ₂ e).1.isSome) (h₂ : (Ψ₁ e).2.isSome ↔ (Ψ₂ e).2.isSome)
    (h : fillBonds T Γ dir s c Ψ₁ (dir e) = fillBonds T Γ dir s c Ψ₂ (dir e)) :
    Ψ₁ e = Ψ₂ e := by
  simp only [fillBonds, hdir.1, Prod.mk.injEq] at h
  obtain ⟨he₁, he₂⟩ := h
  refine Prod.ext ?_ ?_
  · rcases ho : (Ψ₁ e).1 with _ | ψ <;> rcases ho' : (Ψ₂ e).1 with _ | ψ' <;>
      rw [ho, ho'] at h₁ he₁
    · exact absurd (h₁.2 rfl) Bool.false_ne_true
    · exact absurd (h₁.1 rfl) Bool.false_ne_true
    · exact congrArg some (leftJunction_inj.1 he₁)
  · rcases ho : (Ψ₁ e).2 with _ | χ <;> rcases ho' : (Ψ₂ e).2 with _ | χ' <;>
      rw [ho, ho'] at h₂ he₂
    · exact absurd (h₂.2 rfl) Bool.false_ne_true
    · exact absurd (h₂.1 rfl) Bool.false_ne_true
    · exact congrArg some (rightJunction_inj.1 he₂)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A non-zero root matrix of a string along the face `p` has, at each dart of its vertex, a bond
that fits the sides of the edge of the dart. -/
theorem edgeFits_of_rootMatrix_ne_zero {p : F} {s : M} {g : D → Bond T}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {r d : D} (hr : Γ.IsRoot dir r)
    (hd : Γ.vert d = Γ.vert r) (hc' : T.IsAdmissibleAt Γ dir c' (Γ.vert d))
    (hc : T.IsAdmissibleAt Γ dir c (Γ.vert d))
    (hne : rootMatrix T Γ dir (faceLabel T Γ p s) g r (stateOf T Γ dir c' (Γ.vert r))
      (stateOf T Γ dir c (Γ.vert r)) ≠ 0) :
    EdgeFits T (if Γ.face (dir (Γ.edge d)) = p then s else T.one)
      (if Γ.face (Γ.flip (dir (Γ.edge d))) = p then s else T.one)
      (T.dartLabel Γ c (dir (Γ.edge d))) (T.dartLabel Γ c' (dir (Γ.edge d))) (g d) := by
  have h := bondFits_of_rootMatrix_ne_zero hdir hΓ hr hne hd
  have hlc : faceLabel T Γ p s (leftCorner Γ dir d) =
      if Γ.face (dir (Γ.edge d)) = p then s else T.one := by
    unfold leftCorner faceLabel
    by_cases ho : dir (Γ.edge d) = d
    · rw [if_pos ho, ho]
    · rw [if_neg ho, hdir.dir_edge_eq_flip ho, face_flip_eq]
  have hrc : faceLabel T Γ p s (rightCorner Γ dir d) =
      if Γ.face (Γ.flip (dir (Γ.edge d))) = p then s else T.one := by
    unfold rightCorner faceLabel
    by_cases ho : dir (Γ.edge d) = d
    · rw [if_pos ho, ho, face_flip_eq]
    · rw [if_neg ho, hdir.dir_edge_eq_flip ho, Γ.flip_flip]
  unfold BondFits at h
  rw [hlc, hrc, ← hd, stateLabel_stateOf hΓ hdir hc, stateLabel_stateOf hΓ hdir hc'] at h
  exact h

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq F] [Fintype E] [DecidableEq E]
  hΓ hdir in
/-- A dart of a region is glued exactly when the other end of its edge is. -/
theorem IsRegion.flip_mem_iff {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {d : D} :
    Γ.flip d ∈ gl ↔ d ∈ gl :=
  ⟨fun h => by simpa [Γ.flip_flip] using hR.flip_mem _ h, hR.flip_mem d⟩

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq F] [Fintype E] [DecidableEq E]
  hΓ in
/-- A dart of a region is glued exactly when the first dart of its edge is. -/
theorem IsRegion.dir_edge_mem_iff {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) (d : D) :
    dir (Γ.edge d) ∈ gl ↔ d ∈ gl := by
  by_cases h : dir (Γ.edge d) = d
  · rw [h]
  · rw [hdir.dir_edge_eq_flip h, hR.flip_mem_iff]

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq F] [Fintype E] [DecidableEq E]
  hΓ hdir in
/-- A fusion along the face `p` at an edge that is not glued is empty and keeps the label. -/
theorem eq_none_of_dir_notMem {p : F} {s : M} {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (hp : ∀ d, Γ.face d = p → d ∈ gl) {x x' : M} {e : E}
    {o : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
    (h : (o.1.isSome ↔ Γ.face (dir e) = p) ∧ (o.2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
      T.FusesTo s o.1 o.2 x x') (he : dir e ∉ gl) :
    o.1 = none ∧ o.2 = none ∧ x = x' := by
  obtain ⟨ho, hx⟩ := eq_none_of_fusesTo h.1 h.2.1 h.2.2
    (fun h => he (hp _ h)) fun h => he (hR.flip_mem_iff.1 (hp _ h))
  exact ⟨congrArg Prod.fst ho, congrArg Prod.snd ho, hx⟩

/-- `B_p^s` has no entry between configurations that differ outside a region with the sides of
the face `p` glued, the second admissible in it. -/
theorem loopOp_apply_eq_zero {p : F} {s : M} {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (hp : ∀ d, Γ.face d = p → d ∈ gl) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v ∈ W, T.IsAdmissibleAt Γ dir c v)
    (h : ¬((∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v))) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ dir p s) c' c = 0 := by
  classical
  rw [loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    if_pos fun d hd => hc _ (hR.vert_mem d (hp d hd))]
  refine Finset.sum_eq_zero fun Ψ _ => ?_
  refine ite_eq_right_iff.2 fun hΨ => ?_
  obtain hl | hv := not_and_or.1 h
  · refine absurd (fun d hd => ?_) hl
    have hl' : T.dartLabel Γ c (dir (Γ.edge d)) = T.dartLabel Γ c' (dir (Γ.edge d)) :=
      (eq_none_of_dir_notMem hR hp (hΨ _)
          fun h => hd ((hR.dir_edge_mem_iff hdir d).1 h)).2.2
    by_cases hdd : dir (Γ.edge d) = d
    · simp only [hdd] at hl'
      exact hl'.symm
    · have h' : d = Γ.flip (dir (Γ.edge d)) := by
        rw [hdir.dir_edge_eq_flip hdd, Γ.flip_flip]
      rw [h', FullRegister.dartLabel_flip, FullRegister.dartLabel_flip]
      exact congrArg T.dual hl'.symm
  · simp only [not_forall] at hv
    obtain ⟨v, hvW, hv⟩ := hv
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot hΓ v
    subst hrv
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩) ?_
    rw [if_neg fun ⟨d, hd, hdv⟩ => hvW (hdv ▸ hR.vert_mem d (hp d hd)), if_neg hv]

omit [Fintype V] [Fintype E] [DecidableEq E] hΓ in
/-- Bonds that fit the sides of the face `p` at the vertices of a region, glued along it, are
filled in from a family of fusions along `p`. -/
theorem exists_fillBonds_eq {p : F} {s : M} {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (hp : ∀ d, Γ.face d = p → d ∈ gl) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {g : D → Bond T}
    (hlab : ∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d)
    (hglue : ∀ d ∈ gl, g (Γ.flip d) = g d)
    (hout : ∀ d, Γ.vert d ∉ W → g d = unitBond T T.one)
    (hfits : ∀ d, Γ.vert d ∈ W →
      EdgeFits T (if Γ.face (dir (Γ.edge d)) = p then s else T.one)
        (if Γ.face (Γ.flip (dir (Γ.edge d))) = p then s else T.one)
        (T.dartLabel Γ c (dir (Γ.edge d))) (T.dartLabel Γ c' (dir (Γ.edge d))) (g d)) :
    ∃ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))) ∧
        (fun d => if Γ.vert d ∈ W then fillBonds T Γ dir s c Ψ d else unitBond T T.one) = g := by
  have hgd : ∀ d ∈ gl, g d = g (dir (Γ.edge d)) := fun d hd => by
    by_cases h : dir (Γ.edge d) = d
    · rw [h]
    · rw [hdir.dir_edge_eq_flip h, hglue d hd]
  have hfree : ∀ d, Γ.vert d ∈ W → d ∉ gl →
      g d = unitBond T (T.dartLabel Γ c (dir (Γ.edge d))) := by
    intro d hdW hd
    obtain ⟨c₁, c₄, c₂, c₃, c₅⟩ := hfits d hdW
    have h1 : Γ.face (dir (Γ.edge d)) ≠ p := fun h => hd ((hR.dir_edge_mem_iff hdir d).1 (hp _ h))
    have h2 : Γ.face (Γ.flip (dir (Γ.edge d))) ≠ p :=
      fun h => hd ((hR.dir_edge_mem_iff hdir d).1 (hR.flip_mem_iff.1 (hp _ h)))
    rw [if_neg h1] at c₁
    rw [if_neg h2] at c₄
    obtain ⟨e₁, -⟩ := eq_unit_left c₁ c₂
    obtain ⟨e₂, -⟩ := eq_unit_right c₄ c₅
    have hll : T.dartLabel Γ c' (dir (Γ.edge d)) =
        T.dartLabel Γ c (dir (Γ.edge d)) :=
      hlab _ fun h => hd ((hR.dir_edge_mem_iff hdir d).1 h)
    rw [hll] at e₂
    exact Prod.ext e₁ e₂
  have hside : ∀ e, ∃ o : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (o.1.isSome ↔ Γ.face (dir e) = p) ∧ (o.2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo s o.1 o.2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e)) ∧
        (dir e ∈ gl →
          g (dir e) = (fillLeft T s o.1 (T.dartLabel Γ c (dir e)),
            fillRight T s o.2 (midLabel T s o.1 (T.dartLabel Γ c (dir e))))) ∧
        (dir e ∉ gl → o = (none, none)) := by
    intro e
    by_cases he : dir e ∈ gl
    · have hfe := hfits (dir e) (hR.vert_mem _ he)
      rw [hdir.1] at hfe
      obtain ⟨o, h1, h2, h3, h4⟩ := exists_fill_of_edgeFits hfe
      exact ⟨o, h1, h2, h3, fun _ => h4, fun h => absurd he h⟩
    · exact ⟨(none, none), by simpa using fun h => he (hp _ h),
        by simpa using fun h => he (hR.flip_mem_iff.1 (hp _ h)), (hlab _ he).symm,
        fun h => absurd h he, fun _ => rfl⟩
  choose Ψ h₁ h₂ h₃ h₄ h₅ using hside
  refine ⟨Ψ, fun e => ⟨h₁ e, h₂ e, h₃ e⟩, funext fun d => ?_⟩
  by_cases hdW : Γ.vert d ∈ W
  swap
  · exact (if_neg hdW).trans (hout d hdW).symm
  refine (if_pos hdW).trans ?_
  by_cases hd : d ∈ gl
  · change (fillLeft T s (Ψ (Γ.edge d)).1 (T.dartLabel Γ c (dir (Γ.edge d))),
      fillRight T s (Ψ (Γ.edge d)).2
        (midLabel T s (Ψ (Γ.edge d)).1 (T.dartLabel Γ c (dir (Γ.edge d))))) = g d
    rw [← h₄ _ ((hR.dir_edge_mem_iff hdir d).2 hd), ← hgd d hd]
  · have h := h₅ _ fun h => hd ((hR.dir_edge_mem_iff hdir d).1 h)
    rw [hfree d hdW hd]
    simp only [fillBonds, h]
    rfl

/-- Between configurations that are admissible at the vertices of a region with the sides of the
face `p` glued, `B_p^s` keeps what lies outside the region and has the entry of its loop net
between any two families of states that show those of the configurations inside. -/
theorem loopOp_apply_eq_loopNet (p : F) (s : M)
    {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) (hp : ∀ d, Γ.face d = p → d ∈ gl)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc' : ∀ v ∈ W, T.IsAdmissibleAt Γ dir c' v)
    (hc : ∀ v ∈ W, T.IsAdmissibleAt Γ dir c v) {y' y : V → State T}
    (hy' : ∀ v ∈ W, y' v = stateOf T Γ dir c' v) (hy : ∀ v ∈ W, y v = stateOf T Γ dir c v)
    (hout : ∀ v, v ∉ W → y' v = y v)
    [Decidable ((∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v))] :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ dir p s) c' c =
      if (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
          ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v) then
        loopNet T Γ dir W gl (faceLabel T Γ p s) y' y
      else 0 := by
  classical
  have hpW : ∀ d, Γ.face d = p → Γ.vert d ∈ W := fun d hd => hR.vert_mem d (hp d hd)
  by_cases hsame : (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v)
  swap
  · rw [if_neg hsame, loopOp_apply_eq_zero hΓ hdir hR hp hc hsame]
  rw [loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    if_pos fun d hd => hc _ (hR.vert_mem d (hp d hd))]
  rw [if_pos hsame, loopNet_apply W _ hR.vert_mem hout]
  obtain ⟨hsameLab, hsameSite⟩ := hsame
  let GW : (E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')) →
      D → Bond T := fun Ψ d =>
    if Γ.vert d ∈ W then fillBonds T Γ dir s c Ψ d else unitBond T T.one
  -- the terms of valid families of fusions
  have hterm := fun (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'))
      hΨ r (hr : r ∈ Finset.univ.filter fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W) =>
    rootFactor_eq_rootMatrix_fillBonds hΓ hdir (p := p) (Ψ := Ψ) hΨ (Finset.mem_filter.1 hr).2.1
      (hc' _ (Finset.mem_filter.1 hr).2.2) (hc _ (Finset.mem_filter.1 hr).2.2)
  have hGW : ∀ Ψ, ∀ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir (faceLabel T Γ p s) (GW Ψ) r (y' (Γ.vert r)) (y (Γ.vert r)) =
        rootMatrix T Γ dir (faceLabel T Γ p s) (fillBonds T Γ dir s c Ψ) r
          (stateOf T Γ dir c' (Γ.vert r)) (stateOf T Γ dir c (Γ.vert r)) := by
    intro Ψ r hr
    have hrW := (Finset.mem_filter.1 hr).2.2
    rw [hy' _ hrW, hy _ hrW, rootMatrix_congr (g' := fillBonds T Γ dir s c Ψ) (fun _ _ => rfl)
      fun d hd => if_pos (hd ▸ hrW)]
  have hsplit : ∀ f : D → ℂ, (∀ r, Γ.vert r ∉ W → f r = 1) →
      ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir), f r =
        ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W), f r := fun f hf => by
    rw [← Finset.filter_filter]
    exact (Finset.prod_filter_of_ne fun r _ hne => by_contra fun hrW => hne (hf r hrW)).symm
  have hoff : ∀ r, Γ.vert r ∉ W → ¬∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r :=
    fun r hr ⟨d, hd, hv⟩ => hr (hv ▸ hR.vert_mem d (hp d hd))
  -- change of variables from fusions to bonds
  refine Finset.sum_bij_ne_zero (fun Ψ _ _ => GW Ψ) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro Ψ₁ _ h₁ Ψ₂ _ h₂ heq
    rw [ite_ne_right_iff] at h₁ h₂
    funext e
    by_cases hev : dir e ∈ gl
    swap
    · obtain ⟨p1, p2, -⟩ := eq_none_of_dir_notMem hR hp (h₁.1 e) hev
      obtain ⟨q1, q2, -⟩ := eq_none_of_dir_notMem hR hp (h₂.1 e) hev
      exact Prod.ext (p1.trans q1.symm) (p2.trans q2.symm)
    refine eq_of_fillBonds_eq (c := c) hdir ((h₁.1 e).1.trans (h₂.1 e).1.symm)
      ((h₁.1 e).2.1.trans (h₂.1 e).2.1.symm) ?_
    simpa only [GW, if_pos (hR.vert_mem _ hev)] using congrFun heq (dir e)
  · intro g _ hg
    rw [ite_ne_right_iff, Finset.prod_ne_zero_iff] at hg
    obtain ⟨⟨hglue, -, hout'⟩, hne⟩ := hg
    obtain ⟨Ψ, hΨ, hG⟩ := exists_fillBonds_eq hdir (c' := c') (c := c) hR hp hsameLab hglue
      hout' fun d hdW => by
        obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot hΓ (Γ.vert d)
        have hrW : Γ.vert r ∈ W := hrv.symm ▸ hdW
        have h := hne r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hrW⟩)
        rw [hy' _ hrW, hy _ hrW] at h
        exact edgeFits_of_rootMatrix_ne_zero hΓ hdir hr hrv.symm (hc' _ hdW) (hc _ hdW) h
    refine ⟨Ψ, Finset.mem_univ _, ?_, hG⟩
    rw [if_pos hΨ, hsplit _ fun r hr => by rw [if_neg (hoff r hr), if_pos (hsameSite _ hr)],
      Finset.prod_ne_zero_iff]
    intro r hr
    rw [hterm Ψ hΨ r hr, ← hGW Ψ r hr]
    change rootMatrix T Γ dir _ (GW Ψ) r _ _ ≠ 0
    rw [show GW Ψ = g from hG]
    exact hne r hr
  · intro Ψ _ hΨ
    rw [ite_ne_right_iff] at hΨ
    rw [if_pos hΨ.1, hsplit _ fun r hr => by rw [if_neg (hoff r hr), if_pos (hsameSite _ hr)],
      if_pos, Finset.prod_congr rfl (hterm Ψ hΨ.1), Finset.prod_congr rfl (hGW Ψ)]
    refine ⟨fun d hd => ?_, fun d hdW hd => ?_, fun d hdW => if_neg hdW⟩
    · simp only [GW, fillBonds, if_pos (hR.vert_mem _ hd),
        if_pos (hR.vert_mem _ (hR.flip_mem d hd)),
        Γ.edge_flip_apply]
    · obtain ⟨n1, n2, -⟩ := eq_none_of_dir_notMem hR hp (hΨ.1 (Γ.edge d))
        fun h => hd ((hR.dir_edge_mem_iff hdir d).1 h)
      refine ⟨T.dartLabel Γ c (dir (Γ.edge d)), ?_⟩
      simp only [GW, fillBonds, if_pos hdW, n1, n2]
      rfl

/-- Between admissible configurations the operator `B_p^s` has the entry of its net on the whole
map, between their states. -/
theorem loopOp_apply_eq_net (p : F) (s : M) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc' : ∀ v, T.IsAdmissibleAt Γ dir c' v) (hc : ∀ v, T.IsAdmissibleAt Γ dir c v)
    (β : D → Bond T) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ dir p s) c' c =
      net T Γ dir Finset.univ Finset.univ (faceLabel T Γ p s) β (stateOf T Γ dir c')
        (stateOf T Γ dir c) := by
  classical
  rw [loopOp_apply_eq_loopNet hΓ hdir p s (W := Finset.univ) (gl := Finset.univ)
      ⟨fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩ (fun _ _ => Finset.mem_univ _)
      (fun v _ => hc' v) (fun v _ => hc v) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v h => absurd (Finset.mem_univ v) h),
    if_pos ⟨fun d h => absurd (Finset.mem_univ d) h, fun v h => absurd (Finset.mem_univ v) h⟩,
    loopNet_apply _ _ (fun _ _ => Finset.mem_univ _) fun v h => absurd (Finset.mem_univ v) h,
    net, Matrix.of_apply, if_pos fun v h => absurd (Finset.mem_univ v) h]
  exact Finset.sum_congr rfl fun g _ => if_congr (by simp) rfl rfl

end Map

end LatticeConjectures.LevinWenNet
