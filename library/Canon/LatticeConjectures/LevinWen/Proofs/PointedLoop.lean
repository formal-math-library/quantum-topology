/-
The operators B_p^s of a pointed Levin–Wen model in closed form.
-/
import Canon.LatticeConjectures.LevinWen.Proofs.Configurations
import Canon.Lemmas.LatticeConjectures.LevinWen.PhaseDefs
import Canon.Lemmas.LatticeConjectures.Pointed.Phases

/-!
# The loop operators of a pointed Levin–Wen model

For a pointed fusion theory with group of labels `M` and associativity phase `ω`, the operator
`B_p^s` takes the basis state of a configuration `c` that is admissible at the vertices of `p` to
`gaugePhase ω g c` times the basis state of the gauge transform of `c` by the function `g` that is
`s` at `p` and `1` elsewhere (`loopOp_single`). In particular it is monomial.

The corner matrices give the three factors of `LatticeConjectures.LevinWen.vertexPhase`: the loop
is fused into each side of an edge in one way, first on the left and then on the right.
-/

namespace LatticeConjectures.Pointed

open FusionTheory LatticeConjectures.LevinWen

/-- If the column `y` of a matrix `A` is `v` times the basis vector at `f`, then the column `y`
of a product `B * A` is `v` times the column `f` of `B`. -/
theorem mul_apply_of_monomial_column {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ)
    (y' y f : n) (v : ℂ) (h : ∀ z, A z y = if z = f then v else 0) :
    (B * A) y' y = B y' f * v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem f (Finset.mem_univ _), h f, if_pos rfl]
  intro z _ hz
  rw [h z, if_neg hz, mul_zero]

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Group M]
variable (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- The vertex state with first label `a` and second label `b`; its root label is `a * b`. -/
noncomputable def stateOf (a b : M) : Σ a b c, T.V a b c :=
  ⟨a, b, a * b, ((nonempty_V_iff hV).2 rfl).some⟩

/-- A vertex state is determined by its first two labels. -/
theorem eq_stateOf_iff (y : Σ a b c, T.V a b c) (a b : M) :
    y = stateOf hV a b ↔ y.1 = a ∧ y.2.1 = b := by
  refine ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨a', b', c', x⟩ := y
  rintro ⟨rfl, rfl⟩
  obtain rfl := mul_eq_of_V hV x
  have := subsingleton_V hV a' b' (a' * b')
  rw [stateOf, Subsingleton.elim x ((nonempty_V_iff hV).2 rfl).some]

/-- The fusion of a strand with label `s` into an edge with label `x` from the left. -/
noncomputable def leftFusion (s x : M) : Σ x x', T.V s x x' :=
  ⟨x, s * x, ((nonempty_V_iff hV).2 rfl).some⟩

/-- The fusion of a strand with label `s` into an edge with label `x` from the right. -/
noncomputable def rightFusion (s x : M) : Σ x x', T.V x (T.dual s) x' :=
  ⟨x, x * s⁻¹, ((nonempty_V_iff hV).2 (by rw [dual_eq hV])).some⟩

/-- A strand fuses into an edge from the left in one way. -/
theorem eq_leftFusion {s : M} (ψ : Σ x x', T.V s x x') : ψ = leftFusion hV s ψ.1 := by
  obtain ⟨x, x', v⟩ := ψ
  obtain rfl := mul_eq_of_V hV v
  have := subsingleton_V hV s x (s * x)
  simp only [leftFusion, Subsingleton.elim v ((nonempty_V_iff hV).2 rfl).some]

/-- A strand fuses into an edge from the right in one way. -/
theorem eq_rightFusion {s : M} (χ : Σ x x', T.V x (T.dual s) x') :
    χ = rightFusion hV s χ.1 := by
  obtain ⟨x, x', v⟩ := χ
  obtain rfl : x * s⁻¹ = x' := by rw [← dual_eq hV]; exact mul_eq_of_V hV v
  have := subsingleton_V hV x (T.dual s) (x * s⁻¹)
  simp only [rightFusion, Subsingleton.elim v ((nonempty_V_iff hV).2 (by rw [dual_eq hV])).some]

/-- The conditions of `loopOp` on the two fusions into an edge with label `l`, present exactly
when `P` and `Q` hold, determine the fusions and the new label. -/
theorem fusesTo_iff_eq (s : M) (P Q : Prop) [Decidable P] [Decidable Q]
    (ψ : Option (Σ x x', T.V s x x')) (χ : Option (Σ x x', T.V x (T.dual s) x')) (l l' : M) :
    ((ψ.isSome ↔ P) ∧ (χ.isSome ↔ Q) ∧ T.FusesTo s ψ χ l l') ↔
      l' = (if P then s else 1) * l * (if Q then s else 1)⁻¹ ∧
        ψ = (if P then some (leftFusion hV s l) else none) ∧
          χ = (if Q then some (rightFusion hV s ((if P then s else 1) * l)) else none) := by
  constructor
  · rintro ⟨hP, hQ, h⟩
    rcases ψ with _ | ψ <;> rcases χ with _ | χ
    · have nP : ¬ P := by simpa using hP
      have nQ : ¬ Q := by simpa using hQ
      simp only [FusesTo] at h
      simp [nP, nQ, h]
    · have nP : ¬ P := by simpa using hP
      have pQ : Q := by simpa using hQ
      obtain ⟨h1, h2⟩ := h
      simp only [if_neg nP, if_pos pQ, one_mul]
      subst h1 h2
      exact ⟨congrArg (·.2.1) (eq_rightFusion hV χ), trivial, congrArg some (eq_rightFusion hV χ)⟩
    · have pP : P := by simpa using hP
      have nQ : ¬ Q := by simpa using hQ
      obtain ⟨h1, h2⟩ := h
      simp only [if_pos pP, if_neg nQ, inv_one, mul_one]
      subst h1 h2
      exact ⟨congrArg (·.2.1) (eq_leftFusion hV ψ), congrArg some (eq_leftFusion hV ψ), trivial⟩
    · have pP : P := by simpa using hP
      have pQ : Q := by simpa using hQ
      obtain ⟨h1, h2, h3⟩ := h
      simp only [if_pos pP, if_pos pQ]
      subst h1 h3
      have h4 : χ.1 = s * ψ.1 := h2.symm.trans (congrArg (·.2.1) (eq_leftFusion hV ψ))
      rw [← h4]
      exact ⟨congrArg (·.2.1) (eq_rightFusion hV χ), congrArg some (eq_leftFusion hV ψ),
        congrArg some (eq_rightFusion hV χ)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp [hP, hQ, FusesTo, leftFusion, rightFusion]

/-- The entries of `moveL` when the strand is present exactly if `P` holds. -/
theorem moveL_apply_ite (s : M) (P : Prop) [Decidable P] (a c : M)
    (z y : Σ a b c, T.V a b c) (hy : P → y.1 = a ∧ y.2.2.1 = c) :
    T.moveL s (if P then some (leftFusion hV s a) else none)
        (if P then some (leftFusion hV s c) else none) z y =
      if z = stateOf hV ((if P then s else 1) * y.1) y.2.1 then
        (((assocPhase T (if P then s else 1) y.1 y.2.1)⁻¹ : Circle) : ℂ) else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    obtain ⟨a₀, b₀, c₀, x⟩ := y
    obtain ⟨rfl, rfl⟩ := hy hP
    dsimp only
    by_cases hz : z = stateOf hV (s * a₀) b₀
    · rw [if_pos hz]
      obtain ⟨a₁, b₁, c₁, x₁⟩ := z
      obtain ⟨rfl, rfl⟩ : a₁ = s * a₀ ∧ b₁ = b₀ := (eq_stateOf_iff hV _ _ _).1 hz
      obtain rfl : c₁ = s * c₀ := by
        rw [← mul_eq_of_V hV x₁, ← mul_eq_of_V hV x, mul_assoc]
      rw [leftFusion, leftFusion, FullRegister.moveL_apply, vertexWeight_eq_one hV,
        vertexWeight_eq_one hV, F_eq hV, coe_inv_assocPhase hV]
      simp
    · rw [if_neg hz]
      by_contra hne
      obtain ⟨h1, h2, -⟩ := FullRegister.moveL_apply_ne_zero T hne
      exact hz ((eq_stateOf_iff hV _ _ _).2 ⟨h1.2.symm, h2⟩)
  · simp only [if_neg hP, one_mul, assocPhase_one_left hV, inv_one, Circle.coe_one]
    change (1 : Matrix _ _ ℂ) z y = _
    rw [Matrix.one_apply, ← (eq_stateOf_iff hV y _ _).2 ⟨rfl, rfl⟩]

/-- The entries of `moveMid` when the strand is present exactly if `P` holds. -/
theorem moveMid_apply_ite (s : M) (P : Prop) [Decidable P] (a b : M)
    (z y : Σ a b c, T.V a b c) (hy : P → y.1 = a ∧ y.2.1 = b) :
    T.moveMid s (if P then some (rightFusion hV s a) else none)
        (if P then some (leftFusion hV s b) else none) z y =
      if z = stateOf hV (y.1 * (if P then s else 1)⁻¹) ((if P then s else 1) * y.2.1) then
        ((assocPhase T (if P then s else 1)⁻¹ (if P then s else 1) y.2.1 *
          (assocPhase T y.1 (if P then s else 1)⁻¹ ((if P then s else 1) * y.2.1))⁻¹ : Circle) : ℂ)
      else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    obtain ⟨a₀, b₀, c₀, x⟩ := y
    obtain ⟨rfl, rfl⟩ := hy hP
    dsimp only
    by_cases hz : z = stateOf hV (a₀ * s⁻¹) (s * b₀)
    · rw [if_pos hz]
      obtain ⟨a₁, b₁, c₁, x₁⟩ := z
      obtain ⟨rfl, rfl⟩ : a₁ = a₀ * s⁻¹ ∧ b₁ = s * b₀ := (eq_stateOf_iff hV _ _ _).1 hz
      obtain rfl : c₁ = c₀ := by
        rw [← mul_eq_of_V hV x₁, ← mul_eq_of_V hV x]
        group
      obtain ⟨χ⟩ := (nonempty_V_iff hV (a := T.dual s) (b := s * b₀) (c := b₀)).2
        (by rw [dual_eq hV, inv_mul_cancel_left])
      rw [leftFusion, rightFusion, FullRegister.moveMid_apply, vertexWeight_eq_one hV,
        vertexWeight_eq_one hV, qdim_eq_one hV, sum_V hV χ, F_eq hV, F_eq hV, Circle.coe_mul,
        coe_assocPhase hV, coe_inv_assocPhase hV, dual_eq hV]
      simp
    · rw [if_neg hz]
      by_contra hne
      obtain ⟨h1, h2, -⟩ := FullRegister.moveMid_apply_ne_zero T hne
      exact hz ((eq_stateOf_iff hV _ _ _).2 ⟨h1.2.symm, h2.2.symm⟩)
  · simp only [if_neg hP, inv_one, mul_one, one_mul, assocPhase_one_left hV,
      assocPhase_one_middle hV, Circle.coe_one]
    change (1 : Matrix _ _ ℂ) z y = _
    rw [Matrix.one_apply, ← (eq_stateOf_iff hV y _ _).2 ⟨rfl, rfl⟩]

/-- The entries of `moveR` when the strand is present exactly if `P` holds. -/
theorem moveR_apply_ite (s : M) (P : Prop) [Decidable P] (b c : M)
    (z y : Σ a b c, T.V a b c) (hy : P → y.2.1 = b ∧ y.2.2.1 = c) :
    T.moveR s (if P then some (rightFusion hV s b) else none)
        (if P then some (rightFusion hV s c) else none) z y =
      if z = stateOf hV y.1 (y.2.1 * (if P then s else 1)⁻¹) then
        (assocPhase T y.1 y.2.1 (if P then s else 1)⁻¹ : ℂ) else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    obtain ⟨a₀, b₀, c₀, x⟩ := y
    obtain ⟨rfl, rfl⟩ := hy hP
    dsimp only
    by_cases hz : z = stateOf hV a₀ (b₀ * s⁻¹)
    · rw [if_pos hz]
      obtain ⟨a₁, b₁, c₁, x₁⟩ := z
      obtain ⟨rfl, rfl⟩ : a₁ = a₀ ∧ b₁ = b₀ * s⁻¹ := (eq_stateOf_iff hV _ _ _).1 hz
      obtain rfl : c₁ = c₀ * s⁻¹ := by
        rw [← mul_eq_of_V hV x₁, ← mul_eq_of_V hV x, mul_assoc]
      rw [rightFusion, rightFusion, FullRegister.moveR_apply, vertexWeight_eq_one hV,
        vertexWeight_eq_one hV, F_eq hV, coe_assocPhase hV, dual_eq hV]
      simp
    · rw [if_neg hz]
      by_contra hne
      obtain ⟨h1, h2, -⟩ := FullRegister.moveR_apply_ne_zero T hne
      exact hz ((eq_stateOf_iff hV _ _ _).2 ⟨h1, h2.2.symm⟩)
  · simp only [if_neg hP, inv_one, mul_one, assocPhase_one_right hV, Circle.coe_one]
    change (1 : Matrix _ _ ℂ) z y = _
    rw [Matrix.one_apply, ← (eq_stateOf_iff hV y _ _).2 ⟨rfl, rfl⟩]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  {dir : E → D} [DecidableEq F]

/-- The one way of fusing a loop with label `s` in the face `p` into the edges with labels `l`. -/
noncomputable def loopFusion (dir : E → D) (p : F) (s : M) (l : E → M) (e : E) :
    Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x') :=
  (if Γ.face (dir e) = p then some (leftFusion hV s (l e)) else none,
    if Γ.face (Γ.flip (dir e)) = p then
      some (rightFusion hV s ((if Γ.face (dir e) = p then s else 1) * l e))
    else none)

omit hV [DecidableEq M] [Fintype M] [Group M] [DecidableEq F] in
/-- The face on the left of the second leg of a root is the face on the left of the dart after
the root. -/
theorem face_secondLeg (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) :
    Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = Γ.face (Γ.rot r) := by
  unfold CombinatorialMapB.secondLeg
  by_cases h : dir (Γ.edge r) = r
  · rw [if_pos h, (FullRegister.dir_edge_eq_or Γ dir hdir.1 _).resolve_left (hr.2.1 h),
      face_flip_rot_rot hΓ, hΓ.rot_rot_rot]
  · rw [if_neg h, not_not.1 (mt hr.1.2 h)]

/-- The entry of `vertexMove` at a root is monomial: its value is the phase of the vertex. -/
theorem vertexMove_apply (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) (s : M)
    (l : E → M) {r : D} (hr : Γ.IsRoot dir r) (y' y : Σ a b c, T.V a b c)
    (hy : y.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ y.2.1 = l (Γ.edge (Γ.secondLeg dir r)) ∧
      y.2.2.1 = l (Γ.edge r)) :
    T.vertexMove s Γ dir (loopFusion hV Γ dir p s l) r y' y =
      if y' = stateOf hV
          ((Pi.mulSingle p s : F → M) (Γ.face (dir (Γ.edge r))) * y.1 *
            ((Pi.mulSingle p s : F → M) (Γ.face (Γ.rot r)))⁻¹)
          ((Pi.mulSingle p s : F → M) (Γ.face (Γ.rot r)) * y.2.1 *
            ((Pi.mulSingle p s : F → M) (Γ.face (Γ.flip (dir (Γ.edge r)))))⁻¹) then
        ((orientSign Γ dir r (vertexPhase (assocPhase T)
          ((Pi.mulSingle p s : F → M) (Γ.face (dir (Γ.edge r))))
              ((Pi.mulSingle p s : F → M) (Γ.face (Γ.rot r)))
          ((Pi.mulSingle p s : F → M) (Γ.face (Γ.flip (dir (Γ.edge r))))) y.1 y.2.1) : Circle) : ℂ)
      else 0 := by
  obtain ⟨hL, hMid, hR⟩ := FullRegister.face_legs_of_isRoot Γ dir hΓ hdir r hr
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hM := face_secondLeg Γ hΓ hdir hr
  simp only [Pi.mulSingle_apply]
  generalize hu : (if Γ.face (dir (Γ.edge r)) = p then s else 1) = gL
  generalize hv : (if Γ.face (Γ.rot r) = p then s else 1) = gM
  generalize hw : (if Γ.face (Γ.flip (dir (Γ.edge r))) = p then s else 1) = gR
  have hc : y.1 * y.2.1 = y.2.2.1 := mul_eq_of_V hV y.2.2.2
  have key : (T.moveR s (loopFusion hV Γ dir p s l (Γ.edge (Γ.secondLeg dir r))).2
        (loopFusion hV Γ dir p s l (Γ.edge r)).2 *
      T.moveMid s (loopFusion hV Γ dir p s l (Γ.edge (Γ.firstLeg dir r))).2
        (loopFusion hV Γ dir p s l (Γ.edge (Γ.secondLeg dir r))).1 *
      T.moveL s (loopFusion hV Γ dir p s l (Γ.edge (Γ.firstLeg dir r))).1
        (loopFusion hV Γ dir p s l (Γ.edge r)).1) y' y =
      if y' = stateOf hV (gL * y.1 * gM⁻¹) (gM * y.2.1 * gR⁻¹) then
        ((vertexPhase (assocPhase T) gL gM gR y.1 y.2.1 : Circle) : ℂ) else 0 := by
    unfold loopFusion
    simp only [hL, hR, hMid, hM, hu, hv]
    rw [mul_apply_of_monomial_column _ _ _ _ _ _ fun z =>
      (moveL_apply_ite hV s _ _ _ z y fun _ => ⟨hy1, hy3⟩)]
    rw [hu, mul_apply_of_monomial_column _ _ _ _ _ _ fun z =>
      (moveMid_apply_ite hV s _ _ _ z (stateOf hV (gL * y.1) y.2.1) fun _ =>
        ⟨by simp [stateOf, hy1], hy2⟩)]
    rw [hv, moveR_apply_ite hV s _ _ _ y' _ fun _ => ⟨by simp [stateOf, hy2],
      by simp [stateOf, ← hy3, ← hc, mul_assoc]⟩, hw]
    by_cases h : y' = stateOf hV (gL * y.1 * gM⁻¹) (gM * y.2.1 * gR⁻¹)
    · rw [if_pos h, if_pos (by simpa [stateOf] using h)]
      simp only [vertexPhase, stateOf, Circle.coe_mul]
      ring
    · rw [if_neg h, if_neg (by simpa [stateOf] using h), zero_mul, zero_mul]
  unfold FusionTheory.vertexMove orientSign
  by_cases hd : dir (Γ.edge r) = r
  · rw [if_pos hd, Matrix.map_apply, key]
    split_ifs
    · rw [Circle.coe_inv_eq_conj]
      rfl
    · exact star_zero _
  · rw [if_neg hd, key, if_neg hd]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The loop operators of a pointed model are gauge transformations.** On a configuration that
is admissible at the vertices of `p`, the operator `B_p^s` is the gauge transformation by `s` at
`p`, times its phase; it kills all other configurations. -/
theorem loopOp_single (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) (s : M)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.loopOp Γ dir p s (EuclideanSpace.single c 1) =
      if ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d) then
        ((gaugePhase Γ dir (assocPhase T) (Pi.mulSingle p s) (T.dartLabel Γ c) : Circle) : ℂ) •
          EuclideanSpace.single (gaugeConfig Γ hV (Pi.mulSingle p s) c) 1
      else 0 := by
  by_cases hc : ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d)
  swap
  · rw [if_neg hc]
    ext c'
    rw [loopOp, FullRegister.toEuclideanCLM_single]
    exact if_neg hc
  rw [if_pos hc]
  ext c'
  rw [loopOp, FullRegister.toEuclideanCLM_single]
  change (if _ then _ else _) = _
  rw [if_pos hc]
  simp only [fusesTo_iff_eq hV]
  set g : F → M := Pi.mulSingle p s with hg
  have hgauge : ∀ e, gauge Γ g (T.dartLabel Γ c) (dir e) =
      (if Γ.face (dir e) = p then s else 1) * T.dartLabel Γ c (dir e) *
        (if Γ.face (Γ.flip (dir e)) = p then s else 1)⁻¹ := fun e => by
    simp only [gauge, hg, Pi.mulSingle_apply]
  simp only [← hgauge]
  by_cases hA : c' = gaugeConfig Γ hV g c
  swap
  · rw [PiLp.smul_apply, PiLp.single_apply, if_neg hA, smul_zero]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun h => hA (config_ext Γ hV ?_)
    exact FullRegister.dartLabel_eq_of_dir T Γ dir hdir.1 fun e => (h e).1
  subst hA
  rw [PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one,
    Finset.sum_eq_single_of_mem
      (loopFusion hV Γ dir p s fun e => T.dartLabel Γ c (dir e)) (Finset.mem_univ _)
      fun Ψ _ hne => if_neg fun h => hne (funext fun e => Prod.ext (h e).2.1 (h e).2.2),
    if_pos fun e => ⟨rfl, rfl, rfl⟩, gaugePhase]
  refine Eq.trans ?_ (map_prod Circle.coeHom _ _).symm
  refine Finset.prod_congr rfl fun r hr => ?_
  replace hr := (Finset.mem_filter.1 hr).2
  obtain ⟨⟨dL, hvL, hfL⟩, ⟨dR, hvR, hfR⟩, ⟨dM, hvM, hfM⟩⟩ :=
    FullRegister.exists_face_eq_of_isRoot Γ dir hΓ hdir hr
  have hlegs := FullRegister.face_legs_of_isRoot Γ dir hΓ hdir r hr
  by_cases ht : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
  · rw [if_pos ht]
    obtain ⟨d, hd, hdv⟩ := ht
    obtain ⟨y, hy⟩ := hc d hd r hdv.symm (Or.inl hr)
    have hadm' : T.IsAdmissibleAt Γ dir (gaugeConfig Γ hV g c) (Γ.vert r) := by
      rw [isAdmissibleAt_gaugeConfig Γ hV hΓ hdir, ← hdv]
      exact hc d hd
    obtain ⟨y', hy'⟩ := hadm' r rfl (Or.inl hr)
    refine (Finset.sum_eq_single_of_mem y' (Finset.mem_univ _) fun x' _ hx' =>
        Finset.sum_eq_zero fun x _ => if_neg fun h =>
          hx' (FullRegister.IsStateAt.unique T Γ dir h.1 hy')).trans ?_
    refine (Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun x _ hx => if_neg fun h =>
          hx (FullRegister.IsStateAt.unique T Γ dir h.2 hy)).trans ?_
    rw [if_pos ⟨hy', hy⟩]
    have h1 := hy.1
    have h2 := hy'.1
    rw [FullRegister.stateLabels_of_isRoot T Γ dir hdir.1 _ hr, Prod.mk.injEq, Prod.mk.injEq]
      at h1 h2
    rw [vertexMove_apply hV Γ hΓ hdir p s _ hr y' y h1, if_pos]
    · rw [← h1.1, ← h1.2.1]
      rfl
    · refine (eq_stateOf_iff hV _ _ _).2 ⟨h2.1.trans ?_, h2.2.1.trans ?_⟩
      · simp only [dartLabel_gaugeConfig, gauge, hg, hlegs.1, hlegs.2.1,
          face_secondLeg Γ hΓ hdir hr, ← h1.1]
      · simp only [dartLabel_gaugeConfig, gauge, hg, hlegs.2.2,
          face_secondLeg Γ hΓ hdir hr, ← h1.2.1]
  · rw [if_neg ht, if_pos ((vertex_eq_none hV _).trans (vertex_eq_none hV _).symm)]
    have hgp : ∀ d, Γ.vert d = Γ.vert r → g (Γ.face d) = 1 := fun d hd =>
      Pi.mulSingle_eq_of_ne (M := fun _ : F => M) (fun he => ht ⟨d, he, hd⟩) s
    have hgM : g (Γ.face (Γ.rot r)) = 1 := hgp _ (Γ.vert_rot_apply r)
    rw [← hfL, ← hfR, hgp dL hvL, hgp dR hvR, hgM,
      vertexPhase_one (assocPhase_one_left hV) (assocPhase_one_middle hV)
        (assocPhase_one_right hV)]
    simp [orientSign]

end LatticeConjectures.Pointed
