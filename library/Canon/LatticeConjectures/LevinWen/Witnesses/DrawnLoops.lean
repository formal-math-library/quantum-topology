/-
The states of drawn loops of the Levin–Wen model.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.SideStates
import Canon.FusionTheory.LevinWen.Witnesses.Bridge
import Canon.Lemmas.CombinatorialMap.Trivalent

/-!
# Loops drawn from the vacuum in some of the faces

Draw a loop with label `σ q` in each face `q` of a set, one face after another, starting from the
vacuum. Among the configurations whose finished edges (both sides drawn) carry the vacuum at most
one appears, `drawnConfig`; it appears only if the two labels at every finished edge agree, and
its amplitude is then the product over the roots of the corner potentials.

## Main definitions

* `LatticeConjectures.LevinWen.drawnConfig`, `drawnAmplitude`

## Main results

* `LatticeConjectures.LevinWen.loopOp_single_drawnConfig`: one more loop.
-/

namespace LatticeConjectures.LevinWen

open FusionTheory FusionTheory.FullRegister CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D) (σ : F → M) (m : F → Bool)

/-- The label of an edge after loops with labels `σ` are drawn in the faces with `m`. -/
def drawnLabel (e : E) : M :=
  if m (Γ.face (dir e)) = true then
    if m (Γ.face (Γ.flip (dir e))) = true then T.one else σ (Γ.face (dir e))
  else if m (Γ.face (Γ.flip (dir e))) = true then T.dual (σ (Γ.face (Γ.flip (dir e)))) else T.one

/-- The configuration of the drawn loops: their labels on the edges, blank vertices. -/
def drawnConfig (hdir : ∀ e, Γ.edge (dir e) = e) : (x : E ⊕ V) → T.SiteBasis Γ x :=
  T.edgeConfig Γ dir hdir (drawnLabel T Γ dir σ m)

/-- The two loops at each edge that has both sides drawn have one label. -/
def IsDrawable : Prop :=
  ∀ e, m (Γ.face (dir e)) = true → m (Γ.face (Γ.flip (dir e))) = true →
    σ (Γ.face (dir e)) = σ (Γ.face (Γ.flip (dir e)))

/-- The label of the loops drawn at the vertex of a root. -/
def rootLabel (r : D) : M :=
  if m (Γ.face (dir (Γ.edge r))) = true then σ (Γ.face (dir (Γ.edge r)))
  else if m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))) = true then
    σ (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))
  else σ (Γ.face (Γ.flip (dir (Γ.edge r))))

/-- The factor of the vertex of a root in the amplitude of the drawn loops. -/
noncomputable def rootFactor (r : D) : ℂ :=
  if dir (Γ.edge r) = r then
    star (sidePotential T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
      (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
      (m (Γ.face (Γ.flip (dir (Γ.edge r))))))
  else sidePotential T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
    (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
    (m (Γ.face (Γ.flip (dir (Γ.edge r)))))

open Classical in
/-- The amplitude of the configuration of the drawn loops. -/
noncomputable def drawnAmplitude : ℂ :=
  if IsDrawable Γ dir σ m then
    ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir), rootFactor T Γ dir σ m r
  else 0

variable {Γ dir σ m}

omit [Fintype M] [DecidableEq M] in
/-- The loops drawn at the three faces of a root have its label. -/
theorem eq_rootLabel (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hd : IsDrawable Γ dir σ m) {r : D} (hr : Γ.IsRoot dir r) {q : F} (hq : m q = true)
    (hf : q = Γ.face (dir (Γ.edge r)) ∨ q = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      q = Γ.face (Γ.flip (dir (Γ.edge r)))) :
    σ q = rootLabel Γ dir σ m r := by
  obtain ⟨h1, h2, h3⟩ := face_legs_of_isRoot Γ dir hΓ hb r hr
  have e1 := hd (Γ.edge r)
  have e2 := hd (Γ.edge (Γ.firstLeg dir r))
  have e3 := hd (Γ.edge (Γ.secondLeg dir r))
  rw [h1, h2] at e2
  rw [h3] at e3
  unfold rootLabel
  by_cases hL : m (Γ.face (dir (Γ.edge r))) = true <;>
    by_cases hm : m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))) = true <;>
    rcases hf with rfl | rfl | rfl <;> simp_all

omit [DecidableEq D] in
/-- An edge with the drawn sides of one label has the label `sideLabel` of it. -/
theorem drawnLabel_eq_sideLabel {e : E} {s : M}
    (hl : m (Γ.face (dir e)) = true → σ (Γ.face (dir e)) = s)
    (hr : m (Γ.face (Γ.flip (dir e))) = true → σ (Γ.face (Γ.flip (dir e))) = s) :
    drawnLabel T Γ dir σ m e =
      sideLabel T s (m (Γ.face (dir e))) (m (Γ.face (Γ.flip (dir e)))) := by
  unfold drawnLabel
  cases hl' : m (Γ.face (dir e)) <;> cases hr' : m (Γ.face (Γ.flip (dir e))) <;>
    simp_all [sideLabel]

/-- The labels at a root are those of strings with the label of the root in its corners. -/
theorem drawnLabel_legs (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hd : IsDrawable Γ dir σ m) {r : D} (hr : Γ.IsRoot dir r) :
    drawnLabel T Γ dir σ m (Γ.edge (Γ.firstLeg dir r)) =
        sideLabel T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
          (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))) ∧
      drawnLabel T Γ dir σ m (Γ.edge (Γ.secondLeg dir r)) =
        sideLabel T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
          (m (Γ.face (Γ.flip (dir (Γ.edge r))))) ∧
      drawnLabel T Γ dir σ m (Γ.edge r) =
        sideLabel T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
          (m (Γ.face (Γ.flip (dir (Γ.edge r))))) := by
  obtain ⟨h1, h2, h3⟩ := face_legs_of_isRoot Γ dir hΓ hb r hr
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← h2]
    exact drawnLabel_eq_sideLabel T
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inl h1))
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inr (Or.inl h2)))
  · rw [← h3]
    exact drawnLabel_eq_sideLabel T
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inr (Or.inl rfl)))
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inr (Or.inr h3)))
  · exact drawnLabel_eq_sideLabel T
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inl rfl))
      (fun h => eq_rootLabel hΓ hb hd hr h (Or.inr (Or.inr rfl)))

/-- A configuration with the drawn labels has a state at a root exactly if its vertex is blank,
and this is then `sideState`. -/
theorem isStateAt_iff_sideState (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hd : IsDrawable Γ dir σ m) {r : D} (hr : Γ.IsRoot dir r)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ e, T.dartLabel Γ c (dir e) = drawnLabel T Γ dir σ m e) (y : Σ a b c, T.V a b c) :
    T.IsStateAt Γ dir c r y ↔ c (Sum.inr (Γ.vert r)) = none ∧
      y = sideState T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
        (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
        (m (Γ.face (Γ.flip (dir (Γ.edge r))))) := by
  obtain ⟨ha, hb', hc'⟩ := drawnLabel_legs T hΓ hb hd hr
  have := subsingleton_sideVec T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
    (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))) (m (Γ.face (Γ.flip (dir (Γ.edge r)))))
  unfold IsStateAt
  rw [stateLabels_of_isRoot T Γ dir hb.1 c hr, hc, hc, hc, ha, hb', hc']
  constructor
  · rintro ⟨hl, hv⟩
    simp only [Prod.mk.injEq] at hl
    have hy := eq_sideState_of_labels T _ hl.1 hl.2.1 hl.2.2
    refine ⟨?_, hy⟩
    rcases hcv : c (Sum.inr (Γ.vert r)) with _ | z
    · rfl
    · rw [hcv] at hv
      have hz : z.1 = y := hv
      have h1 := z.2
      rw [hz, hy] at h1
      exact absurd h1 (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2 this))
  · rintro ⟨hv, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [hv]
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this)
      (Fintype.card_pos_iff.2 ⟨sideVec T _ _ _ _⟩)

/-- The drawn configuration is admissible at every vertex when the loops are drawable. -/
theorem isAdmissibleAt_drawnConfig (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hd : IsDrawable Γ dir σ m) (v : V) :
    T.IsAdmissibleAt Γ dir (drawnConfig (V := V) T Γ dir σ m hb.1) v := by
  intro r hr hroot
  obtain ⟨r₀, ⟨hr₀, hroot₀⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hb v
  have h := hroot.resolve_right fun hno => hno r₀ hr₀ hroot₀
  exact ⟨_, (isStateAt_iff_sideState T hΓ hb hd h
    (fun e => dartLabel_edgeConfig_dir T Γ dir hb.1 _ e) _).2 ⟨rfl, rfl⟩⟩

variable [DecidableEq F]

/-- The set of faces with one face added. -/
def addFace (m : F → Bool) (p : F) (q : F) : Bool :=
  m q || decide (q = p)

omit [DecidableEq D] in
/-- A loop that is fused into an edge of the drawn loops, and leaves the vacuum on it if both
its sides are then drawn, leaves the drawn label, and the two labels of a finished edge agree. -/
theorem fusesTo_drawnLabel {p : F} (hp : m p = false) (hd : IsDrawable Γ dir σ m) {e : E} {l' : M}
    {o₁ : Option (Σ x x', T.V (σ p) x x')} {o₂ : Option (Σ x x', T.V x (T.dual (σ p)) x')}
    (h₁ : o₁.isSome ↔ Γ.face (dir e) = p) (h₂ : o₂.isSome ↔ Γ.face (Γ.flip (dir e)) = p)
    (hf : T.FusesTo (σ p) o₁ o₂ (drawnLabel T Γ dir σ m e) l')
    (hfin : addFace m p (Γ.face (dir e)) = true →
      addFace m p (Γ.face (Γ.flip (dir e))) = true → l' = T.one) :
    l' = drawnLabel T Γ dir σ (addFace m p) e ∧
      (addFace m p (Γ.face (dir e)) = true → addFace m p (Γ.face (Γ.flip (dir e))) = true →
        σ (Γ.face (dir e)) = σ (Γ.face (Γ.flip (dir e)))) := by
  have hne : ∀ q, m q = true → q ≠ p := fun q hq h => by simp [h, hp] at hq
  rcases o₁ with _ | ⟨x, x', ψ⟩ <;> rcases o₂ with _ | ⟨y, y', χ⟩ <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_iff,
      true_iff] at h₁ h₂
  · simp only [FusesTo] at hf
    subst hf
    refine ⟨by simp [drawnLabel, addFace, h₁, h₂], fun a b => hd e ?_ ?_⟩
    · simpa [addFace, h₁] using a
    · simpa [addFace, h₂] using b
  · obtain ⟨rfl, rfl⟩ := hf
    have ha : addFace m p (Γ.face (Γ.flip (dir e))) = true := by simp [addFace, h₂]
    cases hl : m (Γ.face (dir e))
    · have hx : drawnLabel T Γ dir σ m e = T.one := by simp [drawnLabel, hl, h₂, hp]
      refine ⟨?_, fun a _ => by simp [addFace, hl, h₁] at a⟩
      change y' = _
      rw [← T.vacuum_left (T.dual (σ p)) y' (hx ▸ χ)]
      simp [drawnLabel, addFace, hl, h₁, h₂]
    · have hfin' : y' = T.one := hfin (by simp [addFace, hl]) ha
      have hx : drawnLabel T Γ dir σ m e = σ (Γ.face (dir e)) := by simp [drawnLabel, hl, h₂, hp]
      refine ⟨by simp [drawnLabel, addFace, hl, h₂, hfin'], fun _ _ => ?_⟩
      rw [h₂]
      rw [hx, hfin'] at χ
      have h := congrArg T.dual (T.eq_dual_of_V_one χ)
      rw [T.dual_dual, T.dual_dual] at h
      exact h.symm
  · obtain ⟨rfl, rfl⟩ := hf
    have ha : addFace m p (Γ.face (dir e)) = true := by simp [addFace, h₁]
    cases hr : m (Γ.face (Γ.flip (dir e)))
    · have hx : drawnLabel T Γ dir σ m e = T.one := by simp [drawnLabel, hr, h₁, hp]
      refine ⟨?_, fun _ b => by simp [addFace, hr, h₂] at b⟩
      change x' = _
      rw [← T.vacuum_right (σ p) x' (hx ▸ ψ)]
      simp [drawnLabel, addFace, hr, h₁, h₂]
    · have hfin' : x' = T.one := hfin ha (by simp [addFace, hr])
      have hx : drawnLabel T Γ dir σ m e = T.dual (σ (Γ.face (Γ.flip (dir e)))) := by
        simp [drawnLabel, hr, h₁, hp]
      refine ⟨by simp [drawnLabel, addFace, hr, h₁, hfin'], fun _ _ => ?_⟩
      rw [h₁]
      rw [hx, hfin'] at ψ
      have h := congrArg T.dual (T.eq_dual_of_V_one ψ)
      rw [T.dual_dual, T.dual_dual] at h
      exact h.symm
  · obtain ⟨-, -, rfl⟩ := hf
    refine ⟨?_, fun _ _ => by rw [h₁, h₂]⟩
    have hy : y' = T.one := hfin (by simp [addFace, h₁]) (by simp [addFace, h₂])
    simp [drawnLabel, addFace, h₁, h₂, hy]

/-- A string fused into the sides `pa`, `pb` of an edge of the vacuum, those not yet drawn, can
be so in one way only. -/
theorem existsUnique_fusesTo_sideLabel (s : M) (a b pa pb : Bool) (ha : pa = true → a = false)
    (hb : pb = true → b = false) :
    ∃! o : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      o.1.isSome = pa ∧ o.2.isSome = pb ∧
        T.FusesTo s o.1 o.2 (sideLabel T s a b) (sideLabel T s (a || pa) (b || pb)) := by
  have hl := subsingleton_left T s b
  have hr := subsingleton_right T s (a || pa)
  have hne1 : Nonempty (T.V s (sideLabel T s false b) (sideLabel T s true b)) := by
    cases b
    exacts [⟨T.unitL s⟩, ⟨T.cup s⟩]
  have hne2 : Nonempty
      (T.V (sideLabel T s (a || pa) false) (T.dual s) (sideLabel T s (a || pa) true)) := by
    cases (a || pa)
    exacts [⟨T.unitR _⟩, ⟨T.cup s⟩]
  obtain ⟨ψ⟩ := hne1
  obtain ⟨χ⟩ := hne2
  refine ⟨(if pa = true then some ⟨_, _, ψ⟩ else none, if pb = true then some ⟨_, _, χ⟩ else none),
    ?_, ?_⟩
  · cases pa <;> cases pb <;> simp_all [FusesTo]
  · rintro ⟨o₁, o₂⟩ ⟨h1, h2, h⟩
    obtain ⟨k1, k2⟩ := fusesTo_sideLabel T s ⟨ha, hb⟩ h1 h2 h
    refine Prod.ext ?_ ?_
    · dsimp only
      cases pa
      · simpa using h1
      · obtain ⟨⟨x, x', ψ'⟩, rfl⟩ := Option.isSome_iff_exists.1 h1
        obtain rfl := ha rfl
        obtain ⟨rfl, rfl⟩ := k1
        rw [if_pos rfl, Subsingleton.elim ψ ψ']
        rfl
    · dsimp only
      cases pb
      · simpa using h2
      · obtain ⟨⟨x, x', χ'⟩, rfl⟩ := Option.isSome_iff_exists.1 h2
        obtain rfl := hb rfl
        obtain ⟨rfl, rfl⟩ := k2
        rw [if_pos rfl, Subsingleton.elim χ χ']
        rfl

omit [DecidableEq F] in
/-- At a root whose marked faces all have the string `s`, the state and its potential are those
of `s`. -/
theorem sideState_rootLabel_eq {r : D} {s : M}
    (hin : ∀ q, m q = true → (q = Γ.face (dir (Γ.edge r)) ∨
      q = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      q = Γ.face (Γ.flip (dir (Γ.edge r)))) → σ q = s) :
    sidePotential T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
      (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))) (m (Γ.face (Γ.flip (dir (Γ.edge r))))) =
        sidePotential T s (m (Γ.face (dir (Γ.edge r))))
          (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
          (m (Γ.face (Γ.flip (dir (Γ.edge r))))) ∧
      sideState T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
        (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))) (m (Γ.face (Γ.flip (dir (Γ.edge r))))) =
        sideState T s (m (Γ.face (dir (Γ.edge r))))
          (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
          (m (Γ.face (Γ.flip (dir (Γ.edge r))))) := by
  cases hL : m (Γ.face (dir (Γ.edge r)))
  · cases hm : m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))
    · cases hR : m (Γ.face (Γ.flip (dir (Γ.edge r))))
      · exact ⟨by simp [sidePotential, sideLabel], rfl⟩
      · simp only [rootLabel, hL, hm, Bool.false_eq_true, if_false,
          hin _ hR (Or.inr (Or.inr rfl)), and_self]
    · simp only [rootLabel, hL, hm, Bool.false_eq_true, if_false, if_true,
        hin _ hm (Or.inr (Or.inl rfl)), and_self]
  · simp only [rootLabel, hL, if_true, hin _ hL (Or.inl rfl), and_self]

/-- The factor of a root carries the potential from before one loop to after it. -/
theorem vertexMove_mul_rootFactor {p : F} (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hp : m p = false) (hd' : IsDrawable Γ dir σ (addFace m p))
    {Ψ : E → Option (Σ x x', T.V (σ p) x x') × Option (Σ x x', T.V x (T.dual (σ p)) x')}
    (hΨ : ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
      ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo (σ p) (Ψ e).1 (Ψ e).2 (drawnLabel T Γ dir σ m e)
          (drawnLabel T Γ dir σ (addFace m p) e))
    {r : D} (hr : Γ.IsRoot dir r)
    (hpr : Γ.face (dir (Γ.edge r)) = p ∨ Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p ∨
      Γ.face (Γ.flip (dir (Γ.edge r))) = p) (y : Σ a b c, T.V a b c) :
    T.vertexMove (σ p) Γ dir Ψ r y
        (sideState T (rootLabel Γ dir σ m r) (m (Γ.face (dir (Γ.edge r))))
          (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
          (m (Γ.face (Γ.flip (dir (Γ.edge r)))))) *
      rootFactor T Γ dir σ m r =
      if y = sideState T (rootLabel Γ dir σ (addFace m p) r)
          (addFace m p (Γ.face (dir (Γ.edge r))))
          (addFace m p (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
          (addFace m p (Γ.face (Γ.flip (dir (Γ.edge r))))) then
        rootFactor T Γ dir σ (addFace m p) r
      else 0 := by
  have hmono : ∀ q, m q = true → addFace m p q = true := fun q h => by simp [addFace, h]
  have hin : ∀ q, addFace m p q = true → (q = Γ.face (dir (Γ.edge r)) ∨
      q = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      q = Γ.face (Γ.flip (dir (Γ.edge r)))) → σ q = σ p := fun q hq hf => by
    rw [eq_rootLabel hΓ hb hd' hr hq hf, ← eq_rootLabel hΓ hb hd' hr (show addFace m p p = true by
      simp [addFace]) (hpr.imp Eq.symm (Or.imp Eq.symm Eq.symm))]
  obtain ⟨h1, h2, h3⟩ := face_legs_of_isRoot Γ dir hΓ hb r hr
  have hs : rootLabel Γ dir σ (addFace m p) r = σ p :=
    (eq_rootLabel hΓ hb hd' hr (by simp [addFace])
      (hpr.imp Eq.symm (Or.imp Eq.symm Eq.symm))).symm
  have hst := sideState_rootLabel_eq T (Γ := Γ) (dir := dir) (σ := σ) (m := m) (r := r)
    fun q h => hin q (hmono q h)
  have hedge : ∀ e, (Γ.face (dir e) = Γ.face (dir (Γ.edge r)) ∨
      Γ.face (dir e) = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      Γ.face (dir e) = Γ.face (Γ.flip (dir (Γ.edge r)))) →
      (Γ.face (Γ.flip (dir e)) = Γ.face (dir (Γ.edge r)) ∨
      Γ.face (Γ.flip (dir e)) = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      Γ.face (Γ.flip (dir e)) = Γ.face (Γ.flip (dir (Γ.edge r)))) →
      let a := m (Γ.face (dir e)); let b := m (Γ.face (Γ.flip (dir e)))
      let pa := decide (Γ.face (dir e) = p); let pb := decide (Γ.face (Γ.flip (dir e)) = p)
      (Ψ e).1.isSome = pa ∧ (Ψ e).2.isSome = pb ∧
      T.FusesTo (σ p) (Ψ e).1 none (sideLabel T (σ p) a b) (sideLabel T (σ p) (a || pa) b) ∧
        T.FusesTo (σ p) none (Ψ e).2 (sideLabel T (σ p) (a || pa) b)
          (sideLabel T (σ p) (a || pa) (b || pb)) := by
    intro e hf hf'
    obtain ⟨he1, he2, he3⟩ := hΨ e
    rw [drawnLabel_eq_sideLabel T (fun h => hin _ (hmono _ h) hf)
      (fun h => hin _ (hmono _ h) hf'), drawnLabel_eq_sideLabel T (fun h => hin _ h hf)
      (fun h => hin _ h hf')] at he3
    have k1 : (Ψ e).1.isSome = decide (Γ.face (dir e) = p) := by
      rw [Bool.eq_iff_iff, he1]; simp
    have k2 : (Ψ e).2.isSome = decide (Γ.face (Γ.flip (dir e)) = p) := by
      rw [Bool.eq_iff_iff, he2]; simp
    exact ⟨k1, k2, fusesTo_sideLabel T (σ p)
      ⟨fun h => by rw [of_decide_eq_true h, hp], fun h => by rw [of_decide_eq_true h, hp]⟩
      k1 k2 he3⟩
  obtain ⟨c1, c2, c3, c4⟩ := hedge (Γ.edge r) (Or.inl rfl) (Or.inr (Or.inr rfl))
  obtain ⟨a1, a2, a3, a4⟩ := hedge (Γ.edge (Γ.firstLeg dir r)) (Or.inl h1) (Or.inr (Or.inl h2))
  obtain ⟨b1, b2, b3, b4⟩ := hedge (Γ.edge (Γ.secondLeg dir r)) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr h3))
  simp only [h1, h2] at a1 a2 a3 a4
  simp only [h3] at b1 b2 b3 b4
  set L := m (Γ.face (dir (Γ.edge r)))
  set k := m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))
  set R := m (Γ.face (Γ.flip (dir (Γ.edge r))))
  set pL := decide (Γ.face (dir (Γ.edge r)) = p) with hpL
  set pk := decide (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p) with hpk
  set pR := decide (Γ.face (Γ.flip (dir (Γ.edge r))) = p) with hpR
  have dL : pL = true → L = false := fun h => by
    simp only [L, of_decide_eq_true h, hp]
  have dk : pk = true → k = false := fun h => by
    simp only [k, of_decide_eq_true h, hp]
  have dR : pR = true → R = false := fun h => by
    simp only [R, of_decide_eq_true h, hp]
  have hL' := moveL_mulVec_sideState T (σ p) L pL k R dL _ _ a1 c1 a3 c3
  have hM' := moveMid_mulVec_sideState T (σ p) (L || pL) k pk R dk _ _ a2 b1 a4 b3
  have hR' := moveR_mulVec_sideState T (σ p) (L || pL) (k || pk) R pR dR _ _ b2 c2 b4 c4
  have hcol := congrFun (congrArg (fun v => Matrix.mulVec
    (T.moveR (σ p) (Ψ (Γ.edge (Γ.secondLeg dir r))).2 (Ψ (Γ.edge r)).2) v)
    (congrArg (fun v => Matrix.mulVec
      (T.moveMid (σ p) (Ψ (Γ.edge (Γ.firstLeg dir r))).2 (Ψ (Γ.edge (Γ.secondLeg dir r))).1) v)
      hL')) y
  rw [hM', hR'] at hcol
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hcol
  simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.single_apply] at hcol
  unfold rootFactor vertexMove
  rw [hst.1, hst.2, hs]
  change _ = if y = sideState T (σ p) (L || pL) (k || pk) (R || pR) then
    (if _ then star (sidePotential T (σ p) (L || pL) (k || pk) (R || pR))
      else sidePotential T (σ p) (L || pL) (k || pk) (R || pR)) else 0
  by_cases ho : dir (Γ.edge r) = r
  · simp only [if_pos ho, Matrix.map_apply]
    rw [← star_mul', hcol, apply_ite Star.star, star_zero]
  · simp only [if_neg ho]
    exact hcol

omit [Fintype M] [DecidableEq M] [DecidableEq F] in
/-- A face at the vertex of a root is one of the three on the sides of its edges. -/
theorem face_eq_of_vert_eq_root (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) {d : D} (hv : Γ.vert d = Γ.vert r) :
    Γ.face d = Γ.face (dir (Γ.edge r)) ∨
      Γ.face d = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∨
      Γ.face d = Γ.face (Γ.flip (dir (Γ.edge r))) := by
  obtain ⟨g1, g2, g3⟩ := face_legs_of_isRoot Γ dir hΓ hb r hr
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 (Γ.edge d)).symm
  have hd3 : d = r ∨ d = Γ.firstLeg dir r ∨ d = Γ.secondLeg dir r := by
    unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with h | h | h <;> split_ifs <;> simp [h]
  rcases hd3 with h | h | h
  · subst h
    rcases hor d with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by rw [Γ.flip_flip]))
  · rcases hor d with k | k
    · exact Or.inl (by rw [← g1, ← h, k])
    · exact Or.inr (Or.inl (by rw [← g2, ← h, k, Γ.flip_flip]))
  · rcases hor d with k | k
    · exact Or.inr (Or.inl (by rw [← h, k]))
    · exact Or.inr (Or.inr (by rw [← g3, ← h, k, Γ.flip_flip]))

omit [DecidableEq D] in
/-- Between a drawable family of loops and the family with one more loop there is exactly one
fusion along the new loop at each edge. -/
theorem existsUnique_fusion_addFace {p : F} (hp : m p = false)
    (hd' : IsDrawable Γ dir σ (addFace m p)) (e : E) :
    ∃! o : Option (Σ x x', T.V (σ p) x x') × Option (Σ x x', T.V x (T.dual (σ p)) x'),
      (o.1.isSome ↔ Γ.face (dir e) = p) ∧ (o.2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo (σ p) o.1 o.2 (drawnLabel T Γ dir σ m e)
          (drawnLabel T Γ dir σ (addFace m p) e) := by
  by_cases he : Γ.face (dir e) = p ∨ Γ.face (Γ.flip (dir e)) = p
  · have hσ : (addFace m p (Γ.face (dir e)) = true → σ (Γ.face (dir e)) = σ p) ∧
        (addFace m p (Γ.face (Γ.flip (dir e))) = true →
          σ (Γ.face (Γ.flip (dir e))) = σ p) := by
      rcases he with he | he
      · exact ⟨fun _ => by rw [he], fun h => by
          rw [← hd' e (by simp [addFace, he]) h, he]⟩
      · exact ⟨fun h => by rw [hd' e h (by simp [addFace, he]), he], fun _ => by rw [he]⟩
    rw [drawnLabel_eq_sideLabel T (fun h => hσ.1 (by simp [addFace, h]))
      (fun h => hσ.2 (by simp [addFace, h])), drawnLabel_eq_sideLabel T hσ.1 hσ.2]
    obtain ⟨o, ⟨h1, h2, h3⟩, hu⟩ := existsUnique_fusesTo_sideLabel T (σ p)
      (m (Γ.face (dir e))) (m (Γ.face (Γ.flip (dir e)))) (decide (Γ.face (dir e) = p))
      (decide (Γ.face (Γ.flip (dir e)) = p)) (fun h => by rw [of_decide_eq_true h, hp])
      (fun h => by rw [of_decide_eq_true h, hp])
    refine ⟨o, ⟨by rw [h1]; simp, by rw [h2]; simp, h3⟩, fun o' h' => hu o' ⟨?_, ?_, h'.2.2⟩⟩
    · rw [Bool.eq_iff_iff, h'.1]; simp
    · rw [Bool.eq_iff_iff, h'.2.1]; simp
  · rw [not_or] at he
    have heq : drawnLabel T Γ dir σ (addFace m p) e = drawnLabel T Γ dir σ m e := by
      simp [drawnLabel, addFace, he]
    rw [heq]
    refine ⟨(none, none), ⟨by simp [he], by simp [he], rfl⟩, fun o' h' => Prod.ext ?_ ?_⟩
    · simpa [he] using h'.1
    · simpa [he] using h'.2.1

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- One more loop: among the configurations with vacuum on the finished edges only the drawn one
is reached from the drawn one, and the amplitudes multiply. -/
theorem loopOp_single_drawnConfig {p : F} (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hp : m p = false) {c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hfin : ∀ e, addFace m p (Γ.face (dir e)) = true →
      addFace m p (Γ.face (Γ.flip (dir e))) = true → T.dartLabel Γ c' (dir e) = T.one) :
    (T.loopOp Γ dir p (σ p) (EuclideanSpace.single (drawnConfig T Γ dir σ m hb.1) 1)).ofLp c' *
        drawnAmplitude T Γ dir σ m =
      if c' = drawnConfig T Γ dir σ (addFace m p) hb.1 then
        drawnAmplitude T Γ dir σ (addFace m p) else 0 := by
  by_cases hd : IsDrawable Γ dir σ m
  swap
  · have hd' : ¬ IsDrawable Γ dir σ (addFace m p) := fun h => hd fun e a b =>
      h e (by simp [addFace, a]) (by simp [addFace, b])
    simp [drawnAmplitude, hd, hd']
  have hlab : ∀ k e, T.dartLabel Γ (drawnConfig (V := V) T Γ dir σ k hb.1) (dir e) =
      drawnLabel T Γ dir σ k e := fun k e => dartLabel_edgeConfig_dir T Γ dir hb.1 _ e
  unfold loopOp
  rw [toEuclideanCLM_single]
  simp only [Matrix.of_apply]
  rw [if_pos fun d _ => isAdmissibleAt_drawnConfig T hΓ hb hd _]
  simp only [hlab]
  by_cases hd' : IsDrawable Γ dir σ (addFace m p)
  swap
  · rw [Finset.sum_eq_zero, zero_mul, drawnAmplitude, if_neg hd', ite_self]
    intro Ψ _
    refine if_neg fun h => hd' fun e => ?_
    exact (fusesTo_drawnLabel T hp hd (h e).1 (h e).2.1 (h e).2.2 (hfin e)).2
  by_cases hl : ∀ e, T.dartLabel Γ c' (dir e) = drawnLabel T Γ dir σ (addFace m p) e
  swap
  · rw [Finset.sum_eq_zero, zero_mul, if_neg fun h => hl fun e => by rw [h, hlab]]
    intro Ψ _
    refine if_neg fun h => hl fun e => ?_
    exact (fusesTo_drawnLabel T hp hd (h e).1 (h e).2.1 (h e).2.2 (hfin e)).1
  have hex := fun e => (hl e).symm ▸ existsUnique_fusion_addFace T hp hd' e
  choose Ψ₀ hΨ₀ huniq using hex
  rw [Fintype.sum_eq_single Ψ₀ fun Ψ hΨ => if_neg fun h => hΨ (funext fun e => huniq e _ (h e)),
    if_pos hΨ₀, drawnAmplitude, if_pos hd, drawnAmplitude, if_pos hd', ← Finset.prod_mul_distrib]
  classical
  have hterm : ∀ r ∈ Finset.univ.filter (Γ.IsRoot dir),
      (if ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r then
          ∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
            if T.IsStateAt Γ dir c' r x' ∧
                T.IsStateAt Γ dir (drawnConfig T Γ dir σ m hb.1) r x then
              T.vertexMove (σ p) Γ dir Ψ₀ r x' x
            else 0
        else if c' (Sum.inr (Γ.vert r)) =
            drawnConfig T Γ dir σ m hb.1 (Sum.inr (Γ.vert r)) then 1 else 0) *
        rootFactor T Γ dir σ m r =
      if c' (Sum.inr (Γ.vert r)) = none then rootFactor T Γ dir σ (addFace m p) r else 0 := by
    intro r hr
    replace hr := (Finset.mem_filter.1 hr).2
    by_cases hpr : Γ.face (dir (Γ.edge r)) = p ∨ Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p ∨
        Γ.face (Γ.flip (dir (Γ.edge r))) = p
    · obtain ⟨⟨d1, k1, f1⟩, ⟨d2, k2, f2⟩, ⟨d3, k3, f3⟩⟩ :=
        exists_face_eq_of_isRoot Γ dir hΓ hb hr
      have hex : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r := by
        rcases hpr with h | h | h
        exacts [⟨d1, f1.trans h, k1⟩, ⟨d3, f3.trans h, k3⟩, ⟨d2, f2.trans h, k2⟩]
      rw [if_pos hex]
      simp only [isStateAt_iff_sideState T hΓ hb hd' hr hl,
        isStateAt_iff_sideState T hΓ hb hd hr (hlab m)]
      by_cases hv : c' (Sum.inr (Γ.vert r)) = none
      · rw [if_pos hv, Fintype.sum_eq_single (sideState T (rootLabel Γ dir σ (addFace m p) r)
            (addFace m p (Γ.face (dir (Γ.edge r))))
            (addFace m p (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
            (addFace m p (Γ.face (Γ.flip (dir (Γ.edge r)))))),
          Fintype.sum_eq_single (sideState T (rootLabel Γ dir σ m r)
            (m (Γ.face (dir (Γ.edge r)))) (m (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))))
            (m (Γ.face (Γ.flip (dir (Γ.edge r)))))),
          if_pos ⟨⟨hv, rfl⟩, rfl, rfl⟩,
          vertexMove_mul_rootFactor T hΓ hb hp hd'
            (fun e => ⟨(hΨ₀ e).1, (hΨ₀ e).2.1, hl e ▸ (hΨ₀ e).2.2⟩) hr hpr, if_pos rfl]
        · exact fun x hx => if_neg fun h => hx h.2.2
        · exact fun x' hx' => Finset.sum_eq_zero fun x _ => if_neg fun h => hx' h.1.2
      · rw [if_neg hv, Finset.sum_eq_zero, zero_mul]
        exact fun x' _ => Finset.sum_eq_zero fun x _ => if_neg fun h => hv h.1.1
    · obtain ⟨h1, h2, h3⟩ := not_or.1 hpr |>.imp id not_or.1
      have hsame : rootFactor T Γ dir σ (addFace m p) r = rootFactor T Γ dir σ m r := by
        simp [rootFactor, rootLabel, addFace, h1, h2, h3]
      by_cases hd0 : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
      · obtain ⟨d, rfl, hdv⟩ := hd0
        exact absurd ((face_eq_of_vert_eq_root hΓ hb hr hdv).imp Eq.symm
          (Or.imp Eq.symm Eq.symm)) hpr
      · rw [if_neg hd0, hsame]
        rw [ite_mul, one_mul, zero_mul]
        exact if_congr Iff.rfl rfl rfl
  rw [Finset.prod_congr rfl hterm]
  by_cases hc : c' = drawnConfig T Γ dir σ (addFace m p) hb.1
  · rw [if_pos hc]
    exact Finset.prod_congr rfl fun r _ => if_pos (by rw [hc]; rfl)
  · rw [if_neg hc]
    obtain ⟨v, hv⟩ : ∃ v, c' (Sum.inr v) ≠ none := by
      by_contra hcon
      exact hc (config_ext T Γ (dartLabel_eq_of_dir T Γ dir hb.1 fun e => by rw [hl e, hlab])
        fun v => (not_not.1 (not_exists.1 hcon v)).trans rfl)
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hb v
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩)
      (if_neg (by rw [hrv]; exact hv))

end LatticeConjectures.LevinWen
