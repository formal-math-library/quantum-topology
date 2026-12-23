/-
The chain maps of relabellings between disoriented complexes.
-/
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.BarNatan.CubeReorderIso
import Canon.Lemmas.ClarkMorrisonWalker.RelabelTransport

/-!
# The chain map of a relabelling

At every state the product, read on the new names, times `-1` to the number of reversed pairs of
crossings both resolved in the disoriented way, is a chain map: turning one more crossing changes
the number of reversed pairs by those that contain it, and these are counted, modulo two, by the
crossings after it in the two orders together.

## Main results

* `ClarkMorrisonWalker.relabelSign_update`: the signs at the two ends of an edge.
* `ClarkMorrisonWalker.exists_relabelHom`: a chain map with the entries of a relabelling.
-/

open BarNatan CategoryTheory Sum

namespace ClarkMorrisonWalker

/-- Adding one element to a set changes the number of pairs that a renumbering reverses, modulo
two, by the numbers of later elements in the two orders. -/
theorem cubeInvSign_update {n n' : ℕ} (e : Fin n ≃ Fin n') (v : Fin n → Bool) (c : Fin n)
    (hv : v c = false) :
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) (Function.update v c true) =
      cubeInvSign inferInstance (LinearOrder.lift' e e.injective) v *
        ((-1) ^ Nat.card {x // v x = true ∧ c < x} * (-1) ^ Nat.card {x // v x = true ∧ e c < e x}) := by
  classical
  unfold cubeInvSign
  rw [cubeInv_update _ _ hv, ← pow_add, ← pow_add]
  let A := {i | v i = true ∧ i < c ∧ e c < e i}
  let B := {i | v i = true ∧ c < i ∧ e i < e c}
  let C := {i | v i = true ∧ c < i ∧ e c < e i}
  have h₁ : Nat.card {x // v x = true ∧ c < x} = B.ncard + C.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun i hB hC => lt_asymm hB.2.2 hC.2.2)]
    refine (Nat.card_coe_set_eq {i | v i = true ∧ c < i}).trans (congrArg Set.ncard ?_)
    ext i
    constructor
    · rintro ⟨hi, hci⟩
      rcases lt_or_gt_of_ne (e.injective.ne hci.ne') with h | h
      exacts [.inl ⟨hi, hci, h⟩, .inr ⟨hi, hci, h⟩]
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
  have h₂ : Nat.card {x // v x = true ∧ e c < e x} = A.ncard + C.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun i hA hC => lt_asymm hA.2.1 hC.2.1)]
    refine (Nat.card_coe_set_eq {i | v i = true ∧ e c < e i}).trans (congrArg Set.ncard ?_)
    ext i
    constructor
    · rintro ⟨hi, hci⟩
      rcases lt_or_gt_of_ne (fun h : i = c => lt_irrefl _ (h ▸ hci)) with h | h
      exacts [.inl ⟨hi, h, hci⟩, .inr ⟨hi, h, hci⟩]
    · rintro (h | h) <;> exact ⟨h.1, h.2.2⟩
  rw [h₁, h₂]
  show (-1 : ℤ) ^ (cubeInv _ _ v + A.ncard + B.ncard) = _
  rw [show cubeInv inferInstance (LinearOrder.lift' e e.injective) v +
      (B.ncard + C.ncard + (A.ncard + C.ncard)) =
      cubeInv inferInstance (LinearOrder.lift' e e.injective) v + A.ncard + B.ncard + 2 * C.ncard by
    omega, pow_add _ _ (2 * C.ncard), pow_mul, neg_one_sq, one_pow, mul_one]

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
  {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
  {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π)

/-- Along an edge the signs of a relabelling and the signs of the two differentials agree. -/
theorem relabelSign_update (s : Fin X.numCrossings → Bool) (c : Fin X.numCrossings)
    (hc : s c = false) :
    relabelSign e (Function.update s c true) * (-1) ^ X.toCode.1.laterDisoriented X.toCode.2 s c =
      relabelSign e s *
        (-1) ^ Y.toCode.1.laterDisoriented Y.toCode.2 ((relabelRenaming h).state s) (e c) := by
  let t := Function.update s c true
  let v := fun a x => decide (IsDisoriented X a x)
  have hne : ∀ x, x ≠ c → v t x = v s x := fun x hx =>
    decide_eq_decide.2 (iff_of_eq (congrArg (· ≠ X.toCode.1.orientedState X.toCode.2 x)
      (Function.update_of_ne hx _ _)))
  have hlater : ∀ (D : Diagram.PD) (o : D.Orientation) (u : D.State) (x : D.Crossing),
      D.laterDisoriented o u x = Nat.card {y // x < y ∧ D.IsDisorientedAt o u y} :=
    fun D o u x => (Nat.subtype_card _ fun y =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).symm
  have hX : X.toCode.1.laterDisoriented X.toCode.2 s c =
      Nat.card {x // v s x = true ∧ c < x} :=
    (hlater X.toCode.1 X.toCode.2 s c).trans (Nat.card_congr (Equiv.subtypeEquivRight fun (x : Fin X.numCrossings) =>
      show _ ↔ (decide (IsDisoriented X s x) = true ∧ c < x) from
        and_comm.trans (and_congr (decide_eq_true_iff (p := IsDisoriented X s x)).symm Iff.rfl)))
  have hY : Y.toCode.1.laterDisoriented Y.toCode.2 ((relabelRenaming h).state s) (e c) =
      Nat.card {x // v s x = true ∧ e c < e x} :=
    (hlater Y.toCode.1 Y.toCode.2 ((relabelRenaming h).state s) (e c)).trans
      (Nat.card_congr (e.subtypeEquiv fun (x : Fin X.numCrossings) =>
        show (decide (IsDisoriented X s x) = true ∧ e c < e x) ↔ _ from and_comm.trans
          (and_congr Iff.rfl ((decide_eq_true_iff (p := IsDisoriented X s x)).trans
            ((relabelRenaming h).isDisorientedAt_crossing s x).symm))).symm)
  rw [hX, hY]
  unfold relabelSign
  show cubeInvSign _ _ (v t) * _ = cubeInvSign _ _ (v s) * _
  have hor : (v s c = false ∧ v t = Function.update (v s) c true) ∨
      (v t c = false ∧ v s = Function.update (v t) c true) := by
    have hflip : v t c = !v s c := by
      simp only [v, IsDisoriented, Diagram.PD.IsDisorientedAt, t, Function.update_self, hc]
      cases X.toCode.1.orientedState X.toCode.2 c <;> rfl
    cases hvs : v s c
    · refine .inl ⟨rfl, funext fun x => ?_⟩
      by_cases hx : x = c
      · subst hx; rw [Function.update_self, hflip, hvs]; rfl
      · rw [Function.update_of_ne hx, hne x hx]
    · refine .inr ⟨by rw [hflip, hvs]; rfl, funext fun x => ?_⟩
      by_cases hx : x = c
      · subst hx; rw [Function.update_self, hvs]
      · rw [Function.update_of_ne hx, hne x hx]
  have hcount : ∀ p : Fin X.numCrossings → Prop, (∀ x, p x → x ≠ c) →
      Nat.card {x // v t x = true ∧ p x} = Nat.card {x // v s x = true ∧ p x} := fun p hp =>
    Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      and_congr_left fun hx => by rw [hne x (hp x hx)])
  have sq : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rcases hor with ⟨h₀, ht⟩ | ⟨h₀, hs⟩
  · rw [ht, cubeInvSign_update e _ c h₀]
    linear_combination (cubeInvSign inferInstance (LinearOrder.lift' e e.injective) (v s) *
      (-1) ^ Nat.card {x // v s x = true ∧ e c < e x}) * sq (Nat.card {x // v s x = true ∧ c < x})
  · have hu := cubeInvSign_update e _ c h₀
    rw [← hs, hcount _ fun x hx => hx.ne', hcount _ fun x hx h' => lt_irrefl _ (h' ▸ hx)] at hu
    rw [hu]
    linear_combination -(cubeInvSign inferInstance (LinearOrder.lift' e e.injective) (v t) *
      (-1) ^ Nat.card {x // v s x = true ∧ c < x}) * sq (Nat.card {x // v s x = true ∧ e c < e x})

include h

/-- The signs of crossings correspond. -/
theorem sign_relabel (c : Fin X.numCrossings) :
    Y.toCode.1.sign Y.toCode.2 (e c) = X.toCode.1.sign X.toCode.2 c := by
  have key : ∀ (D : Diagram.PD) (o : D.Orientation) (x : D.Crossing),
      D.sign o x = if D.orientedState o x then -1 else 1 := fun D o x => by
    rw [D.orientedState_apply, Diagram.PD.sign]
    cases o.out (x, 0) == o.out (x, 1) <;> cases D.oddOver x <;> rfl
  exact (key _ _ _).trans ((congrArg (fun b : Bool => if b then (-1 : ℤ) else 1)
    ((relabelRenaming h).orientedState_crossing c)).trans (key _ _ _).symm)

/-- Corresponding states have one height. -/
theorem stateHeight_relabel (s : Fin X.numCrossings → Bool) :
    Y.toCode.1.stateHeight Y.toCode.2 ((relabelRenaming h).state s) =
      X.toCode.1.stateHeight X.toCode.2 s := by
  refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
  exact congrArg₂ (fun (b : Bool) (k : ℤ) => (if b then (1 : ℤ) else 0) - if k = 1 then 0 else 1)
    ((relabelRenaming h).state_crossing s c).symm (sign_relabel h c).symm

variable (R ω) in
/-- The entries of the chain map of a relabelling. -/
noncomputable def relabelEntry (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool) :
    stateObject R ω X a ⟶ stateObject R ω Y a' :=
  haveI := Classical.propDecidable (a' = (relabelRenaming h).state a)
  if ha : a' = (relabelRenaming h).state a then
    (relabelSign e a : R) • (DisCob.ofSurface (Diagram.PD.stateSurface
      (isSeamPairing_relabelMate h a) (RelabelJoin e r π)) ≫
        eqToHom (congrArg (stateObject R ω Y) ha.symm))
  else 0

theorem relabelEntry_self (a : Fin X.numCrossings → Bool) :
    relabelEntry R ω h a ((relabelRenaming h).state a) =
      (relabelSign e a : R) • DisCob.ofSurface (Diagram.PD.stateSurface
        (isSeamPairing_relabelMate h a) (RelabelJoin e r π)) := by
  unfold relabelEntry
  exact (dif_pos rfl).trans (congrArg _ (Category.comp_id _))

/-- The entries are those of a relabelling. -/
theorem isRelabelEntry_relabelEntry (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) :
    IsRelabelEntry e r π a a' (relabelEntry R ω h a a') := by
  refine ⟨h, ?_⟩
  by_cases ha : a' = (relabelRenaming h).state a
  · subst ha
    exact .inl ⟨(relabelRenaming h).state_crossing a, _, relabelEntry_self h a⟩
  · refine .inr ⟨fun hc => ha (funext fun y => ?_), dif_neg ha⟩
    obtain ⟨c, rfl⟩ := e.surjective y
    exact (hc c).trans ((relabelRenaming h).state_crossing a c).symm

/-- The states reached by one edge under the new names. -/
theorem state_update (s : Fin X.numCrossings → Bool) (c : Fin X.numCrossings) :
    (relabelRenaming h).state (Function.update s c true) =
      Function.update ((relabelRenaming h).state s) (e c) true := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  refine ((relabelRenaming h).state_crossing _ x).trans ?_
  by_cases hx : x = c
  · subst hx
    exact (Function.update_self x _ s).trans (Function.update_self (e x) true ((relabelRenaming h).state s)).symm
  · exact (Function.update_of_ne hx _ s).trans ((show (relabelRenaming h).state s (e x) = s x from
      (relabelRenaming h).state_crossing s x).symm.trans
      (Function.update_of_ne (e.injective.ne hx) true ((relabelRenaming h).state s)).symm)

/-- **The entries commute with the differentials.** -/
theorem edgeMap_comp_relabelEntry (s t : Fin X.numCrossings → Bool) :
    X.toCode.1.edgeMap X.toCode.2 R ω s t ≫ relabelEntry R ω h t ((relabelRenaming h).state t) =
      relabelEntry R ω h s ((relabelRenaming h).state s) ≫
        Y.toCode.1.edgeMap Y.toCode.2 R ω ((relabelRenaming h).state s)
          ((relabelRenaming h).state t) := by
  rw [relabelEntry_self, relabelEntry_self]
  unfold Diagram.PD.edgeMap
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Fintype.sum_equiv e _ _ fun c => ?_
  by_cases hct : s c = false ∧ t = Function.update s c true
  · obtain ⟨hc, rfl⟩ := hct
    rw [if_pos ⟨hc, rfl⟩,
      if_pos ⟨((relabelRenaming h).state_crossing s c).trans hc, state_update h s c⟩,
      Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul]
    refine congrArg₂ (· • ·) ?_ ?_
    · have key := congrArg (Int.cast : ℤ → R) (relabelSign_update h s c hc)
      push_cast at key
      linear_combination key
    · exact (DisCob.ofCobordism_comp _ _).trans ((congrArg DisCob.ofCobordism (by
        exact Quotient.sound (relabelSurface_comp_saddle h s _ _ _ (fun x => .inl Iff.rfl)
          fun x => .inr Iff.rfl).symm)).trans (DisCob.ofCobordism_comp _ _).symm)
  · refine (congrArg (· ≫ _) (if_neg hct)).trans
      (Limits.zero_comp.trans ((congrArg (_ ≫ ·) (if_neg ?_)).trans Limits.comp_zero).symm)
    rintro ⟨hc, ht⟩
    refine hct ⟨((relabelRenaming h).state_crossing s c).symm.trans hc, funext fun x => ?_⟩
    have := congrFun (ht.trans (state_update h s c).symm) (e x)
    exact ((relabelRenaming h).state_crossing t x).symm.trans
      (this.trans ((relabelRenaming h).state_crossing _ x))

/-- The states of one height, under the new names. -/
def layerEquiv (i : ℤ) :
    X.toCode.1.StateLayer X.toCode.2 i ≃ Y.toCode.1.StateLayer Y.toCode.2 i :=
  (Equiv.arrowCongr e (Equiv.refl Bool)).subtypeEquiv fun s =>
    iff_of_eq (congrArg (· = i) (stateHeight_relabel h s).symm)

variable (R ω) in
/-- The chain map of a relabelling. -/
noncomputable def relabelHom : recordComplex R ω X ⟶ recordComplex R ω Y where
  f _ := fun s t => relabelEntry R ω h s.1 t.1
  comm' i j hij := by
    subst hij
    refine (congrArg (_ ≫ ·) (CochainComplex.of_d (Y.toCode.1.cubeObj Y.toCode.2 R ω)
      (Y.toCode.1.cubeDifferential Y.toCode.2 R ω) i)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (CochainComplex.of_d (X.toCode.1.cubeObj X.toCode.2 R ω)
      (X.toCode.1.cubeDifferential X.toCode.2 R ω) i)).symm
    funext s u
    refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ _ _).symm)
    obtain ⟨t, rfl⟩ := (layerEquiv h (i + 1)).surjective u
    refine (Fintype.sum_eq_single (layerEquiv h i s) fun x hx => ?_).trans
      (Eq.trans ?_ (Fintype.sum_eq_single t fun x hx => ?_).symm)
    · refine (congrArg (· ≫ _) (dif_neg fun hne => hx (Subtype.ext hne))).trans Limits.zero_comp
    · exact (edgeMap_comp_relabelEntry h s.1 t.1).symm
    · refine (congrArg (_ ≫ ·) (dif_neg fun hne => hx ?_)).trans Limits.comp_zero
      exact (layerEquiv h (i + 1)).injective (Subtype.ext hne.symm)

/-- **Every relabelling has a chain map with its entries.** -/
theorem exists_relabelHom :
    ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      ∀ a a', IsRelabelEntry e r π a a' (chainEntry φ a a') := by
  refine ⟨relabelHom R ω h, fun a a' => ?_⟩
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
  · rw [show chainEntry (relabelHom R ω h) a a' = relabelEntry R ω h a a' from dif_pos hr]
    exact isRelabelEntry_relabelEntry h a a'
  · rw [show chainEntry (relabelHom R ω h) a a' = 0 from dif_neg hr]
    have := isRelabelEntry_relabelEntry (R := R) (ω := ω) h a a'
    rwa [relabelEntry, dif_neg fun ha : a' = (relabelRenaming h).state a => hr (by
      rw [ha]; exact stateHeight_relabel h a)] at this

end ClarkMorrisonWalker
