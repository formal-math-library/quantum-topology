/-
Exchanging, regrouping and dropping the parts of a union of records.
-/
import Canon.Lemmas.BarNatan.Union.Smoothing

/-!
# Symmetries of unions of records

Exchanging the parts of a union keeps its states and loops and changes the sign of a state by
`(-1) ^ (|s| |t|)`.  Regrouping a union of three records keeps states and loops, and the products
of the signs of the two groupings agree.  A part without crossings and closed curves is invisible:
the union is then a relabelling of the other part.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.swap_stateSign`, `swap_loops`;
* `BarNatan.OrientedTangleDiagram.Union.assoc`, with `assoc_stateSign` and `assoc_loops`;
* `BarNatan.OrientedTangleDiagram.Union.isRelabelling_of_empty`, `stateSign_of_empty`.
-/

noncomputable section

namespace BarNatan

/-- A property of states holds for all of them if it holds for the state of zeros and passes
along edges. -/
theorem state_induction {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → Prop}
    (h₀ : P fun _ => false)
    (h : ∀ s c, s c = false → P s → P (Function.update s c true)) (s : ι → Bool) : P s := by
  have key : ∀ A : Finset ι, P fun i => decide (i ∈ A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using h₀
    | insert c A hc ih =>
      have e : (fun i => decide (i ∈ insert c A)) =
          Function.update (fun i => decide (i ∈ A)) c true := by
        funext i
        by_cases hi : i = c <;> simp [hi]
      rw [e]
      exact h _ c (by simp [hc]) ih
  simpa using key (Finset.univ.filter fun i => s i = true)

/-- The sign of an edge squares to one. -/
theorem cubeSign_update_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] (lo : LinearOrder ι)
    {s : ι → Bool} {c : ι} (hc : s c = false) :
    cubeSign lo s (Function.update s c true) * cubeSign lo s (Function.update s c true) = 1 := by
  rw [cubeSign_update lo hc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- Regrouping three summands. -/
def regroupEquiv {A B C U V Z : Type} (u : A ⊕ B ≃ U) (v : U ⊕ C ≃ Z) (u' : B ⊕ C ≃ V) :
    A ⊕ V ≃ Z :=
  ((((Equiv.refl A).sumCongr u'.symm).trans (Equiv.sumAssoc A B C).symm).trans
    (u.sumCongr (Equiv.refl C))).trans v

section Regroup

variable {A B C U V Z : Type} (u : A ⊕ B ≃ U) (v : U ⊕ C ≃ Z) (u' : B ⊕ C ≃ V)

theorem regroupEquiv_inl (a : A) :
    regroupEquiv u v u' (Sum.inl a) = v (Sum.inl (u (Sum.inl a))) := rfl

theorem regroupEquiv_inr_inl (b : B) :
    regroupEquiv u v u' (Sum.inr (u' (Sum.inl b))) = v (Sum.inl (u (Sum.inr b))) := by
  simp [regroupEquiv]

theorem regroupEquiv_inr_inr (c : C) :
    regroupEquiv u v u' (Sum.inr (u' (Sum.inr c))) = v (Sum.inr c) := by
  simp [regroupEquiv]

end Regroup

theorem crossingPoint_comp {n m l : ℕ} (f : Fin m → Fin l) (g : Fin n → Fin m)
    (x : ArcEnd (Fin n) (fun _ => 4) 0) :
    crossingPoint f (crossingPoint g x) = crossingPoint (f ∘ g) x := by
  rcases x with q | ⟨c, p⟩ <;> rfl

namespace OrientedTangleDiagram

/-- Closed curves of the smoothings in two equal states through one point are one loop. -/
theorem sigma_curve_ext {T : OrientedTangleDiagram []} {w w' : T.State} (h : w = w')
    (γ : T.arcs.SubstLoop fun c => (crossingSmoothing (T.oddOver c) (w c)).toArcDiagram)
    (γ' : T.arcs.SubstLoop fun c => (crossingSmoothing (T.oddOver c) (w' c)).toArcDiagram) (z)
    (hz : Quotient.mk _ z = γ.1) (hz' : Quotient.mk _ z = γ'.1) :
    (⟨w, Sum.inr (Sum.inr γ)⟩ : Σ w : T.State, (T.smoothing w).Loop) =
      ⟨w', Sum.inr (Sum.inr γ')⟩ := by
  subst h
  obtain rfl : γ = γ' := Subtype.ext (hz.symm.trans hz')
  rfl

/-- Closed curves without crossings of the smoothings in two equal states. -/
theorem sigma_arcLoop_ext {T : OrientedTangleDiagram []} {w w' : T.State} (h : w = w')
    {l l' : Fin T.arcs.loops} (hl : l = l') :
    (⟨w, Sum.inl l⟩ : Σ w : T.State, (T.smoothing w).Loop) = ⟨w', Sum.inl l'⟩ := by
  subst h hl
  rfl

/-- Sets of loops of the smoothings in two equal states with the same members are equal. -/
theorem sigma_loops_ext {T : OrientedTangleDiagram []} {w w' : T.State} (h : w = w')
    {A : Finset (T.smoothing w).Loop} {B : Finset (T.smoothing w').Loop}
    (hAB : ∀ x : Σ w : T.State, (T.smoothing w).Loop,
      (∃ a ∈ A, ⟨w, a⟩ = x) ↔ ∃ b ∈ B, ⟨w', b⟩ = x) :
    (⟨w, A⟩ : Σ w : T.State, Finset (T.smoothing w).Loop) = ⟨w', B⟩ := by
  subst h
  obtain rfl : A = B := Finset.ext fun a => by simpa using hAB ⟨w, a⟩
  rfl

namespace Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)

/-- The members of the set of loops of two sets. -/
theorem exists_mem_loops_iff {s : X.State} {t : Y.State} (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) (P : (Z.smoothing (u.state s t)).Loop → Prop) :
    (∃ a ∈ u.loops S T, P a) ↔
      (∃ x ∈ S, P (u.loopEquiv s t (Sum.inl x))) ∨
        ∃ y ∈ T, P (u.loopEquiv s t (Sum.inr y)) := by
  constructor
  · rintro ⟨a, ha, hP⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ha
    rcases Finset.mem_disjSum.1 hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [.inl ⟨x, hx, hP⟩, .inr ⟨y, hy, hP⟩]
  · rintro (⟨x, hx, hP⟩ | ⟨y, hy, hP⟩)
    exacts [⟨_, Finset.mem_map.2 ⟨_, Finset.mem_disjSum.2 (.inl ⟨x, hx, rfl⟩), rfl⟩, hP⟩,
      ⟨_, Finset.mem_map.2 ⟨_, Finset.mem_disjSum.2 (.inr ⟨y, hy, rfl⟩), rfl⟩, hP⟩]

/-! ### Signs along edges -/

/-- The sign of the state of zeros is one. -/
theorem stateSign_zero : u.stateSign (fun _ => false) (fun _ => false) = 1 := by
  have h : cubeInv u.crossingOrder Fin.instLinearOrder
      (u.state (fun _ => false) fun _ => false) = 0 := by
    unfold cubeInv
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro p
    obtain ⟨(a | a), ha⟩ := u.crossing.surjective p.1 <;> simp [← ha]
  rw [stateSign, cubeInvSign, h, pow_zero]

/-- The sign changes along an edge of the first record by the signs of the edge. -/
theorem stateSign_update_left {s : X.State} (t : Y.State) {c : Fin X.numCrossings}
    (hc : s c = false) :
    u.stateSign (Function.update s c true) t = u.stateSign s t *
      cubeSign Fin.instLinearOrder (u.state s t) (u.state (Function.update s c true) t) *
        cubeSign Fin.instLinearOrder s (Function.update s c true) := by
  rw [u.stateSign_mul_cubeSign_left t (isCubeEdge_update hc), mul_assoc,
    cubeSign_update_mul_self _ hc, mul_one]

/-- The sign changes along an edge of the second record by the signs of the edge and
`(-1) ^ |s|`. -/
theorem stateSign_update_right (s : X.State) {t : Y.State} {c : Fin Y.numCrossings}
    (hc : t c = false) :
    u.stateSign s (Function.update t c true) = u.stateSign s t *
      cubeSign Fin.instLinearOrder (u.state s t) (u.state s (Function.update t c true)) *
        ((-1) ^ cubeHeight s * cubeSign Fin.instLinearOrder t (Function.update t c true)) := by
  rw [u.stateSign_mul_cubeSign_right s (isCubeEdge_update hc), mul_assoc,
    mul_mul_mul_comm ((-1 : ℤ) ^ cubeHeight s), ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    cubeSign_update_mul_self _ hc, mul_one]

/-! ### Exchanging the parts -/

/-- Exchanging the parts keeps the states. -/
theorem swap_state (s : X.State) (t : Y.State) : u.swap.state t s = u.state s t := by
  funext i
  obtain ⟨(a | b), rfl⟩ := u.crossing.surjective i
  · exact (u.swap.state_right t s a).trans (u.state_left s t a).symm
  · exact (u.swap.state_left t s b).trans (u.state_right s t b).symm

/-- **Exchanging the parts changes the sign of a state by `(-1) ^ (|s| |t|)`.** -/
theorem swap_stateSign (s : X.State) (t : Y.State) :
    u.swap.stateSign t s = (-1) ^ (cubeHeight s * cubeHeight t) * u.stateSign s t := by
  revert s
  refine state_induction (P := fun t => ∀ s : X.State, u.swap.stateSign t s =
    (-1) ^ (cubeHeight s * cubeHeight t) * u.stateSign s t) (fun s => ?_) ?_ t
  · have h0 : cubeHeight (fun _ : Fin Y.numCrossings => false) = 0 := by simp [cubeHeight]
    rw [h0, mul_zero, pow_zero, one_mul]
    refine state_induction (P := fun s => u.swap.stateSign (fun _ => false) s =
      u.stateSign s fun _ => false) ?_ (fun s c hc ih => ?_) s
    · rw [stateSign_zero, stateSign_zero]
    · rw [u.swap.stateSign_update_right _ hc, u.stateSign_update_left _ hc, swap_state, swap_state,
        h0, pow_zero, one_mul, ih]
  · intro t c hc ih s
    rw [u.swap.stateSign_update_left _ hc, u.stateSign_update_right _ hc, swap_state, swap_state,
      cubeHeight_update_true hc, mul_add, mul_one, pow_add, ih s]
    have hsq : (-1 : ℤ) ^ cubeHeight s * (-1) ^ cubeHeight s = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    linear_combination (-((-1 : ℤ) ^ (cubeHeight s * cubeHeight t)) * u.stateSign s t *
      cubeSign Fin.instLinearOrder (u.state s t) (u.state s (Function.update t c true)) *
        cubeSign Fin.instLinearOrder t (Function.update t c true)) * hsq

/-- The marked points of a part, seen through either grouping. -/
theorem swap_substEnd_left (z) :
    u.swap.splitting.substEnd (Sum.inr z) = u.splitting.substEnd (Sum.inl z) := by
  rcases z with (x | ⟨a, p⟩) | ⟨a, p | y⟩ <;> first | exact x.elim0 | exact y.1.elim0 | rfl

/-- The marked points of the second part, seen through either grouping. -/
theorem swap_substEnd_right (z) :
    u.swap.splitting.substEnd (Sum.inl z) = u.splitting.substEnd (Sum.inr z) := by
  rcases z with (x | ⟨a, p⟩) | ⟨a, p | y⟩ <;> first | exact x.elim0 | exact y.1.elim0 | rfl

/-- Exchanging the parts keeps the loops of the first. -/
theorem swap_loopEquiv_inr (s : X.State) (t : Y.State) (x : (X.smoothing s).Loop) :
    (⟨_, u.swap.loopEquiv t s (Sum.inr x)⟩ : Σ w : Z.State, (Z.smoothing w).Loop) =
      ⟨_, u.loopEquiv s t (Sum.inl x)⟩ := by
  rcases x with l | ⟨_, i⟩ | γ
  · exact sigma_arcLoop_ext (u.swap_state s t) rfl
  · exact i.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine sigma_curve_ext (u.swap_state s t) _ _ (u.splitting.substEnd (Sum.inl z)) ?_
      ((u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl z) (Sum.inl γ)).2 (.inl hz))
    rw [← swap_substEnd_left]
    exact (u.swap.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr z) (Sum.inr γ)).2 (.inr hz)

/-- Exchanging the parts keeps the loops of the second. -/
theorem swap_loopEquiv_inl (s : X.State) (t : Y.State) (y : (Y.smoothing t).Loop) :
    (⟨_, u.swap.loopEquiv t s (Sum.inl y)⟩ : Σ w : Z.State, (Z.smoothing w).Loop) =
      ⟨_, u.loopEquiv s t (Sum.inr y)⟩ := by
  rcases y with l | ⟨_, i⟩ | γ
  · exact sigma_arcLoop_ext (u.swap_state s t) rfl
  · exact i.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine sigma_curve_ext (u.swap_state s t) _ _ (u.splitting.substEnd (Sum.inr z)) ?_
      ((u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr z) (Sum.inr γ)).2 (.inr hz))
    rw [← swap_substEnd_right]
    exact (u.swap.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl z) (Sum.inl γ)).2 (.inl hz)

/-- **Exchanging the parts keeps the loops.** -/
theorem swap_loops {s : X.State} {t : Y.State} (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) :
    (⟨_, u.swap.loops T S⟩ : Σ w : Z.State, Finset (Z.smoothing w).Loop) = ⟨_, u.loops S T⟩ := by
  refine sigma_loops_ext (u.swap_state s t) fun x => ?_
  rw [u.swap.exists_mem_loops_iff, u.exists_mem_loops_iff]
  simp only [swap_loopEquiv_inl, swap_loopEquiv_inr]
  exact or_comm

/-! ### Regrouping -/

section Assoc

variable {U W V : OrientedTangleDiagram []} (v : Union U W Z) (u₀ : Union X Y U)
  (u' : Union Y W V)

open Classical in
/-- A region of the second group, as a region of the whole. -/
def assocRegion (c : Fin V.regions) : Fin Z.regions :=
  if h : ∃ a, u'.regionLeft a = c then v.regionLeft (u₀.regionRight h.choose)
  else v.regionRight ((u'.region_surjective c).resolve_left h).choose

theorem assocRegion_left (a : Fin Y.regions) :
    assocRegion v u₀ u' (u'.regionLeft a) = v.regionLeft (u₀.regionRight a) := by
  have h : ∃ a', u'.regionLeft a' = u'.regionLeft a := ⟨a, rfl⟩
  rw [assocRegion, dif_pos h, u'.regionLeft_injective h.choose_spec]

theorem assocRegion_right (b : Fin W.regions) :
    assocRegion v u₀ u' (u'.regionRight b) = v.regionRight b := by
  by_cases h : ∃ a, u'.regionLeft a = u'.regionRight b
  · obtain ⟨ha, hb⟩ := (u'.region_eq_iff _ _).1 h.choose_spec
    rw [assocRegion, dif_pos h, ha, u₀.regionRight_base, hb,
      (v.region_eq_iff _ _).2 ⟨rfl, rfl⟩]
  · rw [assocRegion, dif_neg h,
      u'.regionRight_injective ((u'.region_surjective _).resolve_left h).choose_spec]

/-- **Regrouping a union of three records.** -/
def assoc : Union X V Z where
  crossing := regroupEquiv u₀.crossing v.crossing u'.crossing
  loop := regroupEquiv u₀.loop v.loop u'.loop
  regionLeft := v.regionLeft ∘ u₀.regionLeft
  regionRight := assocRegion v u₀ u'
  regionLeft_injective := v.regionLeft_injective.comp u₀.regionLeft_injective
  regionRight_injective := by
    have mixed : ∀ a b, v.regionLeft (u₀.regionRight a) = v.regionRight b →
        u'.regionLeft a = u'.regionRight b := fun a b h => by
      obtain ⟨ha, hb⟩ := (v.region_eq_iff _ _).1 h
      rw [← u₀.regionRight_base] at ha
      exact (u'.region_eq_iff _ _).2 ⟨u₀.regionRight_injective ha, hb⟩
    intro c c' h
    rcases u'.region_surjective c with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases u'.region_surjective c' with ⟨a', rfl⟩ | ⟨b', rfl⟩ <;>
        simp only [assocRegion_left, assocRegion_right] at h
    · rw [u₀.regionRight_injective (v.regionLeft_injective h)]
    · exact mixed _ _ h
    · exact (mixed _ _ h.symm).symm
    · rw [v.regionRight_injective h]
  region_eq_iff x c := by
    constructor
    · intro h
      rcases u'.region_surjective c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [assocRegion_left] at h
        obtain ⟨hx, ha⟩ := (u₀.region_eq_iff _ _).1 (v.regionLeft_injective h)
        exact ⟨hx, by rw [ha, u'.base_eq]⟩
      · rw [assocRegion_right] at h
        obtain ⟨hx, hb⟩ := (v.region_eq_iff _ _).1 h
        exact ⟨u₀.regionLeft_injective (hx.trans u₀.base_eq), by rw [hb, u'.regionRight_base]⟩
    · rintro ⟨rfl, rfl⟩
      rw [u'.base_eq, assocRegion_left, u₀.regionRight_base, u₀.base_eq]
      rfl
  region_surjective c := by
    rcases v.region_surjective c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases u₀.region_surjective a with ⟨x, rfl⟩ | ⟨y, rfl⟩
      exacts [.inl ⟨x, rfl⟩, .inr ⟨u'.regionLeft y, assocRegion_left v u₀ u' y⟩]
    · exact .inr ⟨u'.regionRight b, assocRegion_right v u₀ u' b⟩
  base_eq := v.base_eq.trans (congrArg v.regionLeft u₀.base_eq)
  pair_left x := by
    have e : (regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inl =
        (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inl := rfl
    rw [e, ← crossingPoint_comp, v.pair_left, u₀.pair_left, crossingPoint_comp]
  pair_right x := by
    rcases u'.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u'.pair_left, crossingPoint_comp, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inl = (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inl _ _ _ b
      rw [e, ← crossingPoint_comp, v.pair_left, u₀.pair_right, crossingPoint_comp]
    · rw [u'.pair_right, crossingPoint_comp, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inr = v.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inr _ _ _ b
      rw [e, v.pair_right]
  oddOver_left c := by rw [regroupEquiv_inl, v.oddOver_left, u₀.oddOver_left]
  oddOver_right c := by
    obtain ⟨c | c, rfl⟩ := u'.crossing.surjective c
    · rw [regroupEquiv_inr_inl, v.oddOver_left, u₀.oddOver_right, u'.oddOver_left]
    · rw [regroupEquiv_inr_inr, v.oddOver_right, u'.oddOver_right]
  start_left x := by
    have e : (regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inl =
        (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inl := rfl
    rw [e, ← crossingPoint_comp, v.start_left, u₀.start_left]
  start_right x := by
    rcases u'.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u'.start_left, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inl = (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inl _ _ _ b
      rw [e, ← crossingPoint_comp, v.start_left, u₀.start_right]
    · rw [u'.start_right, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inr = v.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inr _ _ _ b
      rw [e, v.start_right]
  region_left x := by
    have e : (regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inl =
        (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inl := rfl
    rw [e, ← crossingPoint_comp, v.region_left, u₀.region_left]
    rfl
  region_right x := by
    rcases u'.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u'.region_left, assocRegion_left, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inl = (v.crossing ∘ Sum.inl) ∘ u₀.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inl _ _ _ b
      rw [e, ← crossingPoint_comp, v.region_left, u₀.region_right]
    · rw [u'.region_right, assocRegion_right, crossingPoint_comp]
      have e : ((regroupEquiv u₀.crossing v.crossing u'.crossing) ∘ Sum.inr) ∘
          u'.crossing ∘ Sum.inr = v.crossing ∘ Sum.inr :=
        funext fun b => regroupEquiv_inr_inr _ _ _ b
      rw [e, v.region_right]
  sides_left l := by
    rw [regroupEquiv_inl, v.sides_left, u₀.sides_left, Sym2.map_map]
  sides_right l := by
    obtain ⟨l | l, rfl⟩ := u'.loop.surjective l
    · rw [regroupEquiv_inr_inl, v.sides_left, u₀.sides_right, u'.sides_left, Sym2.map_map,
        Sym2.map_map]
      exact Sym2.map_congr fun a _ => (assocRegion_left v u₀ u' a).symm
    · rw [regroupEquiv_inr_inr, v.sides_right, u'.sides_right, Sym2.map_map]
      exact Sym2.map_congr fun a _ => (assocRegion_right v u₀ u' a).symm
  left_left l := by
    rw [regroupEquiv_inl, v.left_left, u₀.left_left]
    rfl
  left_right l := by
    obtain ⟨l | l, rfl⟩ := u'.loop.surjective l
    · rw [regroupEquiv_inr_inl, v.left_left, u₀.left_right, u'.left_left, assocRegion_left]
    · rw [regroupEquiv_inr_inr, v.left_right, u'.left_right, assocRegion_right]

/-- Regrouping keeps the states. -/
theorem assoc_state (s : X.State) (t : Y.State) (r : W.State) :
    (assoc v u₀ u').state s (u'.state t r) = v.state (u₀.state s t) r := by
  funext i
  obtain ⟨(a | c), rfl⟩ := (assoc v u₀ u').crossing.surjective i
  · rw [(assoc v u₀ u').state_left]
    exact ((v.state_left _ r _).trans (u₀.state_left s t a)).symm
  · rw [(assoc v u₀ u').state_right]
    obtain ⟨(b | d), rfl⟩ := u'.crossing.surjective c
    · rw [u'.state_left]
      refine Eq.trans ?_ (congrArg (v.state (u₀.state s t) r)
        (regroupEquiv_inr_inl u₀.crossing v.crossing u'.crossing b).symm)
      rw [v.state_left, u₀.state_right]
    · rw [u'.state_right]
      refine Eq.trans ?_ (congrArg (v.state (u₀.state s t) r)
        (regroupEquiv_inr_inr u₀.crossing v.crossing u'.crossing d).symm)
      rw [v.state_right]

/-- **The signs of the two groupings agree.** -/
theorem assoc_stateSign (s : X.State) (t : Y.State) (r : W.State) :
    u₀.stateSign s t * v.stateSign (u₀.state s t) r =
      u'.stateSign t r * (assoc v u₀ u').stateSign s (u'.state t r) := by
  revert t r
  refine state_induction (P := fun s => ∀ (t : Y.State) (r : W.State),
    u₀.stateSign s t * v.stateSign (u₀.state s t) r =
      u'.stateSign t r * (assoc v u₀ u').stateSign s (u'.state t r)) ?_ ?_ s
  · intro t
    refine state_induction (P := fun t => ∀ r : W.State,
      u₀.stateSign (fun _ => false) t * v.stateSign (u₀.state (fun _ => false) t) r =
        u'.stateSign t r *
          (assoc v u₀ u').stateSign (fun _ => false) (u'.state t r)) ?_ ?_ t
    · intro r
      refine state_induction (P := fun r =>
        u₀.stateSign (fun _ => false) (fun _ => false) *
            v.stateSign (u₀.state (fun _ => false) fun _ => false) r =
          u'.stateSign (fun _ => false) r *
            (assoc v u₀ u').stateSign (fun _ => false) (u'.state (fun _ => false) r)) ?_ ?_ r
      · have e₁ : u₀.state (fun _ => false) (fun _ => false) = fun _ => false := by
          funext i
          obtain ⟨(a | a), rfl⟩ := u₀.crossing.surjective i <;> simp
        have e₂ : u'.state (fun _ => false) (fun _ => false) = fun _ => false := by
          funext i
          obtain ⟨(a | a), rfl⟩ := u'.crossing.surjective i <;> simp
        rw [e₁, e₂]
        simp only [stateSign_zero]
      · intro r c hc ih
        have hc' : u'.state (fun _ => false) r (u'.crossing (Sum.inr c)) = false := by simp [hc]
        have e := u'.update_state_right (fun _ => false) r c
        rw [v.stateSign_update_right _ hc, u'.stateSign_update_right _ hc, ← e,
          (assoc v u₀ u').stateSign_update_right _ hc', e, assoc_state, assoc_state,
          u₀.cubeHeight_state]
        have h1 := cubeSign_update_mul_self Fin.instLinearOrder hc'
        rw [e] at h1
        simp only [cubeHeight, Finset.filter_false, Bool.false_eq_true, Finset.card_empty,
          pow_zero, one_mul, add_zero]
        linear_combination (cubeSign Fin.instLinearOrder
              (v.state (u₀.state (fun _ => false) fun _ => false) r)
              (v.state (u₀.state (fun _ => false) fun _ => false) (Function.update r c true)) *
            cubeSign Fin.instLinearOrder r (Function.update r c true)) * ih -
          (u'.stateSign (fun _ => false) r *
            (assoc v u₀ u').stateSign (fun _ => false) (u'.state (fun _ => false) r) *
            cubeSign Fin.instLinearOrder
              (v.state (u₀.state (fun _ => false) fun _ => false) r)
              (v.state (u₀.state (fun _ => false) fun _ => false) (Function.update r c true)) *
            cubeSign Fin.instLinearOrder r (Function.update r c true)) * h1
    · intro t c hc ih r
      have hc' : u'.state t r (u'.crossing (Sum.inl c)) = false := by simp [hc]
      have hc'' : u₀.state (fun _ => false) t (u₀.crossing (Sum.inr c)) = false := by simp [hc]
      have e := u'.update_state_left t r c
      have e' := u₀.update_state_right (fun _ => false) t c
      rw [u₀.stateSign_update_right _ hc, u'.stateSign_update_left _ hc, ← e', ← e,
        v.stateSign_update_left _ hc'', (assoc v u₀ u').stateSign_update_right _ hc', e', e,
        assoc_state, assoc_state]
      have h1 := cubeSign_update_mul_self Fin.instLinearOrder hc'
      rw [e] at h1
      have h2 := cubeSign_update_mul_self Fin.instLinearOrder hc''
      rw [e'] at h2
      simp only [cubeHeight, Finset.filter_false, Bool.false_eq_true, Finset.card_empty,
        pow_zero, one_mul]
      linear_combination
        (cubeSign Fin.instLinearOrder (v.state (u₀.state (fun _ => false) t) r)
            (v.state (u₀.state (fun _ => false) (Function.update t c true)) r) *
          cubeSign Fin.instLinearOrder t (Function.update t c true)) * (ih r) +
        (u₀.stateSign (fun _ => false) t * v.stateSign (u₀.state (fun _ => false) t) r *
          cubeSign Fin.instLinearOrder (v.state (u₀.state (fun _ => false) t) r)
            (v.state (u₀.state (fun _ => false) (Function.update t c true)) r) *
          cubeSign Fin.instLinearOrder t (Function.update t c true)) * h2 -
        (u'.stateSign t r * (assoc v u₀ u').stateSign (fun _ => false) (u'.state t r) *
          cubeSign Fin.instLinearOrder (v.state (u₀.state (fun _ => false) t) r)
            (v.state (u₀.state (fun _ => false) (Function.update t c true)) r) *
          cubeSign Fin.instLinearOrder t (Function.update t c true)) * h1
  · intro s c hc ih t r
    have hc' : u₀.state s t (u₀.crossing (Sum.inl c)) = false := by simp [hc]
    have e := u₀.update_state_left s t c
    rw [u₀.stateSign_update_left _ hc, (assoc v u₀ u').stateSign_update_left _ hc, ← e,
      v.stateSign_update_left _ hc', e, assoc_state, assoc_state]
    have h1 := cubeSign_update_mul_self Fin.instLinearOrder hc'
    rw [e] at h1
    linear_combination
      (cubeSign Fin.instLinearOrder (v.state (u₀.state s t) r)
          (v.state (u₀.state (Function.update s c true) t) r) *
        cubeSign Fin.instLinearOrder s (Function.update s c true)) * (ih t r) +
      (u₀.stateSign s t * v.stateSign (u₀.state s t) r *
        cubeSign Fin.instLinearOrder (v.state (u₀.state s t) r)
          (v.state (u₀.state (Function.update s c true) t) r) *
        cubeSign Fin.instLinearOrder s (Function.update s c true)) * h1

/-- The marked points of the first part, seen through either grouping. -/
theorem assoc_substEnd_left (z) :
    (assoc v u₀ u').splitting.substEnd (Sum.inl z) =
      v.splitting.substEnd (Sum.inl (u₀.splitting.substEnd (Sum.inl z))) := by
  rcases z with (x | ⟨a, p⟩) | ⟨a, p | y⟩ <;> first | exact x.elim0 | exact y.1.elim0 | rfl

/-- The marked points of the second part, seen through either grouping. -/
theorem assoc_substEnd_middle (z) :
    (assoc v u₀ u').splitting.substEnd (Sum.inr (u'.splitting.substEnd (Sum.inl z))) =
      v.splitting.substEnd (Sum.inl (u₀.splitting.substEnd (Sum.inr z))) := by
  rcases z with (x | ⟨a, p⟩) | ⟨a, p | y⟩
  · exact x.elim0
  · exact congrArg (fun c => (Sum.inl (Sum.inr ⟨c, p⟩) : ArcDiagram.SubstEnd
      (Fin Z.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0) (fun _ i => i.elim0)))
      (regroupEquiv_inr_inl u₀.crossing v.crossing u'.crossing a)
  · exact congrArg (fun c => (Sum.inr ⟨c, Sum.inl p⟩ : ArcDiagram.SubstEnd
      (Fin Z.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0) (fun _ i => i.elim0)))
      (regroupEquiv_inr_inl u₀.crossing v.crossing u'.crossing a)
  · exact y.1.elim0

/-- The marked points of the third part, seen through either grouping. -/
theorem assoc_substEnd_right (z) :
    (assoc v u₀ u').splitting.substEnd (Sum.inr (u'.splitting.substEnd (Sum.inr z))) =
      v.splitting.substEnd (Sum.inr z) := by
  rcases z with (x | ⟨a, p⟩) | ⟨a, p | y⟩
  · exact x.elim0
  · exact congrArg (fun c => (Sum.inl (Sum.inr ⟨c, p⟩) : ArcDiagram.SubstEnd
      (Fin Z.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0) (fun _ i => i.elim0)))
      (regroupEquiv_inr_inr u₀.crossing v.crossing u'.crossing a)
  · exact congrArg (fun c => (Sum.inr ⟨c, Sum.inl p⟩ : ArcDiagram.SubstEnd
      (Fin Z.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0) (fun _ i => i.elim0)))
      (regroupEquiv_inr_inr u₀.crossing v.crossing u'.crossing a)
  · exact y.1.elim0

variable (s : X.State) (t : Y.State) (r : W.State)

/-- Regrouping keeps the loops of the first part. -/
theorem assoc_loopEquiv_left (x : (X.smoothing s).Loop) :
    (⟨_, (assoc v u₀ u').loopEquiv s (u'.state t r) (Sum.inl x)⟩ :
        Σ w : Z.State, (Z.smoothing w).Loop) =
      ⟨_, v.loopEquiv (u₀.state s t) r (Sum.inl (u₀.loopEquiv s t (Sum.inl x)))⟩ := by
  rcases x with l | ⟨_, i⟩ | γ
  · exact sigma_arcLoop_ext (assoc_state v u₀ u' s t r) rfl
  · exact i.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine sigma_curve_ext (assoc_state v u₀ u' s t r) _ _
      ((assoc v u₀ u').splitting.substEnd (Sum.inl z))
      (((assoc v u₀ u').splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl z) (Sum.inl γ)).2 (.inl hz)) ?_
    rw [assoc_substEnd_left]
    exact (v.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl _) (Sum.inl _)).2
      (.inl ((u₀.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl z) (Sum.inl γ)).2 (.inl hz)))

/-- Regrouping keeps the loops of the second part. -/
theorem assoc_loopEquiv_middle (y : (Y.smoothing t).Loop) :
    (⟨_, (assoc v u₀ u').loopEquiv s (u'.state t r) (Sum.inr (u'.loopEquiv t r (Sum.inl y)))⟩ :
        Σ w : Z.State, (Z.smoothing w).Loop) =
      ⟨_, v.loopEquiv (u₀.state s t) r (Sum.inl (u₀.loopEquiv s t (Sum.inr y)))⟩ := by
  rcases y with l | ⟨_, i⟩ | γ
  · exact sigma_arcLoop_ext (assoc_state v u₀ u' s t r)
      (regroupEquiv_inr_inl u₀.loop v.loop u'.loop l)
  · exact i.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine sigma_curve_ext (assoc_state v u₀ u' s t r) _ _
      ((assoc v u₀ u').splitting.substEnd (Sum.inr (u'.splitting.substEnd (Sum.inl z))))
      (((assoc v u₀ u').splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr _) (Sum.inr _)).2
        (.inr ((u'.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl z) (Sum.inl γ)).2 (.inl hz)))) ?_
    rw [assoc_substEnd_middle]
    exact (v.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl _) (Sum.inl _)).2
      (.inl ((u₀.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr z) (Sum.inr γ)).2 (.inr hz)))

/-- Regrouping keeps the loops of the third part. -/
theorem assoc_loopEquiv_right (y : (W.smoothing r).Loop) :
    (⟨_, (assoc v u₀ u').loopEquiv s (u'.state t r) (Sum.inr (u'.loopEquiv t r (Sum.inr y)))⟩ :
        Σ w : Z.State, (Z.smoothing w).Loop) =
      ⟨_, v.loopEquiv (u₀.state s t) r (Sum.inr y)⟩ := by
  rcases y with l | ⟨_, i⟩ | γ
  · exact sigma_arcLoop_ext (assoc_state v u₀ u' s t r)
      (regroupEquiv_inr_inr u₀.loop v.loop u'.loop l)
  · exact i.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine sigma_curve_ext (assoc_state v u₀ u' s t r) _ _
      ((assoc v u₀ u').splitting.substEnd (Sum.inr (u'.splitting.substEnd (Sum.inr z))))
      (((assoc v u₀ u').splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr _) (Sum.inr _)).2
        (.inr ((u'.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr z) (Sum.inr γ)).2 (.inr hz)))) ?_
    rw [assoc_substEnd_right]
    exact (v.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr _) (Sum.inr _)).2 (.inr hz)

variable {s t r}

/-- **Regrouping keeps the loops.** -/
theorem assoc_loops (S : Finset (X.smoothing s).Loop) (T : Finset (Y.smoothing t).Loop)
    (R : Finset (W.smoothing r).Loop) :
    (⟨_, (assoc v u₀ u').loops S (u'.loops T R)⟩ : Σ w : Z.State, Finset (Z.smoothing w).Loop) =
      ⟨_, v.loops (u₀.loops S T) R⟩ := by
  refine sigma_loops_ext (assoc_state v u₀ u' s t r) fun x => ?_
  simp only [exists_mem_loops_iff, assoc_loopEquiv_left, assoc_loopEquiv_middle,
    assoc_loopEquiv_right, or_assoc]

end Assoc

/-- Three records have unions in both groupings. -/
theorem exists_assoc {U W : OrientedTangleDiagram []} (v : Union U W Z) (u₀ : Union X Y U) :
    ∃ (V : OrientedTangleDiagram []) (u' : Union Y W V) (v' : Union X V Z),
      v' = assoc v u₀ u' := by
  obtain ⟨V, ⟨u'⟩⟩ := exists_union Y W
  exact ⟨V, u', assoc v u₀ u', rfl⟩

/-! ### A part without crossings and closed curves -/

section Empty

variable (hn : X.numCrossings = 0) (hl : X.arcs.loops = 0)

include hn hl in
/-- A record without crossings and closed curves has only its outer region. -/
theorem eq_base_of_empty (a : Fin X.regions) : a = X.base none := by
  have := X.isRegions.2.2.2.1 (fun c => decide (c = X.base none))
    (fun x => by
      rcases x with q | ⟨c, p⟩
      · exact q.elim0
      · exact (hn ▸ c : Fin 0).elim0)
    (fun l => (hl ▸ l : Fin 0).elim0) a (X.base none)
  simpa using this

include hn hl in
/-- The regions of the union are those of the other part. -/
theorem bijective_regionRight_of_empty : Function.Bijective u.regionRight := by
  refine ⟨u.regionRight_injective, fun c => ?_⟩
  rcases u.region_surjective c with ⟨a, rfl⟩ | h
  · exact ⟨Y.base none, by rw [eq_base_of_empty hn hl a, u.regionRight_base, u.base_eq]⟩
  · exact h

/-- The crossings of the union are those of the other part. -/
def crossingOfEmpty : Fin Y.numCrossings ≃ Fin Z.numCrossings :=
  haveI : IsEmpty (Fin X.numCrossings) := by rw [hn]; infer_instance
  (Equiv.emptySum (Fin X.numCrossings) _).symm.trans u.crossing

theorem crossingOfEmpty_apply (c : Fin Y.numCrossings) :
    u.crossingOfEmpty hn c = u.crossing (Sum.inr c) := rfl

/-- The closed curves of the union are those of the other part. -/
def loopOfEmpty : Fin Y.arcs.loops ≃ Fin Z.arcs.loops :=
  haveI : IsEmpty (Fin X.arcs.loops) := by rw [hl]; infer_instance
  (Equiv.emptySum (Fin X.arcs.loops) _).symm.trans u.loop

theorem loopOfEmpty_apply (l : Fin Y.arcs.loops) :
    u.loopOfEmpty hl l = u.loop (Sum.inr l) := rfl

include hn hl in
/-- **A part without crossings and closed curves is invisible.** -/
theorem isRelabelling_of_empty :
    Y.IsRelabelling Z (u.crossingOfEmpty hn) (fun _ => 0) (u.loopOfEmpty hl) := by
  have e : ∀ x, TangleDiagram.relabel (u.crossingOfEmpty hn) (fun _ => 0) x =
      crossingPoint (u.crossing ∘ Sum.inr) x := by
    intro x
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    · simp [TangleDiagram.relabel, crossingPoint, crossingOfEmpty_apply]
  refine ⟨fun x => by rw [e, e, u.pair_right], fun c => ?_, fun x => by rw [e, u.start_right],
    Equiv.ofBijective _ (u.bijective_regionRight_of_empty hn hl),
    fun x => by rw [e, u.region_right]; rfl, u.regionRight_base.symm, fun l => ?_, fun l => ?_⟩
  · rw [crossingOfEmpty_apply, u.oddOver_right]
    simp
  · rw [loopOfEmpty_apply, u.sides_right]
    rfl
  · rw [loopOfEmpty_apply, u.left_right]
    rfl

include hn in
/-- A state of the union is a state of the other part. -/
theorem state_of_empty (s : X.State) (t : Y.State) (c : Fin Z.numCrossings) :
    u.state s t c = t ((u.crossingOfEmpty hn).symm c) := by
  obtain ⟨c, rfl⟩ := (u.crossingOfEmpty hn).surjective c
  rw [Equiv.symm_apply_apply, crossingOfEmpty_apply, state_right]

include hn in
/-- The loops of the union all come from the other part. -/
theorem isEmpty_loop_of_empty (hl : X.arcs.loops = 0) (s : X.State) :
    IsEmpty (X.smoothing s).Loop := by
  refine ⟨fun x => ?_⟩
  rcases x with l | ⟨_, i⟩ | ⟨q, hq⟩
  · exact (hl ▸ l : Fin 0).elim0
  · exact i.elim0
  · induction q using Quotient.inductionOn with
    | _ z =>
      rcases z with (x | ⟨c, p⟩) | ⟨c, p⟩
      · exact x.elim0
      · exact (hn ▸ c : Fin 0).elim0
      · exact (hn ▸ c : Fin 0).elim0

include hn in
/-- The sign is one when the crossings keep their order. -/
theorem stateSign_of_empty (hmono : StrictMono fun c => u.crossing (Sum.inr c)) (s : X.State)
    (t : Y.State) : u.stateSign s t = 1 := by
  have h : u.crossingOrder = Fin.instLinearOrder := by
    refine LinearOrder.ext fun a b => ?_
    obtain ⟨a, rfl⟩ := (u.crossingOfEmpty hn).surjective a
    obtain ⟨b, rfl⟩ := (u.crossingOfEmpty hn).surjective b
    simp only [crossingOfEmpty_apply]
    rw [hmono.le_iff_le]
    show finSumFinEquiv (u.crossing.symm (u.crossing (Sum.inr a))) ≤
      finSumFinEquiv (u.crossing.symm (u.crossing (Sum.inr b))) ↔ _
    simp only [Equiv.symm_apply_apply, finSumFinEquiv_apply_right]
    exact Nat.add_le_add_iff_left
  rw [stateSign, h, cubeInvSign_self]

end Empty

end Union

end OrientedTangleDiagram

end BarNatan
