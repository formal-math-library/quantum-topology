/-
Cables of diagrams drawn in layers.
-/
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridWord
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCrossings
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TowerArcs

/-!
# Cables of diagrams drawn in layers

A diagram on `r + r` points is drawn in layers when every hole sits at a height of its own and the
arcs run straight up and down the `r` columns between neighbouring holes of a column and the edges
of the square.  Its cable with `m` strands is then the tower of the single holes among straight
strands, column `b` becoming the band of the places `m * b, …, m * b + m - 1`.  For a given small
diagram the conditions are decided by evaluation.

## Main definitions and results

* `BarNatan.LayerPlan`: a drawing in layers.
* `BarNatan.LayerPlan.Fits`: a diagram for one layer of the cable.
* `BarNatan.LayerPlan.nonempty_iso_tower`: the cable is the tower of its layers.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

attribute [local instance] additive_mapMat

variable {ι : Type} {ks : ι → ℕ} {r L : ℕ}

/-- A drawing of a diagram in layers, the layer `0` on top: the hole of each layer and, for each
column, its points at the bottom and at the top of that hole. -/
structure LayerPlan (ι : Type) (ks : ι → ℕ) (r L : ℕ) where
  /-- The hole of a layer. -/
  hole : Fin L ≃ ι
  /-- The point of the hole below which a column goes on. -/
  bot : ∀ s, Fin r → Option (Fin (ks (hole s)))
  /-- The point of the hole at which a column arrives from above. -/
  top : ∀ s, Fin r → Option (Fin (ks (hole s)))

namespace LayerPlan

variable (π : LayerPlan ι ks r L)

/-- Where a column arrives when it goes down through the last `n` layers. -/
def below (b : Fin r) : ∀ n, n ≤ L → ArcEnd ι ks (r + r)
  | 0, _ => Sum.inl (boundaryEquiv r r (Sum.inl b))
  | n + 1, h => match π.top ⟨L - (n + 1), by omega⟩ b with
    | some v => Sum.inr ⟨π.hole ⟨L - (n + 1), by omega⟩, v⟩
    | none => below b n (Nat.le_of_succ_le h)

/-- The top end of a column. -/
abbrev topEnd (ι : Type) (ks : ι → ℕ) (b : Fin r) : ArcEnd ι ks (r + r) :=
  Sum.inl (boundaryEquiv r r (Sum.inr b))

/-- The diagram `G` has the arcs of the drawing. -/
structure Draws (G : ArcDiagram ι ks (r + r)) : Prop where
  /-- A column meets a hole at the bottom iff at the top. -/
  isSome_iff : ∀ s b, (π.bot s b).isSome = (π.top s b).isSome
  /-- The top end of a column. -/
  pair_top : ∀ b, G.pair (topEnd ι ks b) = π.below b L le_rfl
  /-- The points below holes. -/
  pair_bot : ∀ s b u, π.bot s b = some u →
    G.pair (Sum.inr ⟨π.hole s, u⟩) = π.below b (L - (s + 1)) (Nat.sub_le _ _)
  /-- These are all points. -/
  surj : ∀ x, ∃ b, (x = topEnd ι ks b ∨ x = π.below b L le_rfl) ∨
    ∃ s, (π.bot s b).isSome ∧ (some x = (π.bot s b).map (fun u => Sum.inr ⟨π.hole s, u⟩) ∨
      x = π.below b (L - (s + 1)) (Nat.sub_le _ _))

variable {m N p : ℕ}

/-- The place of the strand `t` of the band `b`. -/
def column (hN : N = m * r) : Fin r × Fin m ≃ Fin N :=
  finProdFinEquiv.trans (finCongr ((Nat.mul_comm r m).trans hN.symm))

/-- The place in numbers. -/
theorem val_column (hN : N = m * r) (b : Fin r) (t : Fin m) :
    (column hN (b, t) : ℕ) = t + m * b := rfl

/-- A diagram for one layer of the cable: the straight strands beside the hole and the band of
each column that meets it at the given points. -/
structure Fits {q : ℕ} (hN : N = m * r) (hp : p = q * m)
    (P : ArcDiagram (Fin 1) (fun _ => p) (N + N)) (bot top : Fin r → Option (Fin q)) : Prop where
  /-- The strands of the other columns are straight. -/
  straight : ∀ b t, top b = none →
    P.pair (Sum.inl (boundaryEquiv N N (Sum.inr (column hN (b, t))))) =
      Sum.inl (boundaryEquiv N N (Sum.inl (column hN (b, t))))
  /-- A band at the bottom of the hole. -/
  bottom : ∀ b t u, bot b = some u →
    P.pair (Sum.inl (boundaryEquiv N N (Sum.inl (column hN (b, t))))) =
      Sum.inr ⟨0, Fin.cast hp.symm (finProdFinEquiv (u, t))⟩
  /-- A band at the top of the hole. -/
  above : ∀ b t v, top b = some v →
    P.pair (Sum.inl (boundaryEquiv N N (Sum.inr (column hN (b, t))))) =
      Sum.inr ⟨0, Fin.cast hp.symm (finProdFinEquiv (v, t.rev))⟩
  /-- No closed arc. -/
  loops : P.loops = 0

section Cable

variable [Fintype ι] [LinearOrder ι] {ks' : ι → ℕ} (hks : ∀ i, ks' i = ks i * m)
  (hN : N = m * r) (hk : (r + r) * m = N + N)

/-- A point of the cable, as one of the composite. -/
def cablePt (z : ArcEnd ι ks (r + r) × Fin m) : ArcEnd ι ks' (N + N) :=
  Sum.map (Fin.cast hk) _root_.id (cableEnd m hks z)

omit [Fintype ι] [LinearOrder ι] in
/-- All points of the cable. -/
theorem cablePt_surjective : Function.Surjective (cablePt (r := r) hks hk) := by
  rintro (q | y)
  · obtain ⟨z, hz⟩ := (cableEnd m hks).surjective (Sum.inl (Fin.cast hk.symm q))
    exact ⟨z, by simp [cablePt, hz]⟩
  · obtain ⟨z, hz⟩ := (cableEnd m hks).surjective (Sum.inr y)
    exact ⟨z, by simp [cablePt, hz]⟩

omit [Fintype ι] [LinearOrder ι] in
/-- The cable along a pair. -/
theorem castOuter_cable_pair (G : ArcDiagram ι ks (r + r)) (x : ArcEnd ι ks (r + r)) (t : Fin m) :
    ((G.cable m hks).castOuter hk).pair (cablePt hks hk (x, t)) =
      cablePt hks hk (G.pair x, t.rev) := by
  rw [cablePt, castOuter_pair, cable_pair_cableEnd]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The top ends of a band. -/
theorem cablePt_topEnd (b : Fin r) (t : Fin m) :
    cablePt hks hk (topEnd ι ks b, t) =
      Sum.inl (boundaryEquiv N N (Sum.inr (column hN (b, t)))) := by
  refine congrArg Sum.inl (Fin.ext ?_)
  simp [boundaryEquiv, finProdFinEquiv, val_column, Fin.val_rev]
  obtain ⟨e, he⟩ : ∃ e, r = b + 1 + e := ⟨r - (b + 1), by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, m = t + 1 + f := ⟨m - (t + 1), by omega⟩
  rw [show r - ((b : ℕ) + 1) = e by omega]
  have h1 : m * (r + e) = m * r + m * e := Nat.mul_add _ _ _
  have h2 : m * r = m * b + m + m * e :=
    (congrArg (m * ·) he).trans (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one])
  have h3 : m * (e + r) = m * e + m * r := Nat.mul_add _ _ _
  omega

omit [Fintype ι] [LinearOrder ι] in
/-- The bottom ends of a band. -/
theorem cablePt_botEnd (b : Fin r) (t : Fin m) :
    cablePt (ι := ι) (ks := ks) hks hk (Sum.inl (boundaryEquiv r r (Sum.inl b)), t.rev) =
      Sum.inl (boundaryEquiv N N (Sum.inl (column hN (b, t)))) := by
  refine congrArg Sum.inl (Fin.ext ?_)
  simp [boundaryEquiv, finProdFinEquiv, val_column]

end Cable

variable [Fintype ι] [LinearOrder ι] {ks' : ι → ℕ} {ps : Fin L → ℕ}
  (hks : ∀ i, ks' i = ks i * m) (hN : N = m * r) (hk : (r + r) * m = N + N)
  (hps : ∀ s, ps s = ks (π.hole s) * m)
  (P : ∀ s, ArcDiagram (Fin 1) (fun _ => ps s) (N + N))

/-- The holes of the composite. -/
def slots : (Σ _ : Fin L, Fin 1) ≃ ι := (Equiv.sigmaUnique _ _).trans π.hole

include hks hps in
omit [Fintype ι] [LinearOrder ι] in
/-- Their sizes. -/
theorem slots_sizes (c : ι) : ps (π.slots.symm c).1 = ks' c := by
  rw [hps, hks]
  exact congrArg (ks · * m) (π.hole.apply_symm_apply c)

/-- A point of the composite, as one of the cable. -/
abbrev join (y : ArcEnd (Σ _ : Fin L, Fin 1) (fun x => ps x.1) (N + N)) : ArcEnd ι ks' (N + N) :=
  joinEnd (ls := fun s (_ : Fin 1) => ps s) π.slots (π.slots_sizes hks hps) y

omit [Fintype ι] [LinearOrder ι] in
/-- A hole point of the composite. -/
theorem cablePt_hole (s : Fin L) (u : Fin (ks (π.hole s))) (t : Fin m) :
    cablePt hks hk (Sum.inr ⟨π.hole s, u⟩, t) =
      π.join hks hps (Sum.inr ⟨⟨s, 0⟩, Fin.cast (hps s).symm (finProdFinEquiv (u, t))⟩) := by
  refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  rfl

/-- The point at which a column enters the last `n` layers. -/
def entry (c : Fin N) : ∀ n, n ≤ L →
    SubstEnd (Fin L) (fun _ => N + N) (N + N) (fun _ => Fin 1) (fun s _ => ps s)
  | 0, _ => substIncl (Sum.inl (boundaryEquiv N N (Sum.inl c)))
  | n + 1, h => Sum.inr ⟨⟨L - (n + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos n) h⟩,
      Sum.inl (boundaryEquiv N N (Sum.inr c))⟩

omit [Fintype ι] [LinearOrder ι] in
/-- Below a layer a column enters the remaining ones. -/
theorem substRel_entry (s : Fin L) (c : Fin N) :
    SubstRel (towerArcs L N) P (Sum.inr ⟨s, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩)
      (entry (ps := ps) c (L - (s + 1)) (Nat.sub_le _ _)) := by
  suffices key : ∀ n (h : n ≤ L), L - (s + 1) = n → SubstRel (towerArcs L N) P
      (Sum.inr ⟨s, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩) (entry (ps := ps) c n h) from
    key _ _ rfl
  intro n h hn
  have hs := s.isLt
  cases n with
  | zero => exact substRel_rim_out (towerArcs_pair_bot (by omega) c)
  | succ n =>
    exact substRel_rim_rim (towerArcs_pair_between (s := s) (t := ⟨L - (n + 1), by omega⟩)
      (show L - (n + 1) = s + 1 by omega) c)

variable (hfit : ∀ s, Fits hN (hps s) (P s) (π.bot s) (π.top s))

include hfit in
omit [Fintype ι] [LinearOrder ι] in
/-- A column going down reaches its target. -/
theorem exists_below (b : Fin r) (t : Fin m) : ∀ n (h : n ≤ L),
    ∃ y, SubstRel (towerArcs L N) P (entry (column hN (b, t)) n h) (substIncl y) ∧
      π.join hks hps y = cablePt hks hk (π.below b n h, t.rev)
  | 0, _ => ⟨Sum.inl (boundaryEquiv N N (Sum.inl (column hN (b, t)))),
      (curveSetoid (substArc_involutive (towerArcs L N) P) substSeam_involutive).refl' _,
      (cablePt_botEnd hks hN hk b t).symm⟩
  | n + 1, h => by
    unfold below
    cases hv : π.top ⟨L - (n + 1), by omega⟩ b with
    | some v =>
      exact ⟨Sum.inr ⟨⟨⟨L - (n + 1), by omega⟩, 0⟩, Fin.cast (hps _).symm
          (finProdFinEquiv (v, t.rev))⟩,
        substRel_arc (E := P) _ ((hfit _).above b t v hv),
        (π.cablePt_hole hks hk hps _ v t.rev).symm⟩
    | none =>
      obtain ⟨y, hy, hj⟩ := exists_below b t n (Nat.le_of_succ_le h)
      have hn : L - (L - (n + 1) + 1) = n := by omega
      refine ⟨y, ((substRel_arc (E := P) _ ((hfit _).straight b t hv)).trans
        (substRel_entry P _ _)).trans ?_, hj⟩
      simp only [hn]
      exact hy

include hfit in
omit [Fintype ι] [LinearOrder ι] in
/-- The arc at the top end of a band. -/
theorem exists_top (hL : 0 < L) (b : Fin r) (t : Fin m) :
    ∃ y z, SubstRel (towerArcs L N) P (substIncl y) (substIncl z) ∧
      π.join hks hps y = cablePt hks hk (topEnd ι ks b, t) ∧
      π.join hks hps z = cablePt hks hk (π.below b L le_rfl, t.rev) := by
  obtain ⟨z, hz, hj⟩ := π.exists_below hks hN hk hps P hfit b t L le_rfl
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  refine ⟨Sum.inl (boundaryEquiv N N (Sum.inr (column hN (b, t)))), z,
    (substRel_rim_out (towerArcs_pair_top (s := ⟨L + 1 - (L + 1), by omega⟩)
      (show L + 1 - (L + 1) = 0 by omega) _)).symm.trans hz, (cablePt_topEnd hks hN hk b t).symm,
        hj⟩

include hfit in
omit [Fintype ι] [LinearOrder ι] in
/-- The arc below a hole. -/
theorem exists_bot (s : Fin L) (b : Fin r) (u : Fin (ks (π.hole s))) (hu : π.bot s b = some u)
    (t : Fin m) :
    ∃ y z, SubstRel (towerArcs L N) P (substIncl y) (substIncl z) ∧
      π.join hks hps y = cablePt hks hk (Sum.inr ⟨π.hole s, u⟩, t) ∧
      π.join hks hps z = cablePt hks hk (π.below b (L - (s + 1)) (Nat.sub_le _ _), t.rev) := by
  obtain ⟨z, hz, hj⟩ := π.exists_below hks hN hk hps P hfit b t (L - (s + 1)) (Nat.sub_le _ _)
  refine ⟨_, z, ?_, (π.cablePt_hole hks hk hps s u t).symm, hj⟩
  exact (substRel_arc (E := P) s ((hfit s).bottom b t u hu)).symm.trans
    ((substRel_entry P s _).trans hz)

variable {G : ArcDiagram ι ks (r + r)} (hG : π.Draws G) (hloops : G.loops = 0)

include hfit hG in
omit [Fintype ι] [LinearOrder ι] in
/-- The cable has the arcs of the tower of the layers. -/
theorem pair_join (hL : 0 < L) : ∀ y, ((G.cable m hks).castOuter hk).pair (π.join hks hps y) =
    π.join hks hps (((towerArcs L N).subst P).pair y) := by
  refine joinEnd_pair_of_rel (D := towerArcs L N) (E := P) fun x => ?_
  obtain ⟨⟨g, t⟩, hg⟩ := cablePt_surjective hks hk (π.join hks hps x)
  have inj := joinEnd_injective (k := N + N) (ls := fun s (_ : Fin 1) => ps s) π.slots
    (π.slots_sizes hks hps)
  have arc : ∀ {g g' t y z}, G.pair g = g' → π.join hks hps y = cablePt hks hk (g, t) →
      π.join hks hps z = cablePt hks hk (g', t.rev) →
      ((G.cable m hks).castOuter hk).pair (π.join hks hps y) = π.join hks hps z := by
    intro g g' t y z h hy hz
    rw [hy, hz, castOuter_cable_pair, h]
  obtain ⟨b, (rfl | rfl) | ⟨s, hs, h⟩⟩ := hG.surj g
  · obtain ⟨y, z, hr, hy, hz⟩ := π.exists_top hks hN hk hps P hfit hL b t
    refine ⟨y, z, Or.inl (inj (hg.symm.trans hy.symm)), hr, ?_⟩
    exact arc (hG.pair_top b) hy hz
  · obtain ⟨y, z, hr, hy, hz⟩ := π.exists_top hks hN hk hps P hfit hL b t.rev
    refine ⟨y, z, Or.inr (inj ?_), hr, ?_⟩
    · exact hg.symm.trans ((congrArg (fun q => cablePt hks hk (_, q)) (Fin.rev_rev t).symm).trans
      hz.symm)
    · exact arc (hG.pair_top b) hy hz
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
    rw [hu, Option.map_some, Option.some_inj] at h
    rcases h with rfl | rfl
    · obtain ⟨y, z, hr, hy, hz⟩ := π.exists_bot hks hN hk hps P hfit s b u hu t
      refine ⟨y, z, Or.inl (inj (hg.symm.trans hy.symm)), hr, ?_⟩
      exact arc (hG.pair_bot s b u hu) hy hz
    · obtain ⟨y, z, hr, hy, hz⟩ := π.exists_bot hks hN hk hps P hfit s b u hu t.rev
      refine ⟨y, z, Or.inr (inj ?_), hr, ?_⟩
      · exact hg.symm.trans ((congrArg (fun q => cablePt hks hk (_, q)) (Fin.rev_rev t).symm).trans
        hz.symm)
      · exact arc (hG.pair_bot s b u hu) hy hz

include hfit hloops in
omit [Fintype ι] [LinearOrder ι] in
/-- The tower of the layers closes no curve. -/
theorem loops_eq : ((G.cable m hks).castOuter hk).loops = ((towerArcs L N).subst P).loops := by
  rw [castOuter_loops, show (G.cable m hks).loops = m * G.loops from rfl, hloops, Nat.mul_zero,
    subst_loops_of_rel]
  · exact ((zero_add _).trans (Finset.sum_eq_zero fun s _ => (hfit s).loops)).symm
  · intro s x
    obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective x
    · obtain ⟨⟨b, t⟩, rfl⟩ := (column (m := m) hN).surjective c
      obtain ⟨y, hy, -⟩ := π.exists_below hks hN hk hps P hfit b t _ (Nat.sub_le L (s + 1))
      exact ⟨y, (substRel_entry P s _).trans hy⟩
    · obtain ⟨⟨b, t⟩, rfl⟩ := (column (m := m) hN).surjective c
      obtain ⟨y, hy, -⟩ := π.exists_below hks hN hk hps P hfit b t (L - s) (Nat.sub_le L s)
      refine ⟨y, ?_⟩
      suffices key : ∀ n (h : n ≤ L), n = L - s →
          SubstRel (towerArcs L N) P (entry (ps := ps) (column hN (b, t)) n h) (substIncl y) →
          SubstRel (towerArcs L N) P
            (Sum.inr ⟨s, Sum.inl (boundaryEquiv N N (Sum.inr (column hN (b, t))))⟩)
              (substIncl y) from
        key _ _ rfl hy
      intro n h hn hy'
      cases n with
      | zero => omega
      | succ n =>
        obtain rfl : (⟨L - (n + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos n) h⟩ : Fin L) = s :=
          Fin.ext (show L - (n + 1) = (s : ℕ) by omega)
        exact hy'

variable {R : Type} [CommRing R] (hP : ∀ s, (P s).IsDrawable)
  (hD : ((G.cable m hks).castOuter hk).IsDrawable)
  (K : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (ks' c))) ℤ) (hK : ∀ c, boundedAbove (K c))
  (K' : ∀ s, CochainComplex (Mat_ (ShiftedDotted R (ps s))) ℤ) (hK' : ∀ s, boundedAbove (K' s))
  (hKK' : ∀ s, HEq (K' s) (K (π.hole s)))

include hfit hG hloops hKK' in
/-- **The cable of a drawing in layers** is the tower of the layers. -/
theorem nonempty_iso_tower (hL : 0 < L) (hT : (towerArcs L N).IsDrawable) :
    Nonempty (boundedAboveOperation (((G.cable m hks).castOuter hk).shiftedDotOp hD)
        (isSlotAdditive_shiftedDotOp R _ hD) (Or.inl rfl) K hK ≅
      boundedAboveOperation ((towerArcs L N).shiftedDotOp hT)
        (isSlotAdditive_shiftedDotOp R _ hT) (Or.inl rfl)
        (fun s => ((oneHoleOp (R := R) (P s) (hP s)).mapMat_.mapHomologicalComplex _).obj (K' s))
        fun s => boundedAbove_mapMat _ (hK' s)) := by
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_compose (R := R) (sh := ComplexShape.up ℤ)
    (ls := fun s (_ : Fin 1) => ps s) (towerArcs L N) hT P hP π.slots (π.slots_sizes hks hps)
    ((G.cable m hks).castOuter hk) hD (π.pair_join hks hN hk hps P hfit hG hL)
    (π.loops_eq hks hN hk hps P hfit hloops) (Or.inl rfl) (fun s _ => K' s) (fun s _ => hK' s)
    K hK fun c => by
      have h := hKK' (π.slots.symm c).1
      rwa [show π.hole (π.slots.symm c).1 = c from π.hole.apply_symm_apply c] at h
  refine ⟨e ≪≫ boundedAboveMapIso _ _ _ _ fun s => ?_⟩
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R (ps s))) ⋙
      (P s).shiftedDotOp (hP s)).Additive := oneHoleOp_additive (R := R) _ (hP s)
  exact (nonempty_boundedAboveOperation_unique (isSlotAdditive_shiftedDotOp R _ (hP s))
    (Or.inl rfl) (K' s) (hK' s)).some

end LayerPlan

end BarNatan
