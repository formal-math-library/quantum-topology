/-
In an oriented manifold blocks are oriented coherently once some discs are turned over.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Orient.SideCoordinates
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Coherent orientations of blocks

The inside of a block is a space of coordinates of the manifold, so it is positive or negative.
Two blocks glued along a pair of arcs fill coordinates across the rectangle, and reading their
two halves in the insides shows that turning over the discs of the negative blocks makes every
pair coherent.

## Main results

* `SkeinStructure.Guts.PreBlocks.exists_signs`: the signs of the blocks.
* `SkeinStructure.Guts.PreBlocks.exists_blocks`: blocks oriented coherently.
-/

open Set Topology Metric Filter KneserMilnor DoubleModels
open scoped unitInterval Real ComplexConjugate

noncomputable section

universe u

namespace SkeinStructure.Guts

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The collar reads the depth by its size alone. -/
theorem sidePoint_congr (a c : ℝ) {v w : E3} (h0 : |v 0| = |w 0|) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) : sidePoint a c v = sidePoint a c w := by
  simp [sidePoint, radial, h0, h1, h2]

/-- The angle of a point of a collar is on the arc. -/
theorem rimArc_lineHeight (a b y : ℝ) :
    rimArc a b (lineHeight y) = anglePoint ((a + b) / 2 + (b - a) * squash y) :=
  congrArg anglePoint (by simp only [lineHeight]; ring)

/-- The collar of an arc of less than a turn, up to the sign of the depth, is injective. -/
theorem sidePoint_inj {a b : ℝ} (hab : a ≠ b) (hlt : |b - a| < 2 * π) {v w : E3}
    (h : sidePoint ((a + b) / 2) (b - a) v = sidePoint ((a + b) / 2) (b - a) w) :
    |v 0| = |w 0| ∧ v 1 = w 1 ∧ v 2 = w 2 := by
  obtain ⟨h0, h1⟩ := radial_inj (congrArg Prod.fst h)
  rw [← rimArc_lineHeight, ← rimArc_lineHeight] at h1
  exact ⟨h0, lineHeight_injective (rimArc_injective hab hlt h1),
    lineHeight_injective (congrArg Prod.snd h)⟩

/-- The height turned, as a map of space. -/
def turnSpace (f : Bool) (v : E3) : E3 :=
  bif f then flipCoord 2 v else v

theorem turnSpace_apply_of_ne_two (f : Bool) (v : E3) {i : Fin 3} (hi : i ≠ 2) :
    turnSpace f v i = v i := by
  cases f <;> simp [turnSpace, flipCoord, hi]

theorem turnSpace_two (f : Bool) (v : E3) : turnSpace f v 2 = bif f then -v 2 else v 2 := by
  cases f <;> simp [turnSpace, flipCoord]

theorem continuous_turnSpace (f : Bool) : Continuous (turnSpace f) := by
  cases f
  · exact continuous_id
  · unfold turnSpace flipCoord
    simp only [cond_true]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    split_ifs <;> fun_prop

theorem carries_turnSpace (f : Bool) (x : Space3.{u}) :
    Carries stdClass (signed (!f) stdClass) (liftMap (turnSpace f)) x := by
  cases f
  · exact Carries.self stdClass x
  · exact carries_flipCoord 2 x

/-- Two signs of one map at an interior point agree. -/
theorem signed_unique {M : Type u} [TopologicalSpace M] [T2Space M]
    {hM : TopManifold.IsTopologicalManifold 3 M} {o : TopManifold.Orientation 3 M}
    {f : Space3.{u} → M} {x : Space3.{u}}
    (hx : f x ∈ TopManifold.manifoldInterior 3 M) {a b : Bool}
    (ha : Carries stdClass (signed a (localClass o)) f x)
    (hb : Carries stdClass (signed b (localClass o)) f x) : a = b := by
  have h := ha.unique hb
  have hne := (isFamilyOn_localClass o hM).ne_neg hx
  cases a <;> cases b <;> first
    | rfl
    | exact absurd h hne
    | exact absurd h.symm hne

/-- The disc, turned over or not. -/
def turnDisc (c : Bool) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  bif c then
    { toFun z := ⟨conj (z : ℂ), mem_closedBall_zero_iff.2
        ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
      invFun z := ⟨conj (z : ℂ), mem_closedBall_zero_iff.2
        ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
      left_inv := fun _ => Subtype.ext (Complex.conj_conj _)
      right_inv := fun _ => Subtype.ext (Complex.conj_conj _)
      continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _ }
  else Homeomorph.refl _

@[simp] theorem turnDisc_turnDisc (c : Bool) (z : closedBall (0 : ℂ) 1) :
    turnDisc c (turnDisc c z) = z := by
  cases c
  · rfl
  · exact Subtype.ext (Complex.conj_conj _)

@[simp] theorem norm_turnDisc (c : Bool) (z : closedBall (0 : ℂ) 1) :
    ‖(turnDisc c z : ℂ)‖ = ‖(z : ℂ)‖ := by
  cases c
  · rfl
  · exact Complex.norm_conj _

/-- An angle, turned over or not. -/
def turnAngle (c : Bool) (θ : ℝ) : ℝ :=
  bif c then -θ else θ

theorem turnDisc_rimArc (c : Bool) (a b : ℝ) (t : I) :
    turnDisc c (rimArc a b t) = rimArc (turnAngle c a) (turnAngle c b) t := by
  cases c
  · rfl
  · refine Subtype.ext ?_
    change conj ((Circle.exp (a + t * (b - a)) : ℂ)) = (Circle.exp (-a + t * (-b - -a)) : ℂ)
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    ring_nf

namespace PreBlocks

variable {X : Type u} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (A : PreBlocks P W b k)

/-- A point off the rim has no other preimage. -/
theorem eq_of_norm_lt {r r' : Fin b} {p p' : closedBall (0 : ℂ) 1 × I}
    (h : A.block r p = A.block r' p') (hp : ‖(p.1 : ℂ)‖ < 1) : r = r' ∧ p = p' := by
  rcases A.eq_of_block_eq r r' p p' h with h' | ⟨j, t, -, h1, -⟩
  · exact h'
  · rw [h1, rimArc, norm_anglePoint] at hp
    exact absurd hp (lt_irrefl 1)

/-- The two arcs of a pair do not meet on one block. -/
theorem rimArc_ne {j : Fin k × Bool} (ho : A.owner j = A.owner (otherArc j)) (t t' : I) :
    rimArc (A.first j) (A.last j) t ≠
      rimArc (A.first (otherArc j)) (A.last (otherArc j)) t' :=
  (A.disjoint_arcs (otherArc_ne j).symm ho).ne_of_mem (mem_range_self t) (mem_range_self t')

/-- A rectangle is embedded. -/
theorem rimArc_block_inj {j : Fin k × Bool} {t t' s s' : I}
    (h : A.block (A.owner j) (rimArc (A.first j) (A.last j) t, s) =
      A.block (A.owner j) (rimArc (A.first j) (A.last j) t', s')) : t = t' ∧ s = s' := by
  rcases A.eq_of_block_eq _ _ _ _ h with ⟨-, h'⟩ | ⟨i, u, hi, hu, hi', hu', -⟩
  · exact ⟨rimArc_injective (A.first_ne_last j) (A.abs_sub_lt j) (congrArg Prod.fst h'),
      congrArg Prod.snd h'⟩
  · obtain rfl : j = i := by
      by_contra hne
      exact (A.disjoint_arcs hne hi).ne_of_mem (mem_range_self t) (mem_range_self u) hu
    exact absurd hu' (A.rimArc_ne hi' t' u)

/-- The collar of an arc in its block, on all of space. -/
def side (j : Fin k × Bool) (v : E3) : closedBall (0 : ℂ) 1 × I :=
  sidePoint ((A.first j + A.last j) / 2) (A.last j - A.first j) v

/-- The coordinates across the rectangle of a pair. -/
def across (e : Fin k) (v : E3) : X :=
  if 0 ≤ v 0 then A.block (A.owner (e, false)) (A.side (e, false) v)
  else A.block (A.owner (e, true)) (A.side (e, true) (turnSpace (A.flip e) v))

theorem continuous_across (e : Fin k) : Continuous (A.across e) := by
  refine Continuous.if_le ((A.block _).continuous.comp (continuous_sidePoint _ _))
    ((A.block _).continuous.comp ((continuous_sidePoint _ _).comp (continuous_turnSpace _)))
    continuous_const (by fun_prop) fun v hv => ?_
  simp only [side, sidePoint_of_eq_zero hv.symm]
  rw [sidePoint_of_eq_zero (v := turnSpace _ v)
      ((turnSpace_apply_of_ne_two _ v (by decide)).trans hv.symm),
    turnSpace_apply_of_ne_two _ v (by decide), turnSpace_two, ← turnHeight_lineHeight]
  exact A.glue (e, false) _ _

theorem norm_side_lt {j : Fin k × Bool} {v : E3} (hv : v 0 ≠ 0) :
    ‖((A.side j v).1 : ℂ)‖ < 1 :=
  norm_radial_lt hv _

/-- The two halves of the coordinates across a rectangle do not meet. -/
theorem side_ne {e : Fin k} {v w : E3} (hw : w 0 ≠ 0) :
    A.block (A.owner (e, false)) (A.side (e, false) v) ≠
      A.block (A.owner (e, true)) (A.side (e, true) w) := by
  intro h
  obtain ⟨ho, hp⟩ := A.eq_of_norm_lt h.symm (A.norm_side_lt hw)
  obtain ⟨-, h1⟩ := radial_inj (congrArg Prod.fst hp)
  rw [← rimArc_lineHeight, ← rimArc_lineHeight] at h1
  exact A.rimArc_ne (j := (e, true)) ho _ _ h1

theorem across_injective (e : Fin k) : Function.Injective (A.across e) := by
  intro v w h
  have key : ∀ (j : Fin k × Bool) (v w : E3), A.block (A.owner j) (A.side j v) =
      A.block (A.owner j) (A.side j w) → |v 0| = |w 0| ∧ v 1 = w 1 ∧ v 2 = w 2 := by
    intro j v w h
    by_cases hv : v 0 = 0
    · by_cases hw : w 0 = 0
      · simp only [side, sidePoint_of_eq_zero hv, sidePoint_of_eq_zero hw] at h
        obtain ⟨h1, h2⟩ := A.rimArc_block_inj h
        exact ⟨by rw [hv, hw], lineHeight_injective h1, lineHeight_injective h2⟩
      · exact sidePoint_inj (A.first_ne_last j) (A.abs_sub_lt j)
          (A.eq_of_norm_lt h.symm (A.norm_side_lt hw)).2.symm
    · exact sidePoint_inj (A.first_ne_last j) (A.abs_sub_lt j)
        (A.eq_of_norm_lt h (A.norm_side_lt hv)).2
  simp only [across] at h
  split_ifs at h with hv hw hw
  · obtain ⟨h0, h1, h2⟩ := key _ _ _ h
    rw [abs_of_nonneg hv, abs_of_nonneg hw] at h0
    ext i
    fin_cases i <;> assumption
  · exact absurd h (A.side_ne (by
      rw [turnSpace_apply_of_ne_two _ w (by decide)]; exact (not_le.1 hw).ne))
  · exact absurd h.symm (A.side_ne (by
      rw [turnSpace_apply_of_ne_two _ v (by decide)]; exact (not_le.1 hv).ne))
  · obtain ⟨h0, h1, h2⟩ := key _ _ _ h
    simp only [turnSpace_two, turnSpace_apply_of_ne_two _ _ (show (0 : Fin 3) ≠ 2 by decide),
      turnSpace_apply_of_ne_two _ _ (show (1 : Fin 3) ≠ 2 by decide)] at h0 h1 h2
    rw [abs_of_neg (not_le.1 hv), abs_of_neg (not_le.1 hw)] at h0
    ext i
    fin_cases i
    · exact neg_injective h0
    · exact h1
    · revert h2
      cases A.flip e
      · exact id
      · exact fun h2 => neg_injective h2

variable (hX : TopManifold.IsTopologicalManifold 3 X) (o : TopManifold.Orientation 3 X)

include hX o in
/-- **The signs of the blocks.** -/
theorem exists_signs : ∃ ε : Fin b → Bool, ∀ e : Fin k,
    ((decide (A.first (e, false) < A.last (e, false)) == ε (A.owner (e, false))) =
      ((decide (A.first (e, true) < A.last (e, true)) == ε (A.owner (e, true))) == A.flip e)) := by
  have := hX.t2Space
  have hemb : ∀ {κ : E3 → X}, Continuous κ → Function.Injective κ → IsOpenEmbedding κ :=
    fun hc hi => .of_continuous_injective_isOpenMap hc hi fun V hV =>
      (TopManifold.isOpen_image_and_exists_chart_of_injOn hX hV hc.continuousOn hi.injOn).1
  have hsign : ∀ {κ : E3 → X}, IsOpenEmbedding κ → ∃ s, ∀ x : Space3.{u},
      Carries stdClass (signed s (localClass o)) (κ ∘ ULift.down) x := by
    intro κ hκ
    rcases isPositive_or_isNegative hX hκ (o := o) with h | h
    · exact ⟨true, h⟩
    · refine ⟨false, fun x => ?_⟩
      have := (h x).neg
      rwa [neg_neg] at this
  have hin : ∀ r, IsOpenEmbedding fun v => A.block r (spacePoint v) := fun r =>
    hemb ((A.block r).continuous.comp continuous_spacePoint) fun v w h =>
      spacePoint_injective (A.eq_of_norm_lt h (norm_shrink_lt _)).2
  choose ε hε using fun r => hsign (hin r)
  obtain ⟨s₀, hs₀⟩ := exists_carries_sideMap.{u}
  refine ⟨ε, fun e => ?_⟩
  have hφ := hemb (A.continuous_across e) (A.across_injective e)
  obtain ⟨p, hp⟩ := hsign hφ
  let x : Space3.{u} := ⟨planeLine 1 0⟩
  have hx : 0 < x.down 0 := by simp [x, planeLine]
  have hnhds : ∀ᶠ v : Space3.{u} in 𝓝 x, 0 < v.down 0 :=
    (isOpen_halfSpace.preimage continuous_uliftDown).mem_nhds hx
  have hint : ∀ {κ : E3 → X}, IsOpenEmbedding κ → ∀ v,
      κ v ∈ TopManifold.manifoldInterior 3 X := fun hκ => mem_manifoldInterior_of_chart hκ
  have hside : ∀ j (y : Space3.{u}), 0 < y.down 0 →
      Carries stdClass
        (signed ((s₀ == decide (A.first j < A.last j)) == ε (A.owner j)) (localClass o))
        (fun v => A.block (A.owner j) (A.side j v.down)) y := by
    intro j y hy
    have h1 := hs₀ ((A.first j + A.last j) / 2) (A.last j - A.first j)
      (sub_ne_zero.2 (A.first_ne_last j).symm) (A.abs_sub_lt j) y hy
    simp only [sub_pos] at h1
    refine (carries_signed_comp h1 (hε (A.owner j) _)).congr ?_
    filter_upwards [(isOpen_halfSpace.preimage continuous_uliftDown).mem_nhds hy] with v hv
    exact congrArg (A.block _) (sidePoint_eq_spacePoint _ _ hv).symm
  have h0 : p = ((s₀ == decide (A.first (e, false) < A.last (e, false))) ==
      ε (A.owner (e, false))) :=
    signed_unique (hM := hX) (hint hφ x.down) (hp x) <| (hside (e, false) x hx).congr <| by
      filter_upwards [hnhds] with v hv
      simp [across, le_of_lt hv]
  have h1 : (false == p) = ((!A.flip e) == ((s₀ == decide (A.first (e, true) < A.last (e, true))) ==
      ε (A.owner (e, true)))) := by
    have hr : Carries stdClass (signed false stdClass) (liftMap.{u} (reflect 3)) x :=
      carries_reflect x
    have hl := carries_signed_comp hr (hp (liftMap (reflect 3) x))
    have hr' := carries_signed_comp (carries_turnSpace (A.flip e) x)
      (hside (e, true) (liftMap (turnSpace (A.flip e)) x)
        (by rw [show (liftMap (turnSpace (A.flip e)) x).down = turnSpace (A.flip e) x.down from rfl,
          turnSpace_apply_of_ne_two _ _ (by decide)]; exact hx))
    refine signed_unique (hM := hX) (hint hφ _) hl (hr'.congr ?_)
    filter_upwards [hnhds] with v hv
    have hneg : ¬ 0 ≤ reflect 3 v.down 0 := by rw [reflect_apply_zero]; linarith
    simp only [Function.comp_apply, liftMap, across, if_neg hneg, side]
    refine congrArg (A.block _) (sidePoint_congr _ _ ?_ ?_ ?_)
    · rw [turnSpace_apply_of_ne_two _ _ (by decide), turnSpace_apply_of_ne_two _ _ (by decide),
        reflect_apply_zero, abs_neg]
    · rw [turnSpace_apply_of_ne_two _ _ (by decide), turnSpace_apply_of_ne_two _ _ (by decide),
        reflect_apply_of_ne _ _ (by decide)]
    · rw [turnSpace_two, turnSpace_two, reflect_apply_of_ne _ _ (by decide)]
  have final : ∀ s₀ p d d' a a' f : Bool, p = ((s₀ == d) == a) →
      (false == p) = ((!f) == ((s₀ == d') == a')) → (d == a) = ((d' == a') == f) := by decide
  exact final s₀ p _ _ _ _ _ h0 h1

/-- The blocks with some discs turned over. -/
def turn (c : Fin b → Bool) : PreBlocks P W b k where
  block r := (A.block r).comp
    ⟨Prod.map (turnDisc (c r)) id, (turnDisc (c r)).continuous.prodMap continuous_id⟩
  owner := A.owner
  first j := turnAngle (c (A.owner j)) (A.first j)
  last j := turnAngle (c (A.owner j)) (A.last j)
  flip := A.flip
  first_ne_last j := by
    cases c (A.owner j) <;> simpa [turnAngle] using A.first_ne_last j
  abs_sub_lt j := by
    have h := A.abs_sub_lt j
    cases c (A.owner j)
    · exact h
    · simpa [turnAngle, neg_add_eq_sub, abs_sub_comm] using h
  disjoint_arcs j j' hne ho := by
    have h := (disjoint_image_iff (turnDisc (c (A.owner j))).injective).2 (A.disjoint_arcs hne ho)
    rw [← range_comp, ← range_comp] at h
    simpa only [Function.comp_def, turnDisc_rimArc, ho] using h
  glue j t s := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Prod.map_apply, id_eq,
      ← turnDisc_rimArc, turnDisc_turnDisc]
    exact A.glue j t s
  eq_of_block_eq r r' p p' h := by
    rcases A.eq_of_block_eq r r' _ _ h with ⟨rfl, h'⟩ | ⟨j, t, hr, h1, hr', h2, h3⟩
    · exact Or.inl ⟨rfl, ((turnDisc (c r)).injective.prodMap Function.injective_id) h'⟩
    · refine Or.inr ⟨j, t, hr, ?_, hr', ?_, h3⟩
      · rw [← turnDisc_rimArc, ← h1, ← hr]
        exact (turnDisc_turnDisc _ _).symm
      · rw [← turnDisc_rimArc, ← h2, ← hr']
        exact (turnDisc_turnDisc _ _).symm
  iUnion_range := by
    refine Eq.trans (iUnion_congr fun r => ?_) A.iUnion_range
    exact (((turnDisc (c r)).surjective.prodMap Function.surjective_id).range_comp (A.block r) :)
  mem_iff r p := A.mem_iff r _
  marked r := turnDisc (c r) ⁻¹' A.marked r
  marked_subset r z hz := by
    obtain ⟨h1, h2⟩ := A.marked_subset r hz
    refine ⟨by rwa [norm_turnDisc] at h1, fun j hj t ht => h2 j hj t ?_⟩
    rw [← ht, ← turnDisc_rimArc, hj, turnDisc_turnDisc]
  isClosed_marked r := (A.isClosed_marked r).preimage (turnDisc (c r)).continuous
  mem_interior r z s h := by
    refine A.mem_interior r (turnDisc (c r) z) s (h.imp (by simp) ?_)
    rintro ⟨j, t, hj, h0, h1, rfl⟩
    exact ⟨j, t, hj, h0, h1, by rw [← turnDisc_rimArc, hj, turnDisc_turnDisc]⟩
  marked_mem r z hz s := A.marked_mem r _ hz s
  notMem_interior r z hz harc hm s := by
    refine A.notMem_interior r (turnDisc (c r) z) (by simpa using hz) (fun j hj t ht => ?_) hm s
    refine harc j hj t ?_
    rw [← turnDisc_rimArc, ht, hj, turnDisc_turnDisc]

include hX o in
/-- **In an oriented manifold blocks are oriented coherently once some discs are turned over.** -/
theorem exists_blocks :
    ∃ (B : Blocks P W b k) (c : Fin b → Bool),
      (∀ r z s, B.block r (z, s) = A.block r (turnDisc (c r) z, s)) ∧
      B.owner = A.owner ∧ B.flip = A.flip ∧
      (∀ r, B.marked r = turnDisc (c r) ⁻¹' A.marked r) ∧
      ∀ j t, turnDisc (c (A.owner j)) (B.arc j t) = rimArc (A.first j) (A.last j) t := by
  obtain ⟨ε, hε⟩ := A.exists_signs hX o
  refine ⟨⟨A.turn fun r => !ε r, fun e => ?_⟩, fun r => !ε r, fun r z s => rfl, rfl, rfl,
    fun r => rfl, fun j t => ?_⟩
  · have key : ∀ j, turnAngle (!ε (A.owner j)) (A.first j) < turnAngle (!ε (A.owner j)) (A.last j)
        ↔ (decide (A.first j < A.last j) == ε (A.owner j)) = true := by
      intro j
      cases ε (A.owner j)
      · simp [turnAngle, (A.first_ne_last j).symm.le_iff_lt]
      · simp [turnAngle]
    show turnAngle _ (A.first (e, false)) < turnAngle _ (A.last (e, false)) ↔ (turnAngle _ _ <
      turnAngle _ _ ↔ A.flip e = true)
    rw [key, key, hε e]
    cases A.flip e <;> cases (decide (A.first (e, true) < A.last (e, true)) ==
      ε (A.owner (e, true))) <;> decide
  · show turnDisc _ (rimArc (turnAngle _ _) (turnAngle _ _) t) = _
    rw [← turnDisc_rimArc, turnDisc_turnDisc]

end PreBlocks

end SkeinStructure.Guts

end
