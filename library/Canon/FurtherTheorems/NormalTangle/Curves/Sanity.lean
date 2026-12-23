/-
Tests of framed tangles of dimension one.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Circle
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Ambient
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Associativity
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.CrossingIsotopy
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Cup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.CupIsotopy
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.FixedEnds
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Mirror
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units
import Canon.Lemmas.FurtherTheorems.NormalTangle.Frames
import Canon.Lemmas.FurtherTheorems.NormalTangle.OpenMap
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Balance
import Canon.FurtherTheorems.NormalTangle.Curves
import Canon.Lemmas.Matrix.DetPosFundamentalGroup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Crossing
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Completion
import Canon.Lemmas.FieldTheoryResults.FramedCurves.SpinLift

/-!
# Examples of framed curves

* Vertical lines over any points of the row, with any signs, are a tangle, and so is a circle.
* The framing directs the curves.  A curve joins points of the top and the bottom with the same
  sign, and points of the top with opposite signs.
* A cup joins two points of the top, and its mirror image is no cup.  Two rising curves can cross.
  The signs determine the cup and the crossing up to isotopy.
* The reflection of the height exchanges the bottom and the top of a tangle.
* A tangle without ends lies in the interior of the cube.
* Framings that are joined by a continuous family of framings give isotopic tangles.
* A curve cannot begin inside the cube.
* The tangle determines the signs of its ends.
* Isotopy is an equivalence relation, and the ends may be kept fixed in an isotopy between tangles
  with the same ends.
* Isotopy classes of tangles are the morphisms of a category, whose composition stacks tangles.
* Curves do not disappear in an isotopy: a circle is not isotopic to the tangle without points.
* In the plane a circle is not isotopic to itself with its bases turned inside out.
* In three and more dimensions a vertical line is not isotopic to itself with bases that make a full
  turn, so an isotopy carries more along than the orientation of the bases.
-/

namespace FurtherTheorems

open Set HigherBord Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

theorem NormalFraming.hasSigns_nil {k : ℕ} {M : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {F : NormalFraming (k + 1) M} {t : ℝ} :
    F.HasSigns t [] ↔ ∀ x ∈ M, x FramedCurves.height ≠ t := by
  constructor
  · rintro ⟨p, -, hp, -⟩ x hx h
    obtain ⟨i, -⟩ : (⟨x, hx⟩ : M) ∈ range p := hp ▸ h
    exact i.elim0
  · intro h
    refine ⟨nofun, nofun, ?_, nofun⟩
    ext x
    simpa using h x x.2

namespace FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- A tangle without ends at the bottom lies above it. -/
theorem height_pos (M : FramedCurves k [] b) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x ∈ M.carrier) : 0 < x height := by
  by_contra! h
  obtain ⟨h', -⟩ := M.isUpright_bottom ⟨x, hx⟩ h 0 self_mem_Iic
  exact NormalFraming.hasSigns_nil.1 M.hasSigns_bottom _ h' (mapCoord_self _)

/-- A tangle without ends at the top lies below it. -/
theorem height_lt_one (M : FramedCurves k a []) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x ∈ M.carrier) : x height < 1 := by
  by_contra! h
  obtain ⟨h', -⟩ := M.isUpright_top ⟨x, hx⟩ h 1 self_mem_Ici
  exact NormalFraming.hasSigns_nil.1 M.hasSigns_top _ h' (mapCoord_self _)

/-- A tangle without ends lies in the interior of the cube. -/
theorem mem_Ioo_of_nil (M : FramedCurves k [] []) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x ∈ M.carrier) (i : Fin (k + 2)) : x i ∈ Ioo (0 : ℝ) 1 :=
  Fin.lastCases ⟨M.height_pos hx, M.height_lt_one hx⟩ (M.mem_Ioo x hx) i

/-- Framings of the same curves are isotopic if a continuous family of framings joins them. -/
theorem isIsotopic_of_forall_carrier_eq {M : unitInterval → FramedCurves k a b}
    {S : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hS : ∀ t, (M t).carrier = S)
    (hM : Continuous fun y : unitInterval × S =>
      (M y.1).framing.frame ⟨y.2, (hS y.1).ge y.2.2⟩) : (M 0).IsIsotopic (M 1) := by
  have hT : track (fun u => M (projIcc 0 1 zero_le_one u)) = (M 0).still := by
    ext y
    exact (congrArg (y.1 ∈ ·) ((hS _).trans (hS 0).symm)).to_iff
  refine ⟨fun u => M (projIcc 0 1 zero_le_one u), by simp, by simp, ?_, fun y hy => ?_, ?_⟩
  · rw [hT]
    exact (M 0).isFamily_still.isClosed
  · rw [hT] at hy ⊢
    exact ((M 0).isFamily_still.framed y hy).submersive
  · have h1 : Continuous fun y : track (fun u => M (projIcc 0 1 zero_le_one u)) =>
        (projIcc (0 : ℝ) 1 zero_le_one y.1.2, (⟨y.1.1, (hS _).le y.2⟩ : S)) := by fun_prop
    exact hM.comp h1

/-- A tangle without ends with another framing. -/
def reframe (M : FramedCurves k [] []) (F : NormalFraming (k + 1) M.carrier) :
    FramedCurves k [] [] where
  carrier := M.carrier
  isClosed_carrier := M.isClosed_carrier
  mem_Ioo := M.mem_Ioo
  framing := F
  isUpright_bottom x hx := absurd hx (M.height_pos x.2).not_ge
  isUpright_top x hx := absurd hx (M.height_lt_one x.2).not_ge
  hasSigns_bottom := NormalFraming.hasSigns_nil.2 fun _ hx => (M.height_pos hx).ne'
  hasSigns_top := NormalFraming.hasSigns_nil.2 fun _ hx => (M.height_lt_one hx).ne

/-- Without ends only the homotopy class of the framing matters. -/
theorem isIsotopic_of_isHomotopic (M : FramedCurves k [] []) {F : NormalFraming (k + 1) M.carrier}
    (h : M.framing.IsHomotopic F) : M.IsIsotopic (M.reframe F) := by
  obtain ⟨H, hH, h0, rfl⟩ := h
  have h1 := isIsotopic_of_forall_carrier_eq (M := fun t => M.reframe (H t)) (fun _ => rfl) hH
  rwa [h0] at h1

theorem isCompact_cube :
    IsCompact {x : EuclideanSpace ℝ (Fin (k + 2)) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  have h := (EuclideanSpace.equiv (Fin (k + 2)) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ : Fin (k + 2) => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  convert h using 1
  ext x
  exact mem_univ_pi.symm

/-- A tangle without ends is compact. -/
theorem isCompact_carrier (M : FramedCurves k [] []) : IsCompact M.carrier :=
  isCompact_cube.of_isClosed_subset M.isClosed_carrier fun _ hx i =>
    Ioo_subset_Icc_self (M.mem_Ioo_of_nil hx i)

/-- A circle about the centre of the cube. -/
noncomputable def circle (k : ℕ) : FramedCurves k [] [] :=
  have h0 x (hx : NormalFraming.circleEquations (k := k) (1 / 2) (1 / 2) x = 0) :
      0 < x height ∧ x height < 1 := by
    have := (NormalFraming.circleEquations_eq_zero.1 hx).2
    constructor <;> nlinarith [sq_nonneg (x row - 1 / 2)]
  { carrier := NormalFraming.circleEquations (1 / 2) (1 / 2) ⁻¹' {0}
    framing := .circleAt k (1 / 2) (1 / 2)
    isClosed_carrier := isClosed_singleton.preimage
      (NormalFraming.contDiff_circleEquations _ _ _).continuous
    mem_Ioo := fun x hx i => by
      obtain ⟨h, h'⟩ := NormalFraming.circleEquations_eq_zero.1 hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · constructor <;> nlinarith [sq_nonneg (x height - 1 / 2)]
      · rw [h j]
        norm_num
    isUpright_bottom := fun x hx => absurd hx (h0 x x.2).1.not_ge
    isUpright_top := fun x hx => absurd hx (h0 x x.2).2.not_ge
    hasSigns_bottom := NormalFraming.hasSigns_nil.2 fun x hx => (h0 x hx).1.ne'
    hasSigns_top := NormalFraming.hasSigns_nil.2 fun x hx => (h0 x hx).2.ne }

/-- Vertical lines over any points of the row, with any signs, are a tangle. -/
theorem exists_vertical {w : List Bool} {p : Fin w.length → ℝ} (hp : StrictMono p)
    (h : ∀ i, p i ∈ Ioo (0 : ℝ) 1) : ∃ M : FramedCurves k w w, ∀ x, x ∈ M.carrier ↔
      (∀ j, x (depth j) = 1 / 2) ∧ ∃ i, x row = p i := by
  obtain ⟨M, hM⟩ := exists_runs_univ (k := k) hp h
  refine ⟨M, fun x => (hM x trivial).1.trans ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    rw [hi]
    exact ⟨by simp, i, by simp⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨i, ext_coords (by simp) (by simpa using hi) (by simpa using h)⟩

/-- A cup joins two points of the top, and the left one may have any sign. -/
theorem exists_isCup_not (k : ℕ) (s : Bool) : ∃ M : FramedCurves k [] [s, !s], M.IsCup :=
  ⟨cup k s, isCup_cup s⟩

/-- Cups with the same ends are isotopic. -/
theorem isIsotopic_of_isCup {M N : FramedCurves k [] b} (hM : M.IsCup) (hN : N.IsCup) :
    M.IsIsotopic N := by
  obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 hM.length_eq
  exact hM.isIsotopic hN

/-- In at least three dimensions two points with any signs can change places. -/
theorem exists_isCrossing_of_pos (hk : 0 < k) (s t : Bool) : ∃ M : FramedCurves k [s, t] [t, s],
    M.IsCrossing :=
  ⟨crossing ⟨0, hk⟩ true s t, isCrossing_crossing s t⟩

/-- Crossings with the same ends are isotopic. -/
theorem isIsotopic_of_isCrossing {M N : FramedCurves k a b} (hM : M.IsCrossing)
    (hN : N.IsCrossing) : M.IsIsotopic N :=
  hM.isIsotopic hN

/-- In the plane curves do not cross. -/
theorem not_isCrossing (M : FramedCurves 0 a b) : ¬ M.IsCrossing :=
  fun ⟨_, _, _, j, _⟩ => j.elim0

open FieldTheoryResults.FramedCurves in
/-- The framing directs the curves: it has a continuous field of tangent vectors that form positive
bases with it. -/
theorem exists_tangent (M : FramedCurves k a b) :
    ∃ τ : M.carrier → EuclideanSpace ℝ (Fin (k + 2)), Continuous τ ∧ ∀ x : M.carrier,
      τ x ∈ tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2))) ∧
        0 < frameDet (Fin.cons (τ x) (M.framing.frame x)) := by
  refine ⟨fun x => cross (M.framing.frame x), continuous_cross.comp M.framing.continuous_frame,
    fun x => ⟨?_, ?_⟩⟩
  · simpa only [M.frameAt_eq x.2] using cross_mem_tangentSpace x.2
  · rw [frameDet_eq_det]
    exact (real_inner_self_pos.2 (cross_ne_zero (M.framing.linearIndependent_frame x))).trans_eq
      (inner_cross _)

/-- A curve from the bottom to the top has the same sign at both ends. -/
theorem sign_eq {s t : Bool} (M : FramedCurves k [s] [t]) : s = t := by
  have h := FieldTheoryResults.FramedCurves.count_add_count M
  revert h
  cases s <;> cases t <;> simp

/-- A curve from the top to the top has opposite signs at its ends. -/
theorem sign_eq_not {s t : Bool} (M : FramedCurves k [] [s, t]) : s = !t := by
  have h := FieldTheoryResults.FramedCurves.count_add_count M
  revert h
  cases s <;> cases t <;> simp

/-- A cup has no ends at the bottom and two at the top, which have opposite signs. -/
theorem eq_pair_of_isCup {M : FramedCurves k a b} (h : M.IsCup) : a = [] ∧ ∃ s, b = [s, !s] := by
  obtain rfl := h.1
  obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 h.length_eq
  exact ⟨rfl, s, by rw [M.sign_eq_not, Bool.not_not]⟩

/-- A cap, the mirror image of a cup, is no cup. -/
theorem IsMirror.not_isCup {c d : List Bool} {M : FramedCurves k a b} {N : FramedCurves k c d}
    (h : M.IsMirror N) (hN : N.IsCup) : ¬ M.IsCup := fun hM => by
  obtain rfl := hM.1
  obtain ⟨-, s, rfl⟩ := eq_pair_of_isCup hN
  obtain ⟨p, -, hp, -⟩ := N.hasSigns_top
  have h1 : (p 0).1 height = 1 := hp.le (mem_range_self 0)
  have h2 := M.height_pos (h.mem_iff.2 (by rw [mirror_mirror]; exact (p 0).2))
  simp [h1] at h2

/-- The reflection of the height makes a tangle from `a` to `b` a tangle from `b` to `a`, and the
reflection of that is the first tangle again. -/
theorem exists_isMirror_isMirror (M : FramedCurves k a b) :
    ∃ N : FramedCurves k b a, N.IsMirror M ∧ M.IsMirror N := by
  obtain ⟨N, h⟩ := exists_isMirror M
  exact ⟨N, h, h.symm⟩

/-- The curves and their bases determine the signs at a height. -/
theorem eq_of_hasSigns {M : Set (EuclideanSpace ℝ (Fin (k + 2)))} {F : NormalFraming (k + 1) M}
    {t : ℝ} (h : F.HasSigns t a) (h' : F.HasSigns t b) : a = b := by
  obtain ⟨p, hp, hr, hs⟩ := h
  obtain ⟨q, hq, hr', hs'⟩ := h'
  have hp' : Function.Injective p := fun i j hij => hp.injective (by rw [hij])
  have hq' : Function.Injective q := fun i j hij => hq.injective (by rw [hij])
  have hl : a.length = b.length := by
    have := Nat.card_range_of_injective hp'
    rw [hr, ← hr', Nat.card_range_of_injective hq'] at this
    simpa using this.symm
  have hpq : ∀ i, p i = q (i.cast hl) := by
    have hc : range (fun i => (p i).1 row) = range fun i => (q (Fin.cast hl i)).1 row := by
      have h1 := range_comp (fun x : M => x.1 row) p
      rw [hr, ← hr', ← range_comp] at h1
      exact h1.trans ((finCongr hl).surjective.range_comp _).symm
    have h1 := (hp.range_inj fun i j hij => hq (by simpa using hij)).1 hc
    intro i
    obtain ⟨j, hj⟩ : q (i.cast hl) ∈ range p := hr ▸ hr' ▸ mem_range_self _
    rw [← hj, hp.injective ((congrFun h1 i).trans (congrArg (fun x : M => x.1 row) hj.symm))]
  refine List.ext_get hl fun n h1 h2 => ?_
  have h := (hs ⟨n, h1⟩).2 (Fin.last k)
  rw [hpq, (hs' _).2] at h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) h
  have h4 : ∀ s : Bool, ((bif s then id else coordReflection row) (EuclideanSpace.single
      (Fin.last k).castSucc (1 : ℝ))) (row : Fin (k + 2)) = bif s then 1 else -1 := fun s => by
    cases s <;> norm_num [coordReflection_apply]
  rw [h4, h4] at h3
  change a.get ⟨n, h1⟩ = b.get (Fin.cast hl ⟨n, h1⟩)
  revert h3
  cases a.get ⟨n, h1⟩ <;> cases b.get (Fin.cast hl ⟨n, h1⟩) <;> norm_num

/-- A curve cannot begin inside the cube: the upper half of a vertical line is no tangle. -/
theorem carrier_ne_ray (M : FramedCurves k a b) :
    M.carrier ≠ {x | (∀ i : Fin (k + 1), x i.castSucc = 1 / 2) ∧ 1 / 2 ≤ x height} := by
  intro hM
  let x₀ : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 fun _ => 1 / 2
  have hx₀ : x₀ ∈ M.carrier := hM ▸ ⟨fun _ => rfl, le_rfl⟩
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold x₀ hx₀
  obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℝ F x₀ v = 0 ∧ v ≠ 0 := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℝ F x₀).toLinearMap) (by simp))
    exact ⟨v, hv, hv0⟩
  have h : IsSubmersiveOnAt 1 M.carrier (innerₗ _ v) ⊤ x₀ :=
    ⟨hx₀, k + 1, F, by simp, hF, fun _ _ => trivial, fun w _ => ⟨(w / ⟪v, v⟫) • v, by simp [hv],
      by simp [hv0]⟩⟩
  have h1 : ∀ y ∈ M.carrier, ⟪v, y⟫ = ⟪v, x₀⟫ + (y height - 1 / 2) * v height := by
    intro y hy
    have h : y = x₀ + (y height - 1 / 2) • EuclideanSpace.single height 1 :=
      PiLp.ext fun i => Fin.lastCases (by simp [x₀]) (fun i => by simp [x₀, (hM.le hy).1 i]) i
    conv_lhs => rw [h, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  have h2 : ∀ s : Set ℝ, (∀ y ∈ M.carrier, ⟪v, y⟫ ∈ s) → s ∈ 𝓝 ⟪v, x₀⟫ := fun s hs =>
    h.nhds_le_map (mem_map.2 (mem_of_superset self_mem_nhdsWithin hs))
  rcases le_total 0 (v height) with h3 | h3
  · have h4 := h2 (Ici ⟪v, x₀⟫) fun y hy => by
      rw [h1 y hy, mem_Ici, le_add_iff_nonneg_right]
      exact mul_nonneg (sub_nonneg.2 (hM.le hy).2) h3
    rw [← mem_interior_iff_mem_nhds, interior_Ici] at h4
    exact (mem_Ioi.1 h4).false
  · have h4 := h2 (Iic ⟪v, x₀⟫) fun y hy => by
      rw [h1 y hy, mem_Iic, add_le_iff_nonpos_right]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hM.le hy).2) h3
    rw [← mem_interior_iff_mem_nhds, interior_Iic] at h4
    exact (mem_Iio.1 h4).false

/-- Isotopy is an equivalence relation. -/
theorem equivalence_isIsotopic : Equivalence (IsIsotopic (k := k) (a := a) (b := b)) :=
  ⟨isIsotopic_refl, .symm, .trans⟩

/-- Isotopy as an equivalence relation on the tangles with given ends. -/
def isotopySetoid (k : ℕ) (a b : List Bool) : Setoid (FramedCurves k a b) :=
  ⟨IsIsotopic, equivalence_isIsotopic⟩

/-- The isotopy class of a stack of two tangles with given isotopy classes. -/
noncomputable def stackClass {c : List Bool} (f : Quotient (isotopySetoid k a b))
    (g : Quotient (isotopySetoid k b c)) : Quotient (isotopySetoid k a c) :=
  ⟦(exists_isStack f.out g.out).choose⟧

/-- It does not depend on the tangles. -/
theorem stackClass_mk {c : List Bool} {L : FramedCurves k a c} {M : FramedCurves k a b}
    {N : FramedCurves k b c} (h : L.IsStack M N) :
    stackClass (.mk (isotopySetoid k a b) M) (.mk (isotopySetoid k b c) N) = .mk _ L := by
  obtain ⟨M', N', hM, hN, h'⟩ := (exists_isStack (Quotient.mk (isotopySetoid k a b) M).out
    (Quotient.mk (isotopySetoid k b c) N).out).choose_spec
  exact Quotient.sound (h'.isIsotopic h
    (hM.symm.trans (Quotient.mk_out (s := isotopySetoid k a b) M))
    (hN.symm.trans (Quotient.mk_out (s := isotopySetoid k b c) N)))

/-- **Isotopy classes of framed tangles are the morphisms of a category.**  Composition stacks
tangles, and vertical lines are the identities. -/
@[instance_reducible]
noncomputable def category (k : ℕ) : CategoryTheory.Category (List Bool) where
  Hom a b := Quotient (isotopySetoid k a b)
  id a := ⟦(exists_isUpright k a).choose⟧
  comp := stackClass
  id_comp := by
    rintro a b ⟨M⟩
    obtain ⟨M', U, -, hM, hU, -, h, -⟩ := M.exists_isStack_isUpright
    have h1 := stackClass_mk h
    rw [show (⟦U⟧ : Quotient (isotopySetoid k a a)) = ⟦(exists_isUpright k a).choose⟧ from
      Quotient.sound (isIsotopic_of_isUpright hU (exists_isUpright k a).choose_spec),
      show (⟦M'⟧ : Quotient (isotopySetoid k a b)) = ⟦M⟧ from Quotient.sound hM.symm] at h1
    exact h1
  comp_id := by
    rintro a b ⟨M⟩
    obtain ⟨M', -, U, hM, -, hU, -, h⟩ := M.exists_isStack_isUpright
    have h1 := stackClass_mk h
    rw [show (⟦U⟧ : Quotient (isotopySetoid k b b)) = ⟦(exists_isUpright k b).choose⟧ from
      Quotient.sound (isIsotopic_of_isUpright hU (exists_isUpright k b).choose_spec),
      show (⟦M'⟧ : Quotient (isotopySetoid k a b)) = ⟦M⟧ from Quotient.sound hM.symm] at h1
    exact h1
  assoc := by
    rintro a b c d ⟨M⟩ ⟨N⟩ ⟨P⟩
    obtain ⟨M', N', P', L, L', X, hM, hN, hP, h1, h2, h3, h4⟩ := exists_isStack_isStack M N P
    rw [show (Quot.mk _ M : Quotient (isotopySetoid k a b)) = ⟦M'⟧ from Quotient.sound hM,
      show (Quot.mk _ N : Quotient (isotopySetoid k b c)) = ⟦N'⟧ from Quotient.sound hN,
      show (Quot.mk _ P : Quotient (isotopySetoid k c d)) = ⟦P'⟧ from Quotient.sound hP,
      stackClass_mk h1, stackClass_mk h2, stackClass_mk h3, stackClass_mk h4]

/-- **The ends may be kept fixed.**  Two tangles with the same ends are isotopic exactly when a
smooth family of tangles that have these ends at all times leads from one to the other. -/
theorem isIsotopic_iff_fixed {M N : FramedCurves k a b}
    (h : M.framing.EqOn N.framing {x | x height ∉ Ioo (0 : ℝ) 1}) :
    M.IsIsotopic N ↔ ∃ F : ℝ → FramedCurves k a b, F 0 = M ∧ F 1 = N ∧
      (∀ u, (F u).framing.EqOn M.framing {x | x height ∉ Ioo (0 : ℝ) 1}) ∧ IsClosed (track F) ∧
      (∀ y ∈ track F, IsSubmersiveOnAt 2 (track F) (LinearMap.snd ℝ _ ℝ) ⊤ y) ∧
      Continuous fun y : track F => (F y.1.2).framing.frame ⟨y.1.1, y.2⟩ := by
  refine ⟨fun hMN => ?_, fun ⟨F, h0, h1, _, h2⟩ => ⟨F, h0, h1, h2⟩⟩
  obtain ⟨q, hq, hMq⟩ := (M.isFamily_still.bottom 0).exists_runs
  obtain ⟨r, hr, hMr⟩ := (M.isFamily_still.top 0).exists_runs
  have hN : ∀ x, x height ∉ Ioo (0 : ℝ) 1 → (x ∈ N.carrier ↔ x ∈ M.carrier) ∧
      (x ∈ M.carrier → N.frameAt x = M.frameAt x) := fun x hx => by
    obtain ⟨h1, h2⟩ := h x hx
    refine ⟨h1.symm, fun h3 => ?_⟩
    rw [M.frameAt_eq h3, N.frameAt_eq (h1.1 h3), h2]
  obtain ⟨T, f, hT, hTM, hTN, hTu⟩ := hMN.exists_runs hq hr hMq hMr
    (hMq.congr fun x hx => hN x fun h => h.1.not_ge hx)
    (hMr.congr fun x hx => hN x fun h => h.2.not_ge hx)
  refine ⟨hT.curves, hT.curves_eq_of_has hTM, hT.curves_eq_of_has hTN, fun u x hx => ?_,
    hT.isClosed, fun y hy => (hT.framed y hy).submersive, ?_⟩
  · have h1 : ((x, u) ∈ T ↔ x ∈ M.carrier) ∧ ((x, u) ∈ T → f (x, u) = M.frameAt x) := by
      rcases le_or_gt (x height) 0 with h0 | h0
      · exact (hTu u).1.agree hMq h0
      · exact (hTu u).2.agree hMr (not_lt.1 fun h1 => hx ⟨h0, h1⟩)
    exact ⟨h1.1, fun h2 h3 => (h1.2 h2).trans (M.frameAt_eq h3)⟩
  · exact continuous_iff_continuousAt.2 fun y =>
      (hT.framed _ y.2).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨continuous_subtype_val.continuousAt, .of_forall fun y => y.2⟩)

/-- Curves do not appear or disappear in an isotopy. -/
theorem IsIsotopic.nonempty_iff {M N : FramedCurves k [] []} (h : M.IsIsotopic N) :
    M.carrier.Nonempty ↔ N.carrier.Nonempty := by
  obtain ⟨F, rfl, rfl, hcl, hsub, -⟩ := h
  have hS : IsClopen {u | (F u).carrier.Nonempty} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun u ⟨x, hx⟩ => (hsub (x, u) hx).nhds_le_map
      (mem_map.2 (mem_of_superset self_mem_nhdsWithin fun y hy => ⟨y.1, hy⟩))⟩
    let K : Set (EuclideanSpace ℝ (Fin (k + 2))) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
    have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_cube
    convert isClosedMap_snd_of_compactSpace _ (hcl.preimage
      ((continuous_subtype_val : Continuous ((↑) : K → _)).prodMap continuous_id)) using 1
    ext u
    exact ⟨fun ⟨x, hx⟩ => ⟨(⟨x, fun i => Ioo_subset_Icc_self ((F u).mem_Ioo_of_nil hx i)⟩, u), hx,
      rfl⟩, fun ⟨y, hy, hu⟩ => ⟨y.1, hu ▸ hy⟩⟩
  rcases isClopen_iff.1 hS with h | h
  · exact iff_of_false (fun h0 => h.le h0) fun h1 => h.le h1
  · exact iff_of_true (h.ge (mem_univ 0)) (h.ge (mem_univ 1))

/-- A circle is not isotopic to a tangle without points. -/
theorem not_isIsotopic_circle {M : FramedCurves k [] []} (hM : M.carrier = ∅) :
    ¬ M.IsIsotopic (circle k) := by
  intro h
  refine (h.nonempty_iff.2 ⟨WithLp.toLp 2 fun i => if i = height then 3 / 4 else 1 / 2,
    ?_⟩).ne_empty hM
  refine NormalFraming.circleEquations_eq_zero.2 ⟨fun j => ?_, ?_⟩
  · simp
  · simp
    norm_num

section Round

variable {c : EuclideanSpace ℝ (Fin (0 + 2))} {r : ℝ}

theorem norm_sub_sq_eq (x y : EuclideanSpace ℝ (Fin (0 + 2))) :
    ‖x - y‖ ^ 2 = (x row - y row) ^ 2 + (x height - y height) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, row, height]

/-- The distance of the centre of a circle in the square from the sides. -/
theorem centre_mem_Ioo (hr : 0 < r) (hc : ∀ x ∈ sphere c r, ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (0 + 2)) : c i ∈ Ioo r (1 - r) := by
  have h : ∀ s : ℝ, |s| = r → c i + s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have h1 := hc (c + EuclideanSpace.single i s) (by simp [hs]) i
    rwa [PiLp.add_apply, PiLp.single_apply, if_pos rfl] at h1
  constructor
  · linarith [(h (-r) (by rw [abs_neg, abs_of_pos hr])).1]
  · linarith [(h r (abs_of_pos hr)).2]

/-- A map of the plane that carries no other points to a circle in the square than its own, and that
keeps the points far away, carries the points outside the circle to such points. -/
theorem lt_norm_of_far (hr : 0 < r) (hc : ∀ x ∈ sphere c r, ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    {Φ : EuclideanSpace ℝ (Fin (0 + 2)) → EuclideanSpace ℝ (Fin (0 + 2))} (hΦ : Continuous Φ)
    (h0 : ∀ x, ‖Φ x - c‖ = r → ‖x - c‖ = r)
    (hh : ∀ x, x height ∉ Icc (-1 : ℝ) 2 → Φ x height = x height)
    (hw : ∀ x, x row ∉ Icc (-1 : ℝ) 2 → Φ x = x) {z : EuclideanSpace ℝ (Fin (0 + 2))}
    (hz : r < ‖z - c‖) : r < ‖Φ z - c‖ := by
  have hcr := centre_mem_Ioo hr hc row
  have hch := centre_mem_Ioo hr hc height
  -- the ray from the centre through `z`
  have hγ : ∀ t : ℝ, 1 ≤ t → ‖c + t • (z - c) - c‖ = t * ‖z - c‖ := fun t ht => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hpos : ∀ t : ℝ, 1 ≤ t → r < ‖c + t • (z - c) - c‖ := fun t ht => by
    rw [hγ t ht]
    nlinarith
  have h1 : 1 ≤ 3 / r := (one_le_div hr).2 (by linarith [hcr.1.trans hcr.2])
  have hfar : r < ‖Φ (c + (3 / r) • (z - c)) - c‖ := by
    by_cases h : (c + (3 / r) • (z - c)) row ∈ Icc (-1 : ℝ) 2
    · have h2 : (c + (3 / r) • (z - c)) height ∉ Icc (-1 : ℝ) 2 := fun h2 => by
        have h3 := norm_sub_sq_eq (c + (3 / r) • (z - c)) c
        have h4 : 3 < ‖c + (3 / r) • (z - c) - c‖ := by
          rw [hγ _ h1, div_mul_eq_mul_div, lt_div_iff₀ hr]
          nlinarith
        nlinarith [h.1, h.2, h2.1, h2.2, hcr.1, hcr.2, hch.1, hch.2]
      have h3 := norm_sub_sq_eq (Φ (c + (3 / r) • (z - c))) c
      rw [hh _ h2] at h3
      have h4 : (c + (3 / r) • (z - c)) height < -1 ∨ 2 < (c + (3 / r) • (z - c)) height := by
        by_contra! h4
        exact h2 h4
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [h3]
      rcases h4 with h4 | h4 <;>
        nlinarith [sq_nonneg (Φ (c + (3 / r) • (z - c)) row - c row), hch.1, hch.2]
    · rw [hw _ h]
      exact hpos _ h1
  by_contra! h
  have hcont : Continuous fun t : ℝ => ‖Φ (c + t • (z - c)) - c‖ := by fun_prop
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc h1 hcont.continuousOn
    ⟨by simpa using h, hfar.le⟩
  exact (hpos t ht.1).ne' (h0 _ h2)

/-- In the plane a round circle whose bases point outwards is not isotopic to the same circle with
bases that point inwards. -/
theorem not_isIsotopic_of_sphere {M N : FramedCurves 0 [] []} (hr : 0 < r)
    (hM : M.carrier = sphere c r) (hN : N.carrier = sphere c r)
    (h : ∀ x : M.carrier, 0 < ⟪M.framing.frame x 0, x.1 - c⟫)
    (h' : ∀ x : N.carrier, ⟪N.framing.frame x 0, x.1 - c⟫ < 0) : ¬ M.IsIsotopic N := by
  intro hMN
  obtain ⟨T, f, hT, h0, h1⟩ := hMN.exists_isFamily
  obtain ⟨Θ, Ξ, hΘ, hΞ, hΘ0, hΞΘ, hΘΞ, hTΘ, hh, hw⟩ := hT.exists_ambient
  have hΘu : ∀ u, ContDiff ℝ ∞ (Θ u) := fun u => hΘ.comp (contDiff_prodMk_right u)
  have hΞu : ∀ u, ContDiff ℝ ∞ (Ξ u) := fun u => hΞ.comp (contDiff_prodMk_right u)
  have hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (x, u) ∈ T ↔ ‖Ξ u x - c‖ = r := fun u hu x => by
    rw [← mem_sphere_iff_norm, ← hM, ← h0.1, ← hTΘ u hu, hΘΞ]
  have hC1 : ∀ x, ‖x - c‖ = r ↔ ‖Ξ 1 x - c‖ = r := fun x => by
    rw [← hC 1 ⟨zero_le_one, le_rfl⟩, h1.1, hN, mem_sphere_iff_norm]
  -- the points inside the circle stay inside
  have hin : ∀ z, ‖z - c‖ < r → ‖Ξ 1 z - c‖ < r := fun z hz => by
    by_contra! hz'
    rcases hz'.eq_or_lt with hz' | hz'
    · exact hz.ne ((hC1 z).2 hz'.symm)
    · have := lt_norm_of_far hr (fun x hx => M.mem_Ioo_of_nil (hM.ge hx)) (hΘu 1).continuous
        (fun x hx => by rwa [hC1, hΞΘ] at hx) (hh 1) (fun x => hw 1 x 0) hz'
      rw [hΘΞ] at this
      exact this.not_gt hz
  -- how the squared distance changes along the normal vector, at a point that moves with the circle
  let Γ : ℝ × EuclideanSpace ℝ (Fin (0 + 2)) → ℝ := fun p => ‖Ξ p.1 p.2 - c‖ ^ 2
  have hΓ : ContDiff ℝ ∞ Γ := (hΞ.sub contDiff_const).norm_sq ℝ
  have hd : ∀ u x v, fderiv ℝ Γ (u, x) (0, v) = 2 * ⟪Ξ u x - c, fderiv ℝ (Ξ u) x v⟫ :=
    fun u x v => by
    have h2 := (((hΞu u).differentiable (by simp) x).hasFDerivAt.sub_const c).norm_sq
    have h3 := ((hΓ.differentiable (by simp) (u, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).unique h2
    refine (congrArg (· v) h3).trans ?_
    simp [inner_sub_left]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : EuclideanSpace ℝ (Fin (0 + 2)), ‖x₀ - c‖ = r :=
    ⟨c + EuclideanSpace.single row r, by simp [hr.le]⟩
  let s : ℝ → ℝ := fun u => fderiv ℝ Γ (u, Θ u x₀) (0, f (Θ u x₀, u) 0)
  have hs : ∀ u, s u = 2 * ⟪x₀ - c, fderiv ℝ (Ξ u) (Θ u x₀) (f (Θ u x₀, u) 0)⟫ := fun u =>
    (hd u _ _).trans (by rw [hΞΘ])
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (Θ u x₀, u) ∈ T := fun u hu => by rwa [hC u hu, hΞΘ]
  have hcont : ContinuousOn s (Icc 0 1) := by
    have h2 : Continuous fun u => Θ u x₀ := hΘ.continuous.comp (Continuous.prodMk_left x₀)
    have h3 : ContinuousOn f T := fun y hy => (hT.framed y hy).continuousWithinAt
    have h4 : ContinuousOn (fun u => f (Θ u x₀, u) 0) (Icc 0 1) :=
      (continuous_apply _).comp_continuousOn (h3.comp (h2.prodMk continuous_id).continuousOn hmem)
    exact ((hΓ.continuous_fderiv (by simp)).comp (continuous_id.prodMk h2)).continuousOn.clm_apply
      (continuousOn_const.prodMk h4)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, s u ≠ 0 := fun u hu hu0 => by
    have h2 := hT.framed _ (hmem u hu)
    let F : EuclideanSpace ℝ (Fin (0 + 2)) → Fin 1 → ℝ := fun x _ => ‖Ξ u x - c‖ ^ 2 - r ^ 2
    have h3 : ∀ v, fderiv ℝ F (Θ u x₀) v = fun _ => 2 * ⟪x₀ - c, fderiv ℝ (Ξ u) (Θ u x₀) v⟫ :=
      fun v => by
      have h4 := (((hΞu u).differentiable (by simp) (Θ u x₀)).hasFDerivAt.sub_const c).norm_sq
      rw [(hasFDerivAt_pi.2 fun _ => h4.sub_const (r ^ 2)).fderiv, hΞΘ]
      funext
      simp [inner_sub_left]
    have h4 : IsLocalEquation {x | (x, u) ∈ T} (Θ u x₀) F := by
      refine ⟨contDiff_pi.2 fun _ => (((hΞu u).sub contDiff_const).norm_sq ℝ).sub contDiff_const,
        fun α => ?_, univ, isOpen_univ, trivial, ?_⟩
      · have h5 := (((hΞu u).differentiable (by simp) _).hasFDerivAt.comp x₀
          ((hΘu u).differentiable (by simp) _).hasFDerivAt).unique
            ((hasFDerivAt_id x₀).congr_of_eventuallyEq (.of_forall (hΞΘ u)))
        refine ⟨fderiv ℝ (Θ u) x₀ ((α 0 / (2 * r ^ 2)) • (x₀ - c)), ?_⟩
        rw [h3]
        funext j
        have h6 := congrArg (· ((α 0 / (2 * r ^ 2)) • (x₀ - c))) h5
        refine (congrArg (fun v => 2 * ⟪x₀ - c, v⟫) h6).trans ?_
        simp only [ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hx₀]
        rw [Subsingleton.elim j 0]
        field_simp
      · ext x
        simp only [inter_univ, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply, F]
        rw [forall_const, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr.le]
        exact hC u hu x
    have h5 : f (Θ u x₀, u) 0 ∈ tangentSpace {x | (x, u) ∈ T} (Θ u x₀) := by
      rw [tangentSpace_eq_ker h4 (hmem u hu)]
      exact (h3 _).trans (funext fun _ => (hs u).symm.trans hu0)
    exact h2.linearIndependent.ne_zero 0
      (inner_self_eq_zero.1 (h2.inner_eq_zero _ (h2.mem_tangentSpace_iff.1 h5)))
  have hs0 : 0 ≤ s 0 := by
    have h2 : Ξ 0 = id := funext fun x => by rw [← hΘ0 (Ξ 0 x), hΘΞ, id]
    have h3 : x₀ ∈ M.carrier := hM.ge (mem_sphere_iff_norm.2 hx₀)
    rw [hs, h2, fderiv_id, hΘ0, h0.2 x₀ h3, real_inner_comm]
    exact mul_nonneg two_pos.le (h ⟨x₀, h3⟩).le
  have hs1 : s 1 ≤ 0 := by
    have hy : ‖Θ 1 x₀ - c‖ = r := by rwa [hC1, hΞΘ]
    have hn : ⟪f (Θ 1 x₀, 1) 0, Θ 1 x₀ - c⟫ < 0 := by
      have h2 : Θ 1 x₀ ∈ N.carrier := hN.ge (mem_sphere_iff_norm.2 hy)
      rw [h1.2 _ h2]
      exact h' ⟨_, h2⟩
    have h2 : HasDerivAt (fun t : ℝ => Γ (1, Θ 1 x₀ + t • f (Θ 1 x₀, 1) 0)) (s 1) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (f (Θ 1 x₀, 1) 0)).const_add (Θ 1 x₀)
      rw [one_smul] at h3
      have h4 := (hΓ.differentiable (by simp) (1, Θ 1 x₀)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := Γ) 0 (by simpa using h4)
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk h3)
    refine le_of_tendsto h2.tendsto_slope_zero_right ?_
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, 2 * ⟪f (Θ 1 x₀, 1) 0, Θ 1 x₀ - c⟫ + t * ‖f (Θ 1 x₀, 1) 0‖ ^ 2 < 0 :=
      (by fun_prop : Continuous fun t : ℝ => 2 * ⟪f (Θ 1 x₀, 1) 0, Θ 1 x₀ - c⟫ +
        t * ‖f (Θ 1 x₀, 1) 0‖ ^ 2).continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t h4 (ht : 0 < t)
    have h5 : ‖Θ 1 x₀ + t • f (Θ 1 x₀, 1) 0 - c‖ < r := by
      refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
      rw [add_sub_right_comm, norm_add_sq_real, hy, real_inner_smul_right, norm_smul, mul_pow,
        real_inner_comm, Real.norm_of_nonneg ht.le]
      nlinarith
    have h6 : Γ (1, Θ 1 x₀ + (0 : ℝ) • f (Θ 1 x₀, 1) 0) = r ^ 2 := by
      simp only [zero_smul, add_zero, Γ, hΞΘ, hx₀]
    rw [zero_add t, h6, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le)
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) (hin _ h5).le 2))
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hs1, hs0⟩
  exact hne u hu hu0

end Round

theorem preimage_circleEquations : NormalFraming.circleEquations (k := 0) (1 / 2) (1 / 2) ⁻¹' {0} =
    sphere (WithLp.toLp 2 fun _ => 1 / 2) (1 / 4) := by
  ext x
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_sq_eq]
  refine NormalFraming.circleEquations_eq_zero.trans ⟨fun h => ?_, fun h => ⟨nofun, ?_⟩⟩
  · exact h.2.trans (by norm_num)
  · exact h.trans (by norm_num)

/-- In the plane a circle is not isotopic to itself with its bases turned inside out. -/
theorem exists_not_isIsotopic : ∃ M N : FramedCurves 0 [] [], M.carrier = N.carrier ∧
    ¬ M.IsIsotopic N := by
  have h : ∀ x : (circle 0).carrier,
      0 < ⟪(circle 0).framing.frame x 0, x.1 - WithLp.toLp 2 fun _ => 1 / 2⟫ := fun x => by
    have h1 := (NormalFraming.circleEquations_eq_zero.1 x.2).2
    have h2 : (circle 0).framing.frame x 0 = _ := NormalFraming.circleGradients_last
    rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, PiLp.sub_apply]
    nlinarith
  exact ⟨circle 0, (circle 0).reframe (circle 0).framing.neg, rfl,
    not_isIsotopic_of_sphere (by norm_num) preimage_circleEquations preimage_circleEquations h
      fun x => (inner_neg_left _ _).trans_lt (neg_neg_of_pos (h x))⟩

section Turn

open FieldTheoryResults.FramedCurves FurtherNotions.SpinReduction
open scoped Matrix

/-- An isotopy carries a vertical line with constant bases to a line along which the lifts of the
bases to the spin group return. -/
theorem IsIsotopic.exists_hasTurning_one {M N : FramedCurves k [true] [true]} (h : M.IsIsotopic N)
    {r : ℝ} (hM : ∀ t, place r t ∈ M.carrier) (hf : ∀ x, M.framing.frame x = signFrame true) :
    ∃ B : ℝ → N.carrier, Continuous B ∧ (B 0).1 height = -2 ∧ (B 1).1 height = 3 ∧
      HasTurning (fun t => completion (N.framing.frame (B t))) 1 := by
  obtain ⟨T, f, hT, hM0, hN1⟩ := h.exists_isFamily
  obtain ⟨Θ, -, hΘ, -, hΘ0, -, -, hΘT, hΘh, -⟩ := hT.exists_ambient
  let c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hc0 : c 0 = 0 := congrArg Subtype.val (projIcc_left _)
  have hc1 : c 1 = 1 := congrArg Subtype.val (projIcc_right _)
  -- the line from the height `-2` to the height `3` is carried along
  let B : ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun z => Θ (c z.1) (place r (5 * z.2 - 2))
  have hB : Continuous B := by
    have h1 : Continuous fun t => (place r t : EuclideanSpace ℝ (Fin (k + 2))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using continuous_id'
        · simpa using continuous_const)
    exact hΘ.continuous.comp ((hc.comp continuous_fst).prodMk (h1.comp (by fun_prop)))
  have hBT : ∀ z, (B z, c z.1) ∈ T := fun z =>
    (hΘT _ (Subtype.coe_prop _) _).2 ((hM0.1 _).2 (hM _))
  have hfB : Continuous fun z => f (B z, c z.1) :=
    ContinuousOn.comp_continuous (s := T) (fun y hy => (hT.framed y hy).continuousWithinAt)
      (hB.prodMk (hc.comp continuous_fst)) hBT
  have hli : ∀ z, LinearIndependent ℝ (f (B z, c z.1)) := fun z =>
    (hT.framed _ (hBT z)).linearIndependent
  -- its ends keep their bases
  have hB0 : ∀ s, B (s, 0) height = -2 := fun s => (hΘh _ _ (by norm_num)).trans (by norm_num)
  have hB1 : ∀ s, B (s, 1) height = 3 := fun s => (hΘh _ _ (by norm_num)).trans (by norm_num)
  have hst : ∀ (u : ℝ) {s : Set ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))}, x height ∈ s →
      IsStandard {x | (x, u) ∈ T} (fun x => f (x, u)) s [true] → (x, u) ∈ T →
        f (x, u) = signFrame true := fun u {s x} hx ⟨l, hl, _, h⟩ hxT => by
    obtain ⟨q, hq, hxq⟩ := (h x hx).1.1 hxT
    rw [← List.eq_of_mem_singleton (hl ▸ List.mem_map_of_mem hq : q.2 ∈ [true])]
    exact (h x hx).2 q hq hxq
  have hf0 : ∀ s, f (B (s, 0), c s) = signFrame true := fun s =>
    hst _ (by rw [hB0]; norm_num) (hT.bottom _) (hBT (s, 0))
  have hf1 : ∀ s, f (B (s, 1), c s) = signFrame true := fun s =>
    hst _ (by rw [hB1]; norm_num) (hT.top _) (hBT (s, 1))
  have h0 : HasTurning (fun t => completion (f (B (0, t), c 0))) 1 := by
    have h1 : ∀ t, f (B (0, t), c 0) = signFrame true := fun t => by
      have h1 : B (0, t) = place r (5 * t - 2) := by simp only [B, hc0, hΘ0]
      rw [h1, hc0, hM0.2 _ (hM _), hf]
    obtain ⟨g, hg⟩ := rotation_surjective (k + 2) ⟨_, polar_mem (completion_mem (hli (0, 0)))⟩
    refine ⟨fun _ => g, continuous_const, fun t => ?_, (one_mul g).symm⟩
    rw [hg]
    simp only [h1]
  have h1 := HasTurning.of_homotopy_of_ends (H := fun z => completion (f (B z, c z.1)))
    (continuousOn_completion.comp_continuous hfB hli) (fun z => completion_mem (hli z))
    (.inl fun s => ⟨by simp only [hf1], by simp only [hf0]⟩) h0 1
  have hBN : ∀ t, B (1, t) ∈ N.carrier := fun t => (hN1.1 _).1 (by
    simpa only [hc1] using hBT (1, t))
  refine ⟨fun t => ⟨B (1, t), hBN t⟩, (hB.comp (by fun_prop)).subtype_mk _, hB0 1, hB1 1, ?_⟩
  have h2 : ∀ t, f (B (1, t), c 1) = N.framing.frame ⟨B (1, t), hBN t⟩ := fun t => by
    rw [hc1, hN1.2]
  simpa only [h2] using h1

/-- The bases of a tangle may be recombined by matrices that depend on the height and are trivial
below the bottom and above the top. -/
private theorem exists_turned (M : FramedCurves k a b)
    {A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hA : Continuous A)
    (hd : ∀ t, (A t).det ≠ 0) (h0 : ∀ t : ℝ, t ≤ 0 → A t = 1) (h1 : ∀ t : ℝ, 1 ≤ t → A t = 1) :
    ∃ (N : FramedCurves k a b) (h : N.carrier = M.carrier), ∀ (y : N.carrier) (i : Fin (k + 1)),
      N.framing.frame y i =
        ∑ j, A (y.1 height) i j • M.framing.frame ⟨y.1, h.le y.2⟩ j := by
  let f : M.carrier → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun x i =>
    ∑ j, A (x.1 height) i j • M.framing.frame x j
  have hf : Continuous f := by
    have h2 : Continuous fun x : M.carrier => x.1 height := by fun_prop
    first
      | exact continuous_recombine M.framing.continuous_frame (hA.comp h2).matrix_transpose
      | exact continuous_pi fun i => continuous_finset_sum _ fun j _ =>
          ((hA.comp h2).matrix_elem i j).smul
            ((continuous_apply j).comp M.framing.continuous_frame)
  have hl : ∀ x, LinearIndependent ℝ (f x) := fun x => by
    have h2 : ((A (x.1 height))ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hd _
    have h3 := linearIndependent_recombine (M.framing.linearIndependent_frame x) h2
    exact h3
  have ho : ∀ (x : M.carrier) (i : Fin (k + 1)),
      ∀ v ∈ tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2))), ⟪f x i, v⟫ = 0 :=
    fun x i v hv => by
    have h2 := M.isFamily_still.framed (x.1, 0) x.2
    have h3 : ∀ j, ⟪M.framing.frame x j, v⟫ = 0 := fun j => by
      rw [← M.frameAt_eq x.2]
      have h4 := h2.mem_tangentSpace_iff.1 hv
      first
        | exact h2.inner_eq_zero _ h4
        | exact (real_inner_comm _ _).trans (h2.inner_eq_zero _ h4)
    simp only [f, sum_inner, real_inner_smul_left, h3, mul_zero, Finset.sum_const_zero]
  have hsp : ∀ x : M.carrier, Submodule.span ℝ (range (f x)) =
      (tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2))))ᗮ := fun x => by
    have h2 : cross (M.framing.frame x) ∈
        tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2))) := by
      simpa only [M.frameAt_eq x.2] using cross_mem_tangentSpace x.2
    have : Nontrivial (tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2)))) :=
      nontrivial_of_ne ⟨_, h2⟩ 0 fun h =>
        cross_ne_zero (M.framing.linearIndependent_frame x) (congrArg Subtype.val h)
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_orthogonal' _ _).2 (ho x i)
    · rw [finrank_span_eq_card (hl x), Fintype.card_fin]
      have h3 := Submodule.finrank_add_finrank_orthogonal
        (tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2))))
      rw [finrank_euclideanSpace_fin] at h3
      have h4 : 0 < Module.finrank ℝ
          (tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2)))) := Module.finrank_pos
      omega
  obtain ⟨G, hG⟩ : ∃ G : NormalFraming (k + 1) M.carrier, G.frame = f := by
    refine ⟨?_, ?_⟩
    · apply NormalFraming.mk (frame := f)
      all_goals first
        | exact M.framing.isSubmanifold
        | exact hf
        | exact hl
        | exact hsp
    · rfl
  have hb : ∀ x : M.carrier, A (x.1 height) = 1 → G.frame x = M.framing.frame x := fun x hx => by
    rw [hG]
    funext i
    change ∑ j, A (x.1 height) i j • M.framing.frame x j = _
    rw [hx]
    simp [Matrix.one_apply]
  exact ⟨{
    carrier := M.carrier
    isClosed_carrier := M.isClosed_carrier
    mem_Ioo := M.mem_Ioo
    framing := G
    isUpright_bottom := fun x hx t ht => by
      obtain ⟨h2, h3⟩ := M.isUpright_bottom x hx t ht
      refine ⟨h2, ?_⟩
      have h4 : (⟨_, h2⟩ : M.carrier).1 height = t := by simp only [mapCoord_self]
      rw [hb ⟨_, h2⟩ (h0 _ (h4.trans_le (mem_Iic.1 ht))), hb x (h0 _ hx)]
      exact h3
    isUpright_top := fun x hx t ht => by
      obtain ⟨h2, h3⟩ := M.isUpright_top x hx t ht
      refine ⟨h2, ?_⟩
      have h4 : (⟨_, h2⟩ : M.carrier).1 height = t := by simp only [mapCoord_self]
      rw [hb ⟨_, h2⟩ (h1 _ ((mem_Ici.1 ht).trans_eq h4.symm)), hb x (h1 _ hx)]
      exact h3
    hasSigns_bottom := by
      obtain ⟨p, h2, h3, h4⟩ := M.hasSigns_bottom
      refine ⟨p, h2, h3, fun i => ⟨(h4 i).1, fun j => ?_⟩⟩
      have h5 : (p i).1 height = 0 := h3.le (mem_range_self i)
      exact (congrFun (hb (p i) (h0 _ h5.le)) j).trans ((h4 i).2 j)
    hasSigns_top := by
      obtain ⟨p, h2, h3, h4⟩ := M.hasSigns_top
      refine ⟨p, h2, h3, fun i => ⟨(h4 i).1, fun j => ?_⟩⟩
      have h5 : (p i).1 height = 1 := h3.le (mem_range_self i)
      exact (congrFun (hb (p i) (h1 _ h5.ge)) j).trans ((h4 i).2 j) }, rfl,
    fun y i => congrFun (congrFun hG y) i⟩

/-- In at least three dimensions an isotopy carries the bases along and not only their orientation:
a vertical line whose bases make one full turn is not isotopic to the line with constant bases. -/
theorem exists_not_isIsotopic_turned (hk : 0 < k) : ∃ M N : FramedCurves k [true] [true],
    (M.carrier = N.carrier ∧ ∀ (x : M.carrier) (y : N.carrier),
      0 < (Matrix.of fun i j => ⟪M.framing.frame x i, N.framing.frame y j⟫).det) ∧
      ¬ M.IsIsotopic N := by
  obtain ⟨M, hM⟩ := exists_isUpright k [true]
  obtain ⟨p, -, hp⟩ := exists_runs_of_isUpright hM
  have hf : ∀ x, M.framing.frame x = signFrame true := fun x => by
    obtain ⟨h1, h2⟩ := hp x trivial
    obtain ⟨i, hi⟩ := h1.1 x.2
    rw [← M.frameAt_eq x.2, h2 i hi, List.eq_of_mem_singleton (List.get_mem _ i)]
  have hMp : ∀ t, place (p 0) t ∈ M.carrier := fun t => (hp _ trivial).1.2 ⟨0, by simp⟩
  have hW : LinearIndependent ℝ (signFrame (k := k) true) :=
    hf ⟨_, hMp 0⟩ ▸ M.framing.linearIndependent_frame _
  -- the rotations by the angle `2 π t`
  have hij : (⟨0, k.succ_pos⟩ : Fin (k + 1)) ≠ Fin.last k := fun h => hk.ne (congrArg Fin.val h)
  let R : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun t =>
    Matrix.planeRotation ⟨0, k.succ_pos⟩ (Fin.last k) (Circle.exp (2 * Real.pi * t))
  have hR : Continuous R := (Matrix.continuous_planeRotation _ _).comp (by fun_prop)
  have hR0 : R 0 = 1 := by simp [R, Matrix.planeRotation_one]
  have hR1 : R 1 = 1 := by simp [R, Matrix.planeRotation_one]
  have hRp : ∀ t, 0 < (R t).det := fun t => Matrix.det_planeRotation_pos hij _
  let c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hc0 : ∀ t ≤ 0, c t = 0 := fun t ht => congrArg Subtype.val (projIcc_of_le_left _ ht)
  have hc1 : ∀ t ≥ 1, c t = 1 := fun t ht => congrArg Subtype.val (projIcc_of_right_le _ ht)
  obtain ⟨N, hN, hNf⟩ := M.exists_turned (A := fun t => (R (c t))ᵀ)
    (hR.comp hc).matrix_transpose (fun t => by
      rw [Matrix.det_transpose]
      exact (hRp _).ne') (fun t ht => by rw [hc0 t ht, hR0, Matrix.transpose_one])
    fun t ht => by rw [hc1 t ht, hR1, Matrix.transpose_one]
  have hNf' : ∀ y : N.carrier,
      N.framing.frame y = recombine (signFrame true) (R (c (y.1 height))) := fun y =>
    funext fun i => (hNf y i).trans (by rw [hf]; rfl)
  refine ⟨M, N, ⟨hN.symm, fun x y => ?_⟩, fun h => ?_⟩
  · rw [hf, hNf']
    convert hRp (c (y.1 height)) using 2
    ext i j
    simp [recombine, inner_sum, signFrame, EuclideanSpace.inner_single_left]
  · obtain ⟨B, hB, hB0, hB1, h1⟩ := h.exists_hasTurning_one hMp hf
    simp only [hNf'] at h1
    have hli : ∀ s, LinearIndependent ℝ (recombine (signFrame true) (R s)) := fun s =>
      linearIndependent_recombine hW (hRp s).ne'
    have h2 := HasTurning.of_homotopy_of_ends (H := fun z => completion (recombine
      (signFrame true) (R ((1 - c z.1) * c ((B z.2).1 height) + c z.1 * c z.2)))) (r := 1)
      (continuousOn_completion.comp_continuous (continuous_recombine continuous_const
        (hR.comp (by fun_prop))) fun z => hli _) (fun z => completion_mem (hli _))
      (.inl fun s => ⟨by simp [hB1, hc1], by simp [hB0, hc0]⟩) (s := 0) (by simpa [hc0] using h1) 1
    obtain ⟨g, hg⟩ := rotation_surjective (k + 2) ⟨_, polar_mem (completion_mem hW)⟩
    have h3 := HasTurning.mul_planeRotation (γ := fun _ => completion (signFrame (k := k) true))
      ⟨fun _ => g, continuous_const, fun _ => congrArg Subtype.val hg, (one_mul g).symm⟩
      (fun _ => completion_mem hW) fun h => hij (Fin.succ_injective _ h)
    have h4 := h2.unique (r' := spinSign (k + 2) (-1) * 1) (by
      convert h3 using 2 with t
      simp only [hc1 1 le_rfl, sub_self, zero_mul, zero_add, one_mul]
      rw [completion_recombine (hRp _), Matrix.DetPos.succBlock_planeRotation]
      rfl)
    rw [mul_one, ← map_one (spinSign (k + 2))] at h4
    exact absurd (spinSign_injective _ h4) (by decide)

end Turn

end FramedCurves

end FurtherTheorems
