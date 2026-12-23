/-
A network with vertices and edges on the disc.
-/
import Canon.DefectTQFT.FRS.Witnesses.OneFieldDisc

/-!
# A dumbbell on the disc

Two vertices in the lower half of the disc send three ribbons each straight up to three edge
coupons: the first edge closes a loop at the left vertex, the second joins the vertices, the third
closes a loop at the right vertex.  At each edge the ribbon further left is the first, which fixes
the halves of the edge.

## Main definitions

* `DefectTQFT.FRS.Dumbbell.network`: the network, on the disc without insertions.

## Main results

* `DefectTQFT.FRS.Dumbbell.isAssembled`: its fragments are put together by the rules.
* `DefectTQFT.FRS.Dumbbell.isPlacedIn`: it lies in the slice as prescribed.
-/

open CategoryTheory MonoidalCategory MonObj Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Dumbbell

open DiscWitness SpiralDisc

/-- Two coupons with three legs on top and three with two legs below. -/
abbrev graph : RibbonGraphB where
  ribbons := 6
  coupons := 5
  dir _ := true
  annular _ := false
  legs c top :=
    if top then ![[(0, false), (1, false), (2, false)], [(3, false), (4, false), (5, false)],
      [], [], []] c
    else ![[], [], [(0, true), (1, true)], [(2, true), (3, true)], [(4, true), (5, true)]] c
  legs_nodup := by decide
  legs_disjoint := by unfold List.Disjoint; decide
  annular_not_leg _ _ _ _ h := by simp at h

/-- The place of a ribbon on the horizontal axis. -/
def place (r : Fin 6) : ℝ := (2 * (r : ℕ) - 5) / 10

/-- The left side of a coupon. -/
def leftSide : Fin 5 → ℝ := ![-29 / 50, 1 / 50, -29 / 50, -9 / 50, 11 / 50]

/-- The width of a coupon. -/
def width : Fin 5 → ℝ := ![14 / 25, 14 / 25, 9 / 25, 9 / 25, 9 / 25]

/-- The bottom side of a coupon: the vertices are below, the edges above. -/
def floor : Fin 5 → ℝ := ![-2 / 5, -2 / 5, 1 / 5, 1 / 5, 1 / 5]

/-- The straight ribbons. -/
def arc (r : Fin 6) (s : ℝ) : Plane := !₂[place r, (2 * s - 1) / 5]

/-- The upright squares. -/
def square (c : Fin 5) (q : ℝ × ℝ) : Plane :=
  !₂[leftSide c + width c * q.1, floor c + q.2 / 5]

theorem width_pos (c : Fin 5) : 0 < width c := by fin_cases c <;> norm_num [width]

theorem floor_of_lt {c : Fin 5} (hc : (c : ℕ) < 2) : floor c = -2 / 5 := by
  fin_cases c <;> simp_all [floor]

theorem floor_of_le {c : Fin 5} (hc : 2 ≤ (c : ℕ)) : floor c = 1 / 5 := by
  fin_cases c <;> simp_all [floor]

theorem abs_place_le (r : Fin 6) : |place r| ≤ 1 / 2 := by
  fin_cases r <;> norm_num [place, abs_le]

theorem norm_lt_one {v : Plane} (h0 : |v 0| ≤ 3 / 5) (h1 : |v 1| ≤ 2 / 5) : ‖v‖ < 1 := by
  rw [abs_le] at h0 h1
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem norm_arc_lt (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖arc r s‖ < 1 := by
  refine norm_lt_one ((abs_place_le r).trans (by norm_num)) ?_
  show |(2 * s - 1) / 5| ≤ 2 / 5
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2]

theorem norm_square_lt (c : Fin 5) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    ‖square c q‖ < 1 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  refine norm_lt_one ?_ ?_
  · show |leftSide c + width c * q.1| ≤ 3 / 5
    rw [abs_le]
    fin_cases c <;> norm_num [leftSide, width] <;> constructor <;> linarith
  · show |floor c + q.2 / 5| ≤ 2 / 5
    rw [abs_le]
    fin_cases c <;> norm_num [floor] <;> constructor <;> linarith

theorem contDiff_arc (r : Fin 6) : ContDiff ℝ ∞ (arc r) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [arc] <;> fun_prop

theorem contDiff_square (c : Fin 5) : ContDiff ℝ ∞ (square c) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [square] <;> fun_prop

/-- A plane curve has the derivative of its two coordinates. -/
theorem hasDerivAt_plane {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun t => (!₂[f t, g t] : Plane)) !₂[f', g'] t := by
  have h : HasDerivAt (fun t => ![f t, g t]) ![f', g'] t := hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact hf
    · exact hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The velocity of a ribbon. -/
theorem fderiv_arc (r : Fin 6) (s : ℝ) : fderiv ℝ (arc r) s 1 = !₂[0, 2 / 5] := by
  rw [fderiv_apply_one_eq_deriv]
  have h : HasDerivAt (fun s : ℝ => (2 * s - 1) / 5) (2 / 5) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1).div_const 5
  exact (hasDerivAt_plane (hasDerivAt_const s (place r)) h).deriv

/-- The derivative of a square. -/
theorem fderiv_square (c : Fin 5) (q v : ℝ × ℝ) :
    fderiv ℝ (square c) q v = !₂[width c * v.1, v.2 / 5] := by
  have hd := ((contDiff_square c).differentiable (by simp) q).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => (q.1 + t * v.1, q.2 + t * v.2)) v 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2))
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)).unique ?_
  refine hasDerivAt_plane ?_ ?_
  · simpa using
      (((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).const_mul (width c)).const_add
        (leftSide c))
  · simpa using
      (((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).div_const 5).const_add (floor c))

/-- Distinct parameters give distinct points of the squares. -/
theorem square_inj {c c' : Fin 5} {q q' : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (hq' : q' ∈ RibbonGraphB.unitSquare) (h : square c q = square c' q') : c = c' ∧ q = q' := by
  have h0 : leftSide c + width c * q.1 = leftSide c' + width c' * q'.1 :=
    congrArg (fun v : Plane => v 0) h
  have h1 : floor c + q.2 / 5 = floor c' + q'.2 / 5 := congrArg (fun v : Plane => v 1) h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  obtain ⟨⟨a0', a1'⟩, b0', b1'⟩ := hq'
  obtain rfl : c = c' := by
    fin_cases c <;> fin_cases c' <;> first
      | rfl
      | (exfalso; norm_num [leftSide, width, floor] at h0 h1; linarith)
  exact ⟨rfl, Prod.ext (mul_left_cancel₀ (width_pos _).ne' (by linarith)) (by linarith)⟩

/-- A ribbon meets a square only at the end by which it is attached. -/
theorem arc_eq_square {r : Fin 6} {c : Fin 5} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ RibbonGraphB.unitSquare) (h : arc r s = square c q) :
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = RibbonGraphB.level e ∧
      q.2 = RibbonGraphB.level top := by
  have h0 : place r = leftSide c + width c * q.1 := congrArg (fun v : Plane => v 0) h
  have h1 : (2 * s - 1) / 5 = floor c + q.2 / 5 := congrArg (fun v : Plane => v 1) h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  obtain ⟨s0, s1⟩ := hs
  have hv : (c : ℕ) < 2 → s = 0 ∧ q.2 = 1 := fun hc => by
    rw [floor_of_lt hc] at h1
    constructor <;> linarith
  have he : 2 ≤ (c : ℕ) → s = 1 ∧ q.2 = 0 := fun hc => by
    rw [floor_of_le hc] at h1
    constructor <;> linarith
  fin_cases c <;> fin_cases r <;> first
    | exact ⟨false, true, by decide, (hv (by decide)).1, (hv (by decide)).2⟩
    | exact ⟨true, false, by decide, (he (by decide)).1, (he (by decide)).2⟩
    | (exfalso; norm_num [place, leftSide, width] at h0; linarith)

section Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] (M : Mod C A)

/-- The fragments: two vertices and three edges. -/
def kindOf : Fin 5 → CouponKind (plainDisc (k := k) M) :=
  ![.vertex, .vertex, .edge, .edge, .edge]

/-- The colours: `A` on every ribbon, the fragments on the coupons. -/
def colouring : graph.Colouring C where
  ribbon _ := A
  coupon := fun
    | ⟨0, _⟩ => vertexMorphism A
    | ⟨1, _⟩ => vertexMorphism A
    | ⟨2, _⟩ => edgeMorphism A
    | ⟨3, _⟩ => edgeMorphism A
    | ⟨4, _⟩ => edgeMorphism A

theorem curveVelocity_arc (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun s => (toDisc (arc r s), (0 : ℝ))) s =
      (chartCoord (toDisc (arc r s)) !₂[0, 2 / 5], 0) := by
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖arc r x‖ ≤ 1 := fun x h => (norm_arc_lt r h).le
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => toDisc (arc r s)) (Icc 0 1) s :=
    (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn hb s hs).mdifferentiableWithinAt
      (by simp)
  unfold curveVelocity
  erw [(hd.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin
    hu.uniqueMDiffWithinAt]
  refine Prod.ext ?_ rfl
  exact (mfderivWithin_toDisc_comp (contDiff_arc r) hb hs hu 1).trans
    (congrArg (discVector _) (fderiv_arc r s))

theorem squareDeriv_square (c : Fin 5) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (v : ℝ × ℝ) :
    squareDeriv (fun q => toDisc (square c q)) q v =
      chartCoord (toDisc (square c q)) !₂[width c * v.1, v.2 / 5] :=
  (mfderivWithin_toDisc_comp (contDiff_square c) (fun _ h => (norm_square_lt c h).le) hq
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq) v).trans
      (congrArg (discVector _) (fderiv_square c q v))

/-- A leg is attached where its place lies on the base. -/
theorem isAttachedAt_arc (r : Fin 6) (c : Fin 5) (e top : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : e ≠ top) (h0 : place r = leftSide c + width c * x)
    (h1 : (2 * RibbonGraphB.level e - 1) / 5 = floor c + RibbonGraphB.level top / 5) :
    IsAttachedAt (fun s => (toDisc (arc r s), (0 : ℝ))) (fun _ => (0, 1))
      (fun q => toDisc (square c q)) e top x := by
  have hl : ∀ b : Bool, RibbonGraphB.level b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [RibbonGraphB.level]
  have hq : (x, RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := ⟨hx, hl top⟩
  have heq : arc r (RibbonGraphB.level e) = square c (x, RibbonGraphB.level top) := by
    simp only [arc, square, h0, h1]
  refine ⟨by simp [heq], ⟨0, 2, two_pos, ?_⟩, rfl⟩
  rw [curveVelocity_arc r (hl e), squareDeriv_square c hq, squareDeriv_square c hq, heq,
    Prod.smul_mk, smul_zero]
  refine Prod.ext ?_ rfl
  refine Eq.trans ?_ (chartCoord_combination _ _ _ _ _).symm
  have := chartCoord_combination (toDisc (square c (x, RibbonGraphB.level top)))
    (-RibbonGraphB.outward e) 0 !₂[0, 2 / 5] 0
  simp only [zero_smul, add_zero] at this
  rw [this]
  refine congrArg (chartCoord _) ?_
  ext i
  cases e <;> cases top <;> first
    | exact absurd rfl hne
    | (fin_cases i <;> norm_num [RibbonGraphB.outward])

/-- **The dumbbell**, on the disc without insertions. -/
abbrev network : Network (plainDisc (k := k) M) where
  graph := graph
  colouring := colouring (A := A)
  kind := kindOf M
  strand r s := (toDisc (arc r s), 0)
  framing _ _ := (0, 1)
  plaque c q := toDisc (square c q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r :=
    (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn fun _ h => (norm_arc_lt r h).le).prodMk
      contMDiffOn_const
  framing_continuousOn r := by
    have h1 : ContinuousOn
        (fun s : ℝ => (⟨toDisc (arc r s), 0⟩ : TangentBundle (𝓡∂ 2) Disc)) (Icc 0 1) :=
      (Bundle.contMDiff_zeroSection ℝ (fun x : Disc => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn fun _ h =>
          (norm_arc_lt r h).le).continuousOn
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := Disc)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
      (h1.prodMk (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  framing_independent r s hs := by
    erw [curveVelocity_arc r hs]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Prod.mk_eq_zero,
      smul_eq_mul, _root_.mul_one] at hab
    refine ⟨(smul_eq_zero.1 hab.1).resolve_right (discVector_ne_zero _ fun h => ?_),
      by simpa using hab.2⟩
    have := congrArg (fun v : Plane => v 1) h
    norm_num at this
  plaque_contMDiffOn c :=
    contMDiffOn_toDisc_comp (contDiff_square c).contDiffOn fun _ h => (norm_square_lt c h).le
  plaque_interior c q hq := by
    show toDisc (square c q) ∈ (𝓡∂ 2).interior Disc
    rw [ClosedBall.interior_eq, mem_ofPred_eq, val_toDisc (norm_square_lt c hq).le]
    exact norm_square_lt c hq
  plaque_positive c q hq := by
    refine (isPositivePair_iff (toDisc (square c q)) _ _).2 ?_
    erw [squareDeriv_square c hq, squareDeriv_square c hq, planeVector_discVector,
      planeVector_discVector]
    simp [area, width_pos c]
  plaque_injective c c' q hq q' hq' h :=
    square_inj hq hq' (toDisc_inj (norm_square_lt c hq).le (norm_square_lt c' hq').le h)
  strand_injective r r' s hs s' hs' h := by
    have h' := toDisc_inj (norm_arc_lt r hs).le (norm_arc_lt r' hs').le (congrArg Prod.fst h)
    have h0 : place r = place r' := congrArg (fun v : Plane => v 0) h'
    have h1 : (2 * s - 1) / 5 = (2 * s' - 1) / 5 := congrArg (fun v : Plane => v 1) h'
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), by linarith⟩
    simp only [place] at h0
    linarith
  strand_plaque r c s hs q hq h :=
    arc_eq_square hs hq (toDisc_inj (norm_arc_lt r hs).le (norm_square_lt c hq).le
      (congrArg Prod.fst h))
  legs_attached c top := by
    fin_cases c <;> cases top
    all_goals first
      | exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil,
          fun _ hx => absurd hx List.not_mem_nil, List.Forall₂.nil⟩
      | (refine ⟨[1 / 7, 1 / 2, 6 / 7], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
          .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩ <;>
        refine isAttachedAt_arc _ _ false true (by norm_num) (by decide) ?_ ?_ <;>
        norm_num [place, leftSide, width, floor, RibbonGraphB.level])
      | (refine ⟨[2 / 9, 7 / 9], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
          .cons ?_ (.cons ?_ .nil)⟩ <;>
        refine isAttachedAt_arc _ _ true false (by norm_num) (by decide) ?_ ?_ <;>
        norm_num [place, leftSide, width, floor, RibbonGraphB.level])

theorem isPlanar (r : Fin 6) : (network (k := k) M).IsPlanar r := fun p => p.elim

/-- The fragments are put together by the rules. -/
theorem isAssembled : (network (k := k) M).IsAssembled := by
  refine ⟨fun c => ?_, fun b => b.elim, fun b => b.elim, fun b => b.elim, fun c i r h => ?_, ?_⟩
  · fin_cases c
    · exact ⟨[], [(0 : Fin 6), 1, 2], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[], [(3 : Fin 6), 4, 5], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[(0 : Fin 6), 1], [], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[(2 : Fin 6), 3], [], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[(4 : Fin 6), 5], [], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · have hE : (network (k := k) M).EndsAtEdge r := by
      have : ∀ r : Fin 6, ∃ c : Fin 5, 2 ≤ (c : ℕ) ∧ (r, true) ∈ graph.legs c false := by decide
      obtain ⟨c, hc, hr⟩ := this r
      refine ⟨c, ?_, hr⟩
      fin_cases c <;> first | rfl | exact absurd hc (by decide)
    fin_cases c <;> exact hE
  · intro r e
    constructor
    · rintro ⟨-, h⟩
      have : ∀ (r : Fin 6) (e : Bool), ∃ c top, (r, e) ∈ graph.legs c top := by decide
      obtain ⟨c, top, hc⟩ := this r e
      exact absurd hc (h c top)
    · rintro ⟨-, ⟨p, -, -⟩ | ⟨b, -⟩⟩
      · exact p.elim
      · exact b.elim

/-- It is placed in the slice as prescribed, in any region. -/
theorem isPlacedIn (h : (plainDisc (k := k) M).carrier → ℝ) :
    (network (k := k) M).IsPlacedIn h := by
  refine ⟨fun r _ => ⟨fun _ _ => rfl, fun s hs => ?_⟩, fun _ _ _ _ _ => rfl, fun b => b.elim,
    Empty.elim, Empty.elim, fun p => p.elim, fun p => p.elim⟩
  show toDisc (arc r s) ∈ (𝓡∂ 2).interior Disc
  rw [ClosedBall.interior_eq, mem_ofPred_eq, val_toDisc (norm_arc_lt r (Ioc_subset_Icc_self hs)).le]
  exact norm_arc_lt r (Ioc_subset_Icc_self hs)

end Network

end DefectTQFT.FRS.Dumbbell

end
