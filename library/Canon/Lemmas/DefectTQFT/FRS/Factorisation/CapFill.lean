/-
The figures in the caps of a cut as a figure inside the band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutClosed
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFill
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandParts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapWindow

/-!
# The figures in the caps

In each cap the field at the pole with the loop round it and the exit from the top of the loop,
which runs on the meridian to the band, are a figure inside the band of a band layout on the sheet
cut along the circle, with field charts, columns and twists at the two new insertions.

## Main results

* `DefectTQFT.FRS.BandLayout.exists_capFill`: the figure.

## Main definitions

* `DefectTQFT.FRS.BandFill.IsCap`: what the figure is.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The height on the band of the point at the distance `y` from the pole on the exit from the cap
glued on the side `b`. -/
def capTop (r l : ℝ) (b : Bool) (y : ℝ) : ℝ :=
  side (!b) * (√(1 - (l * y) ^ 2) / (r / 2))

theorem half_mul_capTop {r : ℝ} (hr : r ≠ 0) (l : ℝ) (b : Bool) (y : ℝ) :
    r / 2 * capTop r l b y = side (!b) * √(1 - (l * y) ^ 2) := by
  rw [capTop]
  field_simp

theorem side_mul_capTop (r l : ℝ) (b : Bool) (y : ℝ) :
    side b * capTop r l b y = -(√(1 - (l * y) ^ 2) / (r / 2)) := by
  cases b <;> simp [capTop, side]

theorem continuous_capTop (r l : ℝ) (b : Bool) : Continuous (capTop r l b) :=
  continuous_const.mul ((continuous_const.sub
    ((continuous_const.mul continuous_id).pow 2)).sqrt.div_const _)

/-- Between two points of an exit the heights lie on the exit. -/
theorem exists_capTop_eq (r l : ℝ) (b : Bool) {p q a : ℝ} (hpq : p ≤ q)
    (ha : a ∈ uIcc (capTop r l b p) (capTop r l b q)) :
    ∃ y ∈ Icc p q, capTop r l b y = a := by
  obtain ⟨y, hy, e⟩ := intermediate_value_uIcc (continuous_capTop r l b).continuousOn ha
  rw [uIcc_of_le hpq] at hy
  exact ⟨y, hy, e⟩

theorem capPlace_injective : Function.Injective CapPiece.place := fun i i' h => by
  have h3 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  fin_cases i <;> fin_cases i' <;> first
    | rfl
    | (exfalso; simp [CapPiece.place] at h0 h1; done)
    | (exfalso; simp [CapPiece.place] at h0 h1; linarith)

/-- The middle ray at the top of the loop in a cap. -/
def capExit : Fin (CapPiece.size false 1) :=
  ⟨1, by simp [CapPiece.size]⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {hf : IsCircleCollar X f ε} {D : Double X}

/-- The figures in the caps at the scale `l`: their places are, by `e`, the sites of the two
windows, at the bottom the field and the pair of the new insertion with the link between them, at
the others one rectangle, between them run the segments of the loop, and the exits from the tops
are on the meridians. -/
structure BandFill.IsCap {B : BandLayout hf D} {Y : CircleCut X f ε i j i' j' φ φ'}
    {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F : BandFill B (B.cutPart Y) hc)
    (l : ℝ) (e : F.Inner ≃ Bool × Fin 4) : Prop where
  carrier_eq : F.carrier = Y.capNet B.width l B.layout.carrier
  line_eq : ∀ b, F.line b = fun a => Y.meridian (!b) (B.width / 2 * a)
  top_eq : ∀ b, F.top b = capTop B.width l b (5 + CapPiece.apexHeight 1)
  exit_eq : ∀ b, e (F.exit b).1 = (!b, 1)
  point_eq : ∀ n, F.point n = Y.capFrame l (e n).1 (CapPiece.place (e n).2)
  marks_eq : ∀ n, F.marks n = if (e n).2 = 0 then {Y.bulkEquiv (Sum.inr (e n).1)} else ∅
  twists : ∀ n, (F.piece n).part.HasTwists
  out_eq : ∀ n j, (F.piece n).out j = decide ((e n).2 = 0 ∨ (e n).2 = 1)
  plaque_eq : ∀ n, (e n).2 ≠ 0 → ∀ d, ∀ q ∈ unitSquare, (F.piece n).part.plaque d q =
    Y.capFrame l (e n).1 (CapPiece.place (e n).2 +
      boxSquare (CapPiece.apexWidth (e n).2) (CapPiece.apexHeight (e n).2) 1 1 q)
  isEmpty_inner : ∀ n, (e n).2 ≠ 0 → IsEmpty (F.piece n).part.Inner
  plaque_field : ∀ n, (e n).2 = 0 → ∀ d, ∃ field : Bool,
    (F.piece n).part.kind d = (if field then .bulkField (Y.bulkEquiv (Sum.inr (e n).1))
      else .pair (Y.bulkEquiv (Sum.inr (e n).1))) ∧
    ∀ q ∈ unitSquare, (F.piece n).part.plaque d q = Y.capFrame l (e n).1 (affineSquare
      (CapPiece.fieldCorner field) (CapPiece.fieldBase field) (CapPiece.fieldSide field) q)
  core_vertical : ∀ n, (e n).2 = 0 → ∀ above r₀,
    (F.piece n).part.IsVertical (Y.bulkEquiv (Sum.inr (e n).1)) above r₀ →
    EqOn ((F.piece n).part.core r₀) (fun s => Y.capFrame l (e n).1 (CapPiece.fieldMap
      ((if above then 1 else 3) * (9 / 10 + s / 10), 9 / 10 + s / 10))) (Icc 0 1)
  core_link : ∀ n, (e n).2 = 0 → ∀ r₀, (∀ p above, ¬ (F.piece n).part.IsVertical p above r₀) →
    EqOn ((F.piece n).part.core r₀)
      (fun s => Y.capFrame l (e n).1 (CapPiece.loop (CapPiece.linkTime s))) (Icc 0 1)
  exists_segments : ∃ g : F.InnerSeg ≃ Bool × Fin 4, ∀ σ, F.curve σ =
    Y.capFrame l (g σ).1 ∘ fun s => CapPiece.loop (CapPiece.segTime false (g σ).2 s)

/-- **The figures in the caps as a figure in the band of a band layout.** -/
theorem BandLayout.exists_capFill (B : BandLayout hf D)
    (Y : CircleCut X f ε i j i' j' φ φ') (D' : Double Y.sheet) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 32) (hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source) :
    ∃ (F : BandFill B (B.cutPart Y) hc) (e : F.Inner ≃ Bool × Fin 4)
      (Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier) (O : Y.sheet.Bulk → Set (ℝ × ℝ)),
      F.IsCap l e ∧
      (∀ b ∉ range (B.cutPart Y).bulk, IsFieldChart b (Φ b) (O b)) ∧
      (∀ b ∉ range (B.cutPart Y).bulk, ∀ b' ∉ range (B.cutPart Y).bulk, b ≠ b' →
        Disjoint (Φ b '' O b) (Φ b' '' O b')) ∧
      (∀ b ∉ range (B.cutPart Y).bulk, Disjoint (Φ b '' O b) (B.cutPart Y).toPart.target) ∧
      (∀ n, ∀ b ∈ F.marks n, (F.piece n).part.HasColumns D' b (Φ b) (O b)) ∧
      ∀ c, Φ (Y.bulkEquiv (Sum.inr c)) = Y.capFrame l c ∘ CapPiece.fieldMap := by
  set r := B.width with hr_def
  have hr := B.width_pos
  have hr3 := B.width_mul
  obtain ⟨hε, hε1⟩ := hf.width
  set G := B.layout.carrier
  set G' := Y.capNet r l G with hG'
  set P := B.cutPart Y
  set Ψ : Bool → Plane → Y.sheet.carrier := Y.capFrame l
  set pl : Bool → Y.sheet.Bulk := fun c => Y.bulkEquiv (Sum.inr c) with hpl
  have hpl_inj : Function.Injective pl := Y.bulkEquiv.injective.comp Sum.inr_injective
  have hplace : ∀ i, CapPiece.place i ∈ CapPiece.box := fun i => by
    rw [← CapPiece.loop_vertexAngle]; exact CapPiece.loop_mem_box _
  have hbox0 : (0 : Plane) ∈ CapPiece.box :=
    show (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 ∧ (0 : ℝ) ∈ Ioo (-2 : ℝ) 8 from
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hrest : ∀ x, P.toPart x = Y.rest x := fun x => by
    show (Y.restPart hf) x = Y.rest x
    rw [Y.coe_restPart]
  have hne : ∀ {x}, x ∈ B.outside → x ∉ f '' equator := fun hx he => hx
    (IsCircleCollar.equator_subset_bandSet (f := f) (r := r) (by norm_num : (0 : ℝ) ≤ 1 / 4) he)
  have hsrc : ∀ {x}, x ∈ B.outside → x ∈ P.toPart.source := fun hx =>
    (B.source_cutPart Y).symm ▸ hx
  have htgt : ∀ {y}, y ∈ P.toPart.target → ∃ x ∈ B.outside, Y.rest x = y := fun {y} hy => by
    obtain ⟨x, hx, rfl⟩ := P.toPart.image_source_eq_target.ge hy
    exact ⟨x, (B.source_cutPart Y).subset hx, (hrest x).symm⟩
  have hmemt : ∀ {x}, x ∈ B.outside → Y.rest x ∈ P.toPart.target := fun {x} hx =>
    hrest x ▸ P.toPart.map_source (hsrc hx)
  have hnt : ∀ c, ∀ z ∈ CapPiece.box, Ψ c z ∉ P.toPart.target := fun c z hz h => by
    obtain ⟨x, hx, e⟩ := htgt h
    exact Y.capFrame_ne_rest hε hl hl' hz (hne hx) e.symm
  have heq : ∀ {c c' z w}, z ∈ CapPiece.box → w ∈ CapPiece.box → Ψ c z = Ψ c' w →
      c = c' ∧ z = w := fun hz hw e => (Y.capFrame_eq_iff hε hl hl' hz hw).1 e
  have hband : ∀ {s : ℝ} {q : ℝ × ℝ}, |q.2| < s → s ≤ 3 → r * |q.2| < 2 * ε := fun h h' =>
    IsCircleCollar.mul_abs_lt hr hr3 (h.le.trans h')
  have hcap : ∀ c, _ := fun c => CapPiece.exists_capPieces (P.mapCollar B.collar hc) D' (pl c)
    (Ψ := Ψ c) (G := G') (fun z hz => Y.isLocalDiffeomorphAt_capFrame hε hl hl' c hz)
    (fun z hz w hw e => (heq hz hw e).2)
    (fun z hz => Y.isPositivePair_capFrame hε hl hl' c hz)
    ((Y.capFrame_zero l c).trans (Y.bulk_new c).1.symm)
    (Y.exists_bulkVec_capFrame hε hl hl' c)
    (fun z hz => Y.capFrame_mem_interior hε hl hl' hz)
    (fun z hz => Manifold.collarTwist_of_notMem_range (fun h => hnt c z hz (by
      obtain ⟨p, hp⟩ := h
      exact hp ▸ P.toPart.map_source (hc (mem_range_self p)))) _)
    (fun z hz => Y.capFrame_mem_capNet_iff hf hr hr3 hl hl' G hz)
  choose disc θ U O₀ Pc cur slot hdisc hap hout hslota hfield hplaque hcurve hfc hfU hcol hvert
    hlink htw hray hR hexmem
    hslot hrange hdir hsm hreg hinj hpt hvel himg hcov htail using hcap
  -- the exits
  set aC : Bool → ℝ := fun c => (Pc c 1).a capExit with haC
  set R : Bool → ℝ := fun c => (disc c 1).radius with hRdef
  have haR : ∀ c, aC c ∈ Ioo 0 (R c) := fun c => (Pc c 1).a_mem capExit
  have hly : ∀ {y : ℝ}, 0 ≤ y → y ≤ 8 → l * y < 1 ∧ 0 ≤ l * y := fun {y} h h' =>
    ⟨by nlinarith, mul_nonneg hl.le h⟩
  have hrad : ∀ {y : ℝ}, 0 ≤ y → y ≤ 8 → 0 < 1 - (l * y) ^ 2 := fun {y} h h' => by
    obtain ⟨h1, h2⟩ := hly h h'
    nlinarith
  set top : Bool → ℝ := fun b => capTop r l b (5 + aC (!b)) with htop
  set Ln : Bool → ℝ → Y.sheet.carrier := fun b a => Y.meridian (!b) (r / 2 * a) with hLn
  have hline : ∀ b, ∀ ρ ∈ Icc 0 (R (!b)),
      (disc (!b) 1).rayCurve (θ (!b) 1) capExit ρ = Ln b (capTop r l b (5 + ρ)) := fun b ρ hρ => by
    refine (hray _ ρ hρ).trans ?_
    refine (Y.capFrame_exit hl.le (by linarith [hρ.1]) (hly (by linarith [hρ.1])
      (by linarith [hρ.2, hR (!b)])).1.le).trans ?_
    rw [hLn]
    exact congrArg _ (half_mul_capTop hr.ne' l b _).symm
  have htoplt : ∀ b, side b * top b < 1 / 4 := fun b => by
    rw [htop, side_mul_capTop]
    linarith [div_nonneg (sqrt_nonneg (1 - (l * (5 + aC (!b))) ^ 2)) (half_pos hr).le]
  have hT : ∀ c, √(1 - (l * (5 + aC c)) ^ 2) ≤ √(1 - (5 * l) ^ 2) ∧
      √(1 - (5 * l) ^ 2) < 1 := fun c =>
    ⟨sqrt_le_sqrt (by nlinarith [(haR c).1, mul_pos (mul_pos hl hl) (haR c).1]),
    (CircleCut.exitHeight_mem hl hl').2⟩
  -- the heights of a line on its meridian
  have hspan : ∀ b, ∀ a ∈ bandLineSpan top b, |r / 2 * a| < 1 ∧
      -(r / 2) < side (!b) * (r / 2 * a) ∧
      side (!b) * (r / 2 * a) ≤ √(1 - (l * (5 + aC (!b))) ^ 2) := fun b a ⟨h1, h2⟩ => by
    rw [htop, side_mul_capTop, ← neg_div, div_le_iff₀ (half_pos hr)] at h1
    have e : side (!b) * (r / 2 * a) = -(side b * a * (r / 2)) := by rw [side_not]; ring
    have hlow : -(r / 2) < side (!b) * (r / 2 * a) := by rw [e]; nlinarith [half_pos hr]
    have hup : side (!b) * (r / 2 * a) ≤ √(1 - (l * (5 + aC (!b))) ^ 2) := by
      rw [e]; linarith
    refine ⟨?_, hlow, hup⟩
    rw [← abs_side_mul (!b), abs_lt]
    exact ⟨by nlinarith, hup.trans_lt ((hT _).1.trans_lt (hT (!b)).2)⟩
  have hdom : ∀ b, ∀ a ∈ bandLineSpan top b, -ε < side (!b) * (r / 2 * a) := fun b a ha => by
    linarith [(hspan b a ha).2.1]
  have hmeet : ∀ b, ∀ a ∈ bandLineSpan top b, ∀ c, ∀ z ∈ CapPiece.box, Ψ c z = Ln b a →
      c = (!b) ∧ z = !₂[0, z 1] ∧ 5 + aC (!b) ≤ z 1 ∧ a = capTop r l b (z 1) := by
    intro b a ha c z hz e
    obtain ⟨rfl, h0, h1, hs⟩ :=
      Y.capFrame_eq_meridian hε hl hl' hz (hspan b a ha).1 (hdom b a ha) e
    refine ⟨rfl, by ext i; fin_cases i <;> simp [h0], ?_, ?_⟩
    · have hle := (hspan b a ha).2.2
      rw [hs, sqrt_le_sqrt_iff (hrad (by linarith [(haR (!b)).1])
        (by linarith [(haR (!b)).2, hR (!b)])).le] at hle
      have hsq : (l * (5 + aC (!b))) ^ 2 ≤ (l * z 1) ^ 2 := by linarith
      rw [sq_le_sq₀ (mul_nonneg hl.le (by linarith [(haR (!b)).1])) (mul_nonneg hl.le h1)] at hsq
      exact le_of_mul_le_mul_left hsq hl
    · have hr' : r ≠ 0 := hr.ne'
      rw [capTop, ← hs]
      cases b <;> simp [side] <;> field_simp
  have hLn_mem : ∀ b, ∀ a ∈ bandLineSpan top b, Ln b a ∈ G' := fun b a ha => by
    obtain ⟨-, h1, h2⟩ := hspan b a ha
    refine Or.inr (mem_iUnion.2 ⟨!b, Or.inl ⟨_, ?_, rfl⟩⟩)
    rw [CircleCut.mem_meridianDomain_iff _ (by linarith [(CircleCut.exitHeight_mem hl hl').1])]
    exact ⟨h1.le, h2.trans (hT _).1⟩
  have hno : ∀ b, ∀ a ∈ bandLineSpan top b, ∀ c i, Ψ c (CapPiece.place i) ≠ Ln b a := by
    intro b a ha c i e
    obtain ⟨-, hz, h5, -⟩ := hmeet b a ha c _ (hplace i) e
    have h0 := congrArg (fun z : Plane => z 0) hz
    have := (haR (!b)).1
    fin_cases i <;> simp [CapPiece.place] at h0 h5 <;> linarith
  -- an old point of a line
  have hold : ∀ b a, side b * a ∈ Ioc (0 : ℝ) 1 → Ln b a =
      Y.rest (bandMap f r (sideAngle b, a)) := fun b a ⟨h1, h2⟩ => by
    show Y.meridian (!b) (r / 2 * a) = _
    rw [Y.meridian_eq_rest hf
      (by rw [side_not]; nlinarith [mul_pos (half_pos hr) h1])
      (by rw [abs_mul, abs_of_pos (half_pos hr), ← abs_side_mul b a, abs_of_pos h1]
          nlinarith), capAngle_not]
    rfl
  have hmiss : ∀ b, ∀ a ∈ bandLineSpan top b, side b * a ≤ 1 / 4 → Ln b a ∉ P.toPart.target :=
    fun b a ha hle h => by
      obtain ⟨x, hx, e⟩ := htgt h
      obtain ⟨hneg, rfl⟩ :=
        (Y.rest_eq_meridian_iff (hspan b a ha).1 (hdom b a ha) (hne hx)).1 e
      rw [side_not] at hneg
      refine hx (bandMap_mem_bandSet f r (q := (capAngle (!b), a)) ?_)
      show |a| ≤ 1 / 4
      rw [← abs_side_mul b, abs_of_pos (by nlinarith [half_pos hr])]
      exact hle
  have hplace_iff : ∀ b, b ∈ range P.bulk ↔
      ∀ n : Bool × Fin 4, b ∉ (if n.2 = 0 then {pl n.1} else (∅ : Set Y.sheet.Bulk)) := fun b => by
    obtain ⟨x, rfl⟩ := Y.bulkEquiv.surjective b
    rcases x with p | c
    · refine iff_of_true ⟨p, rfl⟩ fun n h => ?_
      split_ifs at h
      · exact Sum.inl_ne_inr (Y.bulkEquiv.injective h)
      · exact h
    · exact iff_of_false (Y.bulkEquiv_inr_notMem_range hf c) fun h => h (c, 0) rfl
  set Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier :=
    Function.extend pl (fun c => Ψ c ∘ CapPiece.fieldMap) fun _ => Ψ false ∘ CapPiece.fieldMap
    with hΦ
  set O : Y.sheet.Bulk → Set (ℝ × ℝ) := Function.extend pl O₀ fun _ => ∅ with hO
  have hΦc : ∀ c, Φ (pl c) = Ψ c ∘ CapPiece.fieldMap := fun c => hpl_inj.extend_apply _ _ c
  have hOc : ∀ c, O (pl c) = O₀ c := fun c => hpl_inj.extend_apply _ _ c
  have hnew : ∀ b ∉ range P.bulk, ∃ c, pl c = b := fun b hb => by
    obtain ⟨x, rfl⟩ := Y.bulkEquiv.surjective b
    rcases x with p | c
    exacts [absurd ⟨p, rfl⟩ hb, ⟨c, rfl⟩]
  have hfsub : ∀ c, (Ψ c ∘ CapPiece.fieldMap) '' O₀ c ⊆ Ψ c '' CapPiece.box := fun c =>
    (hfU c).trans (hdisc c 0).2.2.2
  have himgne : ∀ {c c'}, c ≠ c' → Disjoint (Ψ c '' CapPiece.box) (Ψ c' '' CapPiece.box) :=
    fun {c c'} h => disjoint_left.2 fun _ ⟨z, hz, e⟩ ⟨z', hz', e'⟩ =>
      h (heq hz hz' (e.trans e'.symm)).1
  let F : BandFill B P hc :=
    { source_eq := B.source_cutPart Y
      carrier := G'
      boundary_subset := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := htgt (P.boundary_target hy)
        have hb : x ∈ (𝓡∂ 2).boundary X.carrier :=
          ((Y.rest_smooth x (hne hx)).2.2).1 hy
        exact (Y.rest_mem_capNet_iff hf hr hr3 hl hl' B.band hx).2 (B.layout.boundary_subset hb)
      faces := (Y.faces_capNet hf hr hr3 hl hl' B.layout.isClosed_carrier B.band
        B.layout.faces).2
      mem_iff := fun x hx => by
        rw [hrest]
        exact Y.rest_mem_capNet_iff hf hr hr3 hl hl' B.band hx
      Inner := Bool × Fin 4
      size := fun n => CapPiece.size false n.2
      point := fun n => Ψ n.1 (CapPiece.place n.2)
      disc := fun n => disc n.1 n.2
      angle := fun n => θ n.1 n.2
      region := fun n => U n.1 n.2
      marks := fun n => if n.2 = 0 then {pl n.1} else ∅
      piece := fun n => Pc n.1 n.2
      centre := fun n => (hdisc n.1 n.2).1
      injective_point := fun n n' e => by
        obtain ⟨h, h'⟩ := heq (hplace _) (hplace _) e
        exact Prod.ext h (capPlace_injective h')
      star := fun n => (hdisc n.1 n.2).2.1
      region_apart := fun n n' h => by
        by_cases hc' : n.1 = n'.1
        · obtain ⟨c, i⟩ := n
          obtain ⟨c', i'⟩ := n'
          obtain rfl : c = c' := hc'
          exact (hap c i i' fun hh => h (by rw [hh])).1
        · exact (himgne hc').mono (hdisc n.1 n.2).2.2.2 (hdisc n'.1 n'.2).2.2.2
      region_outside := fun n => disjoint_left.2 fun y hy => by
        obtain ⟨z, hz, rfl⟩ := (hdisc n.1 n.2).2.2.2 hy
        exact hnt _ z hz
      disc_outside := fun n => disjoint_left.2 fun y hy => by
        obtain ⟨z, hz, rfl⟩ := (hdisc n.1 n.2).2.2.1 hy
        exact hnt _ z hz
      bulk_iff := hplace_iff
      bulk_unique := fun n n' b h h' => by
        split_ifs at h with h0
        · split_ifs at h' with h0'
          · exact Prod.ext (hpl_inj (h.symm.trans h')) (h0.trans h0'.symm)
          · exact h'.elim
        · exact h.elim
      InnerSeg := Bool × Fin 4
      curve := fun σ => cur σ.1 σ.2
      slot := fun z => ⟨(z.1.1, (slot z.1.1 (z.1.2, z.2)).1), (slot z.1.1 (z.1.2, z.2)).2⟩
      exit := fun b => ⟨(!b, 1), capExit⟩
      slot_injective := by
        rintro ⟨⟨c, σ⟩, e⟩ ⟨⟨c', σ'⟩, e'⟩ h
        have h' := congrArg (fun s : Σ n : Bool × Fin 4, Fin (CapPiece.size false n.2) =>
          ((s.1.1, ⟨s.1.2, s.2⟩) : Bool × Σ i, Fin (CapPiece.size false i))) h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        obtain rfl : c = c' := h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hslot c h2)
        rfl
      exit_injective := fun b b' h => by
        have := congrArg Prod.fst (Sigma.mk.inj_iff.1 h).1
        simpa using this
      range_slot := by
        ext ⟨⟨c, i⟩, j⟩
        constructor
        · rintro ⟨⟨⟨c', σ⟩, e⟩, h⟩ ⟨b, hb⟩
          have h' := congrArg (fun s : Σ n : Bool × Fin 4, Fin (CapPiece.size false n.2) =>
            ((s.1.1, ⟨s.1.2, s.2⟩) : Bool × Σ i, Fin (CapPiece.size false i))) (h.trans hb.symm)
          exact (hrange c').subset (mem_range_self (σ, e)) (Prod.mk.inj h').2
        · intro h
          obtain ⟨⟨σ, e⟩, hσ⟩ := (hrange c).ge (show
            (⟨i, j⟩ : Σ i, Fin (CapPiece.size false i)) ≠ ⟨1, capExit⟩ from
            fun hh => h ⟨!c, by obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hh; simp [eq_of_heq hh]⟩)
          refine ⟨((c, σ), e), ?_⟩
          show (⟨(c, (slot c (σ, e)).1), (slot c (σ, e)).2⟩ :
            Σ n : Bool × Fin 4, Fin (CapPiece.size false n.2)) = _
          rw [hσ]
      smooth := fun σ => hsm σ.1 σ.2
      regular := fun σ => hreg σ.1 σ.2
      injective := fun σ σ' s hs s' hs' e => by
        obtain ⟨z, ⟨hz, -⟩, ez⟩ := himg σ.1 σ.2 (mem_image_of_mem _ hs)
        obtain ⟨z', ⟨hz', -⟩, ez'⟩ := himg σ'.1 σ'.2 (mem_image_of_mem _ hs')
        obtain ⟨c, τ⟩ := σ
        obtain ⟨c', τ'⟩ := σ'
        obtain ⟨rfl, -⟩ := heq hz hz' (ez.trans (e.trans ez'.symm))
        obtain ⟨rfl, rfl⟩ := hinj c τ τ' s hs s' hs' e
        exact ⟨rfl, rfl⟩
      curve_mem := fun σ s hs => by
        obtain ⟨z, ⟨hz, hnet, -, hpl'⟩, e⟩ := himg σ.1 σ.2 (mem_image_of_mem _ hs)
        rw [← e]
        refine ⟨(Y.capFrame_mem_capNet_iff hf hr hr3 hl hl' G hz).2 hnet,
          Y.capFrame_mem_interior hε hl hl' hz, fun ⟨n, hn⟩ => hpl' ⟨n.2, ?_⟩, hnt _ z hz⟩
        exact (heq (hplace _) hz hn).2
      curve_point := fun σ e => hpt σ.1 σ.2 e
      velocity := fun σ e => hvel σ.1 σ.2 e
      directed := fun σ e => hdir σ.1 σ.2 e
      tail := fun n σ s hs hm => by
        obtain ⟨c, i⟩ := n
        obtain ⟨c', τ⟩ := σ
        obtain ⟨z, ⟨hz, -⟩, ez⟩ := himg c' τ (mem_image_of_mem _ hs)
        obtain ⟨z', hz', ez'⟩ := (hdisc c i).2.2.1 hm
        obtain ⟨rfl, -⟩ := heq hz hz' (ez.trans ez'.symm)
        obtain ⟨e, j, hj, h⟩ := htail c' i τ s hs hm
        refine ⟨e, j, ?_, h⟩
        show (⟨(c', (slot c' (τ, e)).1), (slot c' (τ, e)).2⟩ :
          Σ n : Bool × Fin 4, Fin (CapPiece.size false n.2)) = _
        rw [hj]
      top := top
      top_lt := htoplt
      line := Ln
      line_smooth := fun b a ha =>
        (Y.contMDiffAt_meridian (hspan b a ha).1 (hdom b a ha)).comp a
          (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
      line_regular := fun b a ha h => by
        have e := Net.mfderivWithin_comp_apply_one (J := univ) (I := univ) (s := a)
          (ψ := fun x : ℝ => r / 2 * x)
          ((Y.contMDiffAt_meridian (hspan b a ha).1 (hdom b a ha)).mdifferentiableAt
            (by simp)).mdifferentiableWithinAt
          ((hasDerivAt_id a).const_mul (r / 2)).hasDerivWithinAt univ_mem
          (uniqueDiffOn_univ a trivial)
        rw [mfderivWithin_univ, mfderivWithin_univ] at e
        exact smul_ne_zero (by rw [_root_.mul_one]; exact (half_pos hr).ne')
          (Y.regular_meridian (hspan b a ha).1 (hdom b a ha))
          (e.symm.trans h)
      line_injective := fun b b' a ha a' ha' e => by
        obtain ⟨h1, h2⟩ := Y.cap_injective _ _ _ _
          (CircleCut.annulusPoint_mem_sphereCap (hspan b a ha).1 (hdom b a ha))
          (CircleCut.annulusPoint_mem_sphereCap (hspan b' a' ha').1 (hdom b' a' ha')) e
        exact ⟨Bool.not_inj h1, mul_left_cancel₀ (half_pos hr).ne'
          (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2)⟩
      line_mem := fun b a ha => ⟨hLn_mem b a ha, (Y.cap_positive _ _
        (CircleCut.annulusPoint_mem_sphereCap (hspan b a ha).1 (hdom b a ha))).1,
        fun ⟨n, hn⟩ => hno b a ha n.1 n.2 hn⟩
      line_ne_curve := fun b a ha σ s hs e => by
        obtain ⟨z, ⟨hz, -, hz0, -⟩, e'⟩ := himg σ.1 σ.2 (mem_image_of_mem _ hs)
        obtain ⟨-, hzv, h5, -⟩ := hmeet b a ha σ.1 z hz (e'.trans e.symm)
        exact hz0 ⟨by rw [hzv]; simp, by linarith [(haR (!b)).1]⟩
      line_outside := hmiss
      line_old := fun b a ha => by
        rw [hold b a ⟨by linarith [ha.1], ha.2.le⟩, hrest, BandLayout.arc, arcPoint,
          crossingAngle_eq_sideAngle (b := b) (by linarith [ha.1])]
      exit_out := fun b => (hout _ _ _).trans (by simp)
      exit_point := fun b => (hline b _ (Ioo_subset_Icc_self (haR _))).symm
      exit_velocity := fun b => by
        have ha := Ioo_subset_Icc_self (haR (!b))
        set y := 5 + aC (!b) with hy
        have hy0 : 0 < y := by linarith [(haR (!b)).1]
        have hS := sqrt_pos.2 (hrad hy0.le (by linarith [(haR (!b)).2, hR (!b)]))
        set d := l * (l * y) / (√(1 - (l * y) ^ 2) * (r / 2)) with hd_def
        have hd : 0 < d := by positivity
        have hE : HasDerivAt (fun ρ => capTop r l b (5 + ρ)) (side b * d) (aC (!b)) := by
          have h1 : HasDerivAt (fun ρ => 1 - (l * (5 + ρ)) ^ 2) (-(2 * (l * y) * l)) (aC (!b)) :=
            ((((hasDerivAt_id (aC (!b))).const_add 5).const_mul l).fun_pow 2).const_sub 1
              |>.congr_deriv (by simp [hy])
          refine (((h1.sqrt (hrad hy0.le (by linarith [(haR (!b)).2, hR (!b)])).ne').div_const
            (r / 2)).const_mul (side (!b))).congr_deriv ?_
          rw [hd_def, side_not]
          field_simp
          rw [← hy]
          ring
        have htopspan : top b ∈ bandLineSpan top b :=
          ⟨le_rfl, (htoplt b).trans (by norm_num)⟩
        have he : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((disc (!b) 1).rayCurve (θ (!b) 1) capExit)
            (Icc 0 (R (!b))) (aC (!b)) =
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ln b ∘ fun ρ => capTop r l b (5 + ρ))
              (Icc 0 (R (!b))) (aC (!b)) :=
          mfderivWithin_congr (fun x hx => hline b x hx) (hline b _ ha)
        refine ⟨d⁻¹, inv_pos.2 hd, ?_⟩
        show side b • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ln b) (top b) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)) = d⁻¹ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
              ((disc (!b) 1).rayCurve (θ (!b) 1) capExit) (Icc 0 (R (!b))) (aC (!b)) (1 : ℝ) :
                EuclideanSpace ℝ (Fin 2))
        rw [he]
        refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => d⁻¹ • v)
          (Net.mfderivWithin_comp_apply_one (J := univ) (ψ := fun ρ => capTop r l b (5 + ρ))
            (show MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ln b) univ (top b) from
              (((Y.contMDiffAt_meridian (hspan b _ htopspan).1 (hdom b _ htopspan)).comp (top b)
                (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt
                (by simp)).mdifferentiableWithinAt)
            hE.hasDerivWithinAt univ_mem
            (uniqueDiffOn_Icc ((haR _).1.trans (haR _).2) _ ha))).symm
        rw [mfderivWithin_univ]
        exact ((smul_smul _ _ _).trans (congrArg (· • _) (by field_simp))).symm
      exit_tail := fun n b a ha hmem => by
        obtain ⟨c, i⟩ := n
        obtain ⟨z, hz, e⟩ := (hdisc c i).2.2.1 hmem
        obtain ⟨rfl, hzv, h5, hay⟩ := hmeet b a ha c z hz e
        have h5' : 5 ≤ z 1 := by linarith [(haR (!b)).1]
        obtain ⟨rfl, hy⟩ := hexmem (!b) i (z 1) h5' (hzv ▸ hz)
          (show Ψ (!b) !₂[0, z 1] ∈ _ from hzv ▸ (e.symm ▸ hmem))
        have hρ : z 1 - 5 ∈ Icc (aC (!b)) (R (!b)) :=
          ⟨by linarith, show z 1 - 5 ≤ (disc (!b) 1).radius by linarith⟩
        refine ⟨capExit, rfl, z 1 - 5, hρ, ?_, fun a' ha' => ?_⟩
        · rw [hline b _ ⟨(haR _).1.le.trans hρ.1, hρ.2⟩, add_sub_cancel, ← hay]
        · rw [hay] at ha'
          obtain ⟨y', hy', rfl⟩ := exists_capTop_eq r l b h5 ha'
          refine ⟨y' - 5, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ?_⟩
          rw [hline b _ ⟨by linarith [hy'.1, (haR (!b)).1], by linarith [hy'.2, hρ.2]⟩,
            add_sub_cancel]
      cover := fun y hy hyt => by
        rcases hy with ⟨x, ⟨-, hx⟩, e⟩ | hy
        · refine absurd (e ▸ hmemt (x := x) ?_) hyt
          rintro ⟨q, hq, rfl⟩
          exact hx ⟨q, show |q.2| < 1 from hq.2.trans_lt (by norm_num), rfl⟩
        obtain ⟨c, ⟨s, hs, rfl⟩ | ⟨w, ⟨t, rfl⟩, rfl⟩⟩ := mem_iUnion.1 hy
        · obtain ⟨b, rfl⟩ : ∃ b, c = !b := ⟨!c, by simp⟩
          rw [CircleCut.mem_meridianDomain_iff (!b)
            (by linarith [(CircleCut.exitHeight_mem hl hl').1])] at hs
          set a := s / (r / 2) with ha
          have hsr : r / 2 * a = s := mul_div_cancel₀ _ (half_pos hr).ne'
          have hsa : side (!b) * s = -(r / 2 * (side b * a)) := by rw [← hsr, side_not]; ring
          have he : Y.meridian (!b) s = Ln b a := by rw [hLn]; exact congrArg _ hsr.symm
          have hle : side b * a ≤ 1 / 4 := by
            by_contra hgt
            have hgt' := not_le.1 hgt
            have h1 : side b * a ≤ 1 := by nlinarith [hs.1, half_pos hr]
            refine hyt (he ▸ hold b a ⟨by linarith, h1⟩ ▸ hmemt ?_)
            have habs : |a| = side b * a := by
              rw [← abs_side_mul b, abs_of_pos (by linarith)]
            have h := B.notMem_bandSet_of_abs_lt (s := 1 / 4) (a := a) (habs ▸ hgt')
              (by linarith)
            rwa [BandLayout.arc, arcPoint,
              crossingAngle_eq_sideAngle (b := b) (by linarith)] at h
          rcases le_or_gt (side b * top b) (side b * a) with h | h
          · exact Or.inr (Or.inr (Or.inr ⟨b, a, ⟨h, by linarith⟩, hle, he.symm⟩))
          have hu : a ∈ uIcc (capTop r l b 5) (capTop r l b (5 + aC (!b))) := by
            have h2 : side b * capTop r l b 5 ≤ side b * a := by
              rw [side_mul_capTop, ← neg_div, div_le_iff₀ (half_pos hr), mul_comm l]
              linarith [hs.2]
            rw [mem_uIcc]
            cases b <;> simp [side, htop] at h h2
            exacts [Or.inr ⟨h.le, h2⟩, Or.inl ⟨h2, h.le⟩]
          obtain ⟨y, hy, hya⟩ := exists_capTop_eq r l b (by linarith [(haR (!b)).1]) hu
          rw [he, ← hya]
          rcases hy.1.eq_or_lt with rfl | hy5
          · refine Or.inl ⟨(!b, 1), ?_⟩
            show _ = Ψ (!b) (CapPiece.place 1)
            have h := hline b 0 (left_mem_Icc.2 ((haR _).1.trans (haR _).2).le)
            rw [add_zero] at h
            rw [← h, ← (hdisc _ _).1]
            simp [Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]
          · refine Or.inr (Or.inl ⟨(!b, 1), capExit, y - 5,
              ⟨by linarith, ?_⟩, ?_⟩)
            · show y - 5 < aC (!b)
              rcases hy.2.eq_or_lt with rfl | h'
              · rw [← hya] at h
                exact absurd h (lt_irrefl _)
              · linarith
            · show _ = (disc (!b) 1).rayCurve (θ (!b) 1) capExit (y - 5)
              rw [hline b _ ⟨by linarith, by linarith [hy.2, (haR (!b)).2]⟩, add_sub_cancel]
        · by_cases hp : CapPiece.loop t ∈ range CapPiece.place
          · obtain ⟨i, hi⟩ := hp
            exact Or.inl ⟨(c, i), congrArg (Ψ c) hi.symm⟩
          · rcases hcov c _ ⟨CapPiece.loop_mem_box t, CapPiece.loop_mem_net t⟩ (fun ⟨h0, h5⟩ => by
                rw [CapPiece.loop_zero_apply, mul_eq_zero, or_iff_right two_ne_zero] at h0
                rw [CapPiece.loop_one_apply, CapPiece.height] at h5
                have hs := Real.sin_sq_add_cos_sq t
                have hsin : Real.sin t = 1 := by
                  rw [h0] at hs
                  nlinarith [Real.sin_le_one t]
                refine hp ⟨1, ?_⟩
                ext i
                fin_cases i <;> (simp [CapPiece.place, CapPiece.loop, h0, hsin]; try norm_num)) hp
              with ⟨i, j, ρ, hρ, e⟩ | ⟨σ, s, hs, e⟩
            exacts [Or.inr (Or.inl ⟨(c, i), j, ρ, hρ, e⟩),
              Or.inr (Or.inr (Or.inl ⟨(c, σ), s, hs, e⟩))] }
  have haC' : ∀ c, aC c = CapPiece.apexHeight 1 := fun c =>
    (hslota c 1 capExit).trans (CapPiece.slotRadius_exit false (Or.inr (by decide))
      (by simp [CapPiece.IsExit, capExit])).1
  refine ⟨F, Equiv.refl _, Φ, O,
    { carrier_eq := rfl
      line_eq := fun b => rfl
      top_eq := fun b => by show capTop r l b (5 + aC (!b)) = _; rw [haC']
      exit_eq := fun b => rfl
      point_eq := fun n => rfl
      marks_eq := fun n => rfl
      twists := fun n => htw _ _
      out_eq := fun n => hout _ _
      plaque_eq := fun n h0 => (hplaque _ _ h0).1
      isEmpty_inner := fun n h0 => (hplaque _ _ h0).2
      plaque_field := ?_
      core_vertical := ?_
      core_link := ?_
      exists_segments := ⟨Equiv.refl _, fun σ => hcurve σ.1 σ.2⟩ },
    fun b hb => ?_, fun b hb b' hb' hne' => ?_, fun b hb => ?_, fun n b hb => ?_, hΦc⟩
  on_goal 1 =>
    rintro ⟨c, i⟩ (rfl : i = 0)
    exact hfield c
  on_goal 1 =>
    rintro ⟨c, i⟩ (rfl : i = 0)
    exact hvert c
  on_goal 1 =>
    rintro ⟨c, i⟩ (rfl : i = 0)
    exact hlink c
  · obtain ⟨c, rfl⟩ := hnew b hb
    rw [hΦc, hOc]
    exact hfc c
  · obtain ⟨c, rfl⟩ := hnew b hb
    obtain ⟨c', rfl⟩ := hnew b' hb'
    rw [hΦc, hOc, hΦc, hOc]
    exact (himgne fun h => hne' (congrArg pl h)).mono (hfsub c) (hfsub c')
  · obtain ⟨c, rfl⟩ := hnew b hb
    rw [hΦc, hOc]
    exact disjoint_left.2 fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hfsub c hy
      exact hnt c z hz
  · obtain ⟨c, i⟩ := n
    change b ∈ (if i = 0 then {pl c} else ∅) at hb
    split_ifs at hb with h0
    · obtain rfl : b = pl c := hb
      subst h0
      rw [hΦc, hOc]
      exact hcol c
    · exact hb.elim

end DefectTQFT.FRS

end
