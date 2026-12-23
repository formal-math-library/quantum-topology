import Canon.Lemmas.FurtherTheory.CellModuleDimension
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep

/-!
# The dimensions of the lowest weight modules of the annular Temperley–Lieb category

Jones counts the annular tangles that span the modules of each lowest weight and so finds their
dimensions at the circle with `2 m` points: `(2 m).choose (m - k)` for lowest weight `k ≥ 1` and any
`k`-th root of unity, `(2 m).choose m` for a positive double loop, half of it when the double loop
vanishes. Here the same numbers are proved for `AnnularTL.Invariant.LowestWeightModule`. Each
irreducible Hilbert representation is a quotient of the module of its invariant, so the numbers
bound its dimensions.

## Main results

* `Checks.AnnularDimension.card_throughDiagram`: the number of tangles that span the modules of
  lowest weight `k ≥ 1`.
* `Checks.AnnularDimension.finrank_rotation`, `Checks.AnnularDimension.finrank_loop`,
  `Checks.AnnularDimension.two_mul_finrank_shading` and
  `Checks.AnnularDimension.finrank_shading_empty`: the dimensions.
* `Checks.AnnularDimension.exists_surjective_intertwiner`: irreducible representations are
  quotients.
* `Checks.AnnularDimension.finrank_space_le`: the bound for their dimensions.
* `Checks.AnnularDimension.exists_irreducible_iff_carriesPositiveForm`: they exist exactly when the
  invariant form is positive semidefinite.
-/

universe u

namespace Checks.AnnularDimension

open Sum AnnularTL FurtherTheory.CellDimension

variable {n p t j : ℕ} {δ : ℝ}

/-- The crossing parity can be read off at any curve joining the two circles. -/
theorem crossingParity_of_through (D : Diagram n p) {a : Point n} {b : Point p}
    (h : D.arc (inl a) = inr b) : D.crossingParity = (a.pos : ZMod 2) + (b.pos : ZMod 2) := by
  rw [Diagram.crossingParity, D.loops_eq_zero a (by rw [h]; rfl),
    Diagram.crossParity_of_uncut D a.pos b.pos fun v => Diagram.rightOfCut_arc_of_through D h,
    if_neg a.2.pos.ne', if_neg b.2.pos.ne', Nat.cast_zero, zero_add]

/-- Turning the inner circle by `c` points moves the crossing parity by `c`. -/
theorem crossingParity_shiftInner (hn : 0 < n) (D : Diagram n p) (c : ℤ) :
    (D.shiftInner c).crossingParity = D.crossingParity + (c : ZMod 2) := by
  rw [← (Diagram.comp_rotation D c).1, Diagram.crossingParity_comp, add_comm,
    crossingParity_of_through (Diagram.rotation n c)
      (Diagram.rotation_arc_inl c ((0 : ℤ), (⟨0, hn⟩ : Fin n))), Point.pos_shift]
  simp [Point.pos]

/-- A diagram is shaded exactly when its crossing parity is the sum of the shadings in front of
the points numbered zero. -/
theorem isShaded_iff_crossingParity {x y : ShadedObj} (D : Diagram x.size y.size) :
    D.IsShaded x y ↔
      D.crossingParity = shadeBit (x.gapShade 0) + shadeBit (y.gapShade 0) := by
  refine (Diagram.isShaded_iff D).trans (and_iff_right_of_imp fun h a b hab => ?_)
  rw [crossingParity_of_through D hab] at h
  have hx := x.shadeBit_gapShade a.pos
  have hy := y.shadeBit_gapShade b.pos
  rw [if_neg a.2.pos.ne'] at hx
  rw [if_neg b.2.pos.ne'] at hy
  have h1 : shadeBit (x.gapShade a.pos) = shadeBit (y.gapShade b.pos) := by
    rw [hx, hy]
    generalize (a.pos : ZMod 2) = u at h ⊢
    generalize (b.pos : ZMod 2) = v at h ⊢
    generalize shadeBit (x.gapShade 0) = c at h ⊢
    generalize shadeBit (y.gapShade 0) = d at h ⊢
    revert u v c d
    decide
  revert h1
  generalize x.gapShade a.pos = c
  generalize y.gapShade b.pos = d
  revert c d
  decide

/-- A quotient of the combinations of `X` in which each element of `X` is a combination of
representatives `b` has as many dimensions as there are representatives, if they are told apart. -/
theorem finrank_quotient_eq {X K : Type*} [Finite K] (R : Submodule ℂ (X →₀ ℂ)) (b : K → X)
    (f : X → K →₀ ℂ) (hR : R ≤ LinearMap.ker (Finsupp.linearCombination ℂ f))
    (hb : ∀ S, f (b S) = Finsupp.single S 1)
    (hf : ∀ D, R.mkQ (Finsupp.single D 1) =
      Finsupp.linearCombination ℂ (fun S => R.mkQ (Finsupp.single (b S) 1)) (f D)) :
    Module.finrank ℂ ((X →₀ ℂ) ⧸ R) = Nat.card K := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  refine (LinearEquiv.ofLinearMap (R.liftQ _ hR)
    (Finsupp.linearCombination ℂ fun S => R.mkQ (Finsupp.single (b S) 1)) ?_ ?_).finrank_eq.trans
      (Module.finrank_finsupp_self ℂ)
  · refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    simp [hb]
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
    simpa using (hf D).symm

open scoped Classical in
/-- A diagram from `t` to `t + 2 j` points has `j` starting points. -/
theorem card_filter_opens (hn : n = t + 2 * j) (D : CellDiagram t n) :
    (Finset.univ.filter fun i => Opens D.diagram (0, i)).card = j := by
  subst hn
  exact card_opens D _ (by simp)

/-- Every set of `j` outer points is the set of starting points of a shaded diagram from `k` whose
inner points are all joined to the outer circle. -/
theorem exists_shaded_opens {x y : ShadedObj} (hy : 0 < y.size) (hx : x.size = y.size + 2 * j)
    (S : Finset (Fin x.size)) (hS : S.card = j) : ∃ D : CellDiagram y.size x.size,
      D.diagram.IsShaded y x ∧ ∀ i, i ∈ S ↔ Opens D.diagram (0, i) := by
  obtain ⟨D, hD⟩ : ∃ D : CellDiagram y.size x.size, ∀ i, i ∈ S ↔ Opens D.diagram (0, i) := by
    generalize x.size = n at hx S hS
    subst hx
    exact exists_opens S hS
  by_cases h : D.diagram.IsShaded y x
  · exact ⟨D, h, hD⟩
  refine ⟨⟨D.diagram.shiftInner 1, (CellModule.throughCount_shiftInner_iff 1 _).2
    D.throughCount_eq, D.loops_eq⟩, ?_, fun i => (hD i).trans (opens_shiftInner _ _ _).symm⟩
  rw [isShaded_iff_crossingParity] at h ⊢
  rw [crossingParity_shiftInner hy]
  generalize D.diagram.crossingParity = a at h ⊢
  generalize shadeBit (y.gapShade 0) + shadeBit (x.gapShade 0) = b at h ⊢
  revert a b
  decide

/-- Shaded diagrams with the same starting points, whose inner points are all joined to the outer
circle, differ by a power of the rotation by two points. -/
theorem exists_eq_shiftInner_two {x y : ShadedObj} (hy : 0 < y.size)
    {D D' : CellDiagram y.size x.size} (hD : D.diagram.IsShaded y x)
    (hD' : D'.diagram.IsShaded y x)
    (h : ∀ i, Opens D.diagram (0, i) ↔ Opens D'.diagram (0, i)) :
    ∃ e : ℤ, D'.diagram = D.diagram.shiftInner (2 * e) := by
  obtain ⟨c, -, hc⟩ := exists_shiftInner_eq (D := D) (D' := D') fun x => by
    rw [show x = Point.translate x.1 (0, x.2) by simp [Point.translate], opens_translate,
      opens_translate, h]
  rw [isShaded_iff_crossingParity] at hD hD'
  rw [hc, crossingParity_shiftInner hy, hD, add_eq_left, ZMod.intCast_eq_zero_iff_even] at hD'
  obtain ⟨e, rfl⟩ := hD'
  exact ⟨e, by rw [hc, two_mul]⟩

/-- **Normal form of the diagrams without returning inner curves:** each is a power of the rotation
of exactly one of the diagrams `b S`, one for each set `S` of `m - k` outer points. -/
theorem exists_normalForm {k : ℕ+} {x : ShadedObj} (hx : x.weight = k + j) :
    ∃ b : {S : Finset (Fin x.size) // S.card = j} →
        Diagram (ShadedObj.size (.marked k)) x.size,
      (∀ S (e : ℤ), ((b S).shiftInner (2 * e)).IsShaded (.marked k) x ∧
        ((b S).shiftInner (2 * e)).throughCount = 2 * (k : ℕ)) ∧
      ∀ D : ShadedDiagram (.marked k) x, D.1.throughCount = 2 * (k : ℕ) →
        ∃! u : {S : Finset (Fin x.size) // S.card = j} × ℤ,
          D.1 = (b u.1).shiftInner (2 * u.2) := by
  classical
  have hy : 0 < ShadedObj.size (.marked k) := Nat.mul_pos two_pos k.pos
  have hn : x.size = ShadedObj.size (.marked k) + 2 * j :=
    show 2 * x.weight = 2 * (k : ℕ) + 2 * j by rw [hx, mul_add]
  choose b hbs hbo using fun S : {S : Finset (Fin x.size) // S.card = j} =>
    exists_shaded_opens hy hn S.1 S.2
  refine ⟨fun S => (b S).diagram, fun S e => ⟨?_, ?_⟩, fun D hD => ?_⟩
  · rw [isShaded_iff_crossingParity, crossingParity_shiftInner hy,
      (isShaded_iff_crossingParity (b S).diagram).1 (hbs S), add_eq_left,
      ZMod.intCast_eq_zero_iff_even]
    exact even_two_mul e
  · exact (CellModule.throughCount_shiftInner_iff _ _).2 (b S).throughCount_eq
  let D' : CellDiagram (ShadedObj.size (.marked k)) x.size := ⟨D.1, hD, D.1.loops_eq_zero
    (0, ⟨0, hy⟩) ((Diagram.throughCount_eq_iff D.1).1 hD _)⟩
  obtain ⟨e, he⟩ := exists_eq_shiftInner_two hy (hbs ⟨_, card_filter_opens hn D'⟩) (D' := D') D.2
    fun i => by simp [← hbo]
  refine ⟨⟨_, e⟩, he, fun ⟨S, e'⟩ h => ?_⟩
  have h1 := h.symm.trans he
  have h2 : S = ⟨_, card_filter_opens hn D'⟩ := Subtype.ext (Finset.ext fun i => by
    rw [hbo, hbo, ← opens_shiftInner _ (2 * e'), h1, opens_shiftInner])
  rw [← h2] at h1
  have h3 := shiftInner_injective hy _ h1
  exact Prod.ext h2 (by show e' = e; omega)

/-- **The number of annular tangles** from `2 k` to `2 m` points without closed curves all of whose
inner points are joined to the outer circle, up to whole turns, is `k * (2 m).choose (m - k)`. -/
theorem card_throughDiagram {k : ℕ+} {x : ShadedObj} (hx : x.weight = k + j) :
    Nat.card (Quot fun D D' : {D : ShadedDiagram (.marked k) x //
      D.1.throughCount = 2 * (k : ℕ)} => D.1.1.LooselyEquivalent D'.1.1) =
        k * x.size.choose j := by
  classical
  obtain ⟨b, hb, hu⟩ := exists_normalForm hx
  choose u hu huniq using hu
  let P := {D : ShadedDiagram (.marked k) x // D.1.throughCount = 2 * (k : ℕ)}
  have htwist : ∀ (S) (e c : ℤ), ((b S).shiftInner (2 * e)).twist c =
      (b S).shiftInner (2 * (e + k * c)) := fun S e c => by
    rw [Diagram.twist, Diagram.shiftInner_shiftInner]
    refine congrArg (fun a => (b S).shiftInner a) ?_
    show 2 * e + c * ((2 * (k : ℕ) : ℕ) : ℤ) = _
    push_cast
    ring
  let F : P → {S : Finset (Fin x.size) // S.card = j} × ZMod k := fun D =>
    ((u D.1 D.2).1, ((u D.1 D.2).2 : ZMod k))
  have hF : ∀ (D : P) (S) (e : ℤ), D.1.1 = (b S).shiftInner (2 * e) → F D = (S, (e : ZMod k)) :=
    fun D S e h => by
      have := huniq D.1 D.2 (S, e) h
      simp only [F, ← this]
  have hlift : ∀ D D' : P, D.1.1.LooselyEquivalent D'.1.1 → F D = F D' := fun D D' ⟨c, hc⟩ => by
    rw [hu D.1 D.2, htwist] at hc
    rw [hF D' _ _ hc.symm]
    simp [F]
  refine (Nat.card_congr (Equiv.ofBijective (Quot.lift F hlift) ⟨?_, fun ⟨S, z⟩ => ?_⟩)).trans ?_
  · rintro ⟨D⟩ ⟨D'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (show F D = F D' from h)
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    refine Quot.sound ⟨c, ?_⟩
    rw [hu D.1 D.2, htwist, ← hc, add_sub_cancel, h1, ← hu D'.1 D'.2]
  · obtain ⟨e, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨Quot.mk _ ⟨⟨_, (hb S e).1⟩, (hb S e).2⟩, hF _ _ _ rfl⟩
  · rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_finset_len,
      Fintype.card_fin, mul_comm]

/-- **The lowest weight module of a `k`-th root of unity** has dimension `(2 m).choose (m - k)` at
the circles with `2 m` points, `m = k + j`. -/
theorem finrank_rotation {k : ℕ+} {ω : ℂ} (hω : (Invariant.rotation k ω).IsValid) {x : ShadedObj}
    (hx : x.weight = k + j) :
    Module.finrank ℂ ((Invariant.rotation k ω).LowestWeightModule x) = x.size.choose j := by
  classical
  have hω : ω ^ (k : ℕ) = 1 := hω
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  let y : ShadedObj := (Invariant.rotation k ω).base
  let K := {S : Finset (Fin x.size) // S.card = j}
  obtain ⟨b, hb, hu⟩ : ∃ b : K → Diagram y.size x.size,
      (∀ S (e : ℤ), ((b S).shiftInner (2 * e)).IsShaded y x ∧
        ((b S).shiftInner (2 * e)).throughCount = 2 * (k : ℕ)) ∧
      ∀ D : ShadedDiagram y x, D.1.throughCount = 2 * (k : ℕ) →
        ∃! u : K × ℤ, D.1 = (b u.1).shiftInner (2 * u.2) := exists_normalForm hx
  choose u hu huniq using hu
  let f : ShadedDiagram y x → K →₀ ℂ := fun D =>
    if h : D.1.throughCount = 2 * (k : ℕ) then ω ^ (u D h).2 • Finsupp.single (u D h).1 1 else 0
  have hf : ∀ (D : ShadedDiagram y x) (S : K) (e : ℤ), D.1 = (b S).shiftInner (2 * e) →
      f D = ω ^ e • Finsupp.single S 1 := fun D S e h => by
    have h1 : D.1.throughCount = 2 * (k : ℕ) := by rw [h, (hb S e).2]
    have h2 := huniq D h1 (S, e) h
    simp only [f, dif_pos h1, ← h2]
  have hf0 : ∀ D : ShadedDiagram y x, D.1.throughCount ≠ 2 * (k : ℕ) → f D = 0 :=
    fun D h => dif_neg h
  have hturn : ∀ (D D' : ShadedDiagram y x) (c : ℤ), D'.1 = D.1.shiftInner (2 * c) →
      f D' = ω ^ c • f D := fun D D' c h => by
    by_cases h1 : D.1.throughCount = 2 * (k : ℕ)
    · have h2 := hu D h1
      rw [hf D _ _ h2, hf D' (u D h1).1 ((u D h1).2 + c) (by
        rw [h, h2, Diagram.shiftInner_shiftInner, mul_add]), zpow_add₀ hω0, smul_smul, mul_comm]
    · rw [hf0 D h1, smul_zero]
      exact hf0 D' fun h2 => h1 ((CellModule.throughCount_shiftInner_iff _ _).1 (h ▸ h2))
  let R : Submodule ℂ (ShadedDiagram y x →₀ ℂ) := (Invariant.rotation k ω).relations x
  have hstep : ∀ D D' : ShadedDiagram y x, D'.1 = D.1.shiftInner 2 →
      R.mkQ (Finsupp.single D' 1) = ω • R.mkQ (Finsupp.single D 1) := fun D D' h => by
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inr (Or.inr ⟨D, D',
      h.trans (Diagram.comp_rotation D.1 2).1.symm, rfl⟩))
  have hb0 : ∀ S, (b S).IsShaded y x := fun S => by
    have := (hb S 0).1
    rwa [mul_zero, Diagram.shiftInner_zero] at this
  have hmk : ∀ (e : ℤ) (D : ShadedDiagram y x) (S : K), D.1 = (b S).shiftInner (2 * e) →
      R.mkQ (Finsupp.single D 1) = ω ^ e • R.mkQ (Finsupp.single ⟨b S, hb0 S⟩ 1) := fun e => by
    induction e using Int.induction_on with
    | zero =>
      intro D S h
      rw [mul_zero, Diagram.shiftInner_zero] at h
      rw [zpow_zero, one_smul]
      exact congrArg (fun D : ShadedDiagram y x => R.mkQ (Finsupp.single D 1)) (Subtype.ext h)
    | succ c ih =>
      intro D S h
      rw [hstep ⟨_, (hb S c).1⟩ D (by rw [h, Diagram.shiftInner_shiftInner, mul_add, mul_one]),
        ih ⟨_, (hb S c).1⟩ S rfl, smul_smul, zpow_add_one₀ hω0, mul_comm]
    | pred c ih =>
      intro D S h
      have h1 := hstep D ⟨_, (hb S (-c)).1⟩ (by
        rw [h, Diagram.shiftInner_shiftInner, mul_sub_one, sub_add_cancel])
      rw [ih ⟨_, (hb S (-c)).1⟩ S rfl] at h1
      refine smul_right_injective _ hω0 (h1.symm.trans ?_)
      show _ = ω • ω ^ (-(c : ℤ) - 1) • _
      rw [smul_smul, ← zpow_one_add₀ hω0, add_sub_cancel]
  refine (finrank_quotient_eq R (fun S => ⟨b S, hb0 S⟩) f ?_ (fun S => ?_) fun D => ?_).trans ?_
  · have hker : ∀ (D D' : ShadedDiagram y x) (c : ℂ), f D' = c • f D →
        Finsupp.single D' 1 - c • Finsupp.single D 1 ∈
          LinearMap.ker (Finsupp.linearCombination ℂ f) := fun D D' c h => by
      simp [h]
    refine Submodule.span_le.2 ?_
    rintro _ (⟨D, D', ⟨c, h⟩, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · have h1 := hturn D D' (k * c) (by
        rw [← h, Diagram.twist]
        refine congrArg (D.1.shiftInner ·) ?_
        show c * ((2 * (k : ℕ) : ℕ) : ℤ) = _
        push_cast
        ring)
      rw [zpow_mul, zpow_natCast, hω, one_zpow] at h1
      have := hker D D' 1 h1
      rwa [one_smul] at this
    · have h1 := hf0 D h.ne
      exact LinearMap.mem_ker.2 ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans
        (by rw [h1, smul_zero]))
    · exact hker D D' ω ((hturn D D' 1 (h.trans (Diagram.comp_rotation D.1 2).1)).trans
        (by rw [zpow_one]))
  · exact (hf ⟨b S, hb0 S⟩ S 0 (by rw [mul_zero, Diagram.shiftInner_zero])).trans
      (by rw [zpow_zero, one_smul])
  · by_cases h : D.1.throughCount = 2 * (k : ℕ)
    · have h1 := hu D h
      rw [hf D _ _ h1, hmk _ D _ h1, map_smul, Finsupp.linearCombination_single, one_smul]
    · rw [hf0 D h, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Or.inr (Or.inl ⟨D, lt_of_le_of_ne
        ((Finset.card_le_univ _).trans (Fintype.card_fin _).le) h, rfl⟩))
  · rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- The diagrams without closed curves from the empty circle to `2 j` points are given by their
starting points. -/
theorem nonempty_cellDiagram_equiv (hn : n = 2 * j) :
    Nonempty (CellDiagram 0 n ≃ {S : Finset (Fin n) // S.card = j}) := by
  classical
  refine ⟨Equiv.ofBijective (fun D => ⟨_, card_filter_opens (hn.trans (zero_add _).symm) D⟩)
    ⟨fun D D' h => ?_, fun S => ?_⟩⟩
  · obtain ⟨c, hc, h1⟩ := exists_shiftInner_eq (D := D) (D' := D') fun x => by
      have h2 := Finset.ext_iff.1 (congrArg Subtype.val h) x.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rw [show x = Point.translate x.1 (0, x.2) by simp [Point.translate], opens_translate,
        opens_translate, h2]
    rw [hc rfl, Diagram.shiftInner_zero] at h1
    exact CellDiagram.ext h1.symm
  · obtain ⟨D, hD⟩ : ∃ D : CellDiagram 0 n, ∀ i, i ∈ S.1 ↔ Opens D.diagram (0, i) := by
      obtain ⟨S, hS⟩ := S
      generalize h0 : 0 + 2 * j = m
      obtain rfl : n = m := by omega
      subst h0
      exact exists_opens S hS
    exact ⟨D, Subtype.ext (Finset.ext fun i => by simp [hD])⟩

/-- Closed curves added around the hole add to the crossing parity. -/
theorem crossingParity_comp_concentric (D : Diagram 0 p) (e : ℕ) :
    (D.comp (Diagram.concentric e)).crossingParity = D.crossingParity + (e : ZMod 2) := by
  rw [Diagram.crossingParity_comp, add_comm]
  congr 1
  simp [Diagram.crossingParity, Winding.crossParity, Diagram.concentric]

/-- A diagram from the empty circle is one without closed curves, to which they are added. -/
theorem exists_eq_comp_concentric (D : Diagram 0 p) :
    ∃ C : CellDiagram 0 p, D = C.diagram.comp (Diagram.concentric D.loops) :=
  ⟨⟨D.deleteLoops, Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), rfl⟩,
    (Diagram.comp_concentric_eq (D := D.deleteLoops) (D' := D) rfl (add_zero _).symm).symm⟩

/-- The part without closed curves and their number are determined. -/
theorem comp_concentric_injective {C C' : CellDiagram 0 p} {e e' : ℕ}
    (h : C.diagram.comp (Diagram.concentric e) = C'.diagram.comp (Diagram.concentric e')) :
    C = C' ∧ e = e' := by
  have h1 := congrArg Diagram.arc h
  have h2 := congrArg Diagram.loops h
  rw [(Diagram.comp_concentric _ _).1, (Diagram.comp_concentric _ _).1] at h1
  rw [(Diagram.comp_concentric _ _).2.1, (Diagram.comp_concentric _ _).2.1, C.loops_eq,
    C'.loops_eq] at h2
  exact ⟨CellDiagram.ext (Diagram.ext h1 (C.loops_eq.trans C'.loops_eq.symm)), h2⟩

/-- **The lowest weight module of a positive double loop** has dimension `(2 m).choose m` at the
circles with `2 m` points. -/
theorem finrank_loop (t : ℝ) (x : ShadedObj) :
    Module.finrank ℂ ((Invariant.loop t).LowestWeightModule x) = x.size.choose x.weight := by
  classical
  let y : ShadedObj := (Invariant.loop t).base
  let K := CellDiagram 0 x.size
  obtain ⟨E⟩ := nonempty_cellDiagram_equiv (n := x.size) (j := x.weight) rfl
  have : Finite K := Finite.of_equiv _ E.symm
  let a : ZMod 2 := shadeBit (y.gapShade 0) + shadeBit (x.gapShade 0)
  have ha : ∀ D : Diagram 0 x.size, D.IsShaded y x ↔ D.crossingParity = a := fun D =>
    isShaded_iff_crossingParity (x := y) D
  have hq : ∀ C : K, ∃ q < 2, (C.diagram.comp (Diagram.concentric q)).IsShaded y x := fun C => by
    obtain ⟨q, hq, h⟩ : ∃ q : ℕ, q < 2 ∧ C.diagram.crossingParity + (q : ZMod 2) = a :=
      (show ∀ a b : ZMod 2, ∃ q : ℕ, q < 2 ∧ b + (q : ZMod 2) = a by decide) _ _
    exact ⟨q, hq, (ha _).2 (by rw [crossingParity_comp_concentric, h])⟩
  choose q hq2 hqs using hq
  have hD : ∀ D : ShadedDiagram y x, ∃ (C : K) (e : ℕ),
      D.1 = C.diagram.comp (Diagram.concentric (q C + 2 * e)) := fun D => by
    obtain ⟨C, hC⟩ := exists_eq_comp_concentric D.1
    have h1 := (ha _).1 (hqs C)
    have h2 := (ha _).1 D.2
    rw [hC] at h2
    rw [crossingParity_comp_concentric] at h1 h2
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (add_left_cancel (h2.trans h1.symm))
    refine ⟨C, D.1.loops / 2, hC.trans (congrArg (fun l => C.diagram.comp (.concentric l)) ?_)⟩
    have := hq2 C
    change D.1.loops % 2 = _ at h3
    show D.1.loops = _
    omega
  choose c e hce using hD
  let f : ShadedDiagram y x → K →₀ ℂ := fun D => (t : ℂ) ^ e D • Finsupp.single (c D) 1
  have hf : ∀ (D : ShadedDiagram y x) (C : K) (m : ℕ),
      D.1 = C.diagram.comp (Diagram.concentric (q C + 2 * m)) →
      f D = (t : ℂ) ^ m • Finsupp.single C 1 := fun D C m h => by
    obtain ⟨h1, h2⟩ := comp_concentric_injective ((hce D).symm.trans h)
    rw [h1] at h2
    simp only [f, h1]
    rw [show e D = m by omega]
  let R : Submodule ℂ (ShadedDiagram y x →₀ ℂ) := (Invariant.loop t).relations x
  have hstep : ∀ D D' : ShadedDiagram y x,
      D'.1 = Diagram.comp (n := 0) (p := 0) D.1 (Diagram.concentric 2) →
      R.mkQ (Finsupp.single D' 1) = (t : ℂ) • R.mkQ (Finsupp.single D 1) := fun D D' h => by
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inr ⟨D, D', h, rfl⟩)
  have hcc : ∀ (D : Diagram 0 x.size) (u v : ℕ), (D.comp (.concentric u)).comp (.concentric v) =
      D.comp (.concentric (u + v)) := fun D u v => by
    rw [Diagram.comp_assoc, (Diagram.concentric_comp_concentric v u).1, add_comm]
  have hmk : ∀ (m : ℕ) (D : ShadedDiagram y x) (C : K),
      D.1 = C.diagram.comp (.concentric (q C + 2 * m)) →
      R.mkQ (Finsupp.single D 1) = (t : ℂ) ^ m • R.mkQ (Finsupp.single ⟨_, hqs C⟩ 1) := fun m => by
    induction m with
    | zero =>
      intro D C h
      rw [pow_zero, one_smul]
      exact congrArg (fun D : ShadedDiagram y x => R.mkQ (Finsupp.single D 1)) (Subtype.ext h)
    | succ m ih =>
      intro D C h
      have hs : (C.diagram.comp (.concentric (q C + 2 * m))).IsShaded y x := by
        have h1 := (ha _).1 (hqs C)
        rw [ha]
        rw [crossingParity_comp_concentric] at h1 ⊢
        rw [← h1, Nat.cast_add, ZMod.natCast_eq_zero_iff_even.2 (even_two_mul m), add_zero]
      rw [hstep ⟨_, hs⟩ D (h.trans (hcc C.diagram (q C + 2 * m) 2).symm), ih ⟨_, hs⟩ C rfl,
        smul_smul, pow_succ']
  refine (finrank_quotient_eq R (fun C => ⟨_, hqs C⟩) f ?_ (fun C => ?_) fun D => ?_).trans ?_
  · have hker : ∀ (D D' : ShadedDiagram y x) (c : ℂ), f D' = c • f D →
        Finsupp.single D' 1 - c • Finsupp.single D 1 ∈
          LinearMap.ker (Finsupp.linearCombination ℂ f) := fun D D' c h => by
      simp [h]
    refine Submodule.span_le.2 ?_
    rintro _ (⟨D, D', ⟨c, h⟩, rfl⟩ | ⟨D, D', h, rfl⟩)
    · obtain rfl : D' = D := Subtype.ext (h.symm.trans (by
        show D.1.shiftInner (c * ((0 : ℕ) : ℤ)) = D.1
        rw [Nat.cast_zero, mul_zero, Diagram.shiftInner_zero]))
      rw [sub_self]
      exact Submodule.zero_mem _
    · refine hker D D' t ((hf D' (c D) (e D + 1) (h.trans ?_)).trans ?_)
      · exact (congrArg (fun F : Diagram 0 x.size => F.comp (.concentric 2)) (hce D)).trans
          (hcc (c D).diagram (q (c D) + 2 * e D) 2)
      · rw [hf D _ _ (hce D), smul_smul, pow_succ']
  · exact (hf ⟨_, hqs C⟩ C 0 rfl).trans (by rw [pow_zero, one_smul])
  · rw [hf D _ _ (hce D), hmk _ D _ (hce D), map_smul, Finsupp.linearCombination_single, one_smul]
  · rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- **The lowest weight module of a vanishing double loop** has as many dimensions as there are
shaded diagrams without closed curves. -/
theorem finrank_shading (s : Bool) (x : ShadedObj) :
    Module.finrank ℂ ((Invariant.shading s).LowestWeightModule x) =
      Nat.card {C : CellDiagram 0 x.size // C.diagram.IsShaded (.empty s) x} := by
  classical
  let y : ShadedObj := (Invariant.shading s).base
  let K := {C : CellDiagram 0 x.size // C.diagram.IsShaded (.empty s) x}
  obtain ⟨E⟩ := nonempty_cellDiagram_equiv (n := x.size) (j := x.weight) rfl
  have : Finite (CellDiagram 0 x.size) := Finite.of_equiv _ E.symm
  let R : Submodule ℂ (ShadedDiagram y x →₀ ℂ) := (Invariant.shading s).relations x
  let f : ShadedDiagram y x → K →₀ ℂ := fun D =>
    if h : D.1.loops = 0 then
      Finsupp.single ⟨⟨D.1, Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), h⟩, D.2⟩ 1
    else 0
  refine finrank_quotient_eq R (fun C => ⟨C.1.diagram, C.2⟩) f ?_
    (fun C => dif_pos C.1.loops_eq) fun D => ?_
  · refine Submodule.span_le.2 ?_
    rintro _ (⟨D, D', ⟨c, h⟩, rfl⟩ | ⟨D, h, rfl⟩)
    · obtain rfl : D' = D := Subtype.ext (h.symm.trans (by
        show D.1.shiftInner (c * ((0 : ℕ) : ℤ)) = D.1
        rw [Nat.cast_zero, mul_zero, Diagram.shiftInner_zero]))
      rw [sub_self]
      exact Submodule.zero_mem _
    · exact LinearMap.mem_ker.2 ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans
        (by rw [show f D = 0 from dif_neg h, smul_zero]))
  · by_cases h : D.1.loops = 0
    · rw [show f D = _ from dif_pos h, Finsupp.linearCombination_single, one_smul]
    · rw [show f D = 0 from dif_neg h, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Or.inr ⟨D, h, rfl⟩)

/-- Turning the outer circle by one point exchanges the two shadings. -/
theorem card_shaded_eq (hp : 0 < p) (a b : ZMod 2) :
    Nat.card {C : CellDiagram 0 p // C.diagram.crossingParity = a} =
      Nat.card {C : CellDiagram 0 p // C.diagram.crossingParity = b} := by
  let turn : ℤ → CellDiagram 0 p → CellDiagram 0 p := fun c C =>
    ⟨(C.diagram.adjoint.shiftInner c).adjoint,
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), C.loops_eq⟩
  have h1 : ∀ c c' C, c + c' = 0 → turn c' (turn c C) = C := fun c c' C h =>
    CellDiagram.ext (by
      show ((C.diagram.adjoint.shiftInner c).adjoint.adjoint.shiftInner c').adjoint = _
      rw [Diagram.adjoint_adjoint, Diagram.shiftInner_shiftInner, h, Diagram.shiftInner_zero,
        Diagram.adjoint_adjoint])
  have h2 : ∀ c C, (turn c C).diagram.crossingParity = C.diagram.crossingParity + (c : ZMod 2) :=
    fun c C => by
      show (C.diagram.adjoint.shiftInner c).adjoint.crossingParity = _
      rw [Diagram.crossingParity_adjoint, crossingParity_shiftInner hp,
        Diagram.crossingParity_adjoint]
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (b - a)
  exact Nat.card_congr
    { toFun := fun C => ⟨turn c C.1, by rw [h2, C.2, hc, add_sub_cancel]⟩
      invFun := fun C => ⟨turn (-c) C.1, by rw [h2, C.2, Int.cast_neg, hc]; abel⟩
      left_inv := fun C => Subtype.ext (h1 _ _ _ (add_neg_cancel c))
      right_inv := fun C => Subtype.ext (h1 _ _ _ (neg_add_cancel c)) }

/-- The lowest weight module of a vanishing double loop has half the dimension `(2 m).choose m` at
the circles with `2 m > 0` points. -/
theorem two_mul_finrank_shading (s : Bool) {x : ShadedObj} (hx : 0 < x.size) :
    2 * Module.finrank ℂ ((Invariant.shading s).LowestWeightModule x) =
      x.size.choose x.weight := by
  classical
  obtain ⟨E⟩ := nonempty_cellDiagram_equiv (n := x.size) (j := x.weight) rfl
  have : Finite (CellDiagram 0 x.size) := Finite.of_equiv _ E.symm
  let a : ZMod 2 := shadeBit s + shadeBit (x.gapShade 0)
  have hz : ∀ a b : ZMod 2, ¬ b = a ↔ b = a + 1 := by decide
  have h1 : Nat.card {C : CellDiagram 0 x.size // C.diagram.IsShaded (.empty s) x} =
      Nat.card {C : CellDiagram 0 x.size // C.diagram.crossingParity = a} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun C =>
      isShaded_iff_crossingParity (x := .empty s) C.diagram)
  have h2 : Nat.card {C : CellDiagram 0 x.size // ¬ C.diagram.crossingParity = a} =
      Nat.card {C : CellDiagram 0 x.size // C.diagram.crossingParity = a} :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun C : CellDiagram 0 x.size =>
      hz a C.diagram.crossingParity)).trans (card_shaded_eq hx _ _)
  have h3 := Nat.card_congr (Equiv.sumCompl fun C : CellDiagram 0 x.size =>
    C.diagram.crossingParity = a)
  rw [Nat.card_sum, h2, Nat.card_congr E] at h3
  rw [finrank_shading, h1, two_mul, h3, Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

/-- At the circles without points the lowest weight module of a vanishing double loop has
dimension one next to its own shading and vanishes next to the other. -/
theorem finrank_shading_empty (s s' : Bool) :
    Module.finrank ℂ ((Invariant.shading s).LowestWeightModule (.empty s')) =
      if s = s' then 1 else 0 := by
  rw [finrank_shading]
  have h1 : ∀ C : CellDiagram 0 0, C = ⟨Diagram.id 0, rfl, rfl⟩ := fun C =>
    CellDiagram.ext (Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0)
      C.loops_eq)
  by_cases h : s = s'
  · subst h
    rw [if_pos rfl]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun C C' => Subtype.ext ((h1 _).trans (h1 _).symm)⟩,
      ⟨⟨⟨Diagram.id 0, rfl, rfl⟩, Diagram.isShaded_id (.empty s)⟩⟩⟩
  · rw [if_neg h]
    have : IsEmpty {C : CellDiagram 0 (ShadedObj.empty s').size //
        C.diagram.IsShaded (.empty s) (.empty s')} := ⟨fun C => h (by
      have h2 := C.2.2 (fun a => a.2.elim0) 0 0 (fun a => a.2.elim0) fun a => a.2.elim0
      rw [C.1.loops_eq] at h2
      exact eq_of_beq h2)⟩
    exact Nat.card_of_isEmpty

/-- The lowest weight modules have finite dimension at every object. -/
theorem finiteDimensional_lowestWeightModule (inv : Invariant) (x : ShadedObj) :
    FiniteDimensional ℂ (inv.LowestWeightModule x) := by
  obtain ⟨s, hs, h⟩ := Invariant.exists_finite_spanning inv x
  exact ⟨Submodule.fg_def.2 ⟨_, hs.image _, h⟩⟩

/-- **An irreducible Hilbert representation is a quotient of the lowest weight module of its
invariant**, by maps that carry the action of the diagrams on the module to the representation. -/
theorem exists_surjective_intertwiner {V : ShadedRep.{u} δ} (hV : V.IsIrreducible)
    {inv : Invariant} (hi : V.HasInvariant inv) :
    ∃ Ψ : ∀ x, inv.LowestWeightModule x →ₗ[ℂ] V.space x, (∀ x, Function.Surjective (Ψ x)) ∧
      ∀ (x y : ShadedObj) (T : ShadedDiagram x y) (v : inv.LowestWeightModule x),
        Ψ y (inv.act δ T v) = V.map T (Ψ x v) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  have hb : Nontrivial (V.space inv.base) := by
    match inv, hi with
    | .rotation k ω, hi => exact HilbertRep.nontrivial_marked hi.1
    | .shading s, hi => exact hi.2.2.1
    | .loop t, hi =>
      obtain ⟨-, t', -, hd, hpos, -⟩ := HilbertRep.exists_loop_scalar @hc @ha hV hi.1
      obtain ⟨s, hs⟩ := HilbertRep.exists_nontrivial_empty hi.1
      have e : t = t' := Complex.ofReal_injective
        (HilbertRep.eq_of_smul_id_eq ((hi.2.2 s).symm.trans (hd s)))
      exact hpos (e ▸ hi.2.1) false
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V.space inv.base)
  let Ψ : ∀ x, inv.LowestWeightModule x →ₗ[ℂ] V.space x := fun x =>
    (inv.relations x).liftQ _ (HilbertRep.relations_le_ker @hc @ha hV hi x ξ)
  have hΨ : ∀ {x} (D : ShadedDiagram inv.base x), Ψ x (inv.classOf D) = V.map D ξ := fun D => by
    simp [Ψ, Invariant.classOf]
  have hact : ∀ (x y : ShadedObj) (T : ShadedDiagram x y) (v : inv.LowestWeightModule x),
      Ψ y (inv.act δ T v) = V.map T (Ψ x v) := fun x y T v => by
    have h : (Ψ y).comp (inv.act δ T) = (V.map T).toLinearMap.comp (Ψ x) := by
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
      show Ψ y (inv.act δ T (inv.classOf D)) = V.map T (Ψ x (inv.classOf D))
      rw [Invariant.act_classOf, map_smul, hΨ, hΨ]
      exact congr($(V.map_comp T D (hc T D)) ξ).symm
    exact congr($h v)
  refine ⟨Ψ, fun x => ?_, hact⟩
  have := finiteDimensional_lowestWeightModule inv
  rcases hV.2 (fun x => LinearMap.range (Ψ x))
    ⟨fun x => Submodule.closed_of_finiteDimensional _, fun x y T w ⟨v, hv⟩ =>
      ⟨inv.act δ T v, (hact x y T v).trans (congrArg (V.map T) hv)⟩⟩ with h | h
  · have h1 : Ψ inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) ∈
      LinearMap.range (Ψ inv.base) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, hΨ, V.map_id] at h1
    exact absurd h1 hξ
  · exact LinearMap.range_eq_top.1 (h x)

/-- An irreducible Hilbert representation with a given invariant exists exactly when the lowest
weight module of the invariant carries a positive semidefinite invariant form. -/
theorem exists_irreducible_iff_carriesPositiveForm {inv : Invariant} (hv : inv.IsValid) :
    (∃ V : ShadedRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant inv) ↔ inv.CarriesPositiveForm δ :=
  ⟨fun ⟨_, hV, hi⟩ => HilbertRep.carriesPositiveForm (fun E D => E.2.comp D.2)
    (fun D => D.2.adjoint) hV hi, Invariant.exists_irreducible_of_carriesPositiveForm inv hv⟩

/-- The dimensions of an irreducible Hilbert representation are at most those of the lowest weight
module of its invariant. -/
theorem finrank_space_le {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {inv : Invariant}
    (hi : V.HasInvariant inv) (x : ShadedObj) :
    Module.finrank ℂ (V.space x) ≤ Module.finrank ℂ (inv.LowestWeightModule x) := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_surjective_intertwiner hV hi
  have := finiteDimensional_lowestWeightModule inv x
  exact LinearMap.finrank_le_finrank_of_surjective (hΨ x)

end Checks.AnnularDimension
