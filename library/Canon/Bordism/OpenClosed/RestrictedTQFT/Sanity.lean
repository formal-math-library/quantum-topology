/-
Tests of open, closed and planar open TQFTs.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Identity
import Canon.Bordism.OpenClosed.RestrictedTQFT
import Canon.Bordism.OpenClosed.RestrictedTQFT.Widening.SewnDiscs
import Canon.Bordism.OpenClosed.RestrictedTQFT.Widening.StripDisc
import Canon.Bordism.TwoDim.FrobeniusTheory
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.OpenClosedTFT.AnnulusStrip
import Canon.Lemmas.OpenClosedTFT.ColouringTheory
import Canon.Lemmas.OpenClosedTFT.PlanarUnion

/-!
# Tests of open, closed and planar open TQFTs

* Examples: the colouring theory of two colours is an open and a planar open TQFT with the space
  `ℚ × ℚ` for one interval, and the Frobenius theory of `ℚ × ℚ` is a closed TQFT.
* The half-strip is a planar open cobordism, and so is the union of two half-strips; the
  exchange of two intervals is purely open and not planar.
* The annulus with one interval on each side is planar, and the exchange of two annuli is not.
* Two cylinders and the torus are not purely open.
* Every open TQFT sends the half-strip to the identity and the exchange of two intervals to the
  braiding; the pairing of two colours is the Kronecker delta.
* The disc with free boundary is the unit disc sewn to the counit disc, and goes to `2` in the
  example.
* The only closed TQFT with values in the discrete monoidal category of natural numbers is the
  trivial one.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff TensorProduct

namespace OpenClosedBorderedSurface.RestrictedSanity

open OpenClosedTopologicalFieldTheory OpenClosedHalfStrip OpenClosedCobordismCategory
open OpenClosedAnnulusStrip OpenClosedSewnDiscs

/-! ### Surfaces -/

/-- The half-strip with a single colour. -/
abbrev halfStrip : OpenClosedBorderedSurface.{0} Unit := strip () () ![true, false]

/-- The strip with two incoming intervals. -/
abbrev capStrip : OpenClosedBorderedSurface.{0} Unit := strip () () ![true, true]

/-- The incoming interval of the half-strip. -/
def stripIn : Fin 1 → Fin halfStrip.n := (![0] : Fin 1 → Fin 4)

/-- The outgoing interval of the half-strip. -/
def stripOut : Fin 1 → Fin halfStrip.n := (![2] : Fin 1 → Fin 4)

/-- The two intervals of the cap. -/
def capIn : Fin 2 → Fin capStrip.n := (![0, 2] : Fin 2 → Fin 4)

/-- Every point of a connected surface with a free boundary curve sees that curve. -/
theorem freeBoundary_strip (δ : Fin 2 → Bool)
    (x : (strip () () δ : OpenClosedBorderedSurface Unit).W) :
    ∃ k, (strip () () δ).label k ≠ none ∧
      (connectedComponent x ∩ ((strip () () δ).piece k).carrier).Nonempty := by
  have : PreconnectedSpace (strip () () δ : OpenClosedBorderedSurface Unit).W :=
    inferInstanceAs (PreconnectedSpace (ClosedBall 2))
  obtain ⟨z, hz⟩ := (isConnected_carrier (strip () () δ) (1 : Fin 4)).nonempty
  exact ⟨(1 : Fin 4), by simp [strip, stripLabel], z,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hz⟩

/-- The half-strip is a purely open cobordism from one interval to one. -/
theorem isPurelyOpen_halfStrip : halfStrip.IsPurelyOpen stripIn stripOut := by
  refine ⟨isEnumeration_strip_identity () (), fun k hk => ?_, freeBoundary_strip _⟩
  change Fin 4 at k
  fin_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact absurd hk (Option.some_ne_none ())
  · exact Or.inr ⟨0, rfl⟩
  · exact absurd hk (Option.some_ne_none ())

/-- The strip with two incoming intervals is a purely open cobordism from two intervals to
none. -/
theorem isPurelyOpen_capStrip :
    capStrip.IsPurelyOpen capIn (Fin.elim0 : Fin 0 → Fin capStrip.n) := by
  refine ⟨isEnumeration_strip_incoming () () (intervalSectors 0) |> fun h => ?_, fun k hk => ?_,
    freeBoundary_strip _⟩
  · have e : intervalSectors 2 = ![some ((), ()), some ((), ())] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact h
  · change Fin 4 at k
    fin_cases k
    · exact Or.inl ⟨0, rfl⟩
    · exact absurd hk (Option.some_ne_none ())
    · exact Or.inl ⟨1, rfl⟩
    · exact absurd hk (Option.some_ne_none ())

/-- The half-strip is the identity of one interval. -/
theorem isIdentity_halfStrip : IsIdentity halfStrip (intervalSectors 1) stripIn stripOut := by
  obtain ⟨e⟩ := nonempty_homeomorph_square
  exact ⟨fun _ => univ, fun _ => isClopen_univ, fun i j h => absurd (Subsingleton.elim i j) h,
    iUnion_const _, fun _ => ⟨subset_univ _, subset_univ _,
      ⟨(Homeomorph.Set.univ _).trans e⟩⟩⟩

/-- Two half-strips side by side. -/
abbrev twoStrips : OpenClosedBorderedSurface.{0} Unit := disjointUnion halfStrip halfStrip

/-- The incoming intervals of the two half-strips. -/
def twoIn : Fin 2 → Fin twoStrips.n := unionList stripIn stripIn

/-- The outgoing intervals of the two half-strips, in the order of the strips. -/
def twoOut : Fin 2 → Fin twoStrips.n := unionList stripOut stripOut

/-- The piece of a list in the first of two copies. -/
theorem piece_twoList_zero {S : OpenClosedBorderedSurface.{0} Unit} (l : Fin 1 → Fin S.n) :
    (disjointUnion S S).piece (unionList l l (0 : Fin 2)) = (S.piece (l 0)).map Sum.inl :=
  (piece_unionList l l _).trans (Fin.append_left _ _ (0 : Fin 1))

/-- The piece of a list in the second of two copies. -/
theorem piece_twoList_one {S : OpenClosedBorderedSurface.{0} Unit} (l : Fin 1 → Fin S.n) :
    (disjointUnion S S).piece (unionList l l (1 : Fin 2)) = (S.piece (l 0)).map Sum.inr :=
  (piece_unionList l l _).trans (Fin.append_right _ _ (0 : Fin 1))

/-- The first listed piece of two copies lies in the first copy, the second in the second. -/
theorem carrier_twoList_subset {S : OpenClosedBorderedSurface.{0} Unit} (l : Fin 1 → Fin S.n)
    (i : Fin 2) :
    ((disjointUnion S S).piece (unionList l l i)).carrier ⊆
      (![range Sum.inl, range Sum.inr] : Fin 2 → Set (S.W ⊕ S.W)) i := by
  fin_cases i
  · intro z hz
    have e := carrier_map' (Sum.inl : S.W → S.W ⊕ S.W) (S.piece (l 0))
    rw [← piece_twoList_zero l] at e
    exact image_subset_range _ _ (e ▸ hz)
  · intro z hz
    have e := carrier_map' (Sum.inr : S.W → S.W ⊕ S.W) (S.piece (l 0))
    rw [← piece_twoList_one l] at e
    exact image_subset_range _ _ (e ▸ hz)

/-- The two half-strips are purely open. -/
theorem isPurelyOpen_twoStrips : twoStrips.IsPurelyOpen twoIn twoOut :=
  isPurelyOpen_disjointUnion
    (fun _ h => HasDirection.false_of_true_of_false h.1 h.2)
    isPurelyOpen_halfStrip isPurelyOpen_halfStrip

/-- **The exchange of two intervals** is purely open. -/
theorem isPurelyOpen_exchange :
    twoStrips.IsPurelyOpen twoIn fun i => twoOut (finAddFlip (m := 1) (n := 1) i) := by
  obtain ⟨⟨a, b, c, d, e, f⟩, g, h⟩ := isPurelyOpen_twoStrips
  have hr : range (fun i => twoOut (finAddFlip (m := 1) (n := 1) i)) = range twoOut :=
    (finAddFlip (m := 1) (n := 1)).surjective.range_comp twoOut
  exact ⟨⟨a, b.comp (finAddFlip (m := 1) (n := 1)).injective, c, fun i => d _, e,
    fun k s hk => hr ▸ f k s hk⟩, fun k hk => hr ▸ g k hk, h⟩

/-- The two half-strips in their own order are an identity. -/
theorem isIdentity_twoStrips : IsIdentity twoStrips (intervalSectors 2) twoIn twoOut := by
  obtain ⟨e⟩ := nonempty_homeomorph_square
  refine ⟨(![range Sum.inl, range Sum.inr] : Fin 2 → Set (halfStrip.W ⊕ halfStrip.W)),
    fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · exact isClopen_range_inl
    · exact isClopen_range_inr
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact isCompl_range_inl_range_inr.disjoint
    · exact isCompl_range_inl_range_inr.disjoint.symm
    · exact absurd rfl hij
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases z with x | x
    · exact ⟨0, mem_range_self x⟩
    · exact ⟨1, mem_range_self x⟩
  · refine ⟨carrier_twoList_subset stripIn i, carrier_twoList_subset stripOut i, ?_⟩
    fin_cases i
    · exact ⟨Topology.IsEmbedding.inl.toHomeomorph.symm.trans e⟩
    · exact ⟨Topology.IsEmbedding.inr.toHomeomorph.symm.trans e⟩

/-- The annulus with one incoming and one outgoing interval on one of its circles is purely
open. -/
theorem isPurelyOpen_annulus :
    throughAnnulus.IsPurelyOpen (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5) :=
  strings_through

/-- The annulus with two incoming intervals is purely open. -/
theorem isPurelyOpen_annulusCap :
    capAnnulus.IsPurelyOpen (![0, 2] : Fin 2 → Fin 5) (Fin.elim0 : Fin 0 → Fin 5) :=
  strings_cap

/-- Two annuli with two incoming intervals each are purely open. -/
theorem isPurelyOpen_twoAnnulusCaps :
    (disjointUnion capAnnulus capAnnulus).IsPurelyOpen
      (unionList (![0, 2] : Fin 2 → Fin 5) (![0, 2] : Fin 2 → Fin 5))
      (unionList (Fin.elim0 : Fin 0 → Fin 5) (Fin.elim0 : Fin 0 → Fin 5)) :=
  strings_disjointUnion (fun _ => not_both_directions) strings_cap strings_cap

/-- The empty surface is planar. -/
theorem isPlanarOpen_emptySurface :
    (OpenClosedAnnulus.emptySurface.{0} Unit).IsPlanarOpen (Fin.elim0 : Fin 0 → Fin 0)
      (Fin.elim0 : Fin 0 → Fin 0) :=
  ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩, fun k => Fin.elim0 k, fun x => isEmptyElim x⟩,
    isEmptyElim, Topology.IsEmbedding.of_subsingleton _, isEmptyElim, fun i => i.elim0,
    fun i => i.elim0, isEmptyElim⟩

/-! ### Planarity -/

/-- **The half-strip is planar.** -/
theorem isPlanarOpen_halfStrip : halfStrip.IsPlanarOpen stripIn stripOut := by
  obtain ⟨e0, e1, e3, e2⟩ := stripEmbedding_ends
  refine ⟨isPurelyOpen_halfStrip, stripEmbedding, isEmbedding_stripEmbedding,
    fun p => (stripEmbedding_snd_mem p).1, fun i => ?_, fun j => ?_,
    fun p => ⟨fun h => ⟨0, (stripEmbedding_snd_mem p).2.1 h⟩,
      fun h => ⟨0, (stripEmbedding_snd_mem p).2.2 h⟩⟩⟩
  · fin_cases i
    refine ⟨discEdge 0 1, discPt 0, discPt 1, rfl, ?_, ?_, ?_⟩
    · refine image_edges.1.trans ?_
      norm_num
    · rw [e0]
      norm_num
    · rw [e1]
      norm_num
  · fin_cases j
    refine ⟨discEdge 2 3, discPt 3, discPt 2, rfl, ?_, ?_, ?_⟩
    · refine image_edges.2.trans ?_
      norm_num
    · rw [e3]
      norm_num
    · rw [e2]
      norm_num

/-- **Two half-strips are planar.** -/
theorem isPlanarOpen_twoStrips : twoStrips.IsPlanarOpen twoIn twoOut :=
  isPlanarOpen_disjointUnion isPlanarOpen_halfStrip isPlanarOpen_halfStrip isPurelyOpen_twoStrips

theorem piece_map_eq {W W' : Type} {j : W → W'} {p : Set W × W × W} {J : Set W'} {a b : W'}
    (h : Piece.map j (p.1, Sum.inr p.2) = (J, Sum.inr (a, b))) :
    j '' p.1 = J ∧ j p.2.1 = a ∧ j p.2.2 = b :=
  ⟨congrArg Prod.fst h, congrArg (fun q : W' × W' => q.1) (Sum.inr_injective (congrArg Prod.snd h)),
    congrArg (fun q : W' × W' => q.2) (Sum.inr_injective (congrArg Prod.snd h))⟩

/-- **The exchange of two intervals is not planar** in two copies of a surface in which a path
joins the incoming interval to the outgoing one: the paths of the two copies would cross. -/
theorem not_isPlanarOpen_exchange_of_path {S : OpenClosedBorderedSurface.{0} Unit}
    {inc out : Fin 1 → Fin S.n} {c : ℝ → S.W} (hc : Continuous c) {I J : Set S.W} {x y : S.W}
    (hI : S.piece (inc 0) = (I, Sum.inr (c 0, y))) (hJ : S.piece (out 0) = (J, Sum.inr (x, c 1))) :
    ¬ (disjointUnion S S).IsPlanarOpen (unionList inc inc)
      fun i => unionList out out (finAddFlip (m := 1) (n := 1) i) := by
  rintro ⟨-, e, he, -, hi, ho, hz⟩
  let clamp : ℝ → ℝ := fun t => max 0 (min t 1)
  let γ : ℝ → ℝ × ℝ := fun t => e (Sum.inl (c (clamp t)))
  let δ : ℝ → ℝ × ℝ := fun t => e (Sum.inr (c (clamp t)))
  have hcl : Continuous fun t => c (clamp t) := hc.comp (by fun_prop)
  have hγ : Continuous γ := he.continuous.comp (continuous_inl.comp hcl)
  have hδ : Continuous δ := he.continuous.comp (continuous_inr.comp hcl)
  have c0 : clamp 0 = 0 := by simp [clamp]
  have c1 : clamp 1 = 1 := by simp [clamp]
  have hγ0 : γ 0 = (((0 : ℕ) : ℝ) + 3 / 4, (0 : ℝ)) := by
    obtain ⟨K, a, b, hK, -, ha, -⟩ := hi 0
    rw [piece_twoList_zero, hI] at hK
    obtain ⟨-, rfl, -⟩ := piece_map_eq (p := (I, c 0, y)) hK
    change e (Sum.inl (c (clamp 0))) = _
    rw [c0]
    exact ha
  have hδ0 : δ 0 = (((1 : ℕ) : ℝ) + 3 / 4, (0 : ℝ)) := by
    obtain ⟨K, a, b, hK, -, ha, -⟩ := hi 1
    rw [piece_twoList_one, hI] at hK
    obtain ⟨-, rfl, -⟩ := piece_map_eq (p := (I, c 0, y)) hK
    change e (Sum.inr (c (clamp 0))) = _
    rw [c0]
    exact ha
  have hγ1 : γ 1 = (((1 : ℕ) : ℝ) + 5 / 4, (1 : ℝ)) := by
    obtain ⟨K, a, b, hK, -, -, hb⟩ := ho 1
    replace hK : (disjointUnion S S).piece (unionList out out (0 : Fin 2)) =
      (K, Sum.inr (a, b)) := hK
    rw [piece_twoList_zero, hJ] at hK
    obtain ⟨-, -, rfl⟩ := piece_map_eq (p := (J, x, c 1)) hK
    change e (Sum.inl (c (clamp 1))) = _
    rw [c1]
    exact hb
  have hδ1 : δ 1 = (((0 : ℕ) : ℝ) + 5 / 4, (1 : ℝ)) := by
    obtain ⟨K, a, b, hK, -, -, hb⟩ := ho 0
    replace hK : (disjointUnion S S).piece (unionList out out (1 : Fin 2)) =
      (K, Sum.inr (a, b)) := hK
    rw [piece_twoList_one, hJ] at hK
    obtain ⟨-, -, rfl⟩ := piece_map_eq (p := (J, x, c 1)) hK
    change e (Sum.inr (c (clamp 1))) = _
    rw [c1]
    exact hb
  -- where the two copies meet the edges
  have meetBottom : ∀ q : S.W ⊕ S.W, (e q).2 = 0 →
      (q ∈ range Sum.inl → (e q).1 ≤ 5 / 4) ∧ (q ∈ range Sum.inr → 7 / 4 ≤ (e q).1) := by
    intro q hq
    obtain ⟨i, hi'⟩ := (hz q).1 hq
    have hh := ((hi i).height hi').2
    have hsub := carrier_twoList_subset inc i hi'
    fin_cases i
    · refine ⟨fun _ => by simpa using hh.2.trans (by norm_num), fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := hsub
      exact absurd hy Sum.inr_ne_inl
    · refine ⟨fun ⟨y, hy⟩ => ?_, fun _ => le_trans (by norm_num) hh.1⟩
      obtain ⟨x, rfl⟩ := hsub
      exact absurd hy Sum.inl_ne_inr
  have meetTop : ∀ q : S.W ⊕ S.W, (e q).2 = 1 →
      (q ∈ range Sum.inl → 7 / 4 ≤ (e q).1) ∧ (q ∈ range Sum.inr → (e q).1 ≤ 5 / 4) := by
    intro q hq
    obtain ⟨i, hi'⟩ := (hz q).2 hq
    have hh := ((ho i).height hi').2
    have hsub := carrier_twoList_subset out (finAddFlip (m := 1) (n := 1) i) hi'
    fin_cases i
    · refine ⟨fun ⟨y, hy⟩ => ?_, fun _ => by simpa using hh.2.trans (by norm_num)⟩
      obtain ⟨x, rfl⟩ := hsub
      exact absurd hy Sum.inl_ne_inr
    · refine ⟨fun _ => le_trans (by norm_num) hh.1, fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := hsub
      exact absurd hy Sum.inr_ne_inl
  obtain ⟨s, t, hst⟩ := exists_crossing hγ hδ hγ0 hγ1 hδ0 hδ1
    (fun t h => by
      have := (meetBottom _ h).1 (mem_range_self _); push_cast; linarith)
    (fun t h => by
      have := (meetTop _ h).1 (mem_range_self _); push_cast; linarith)
    (fun t h => by
      have := (meetBottom _ h).2 (mem_range_self _); push_cast; linarith)
    (fun t h => by
      have := (meetTop _ h).2 (mem_range_self _); push_cast; linarith)
  exact Sum.inl_ne_inr (he.injective hst)

/-- **The exchange of two half-strips is not planar.** -/
theorem not_isPlanarOpen_exchange :
    ¬ twoStrips.IsPlanarOpen twoIn fun i => twoOut (finAddFlip (m := 1) (n := 1) i) :=
  not_isPlanarOpen_exchange_of_path (S := halfStrip) (c := fun t => discPt (2 * t))
    (continuous_discPt.comp (by fun_prop)) (I := discEdge 0 1) (y := discPt 1)
    (J := discEdge 2 3) (x := discPt 3) (by simp only [mul_zero]; rfl)
    (by simp only [mul_one]; rfl)

/-- **The annulus with one interval on each side is planar.** -/
theorem isPlanarOpen_annulus :
    throughAnnulus.IsPlanarOpen (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5) := by
  refine ⟨isPurelyOpen_annulus, stripMap, isEmbedding_stripMap, stripMap_snd_mem,
    fun i => ?_, fun j => ?_, fun x => ⟨fun h => ⟨0, (stripMap_edges x).1 h⟩,
      fun h => ⟨0, (stripMap_edges x).2 h⟩⟩⟩
  · fin_cases i
    refine ⟨_, _, _, rfl, image_lower.trans (by norm_num), ?_, ?_⟩
    · exact (stripMap_lower ⟨le_rfl, zero_le_one⟩).trans (by norm_num)
    · exact (stripMap_lower ⟨zero_le_one, le_rfl⟩).trans (by norm_num)
  · fin_cases j
    refine ⟨_, _, _, rfl, image_upper.trans (by norm_num), ?_, ?_⟩
    · exact (stripMap_upper ⟨by norm_num, le_rfl⟩).trans (by norm_num)
    · exact (stripMap_upper ⟨le_rfl, by norm_num⟩).trans (by norm_num)

/-- **The exchange of two annuli is not planar.** -/
theorem not_isPlanarOpen_exchangeAnnuli :
    ¬ (disjointUnion throughAnnulus throughAnnulus).IsPlanarOpen
      (unionList (![0] : Fin 1 → Fin 5) (![0] : Fin 1 → Fin 5))
      fun i => unionList (![2] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5)
        (finAddFlip (m := 1) (n := 1) i) :=
  not_isPlanarOpen_exchange_of_path (S := throughAnnulus)
    (c := fun t => Surface.CutExamples.annulusPt (2 * t))
    (Surface.CutExamples.continuous_annulusPt.comp (by fun_prop))
    (I := Surface.CutExamples.annulusEdge 0 1) (y := Surface.CutExamples.annulusPt 1)
    (J := Surface.CutExamples.annulusEdge 2 3) (x := Surface.CutExamples.annulusPt 3)
    (by simp only [mul_zero]; rfl) (by simp only [mul_one]; rfl)

/-! ### Cobordisms which are not purely open -/

/-- Two cylinders are not purely open. -/
theorem not_isPurelyOpen_twoCylinders :
    ¬ (OpenClosedAnnulus.twoCylinders Unit).IsPurelyOpen (![0, 2] : Fin 2 → Fin 4)
      (![1, 3] : Fin 2 → Fin 4) := fun h => by
  have h0 := (OpenClosedAnnulus.isString_twoCylinders_iff true (some ((), ())) 0).1 (h.1.2.2.1 0)
  exact Option.some_ne_none _ h0.2

/-- The torus, as an open-closed surface without pieces. -/
def torus : OpenClosedBorderedSurface.{0} Unit where
  W := TorusOverHalfSpace
  orientation := TorusOverHalfSpace.orientation
  n := 0
  piece := Fin.elim0
  label := Fin.elim0
  isPieceOf i := i.elim0
  boundary_subset := by
    rw [TorusOverHalfSpace.boundary_eq_empty]
    exact empty_subset _
  meet i := i.elim0
  ends_subset i := i.elim0

/-- **A closed component is not purely open**, although it has no closed string boundary. -/
theorem not_isPurelyOpen_torus :
    ¬ torus.IsPurelyOpen (Fin.elim0 : Fin 0 → Fin torus.n) (Fin.elim0 : Fin 0 → Fin torus.n) :=
  fun h => Fin.elim0 (h.2.2 (TorusOverHalfSpace.mk 1 1)).choose

/-! ### Theories -/

/-- Two functions on one point are a pair of numbers. -/
def intervalEquiv : ((Fin 1 → Bool) →₀ ℚ) ≃ₗ[ℚ] ℚ × ℚ :=
  (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin 1 → Bool)).trans
    ((LinearEquiv.funCongrLeft ℚ ℚ (Equiv.funUnique (Fin 1) Bool).symm).trans
      { toFun := fun f => (f false, f true)
        invFun := fun p b => if b then p.2 else p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by ext b; cases b <;> rfl
        right_inv := fun p => rfl })

/-- **Example.**  A planar open TQFT in `ℚ`-modules with `Z(1) ≅ ℚ × ℚ`. -/
theorem exists_planarOpenTQFT :
    ∃ Z : PlanarOpenTQFT.{0} (ModuleCat.{0} ℚ), Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) :=
  ⟨colouringPlanarTQFT Bool, ⟨intervalEquiv.toModuleIso⟩⟩

/-- **Example.**  An open TQFT in `ℚ`-modules with `Z(1) ≅ ℚ × ℚ`. -/
theorem exists_openTQFT :
    ∃ Z : OpenTQFT.{0} (ModuleCat.{0} ℚ), Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) :=
  ⟨colouringOpenTQFT Bool, ⟨intervalEquiv.toModuleIso⟩⟩

/-- The trace of `ℚ × ℚ`. -/
def pairTrace : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ

theorem bijective_pairTrace :
    Function.Bijective ((LinearMap.mul ℚ (ℚ × ℚ)).compr₂ pairTrace) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun hp (1, 0)
    have h2 := LinearMap.congr_fun hp (0, 1)
    simp [pairTrace] at h1 h2
    exact Prod.ext h1 h2
  · refine LinearMap.ext fun q => ?_
    have e : q = q.1 • ((1, 0) : ℚ × ℚ) + q.2 • (0, 1) := by ext <;> simp
    conv_rhs => rw [e, map_add, map_smul, map_smul]
    simp [pairTrace, mul_comm]

/-- **Example.**  A closed TQFT in `ℚ`-modules with the algebra `ℚ × ℚ` on the circle. -/
theorem exists_closedTQFT :
    ∃ Z : ClosedTQFT (ModuleCat.{0} ℚ), Z.HasCircleAlgebra (ℚ × ℚ) pairTrace :=
  BordismB.TQFT.exists_hasCircleAlgebra ℚ (ℚ × ℚ) pairTrace bijective_pairTrace

/-- Every closed TQFT sends the empty one-manifold to the unit, up to isomorphism. -/
theorem closedTQFT_obj_empty {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] (Z : ClosedTQFT C) :
    Nonempty (Z.obj (BordismB.ClosedOrientedManifold.empty 1) ≅ 𝟙_ C) := by
  let := Z.laxBraided
  let := Z.isIso_ε
  exact ⟨(asIso (Functor.LaxMonoidal.ε Z.toFunctor)).symm⟩

/-- Every open TQFT sends the half-strip to the identity of the interval. -/
theorem map_halfStrip {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : OpenTQFT.{0} C) : Z.map halfStrip isPurelyOpen_halfStrip = 𝟙 (Z.obj 1) :=
  Z.functorial.2.2 _ _ _ _ isPurelyOpen_halfStrip isIdentity_halfStrip

/-- Every planar open TQFT sends the half-strip to the identity of the interval. -/
theorem map_halfStrip_planar {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (Z : PlanarOpenTQFT.{0} C) : Z.map halfStrip isPlanarOpen_halfStrip = 𝟙 (Z.obj 1) :=
  Z.functorial.2.2 _ _ _ _ isPlanarOpen_halfStrip isIdentity_halfStrip

/-- Two caps side by side are purely open. -/
theorem isPurelyOpen_twoCaps :
    (disjointUnion capStrip capStrip).IsPurelyOpen (unionList capIn capIn)
      (unionList (Fin.elim0 : Fin 0 → Fin capStrip.n) (Fin.elim0 : Fin 0 → Fin capStrip.n)) :=
  isPurelyOpen_disjointUnion (fun _ h => HasDirection.false_of_true_of_false h.1 h.2)
    isPurelyOpen_capStrip isPurelyOpen_capStrip

/-- Every planar open TQFT sends the empty surface to the identity of the empty sequence. -/
theorem map_emptySurface {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (Z : PlanarOpenTQFT.{0} C) :
    Z.map (OpenClosedAnnulus.emptySurface.{0} Unit) isPlanarOpen_emptySurface = 𝟙 (Z.obj 0) :=
  Z.functorial.2.2 _ _ _ _ isPlanarOpen_emptySurface
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      eq_univ_of_forall fun x => isEmptyElim x, fun i => i.elim0⟩

/-- Every open TQFT takes two annuli with two incoming intervals each to the tensor square of
the value of one. -/
theorem map_twoAnnulusCaps {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : OpenTQFT.{0} C) :
    (Z.tensor 2 2).hom ≫ Z.map (disjointUnion capAnnulus capAnnulus) isPurelyOpen_twoAnnulusCaps =
      (Z.map capAnnulus isPurelyOpen_annulusCap ⊗ₘ Z.map capAnnulus isPurelyOpen_annulusCap) ≫
        (Z.tensor 0 0).hom :=
  Z.map_union _ _ _ _ _ _ _ _ _ _ _ _ _ isPurelyOpen_annulusCap isPurelyOpen_annulusCap
    isPurelyOpen_twoAnnulusCaps (isFreeUnion_disjointUnion _ _ _ _)

/-- Every open TQFT pairs four intervals by two caps as the tensor square of its pairing. -/
theorem map_twoCaps {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : OpenTQFT.{0} C) :
    (Z.tensor 2 2).hom ≫ Z.map (disjointUnion capStrip capStrip) isPurelyOpen_twoCaps =
      (Z.map capStrip isPurelyOpen_capStrip ⊗ₘ Z.map capStrip isPurelyOpen_capStrip) ≫
        (Z.tensor 0 0).hom :=
  Z.map_union _ _ _ _ _ _ _ _ _ _ _ _ _ isPurelyOpen_capStrip isPurelyOpen_capStrip
    isPurelyOpen_twoCaps (isFreeUnion_disjointUnion _ _ _ _)

/-- **The symmetry.**  Every open TQFT sends the exchange of two intervals to the braiding. -/
theorem map_exchange {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : OpenTQFT.{0} C) :
    (Z.tensor 1 1).hom ≫ Z.map twoStrips isPurelyOpen_exchange =
      (β_ (Z.obj 1) (Z.obj 1)).hom ≫ (Z.tensor 1 1).hom :=
  Z.map_symm isPurelyOpen_exchange (by
    have h : (fun i => twoOut (finAddFlip (m := 1) (n := 1) (finAddFlip (m := 1) (n := 1) i))) =
        twoOut := by
      funext i
      congr 1
      fin_cases i <;> rfl
    rw [h]
    exact isIdentity_twoStrips)

/-- Every planar open TQFT sends two half-strips to the tensor product of the values of one. -/
theorem map_twoStrips {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (Z : PlanarOpenTQFT.{0} C) :
    (Z.tensor 1 1).hom ≫ Z.map twoStrips isPlanarOpen_twoStrips =
      (Z.map halfStrip isPlanarOpen_halfStrip ⊗ₘ Z.map halfStrip isPlanarOpen_halfStrip) ≫
        (Z.tensor 1 1).hom :=
  Z.map_union _ _ _ _ _ _ _ _ _ _ _ _ _ isPlanarOpen_halfStrip isPlanarOpen_halfStrip
    isPlanarOpen_twoStrips (isFreeUnion_disjointUnion _ _ _ _)

/-- **The pairing.**  In the theory of two colours the strip with two incoming intervals pairs
equal colours to `1` and different colours to `0`. -/
theorem colouringCount_capStrip (a : Fin 2 → Bool) :
    colouringCount capStrip capIn (Fin.elim0 : Fin 0 → Fin capStrip.n) a Fin.elim0 =
      if a 0 = a 1 then 1 else 0 := by
  have : PreconnectedSpace capStrip.W := inferInstanceAs (PreconnectedSpace (ClosedBall 2))
  obtain ⟨x, hx⟩ := (isConnected_carrier capStrip (capIn 0)).nonempty
  obtain ⟨y, hy⟩ := (isConnected_carrier capStrip (capIn 1)).nonempty
  have hconst : ∀ f : LocallyConstant capStrip.W Bool, ∀ z w, f z = f w := fun f =>
    f.isLocallyConstant.apply_eq_of_preconnectedSpace
  by_cases h : a 0 = a 1
  · rw [if_pos h]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
      ⟨⟨LocallyConstant.const _ (a 0), ?_, fun j => j.elim0⟩⟩⟩
    · rw [hconst f.1 z x, hconst g.1 z x, f.2.1 0 x hx, g.2.1 0 x hx]
    · intro i z _
      fin_cases i
      · rfl
      · exact h
  · rw [if_neg h]
    have : IsEmpty {f : LocallyConstant capStrip.W Bool // HasBoundaryValues f capIn a ∧
        HasBoundaryValues f (Fin.elim0 : Fin 0 → Fin capStrip.n) Fin.elim0} :=
      ⟨fun f => h ((f.2.1 0 x hx).symm.trans ((hconst f.1 x y).trans (f.2.1 1 y hy)))⟩
    exact Nat.card_of_isEmpty

/-- **The exchange in the example is not the identity.** -/
theorem colouringMap_exchange_ne :
    colouringMap Bool twoStrips twoIn (fun i => twoOut (finAddFlip (m := 1) (n := 1) i)) ≠
      𝟙 (colouringObj Bool 2) := by
  intro h
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    (Finsupp.single (![true, false] : Fin 2 → Bool) (1 : ℚ))
  change colouringMatrix Bool twoStrips twoIn _ (Finsupp.single ![true, false] 1) =
    Finsupp.single ![true, false] 1 at h'
  rw [colouringMatrix_single] at h'
  have key : ∀ b : Fin 2 → Bool,
      colouringCount twoStrips twoIn (fun i => twoOut (finAddFlip (m := 1) (n := 1) i))
        ![true, false] b = if ![false, true] = b then 1 else 0 := by
    intro b
    rw [← colouringCount_comp_out (out := fun i => twoOut (finAddFlip (m := 1) (n := 1) i))
      (σ := finAddFlip (m := 1) (n := 1))]
    have e : (fun i => twoOut (finAddFlip (m := 1) (n := 1) (finAddFlip (m := 1) (n := 1) i))) =
        twoOut := by
      funext i
      congr 1
      fin_cases i <;> rfl
    rw [e, colouringCount_of_isIdentity isIdentity_twoStrips]
    refine if_congr ⟨fun hb => ?_, fun hb => ?_⟩ rfl rfl
    · funext i
      fin_cases i
      · exact congrFun hb 1
      · exact congrFun hb 0
    · subst hb
      funext i
      fin_cases i <;> rfl
  simp only [key, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
  have := congrFun (Finsupp.single_left_injective one_ne_zero h') 0
  simp at this

/-- A colouring of the connected annulus has one colour. -/
theorem colouringCount_annulus (a b : Fin 1 → Bool) :
    colouringCount throughAnnulus (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5) a b =
      if a = b then 1 else 0 := by
  have : PreconnectedSpace throughAnnulus.W :=
    inferInstanceAs (PreconnectedSpace Surface.CutExamples.Annulus)
  obtain ⟨x, hx⟩ := (isConnected_carrier throughAnnulus (0 : Fin 5)).nonempty
  obtain ⟨y, hy⟩ := (isConnected_carrier throughAnnulus (2 : Fin 5)).nonempty
  have hconst : ∀ f : LocallyConstant throughAnnulus.W Bool, ∀ z w, f z = f w := fun f =>
    f.isLocallyConstant.apply_eq_of_preconnectedSpace
  by_cases h : a = b
  · rw [if_pos h]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
      ⟨⟨LocallyConstant.const _ (a 0), ?_, ?_⟩⟩⟩
    · rw [hconst f.1 z x, hconst g.1 z x, f.2.1 0 x hx, g.2.1 0 x hx]
    · intro i z _
      fin_cases i
      rfl
    · intro j z _
      fin_cases j
      exact congrFun h 0
  · rw [if_neg h]
    have : IsEmpty {f : LocallyConstant throughAnnulus.W Bool //
        HasBoundaryValues f (![0] : Fin 1 → Fin 5) a ∧
          HasBoundaryValues f (![2] : Fin 1 → Fin 5) b} :=
      ⟨fun f => h (funext fun i => by
        fin_cases i
        exact (f.2.1 0 x hx).symm.trans ((hconst f.1 x y).trans (f.2.2 0 y hy)))⟩
    exact Nat.card_of_isEmpty

/-- **The pairing of the example.**  There is an open TQFT on `ℚ × ℚ` in which the strip with
two incoming intervals pairs `p` and `q` to the trace of `p * q`. -/
theorem exists_openTQFT_pairing :
    ∃ (Z : OpenTQFT.{0} (ModuleCat.{0} ℚ)) (e : Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)),
      ∀ p q : ℚ × ℚ,
        Z.unit.inv.hom ((Z.map capStrip isPurelyOpen_capStrip).hom
          ((Z.tensor 1 1).hom.hom (e.inv.hom p ⊗ₜ[ℚ] e.inv.hom q))) = pairTrace (p * q) := by
  refine ⟨colouringOpenTQFT Bool, intervalEquiv.toModuleIso, fun p q => ?_⟩
  let c : Bool → Fin 1 → Bool := fun t _ => t
  have hsym : ∀ p : ℚ × ℚ, intervalEquiv.symm p =
      p.1 • Finsupp.single (c false) (1 : ℚ) + p.2 • Finsupp.single (c true) (1 : ℚ) := fun p => by
    refine intervalEquiv.injective ?_
    rw [LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul]
    ext <;> simp [intervalEquiv, c, Equiv.funUnique, Pi.single_apply, funext_iff, uniqueElim]
  have key : ∀ t t', (colouringUnit Bool).inv.hom (colouringMatrix Bool capStrip capIn
      (Fin.elim0 : Fin 0 → Fin capStrip.n)
      (colouringAppend Bool 1 1 (Finsupp.single (c t) 1 ⊗ₜ[ℚ] Finsupp.single (c t') 1))) =
        if t = t' then (1 : ℚ) else 0 := fun t t' => by
    rw [colouringAppend_single, colouringMatrix_single,
      Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool), colouringCount_capStrip]
    have hu : (colouringUnit Bool).inv.hom (Finsupp.single (Fin.elim0 : Fin 0 → Bool) (1 : ℚ)) =
        1 := by
      rw [← colouringUnit_one]
      exact (colouringUnit Bool).toLinearEquiv.symm_apply_apply 1
    have e : (Fin.append (c t) (c t') 0 = Fin.append (c t) (c t') 1) ↔ t = t' := Iff.rfl
    simp only [e, map_smul, hu, smul_eq_mul, mul_one]
    push_cast
    rfl
  change (colouringUnit Bool).inv.hom (colouringMatrix Bool capStrip capIn
    (Fin.elim0 : Fin 0 → Fin capStrip.n)
    (colouringAppend Bool 1 1 (intervalEquiv.symm p ⊗ₜ[ℚ] intervalEquiv.symm q))) = _
  rw [hsym, hsym]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_add, map_smul, key]
  simp [pairTrace]
  ring

/-- **Example.**  In a planar open TQFT on `ℚ × ℚ` the annulus with one interval on each side
goes to the identity, the window element of `ℚ × ℚ` being `1`.  The exchange of two intervals
is not in the domain of a planar open TQFT, although two half-strips are. -/
theorem exists_planarOpenTQFT_annulus :
    ∃ Z : PlanarOpenTQFT.{0} (ModuleCat.{0} ℚ),
      Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) ∧
      Z.map throughAnnulus isPlanarOpen_annulus = 𝟙 (Z.obj 1) ∧
      twoStrips.IsPlanarOpen twoIn twoOut ∧
      ¬ twoStrips.IsPlanarOpen twoIn fun i => twoOut (finAddFlip (m := 1) (n := 1) i) := by
  refine ⟨colouringPlanarTQFT Bool, ⟨intervalEquiv.toModuleIso⟩, ?_, isPlanarOpen_twoStrips,
    not_isPlanarOpen_exchange⟩
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
  change colouringMatrix Bool throughAnnulus (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5)
    (Finsupp.single a 1) = Finsupp.single a 1
  refine (colouringMatrix_single throughAnnulus _ _ a).trans ?_
  simp only [colouringCount_annulus, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Example.**  In an open TQFT on `ℚ × ℚ` the exchange of two intervals, which is not
planar, does not go to the identity.  The torus and two cylinders are not in the domain of an
open TQFT. -/
theorem exists_openTQFT_exchange :
    ∃ Z : OpenTQFT.{0} (ModuleCat.{0} ℚ),
      Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) ∧
      Z.map twoStrips isPurelyOpen_exchange ≠ 𝟙 (Z.obj 2) ∧
      ¬ torus.IsPurelyOpen (Fin.elim0 : Fin 0 → Fin torus.n) (Fin.elim0 : Fin 0 → Fin torus.n) ∧
      ¬ (OpenClosedAnnulus.twoCylinders Unit).IsPurelyOpen (![0, 2] : Fin 2 → Fin 4)
        (![1, 3] : Fin 2 → Fin 4) :=
  ⟨colouringOpenTQFT Bool, ⟨intervalEquiv.toModuleIso⟩, colouringMap_exchange_ne,
    not_isPurelyOpen_torus, not_isPurelyOpen_twoCylinders⟩

/-- No planar open TQFT has the zero space for the empty sequence. -/
theorem not_subsingleton_obj_zero (Z : PlanarOpenTQFT.{0} (ModuleCat.{0} ℚ)) :
    ¬ Subsingleton (Z.obj 0) := fun _ =>
  have h1 : (1 : ℚ) = 0 :=
    Z.unit.toLinearEquiv.injective (Subsingleton.elim (α := Z.obj 0) _ _)
  one_ne_zero h1

/-! ### Sewing -/

/-- The disc with one outgoing interval is purely open. -/
theorem isPurelyOpen_unitDisc :
    unitDisc.IsPurelyOpen (Fin.elim0 : Fin 0 → Fin 2) (![0] : Fin 1 → Fin 2) := by
  refine ⟨⟨fun i => i.elim0, Function.injective_of_subsingleton _, fun i => i.elim0, fun j => ?_,
    fun k s hk => absurd (OpenClosedSewnDiscs.eq_zero_of_isString hk).2 (by decide),
    fun k s hk => ⟨0, (OpenClosedSewnDiscs.eq_zero_of_isString hk).1.symm⟩⟩, fun k hk => ?_,
    freeBoundary_oneArc _ _⟩
  · fin_cases j
    exact isString_oneArc _ _
  · change Fin 2 at k
    fin_cases k
    · exact Or.inr ⟨0, rfl⟩
    · exact absurd hk (Option.some_ne_none ())

/-- The disc with one incoming interval is purely open. -/
theorem isPurelyOpen_counitDisc :
    counitDisc.IsPurelyOpen (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  refine ⟨⟨Function.injective_of_subsingleton _, fun j => j.elim0, fun i => ?_, fun j => j.elim0,
    fun k s hk => ⟨0, (OpenClosedSewnDiscs.eq_zero_of_isString hk).1.symm⟩,
    fun k s hk => absurd (OpenClosedSewnDiscs.eq_zero_of_isString hk).2 (by decide)⟩,
    fun k hk => ?_, freeBoundary_oneArc _ _⟩
  · fin_cases i
    exact isString_oneArc _ _
  · change Fin 2 at k
    fin_cases k
    · exact Or.inl ⟨0, rfl⟩
    · exact absurd hk (Option.some_ne_none ())

/-- The disc with free boundary is purely open. -/
theorem isPurelyOpen_freeDisc :
    freeDisc.IsPurelyOpen (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 1) :=
  ⟨⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0,
    fun _ _ hk => absurd hk.1 (Option.some_ne_none ()),
    fun _ _ hk => absurd hk.1 (Option.some_ne_none ())⟩,
    fun _ hk => absurd hk (Option.some_ne_none ()),
    fun x => ⟨(0 : Fin 1), Option.some_ne_none (), discPt 0,
      (Set.ext_iff.1 (PreconnectedSpace.connectedComponent_eq_univ (X := ClosedBall 2) x) _).2
        trivial, mem_range_self _⟩⟩

theorem isEmbedding_coords {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : ClosedBall 2 → ClosedBall 2}
    (hc : Continuous f) (hf : Function.Injective f) :
    Topology.IsEmbedding fun p : ClosedBall 2 => (1 + a * (f p).val 0, c + b * (f p).val 1) := by
  have hp : ∀ i : Fin 2, Continuous fun p : ClosedBall 2 => (f p).val i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp (ClosedBall.continuous_val.comp hc)
  refine (Continuous.isClosedEmbedding ((continuous_const.add (continuous_const.mul (hp 0))).prodMk
    (continuous_const.add (continuous_const.mul (hp 1)))) fun p q h => hf ?_).isEmbedding
  simp only [Pi.add_apply, Pi.mul_apply, Prod.mk.injEq, add_right_inj, mul_right_inj' ha,
    mul_right_inj' hb] at h
  refine ClosedBall.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h.1, h.2]

theorem image_chord (h : ℝ) :
    (fun z : ClosedBall 2 => (1 + 1 / 4 * z.val 0, h + 1 / 2 * z.val 1)) '' {z | z.val 1 = 0} =
      Icc (((0 : ℕ) : ℝ) + 3 / 4) ((0 : ℕ) + 5 / 4) ×ˢ {h} := by
  ext ⟨s, t⟩
  simp only [mem_image, mem_prod, mem_Icc, mem_singleton_iff, Prod.mk.injEq, Nat.cast_zero,
    zero_add]
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    obtain ⟨hb, -⟩ := coord_bounds z
    have h0 : -1 ≤ z.val 0 ∧ z.val 0 ≤ 1 := abs_le.1 (by
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith)
    have hz' : z.val 1 = 0 := hz
    rw [hz']
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨⟨hs, hs'⟩, rfl⟩
    have hn : ‖(!₂[4 * (s - 1), 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
      have := abs_le.2 (show -(1 / 4 : ℝ) ≤ s - 1 ∧ s - 1 ≤ 1 / 4 from
        ⟨by linarith, by linarith⟩)
      linarith
    exact ⟨ClosedBall.mk _ hn, by simp [ClosedBall.val_mk], by simp [ClosedBall.val_mk],
      by simp [ClosedBall.val_mk]⟩

/-- The disc with one outgoing interval is planar. -/
theorem isPlanarOpen_unitDisc :
    unitDisc.IsPlanarOpen (Fin.elim0 : Fin 0 → Fin 2) (![0] : Fin 1 → Fin 2) := by
  have hend : ∀ t ∈ Icc (arcStart 1) (arcStart 1 + 1), (toHalf one_sign (discPt t)).val 1 = 0 :=
    fun t ht => (pressY_eq_zero_iff one_sign _).2 ⟨t, ht, rfl⟩
  refine ⟨isPurelyOpen_unitDisc,
    fun p => (1 + 1 / 4 * (toHalf one_sign p).val 0, 1 + 1 / 2 * (toHalf one_sign p).val 1),
    isEmbedding_coords (by norm_num) (by norm_num) (continuous_toHalf _) (injective_toHalf _),
    fun (p : ClosedBall 2) => ?_, fun i => i.elim0, fun j => ?_,
    fun (p : ClosedBall 2) => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := abs_le.1 (coord_bounds (toHalf one_sign p)).2
    have h2 : 1 * (toHalf one_sign p).val 1 ≤ 0 := sign_mul_pressY one_sign p
    exact ⟨by linarith [h1.1], by linarith⟩
  · fin_cases j
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · exact (image_image _ (toHalf one_sign) _).symm.trans
        ((congrArg _ (image_arc one_sign)).trans (image_chord 1))
    · dsimp only [edgeEnds]
      rw [left_end_one.1, hend _ ⟨by linarith, le_rfl⟩]
      norm_num
    · dsimp only [edgeEnds]
      rw [left_end_one.2, hend _ ⟨le_rfl, by linarith⟩]
      norm_num
  · have := abs_le.1 (coord_bounds (toHalf one_sign p)).2
    change 1 + 1 / 2 * (toHalf one_sign p).val 1 = 0 at h
    linarith
  · refine ⟨0, (pressY_eq_zero_iff one_sign p).1 ?_⟩
    change 1 + 1 / 2 * (toHalf one_sign p).val 1 = 1 at h
    change (toHalf one_sign p).val 1 = 0
    linarith

/-- The disc with one incoming interval is planar. -/
theorem isPlanarOpen_counitDisc :
    counitDisc.IsPlanarOpen (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  have hend : ∀ t ∈ Icc (arcStart (-1)) (arcStart (-1) + 1),
      (toHalf neg_one_sign (discPt t)).val 1 = 0 :=
    fun t ht => (pressY_eq_zero_iff neg_one_sign _).2 ⟨t, ht, rfl⟩
  refine ⟨isPurelyOpen_counitDisc,
    fun p => (1 + 1 / 4 * (toHalf neg_one_sign p).val 0,
      0 + 1 / 2 * (toHalf neg_one_sign p).val 1),
    isEmbedding_coords (by norm_num) (by norm_num) (continuous_toHalf _) (injective_toHalf _),
    fun (p : ClosedBall 2) => ?_, fun i => ?_, fun j => j.elim0,
    fun (p : ClosedBall 2) => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := abs_le.1 (coord_bounds (toHalf neg_one_sign p)).2
    have h2 : -1 * (toHalf neg_one_sign p).val 1 ≤ 0 := sign_mul_pressY neg_one_sign p
    exact ⟨by linarith, by linarith [h1.2]⟩
  · fin_cases i
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · exact (image_image _ (toHalf neg_one_sign) _).symm.trans
        ((congrArg _ (image_arc neg_one_sign)).trans (image_chord 0))
    · dsimp only [edgeEnds]
      rw [left_end_neg.1, hend _ ⟨le_rfl, by linarith⟩]
      norm_num
    · dsimp only [edgeEnds]
      rw [left_end_neg.2, hend _ ⟨by linarith, le_rfl⟩]
      norm_num
  · refine ⟨0, (pressY_eq_zero_iff neg_one_sign p).1 ?_⟩
    change 0 + 1 / 2 * (toHalf neg_one_sign p).val 1 = 0 at h
    change (toHalf neg_one_sign p).val 1 = 0
    linarith
  · have := abs_le.1 (coord_bounds (toHalf neg_one_sign p)).2
    change 0 + 1 / 2 * (toHalf neg_one_sign p).val 1 = 1 at h
    linarith

/-- The disc with free boundary is planar. -/
theorem isPlanarOpen_freeDisc :
    freeDisc.IsPlanarOpen (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 1) := by
  refine ⟨isPurelyOpen_freeDisc,
    fun p : ClosedBall 2 => (1 + 1 / 4 * p.val 0, 1 / 2 + 1 / 4 * p.val 1),
    isEmbedding_coords (f := id) (by norm_num) (by norm_num) continuous_id Function.injective_id,
    fun (p : ClosedBall 2) => ?_, fun i => i.elim0, fun j => j.elim0,
    fun (p : ClosedBall 2) => ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals have h1 := abs_le.1 (coord_bounds p).2
  · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · change 1 / 2 + 1 / 4 * (p : ClosedBall 2).val 1 = 0 at h
    linarith [h1.1]
  · change 1 / 2 + 1 / 4 * (p : ClosedBall 2).val 1 = 1 at h
    linarith [h1.2]

/-- **Sewing.**  Every open TQFT takes the disc with free boundary to the unit disc followed by
the counit disc. -/
theorem map_freeDisc {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : OpenTQFT.{0} C) :
    Z.map freeDisc isPurelyOpen_freeDisc =
      Z.map unitDisc isPurelyOpen_unitDisc ≫ Z.map counitDisc isPurelyOpen_counitDisc :=
  Z.functorial.2.1 _ _ _ _ _ _ _ _ _ _ _ _ isPurelyOpen_unitDisc isPurelyOpen_counitDisc
    isPurelyOpen_freeDisc isSewing_freeDisc

/-- **Sewing in the plane.**  Every planar open TQFT takes the disc with free boundary to the
unit disc followed by the counit disc. -/
theorem map_freeDisc_planar {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (Z : PlanarOpenTQFT.{0} C) :
    Z.map freeDisc isPlanarOpen_freeDisc =
      Z.map unitDisc isPlanarOpen_unitDisc ≫ Z.map counitDisc isPlanarOpen_counitDisc :=
  Z.functorial.2.1 _ _ _ _ _ _ _ _ _ _ _ _ isPlanarOpen_unitDisc isPlanarOpen_counitDisc
    isPlanarOpen_freeDisc isSewing_freeDisc

/-- A disc with free boundary has one colouring for each colour. -/
theorem colouringCount_freeDisc (a b : Fin 0 → Bool) :
    colouringCount freeDisc (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 1) a b = 2 := by
  have : PreconnectedSpace freeDisc.W := inferInstanceAs (PreconnectedSpace (ClosedBall 2))
  let x : freeDisc.W := discPt 0
  have e : {f : LocallyConstant freeDisc.W Bool //
      HasBoundaryValues f (Fin.elim0 : Fin 0 → Fin 1) a ∧
        HasBoundaryValues f (Fin.elim0 : Fin 0 → Fin 1) b} ≃ Bool :=
    { toFun := fun f => f.1 x
      invFun := fun t => ⟨LocallyConstant.const _ t, fun i => i.elim0, fun i => i.elim0⟩
      left_inv := fun f => Subtype.ext (LocallyConstant.ext fun z =>
        f.1.isLocallyConstant.apply_eq_of_preconnectedSpace x z)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

/-- **The sewn value of the example.**  In a planar open TQFT on `ℚ × ℚ` the unit followed by the
counit, the disc with free boundary, is the scalar `2`, the trace of `1`. -/
theorem exists_planarOpenTQFT_sewn_value :
    ∃ Z : PlanarOpenTQFT.{0} (ModuleCat.{0} ℚ),
      Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) ∧
      Z.map unitDisc isPlanarOpen_unitDisc ≫ Z.map counitDisc isPlanarOpen_counitDisc =
        (2 : ℚ) • 𝟙 (Z.obj 0) := by
  refine ⟨colouringPlanarTQFT Bool, ⟨intervalEquiv.toModuleIso⟩, ?_⟩
  rw [← map_freeDisc_planar]
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
  change colouringMatrix Bool freeDisc (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 1)
    (Finsupp.single a 1) = (2 : ℚ) • Finsupp.single a 1
  refine (colouringMatrix_single freeDisc _ _ a).trans ?_
  rw [Fintype.sum_subsingleton _ a, colouringCount_freeDisc]
  norm_num

/-- **The sewn value of the example, open case.**  The unit followed by the counit is the scalar
`2`. -/
theorem exists_openTQFT_sewn_value :
    ∃ Z : OpenTQFT.{0} (ModuleCat.{0} ℚ),
      Nonempty (Z.obj 1 ≅ ModuleCat.of ℚ (ℚ × ℚ)) ∧
      Z.map unitDisc isPurelyOpen_unitDisc ≫ Z.map counitDisc isPurelyOpen_counitDisc =
        (2 : ℚ) • 𝟙 (Z.obj 0) := by
  refine ⟨colouringOpenTQFT Bool, ⟨intervalEquiv.toModuleIso⟩, ?_⟩
  rw [← map_freeDisc]
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
  change colouringMatrix Bool freeDisc (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 1)
    (Finsupp.single a 1) = (2 : ℚ) • Finsupp.single a 1
  refine (colouringMatrix_single freeDisc _ _ a).trans ?_
  rw [Fintype.sum_subsingleton _ a, colouringCount_freeDisc]
  norm_num

end OpenClosedBorderedSurface.RestrictedSanity

namespace OpenClosedCobordismCategory.RestrictedSanity

open Functor.LaxMonoidal Functor.OplaxMonoidal BordismB BordismB.ClosedOrientedManifold

/-- The discrete category of the natural numbers under addition is symmetric. -/
local instance discreteSymmetric : SymmetricCategory (Discrete (Multiplicative ℕ)) :=
  ⟨fun _ _ => Subsingleton.elim _ _⟩

/-- In the monoid of natural numbers, seen as a discrete category, every closed TQFT sends every
one-manifold to the unit: the sum with its reverse bounds a cylinder. -/
theorem closedTQFT_obj_eq_one (Z : ClosedTQFT (Discrete (Multiplicative ℕ)))
    (M : BordismB.ClosedOrientedManifold 1) :
    Z.obj M = ⟨1⟩ := by
  have h0 : Z.obj (empty 1) = ⟨1⟩ := Discrete.ext (Discrete.eq_of_hom (η Z.toFunctor) : _)
  have h1 := Discrete.eq_of_hom (Z.map (Hom.mk (cylinder M).bendIn : empty 1 ⟶ M.sum M.reverse))
  have h2 := Discrete.eq_of_hom (μ Z.toFunctor M M.reverse)
  have h3 : (Z.obj M).as * (Z.obj M.reverse).as = 1 := by
    rw [h0] at h1
    exact (h2.trans h1.symm)
  refine Discrete.ext (Multiplicative.toAdd.injective ?_)
  have := congrArg Multiplicative.toAdd h3
  simp only [toAdd_mul, toAdd_one] at this ⊢
  omega

/-- **Only one closed TQFT takes values in the discrete monoidal category of natural numbers.**
It is not so for functors, which may send the empty manifold anywhere. -/
theorem subsingleton_closedTQFT_discrete :
    Subsingleton (ClosedTQFT (Discrete (Multiplicative ℕ))) := by
  refine ⟨fun Z Z' => ?_⟩
  obtain ⟨F⟩ := Z
  rename_i hb hε hμ
  obtain ⟨G⟩ := Z'
  rename_i gb gε gμ
  have hF : F = G := CategoryTheory.Functor.ext
    (fun M => (closedTQFT_obj_eq_one { toFunctor := F } M).trans
      (closedTQFT_obj_eq_one { toFunctor := G } M).symm)
    fun _ _ _ => Subsingleton.elim _ _
  subst hF
  have : hb = gb := by
    rcases hb with ⟨⟩
    rcases gb with ⟨⟩
    congr
    rename_i a _ b _
    rcases a with ⟨⟩
    rcases b with ⟨⟩
    congr 1 <;> exact Subsingleton.elim _ _
  subst this
  rfl

end OpenClosedCobordismCategory.RestrictedSanity

end
