/-
Negligible endomorphisms of a row above planar pieces of links.
-/
import Canon.Bridge.Proofs.Export.Skein.NegligibleFlatBands
import Canon.Lemmas.TemperleyLieb.ComposeLaws

/-!
# Morphisms out of no points followed by negligible endomorphisms

Links that agree off coordinates of space and are planar there along drawings of the diagrams out
of no points, with straight lines leaving upwards.  Above such a drawing the straight lines are a
row, what that row carries is a drawing of a stacked diagram, and so a linear map that kills the
threadings of `S_{r-1}` kills every morphism that ends with a negligible endomorphism of the row.

## Main results

* `Export.BelowRow.carried_above_eq`: the classes of what is carried above a drawing, whatever
  the number of points below.
* `Export.linearCombination_below_row_eq_zero`
-/

open Set Function Bundle Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TLCat TL Diagram)
open Canon.Skein (IsPositiveEmbedding IsPlanarTangle graphPiece)
open Canon.Skein.BoxAlgebra
open Canon.Skein.Encircling (rowLines)

noncomputable section

namespace Export.BelowRow

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M}

/-- The levels of a window above the strip: from one upwards, two at one. -/
def aboveLevel (t : ℝ) : ℝ := 1 + Real.exp (t - 1)

/-- The window lies above level one. -/
lemma one_lt_aboveLevel (t : ℝ) : 1 < aboveLevel t := by
  have := Real.exp_pos (t - 1)
  unfold aboveLevel
  linarith

/-- Level one goes to level two. -/
lemma aboveLevel_one : aboveLevel 1 = 2 := by
  norm_num [aboveLevel]

/-- The levels of the window increase. -/
lemma strictMono_aboveLevel : StrictMono aboveLevel := fun _ _ h =>
  (add_lt_add_iff_left 1).2 (Real.exp_lt_exp.2 (sub_lt_sub_right h 1))

/-- The levels of the window are smooth. -/
lemma contDiff_aboveLevel : ContDiff ℝ ∞ aboveLevel :=
  contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))

/-- The levels of the window have positive derivative. -/
lemma deriv_aboveLevel_pos (t : ℝ) : 0 < deriv aboveLevel t := by
  have h : HasDerivAt aboveLevel (Real.exp (t - 1) * 1) t :=
    ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).sub_const 1)).const_add 1
  rw [h.deriv, mul_one]
  exact Real.exp_pos _

/-- The window is all of the plane above level one. -/
lemma range_aboveLevel_map :
    range (Prod.map (id : ℝ → ℝ) aboveLevel) = {z | 1 < z.2} := by
  ext z
  refine ⟨fun ⟨v, e⟩ => e ▸ one_lt_aboveLevel v.2,
    fun hz => ⟨(z.1, Real.log (z.2 - 1) + 1), Prod.ext rfl ?_⟩⟩
  show aboveLevel _ = z.2
  rw [aboveLevel, add_sub_cancel_right, Real.exp_log (sub_pos.2 hz)]
  ring

/-- The levels `[-1, 2]` brought to the strip. -/
def wideLevel (t : ℝ) : ℝ := (3 * t + 1) / 2

/-- The inverse of `wideLevel`. -/
def stripLevel (t : ℝ) : ℝ := (2 * t - 1) / 3

/-- `stripLevel` is a right inverse of `wideLevel`. -/
lemma wideLevel_stripLevel (t : ℝ) : wideLevel (stripLevel t) = t := by
  unfold wideLevel stripLevel; ring

/-- `stripLevel` is a left inverse of `wideLevel`. -/
lemma stripLevel_wideLevel (t : ℝ) : stripLevel (wideLevel t) = t := by
  unfold wideLevel stripLevel; ring

variable {m N : ℕ} {x : Fin m → ℝ} {p : Fin N → ℝ}

/-- A tangle up to the level two, with straight lines below and above, read in the strip. -/
lemma wide_tangle {D : Canon.PlanarMatching m N} {c : ℕ} {T : Set (ℝ × ℝ)}
    (hT : IsPlanarTangle x p (-1) 2 T D c) (hT1 : ∀ w ∈ T, |w.1| < 1) :
    IsPlanarTangle x p (-1) 1 (Prod.map id stripLevel '' T) D c ∧
      (∀ w ∈ Prod.map id stripLevel '' T, |w.1| < 1) ∧
      Prod.map id wideLevel ⁻¹' (T ∪ ({w | w.2 ≤ -1 ∧ ∃ i, w.1 = x i} ∪
        {w | 2 ≤ w.2 ∧ ∃ j, w.1 = p j})) =
        Prod.map id stripLevel '' T ∪ TailEnds.stripTails x p := by
  refine ⟨hT.image ?_ ?_ (fun i => ?_) (fun j => ?_) fun w hw => ?_, ?_, ?_⟩
  · unfold stripLevel; fun_prop
  · exact injective_id.prodMap fun a b h => by
      simpa [wideLevel_stripLevel] using congrArg wideLevel h
  · norm_num [stripLevel]
  · norm_num [stripLevel]
  · simp only [Prod.map_snd, stripLevel, mem_Icc] at hw ⊢
    refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩ <;> linarith [hw.1, hw.2]
  · rintro _ ⟨w, hw, rfl⟩
    exact hT1 w hw
  · ext w
    constructor
    · rintro (h | ⟨h, i, hi⟩ | ⟨h, j, hj⟩)
      · exact .inl ⟨_, h, Prod.ext rfl (stripLevel_wideLevel w.2)⟩
      · refine .inr (.inl ⟨?_, i, hi⟩)
        simp only [Prod.map_snd, wideLevel] at h
        linarith
      · refine .inr (.inr ⟨?_, j, hj⟩)
        simp only [Prod.map_snd, wideLevel] at h
        linarith
    · rintro (⟨v, hv, rfl⟩ | (⟨h, i, hi⟩ | ⟨h, j, hj⟩))
      · refine .inl ?_
        show Prod.map id wideLevel (Prod.map id stripLevel v) ∈ T
        simp only [Prod.map, id, wideLevel_stripLevel]
        exact hv
      · refine .inr (.inl ⟨?_, i, hi⟩)
        simp only [Prod.map_snd, wideLevel]
        linarith
      · refine .inr (.inr ⟨?_, j, hj⟩)
        simp only [Prod.map_snd, wideLevel]
        linarith

variable {R : Type*} [CommRing R] {A : Rˣ} [T2Space M]

/-- **What a row above a drawing carries.**  Its class and that of a drawing of the stacked
diagram are proportional by the loop values. -/
theorem carried_above_eq (hE : finrank ℝ E = 3) {φ : Canon.Skein.LineKink.Space → M}
    (hφ : IsPositiveEmbedding o φ) (hx : ∀ i, |x i| < 1) (hxi : Function.Injective x)
    (hp : ∀ i, |p i| < 1) (hm : StrictMono p) {D D' : Diagram m N} {F : Diagram N N}
    (hD' : D.comp F = D') {c c' cF : ℕ}
    {T T' : Set (ℝ × ℝ)} {L L' LF : Canon.FramedLink I M}
    (hT : IsPlanarTangle x p (-1) 1 T (Diagram.toMatching D) c)
    (hT1 : ∀ w ∈ T, |w.1| < 1)
    (hT' : IsPlanarTangle x p (-1) 1 T' (Diagram.toMatching D') c')
    (hT'1 : ∀ w ∈ T', |w.1| < 1)
    (hL : IsPlanarOver φ L (T ∪ TailEnds.stripTails x p))
    (hL' : IsPlanarOver φ L' (T' ∪ TailEnds.stripTails x p))
    (hout : AgreesOff φ L L') {ψ : Canon.Skein.LineKink.Space → M}
    (hψ : IsSubChart φ ψ (Prod.map id aboveLevel))
    (hLF : CarriesMatching ψ L p (Diagram.toMatching F) cF LF) :
    (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ c' • Canon.SkeinModule.mk o R A LF =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ (c + cF + D.loops F) •
        Canon.SkeinModule.mk o R A L' := by
  obtain ⟨U, hU, hU1, hLU, houtU⟩ := hLF
  have hg : StrictMono aboveLevel := strictMono_aboveLevel
  have hwide : ∀ t, 0 < deriv wideLevel t := fun t => by
    have h : HasDerivAt wideLevel (3 * 1 / 2) t :=
      (((hasDerivAt_id t).const_mul 3).add_const 1).div_const 2
    rw [h.deriv]
    norm_num
  obtain ⟨φ', hφ', hs⟩ := exists_isSubChart hφ (f := id) (g := wideLevel) contDiff_id
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const 2) (fun t => by simp) hwide
  have hrange : range φ' = range φ := by
    rw [hs.eq]
    refine Surjective.range_comp (fun q => ⟨!₂[q 0, stripLevel (q 1), q 2], ?_⟩) φ
    ext i
    fin_cases i <;>
      simp [Canon.verticalShear, Canon.planeProj, wideLevel_stripLevel]
  -- the segments above the strip
  have hseg : ∀ b, 1 < b → IsPlanarTangle p p 1 b (⋃ i, graphPiece (fun _ => p i) 1 b)
      (Diagram.toMatching (Diagram.id N)) 0 := fun b hb => by
    rw [Diagram.toMatching_id]
    exact isPlanarTangle_segments hm.injective hb
  have hext : ∀ {D : Diagram m N} {c : ℕ} {T : Set (ℝ × ℝ)} (b : ℝ), 1 < b →
      IsPlanarTangle x p (-1) 1 T (Diagram.toMatching D) c →
      IsPlanarTangle x p (-1) b (T ∪ ⋃ i, graphPiece (fun _ => p i) 1 b)
        (Diagram.toMatching D) c := fun {D c T} b hb h => by
    have h2 := h.stack (by norm_num) hb hm.injective (hseg b hb)
    rwa [Diagram.loopCount_toMatching, TemperleyLiebB.Diagram.loops_id_right,
      ← Diagram.toMatching_comp, TemperleyLiebB.Diagram.comp_id, add_zero, add_zero] at h2
  -- the stacked tangle
  have hUmap : IsPlanarTangle p p (aboveLevel (-1)) 2 (Prod.map id aboveLevel '' U)
      (Diagram.toMatching F) cF := by
    refine hU.image (continuous_id.prodMap contDiff_aboveLevel.continuous)
      (injective_id.prodMap hg.injective) (fun _ => rfl)
      (fun j => Prod.ext rfl aboveLevel_one) fun w hw => ?_
    simp only [Prod.map_snd, ← aboveLevel_one, mem_Icc, hg.le_iff_le, hg.injective.eq_iff]
    exact ⟨⟨hw.1, hw.2⟩, id, id⟩
  have he : aboveLevel (-1) < 2 := aboveLevel_one ▸ hg (by norm_num)
  have hS := (hext _ (one_lt_aboveLevel (-1)) hT).stack
    (lt_trans (by norm_num) (one_lt_aboveLevel (-1))) he hm.injective hUmap
  rw [Diagram.loopCount_toMatching, ← Diagram.toMatching_comp, hD'] at hS
  have hS1 : ∀ w ∈ (T ∪ ⋃ i, graphPiece (fun _ => p i) 1 (aboveLevel (-1))) ∪
      Prod.map id aboveLevel '' U, |w.1| < 1 := by
    rintro w ((h | h) | ⟨v, hv, rfl⟩)
    · exact hT1 w h
    · obtain ⟨-, i, hi⟩ := mem_segments.1 h
      exact hi ▸ hp i
    · exact hU1 v hv
  have hglue := hψ.glue hφ hL hLU houtU
  have hset : ((T ∪ TailEnds.stripTails x p) \ range (Prod.map id aboveLevel)) ∪
      Prod.map id aboveLevel '' (U ∪ rowTails p) =
      ((T ∪ ⋃ i, graphPiece (fun _ => p i) 1 (aboveLevel (-1))) ∪
        Prod.map id aboveLevel '' U) ∪
          ({w | w.2 ≤ -1 ∧ ∃ i, w.1 = x i} ∪ {w | 2 ≤ w.2 ∧ ∃ j, w.1 = p j}) := by
    rw [range_aboveLevel_map]
    ext w
    constructor
    · rintro (⟨(h | h | ⟨h, hj⟩), hn⟩ | ⟨v, (hv | ⟨hv, hj⟩), rfl⟩)
      · exact .inl (.inl (.inl h))
      · exact .inr (.inl h)
      · refine .inl (.inl (.inr (mem_segments.2 ⟨⟨h, ?_⟩, hj⟩)))
        exact (not_lt.1 hn).trans (one_lt_aboveLevel _).le
      · exact .inl (.inr ⟨v, hv, rfl⟩)
      · rcases le_abs'.1 hv with h | h
        · exact .inl (.inl (.inr (mem_segments.2
            ⟨⟨(one_lt_aboveLevel _).le, hg.monotone h⟩, hj⟩)))
        · exact .inr (.inr ⟨aboveLevel_one ▸ hg.monotone h, hj⟩)
    · rintro (((h | h) | ⟨v, hv, rfl⟩) | h' | ⟨h, hj⟩)
      · exact .inl ⟨.inl h, not_lt.2 (hT.level_mem h).2⟩
      · obtain ⟨⟨h1, h2⟩, hj⟩ := mem_segments.1 h
        rcases h1.lt_or_eq with h1 | h1
        · obtain ⟨v, hv⟩ := range_aboveLevel_map.superset (show w ∈ {z : ℝ × ℝ | 1 < z.2} from h1)
          refine .inr ⟨v, .inr ⟨le_abs'.2 (.inl ?_), ?_⟩, hv⟩
          · exact hg.le_iff_le.1 ((congrArg Prod.snd hv).trans_le h2)
          · obtain ⟨i, hi⟩ := hj
            exact ⟨i, (congrArg Prod.fst hv).trans hi⟩
        · exact .inl ⟨.inr (.inr ⟨h1.le, hj⟩), not_lt.2 h1.ge⟩
      · exact .inr ⟨v, .inl hv, rfl⟩
      · refine .inl ⟨.inr (.inl h'), fun hr => ?_⟩
        have h2 : 1 < w.2 := hr
        linarith [h'.1]
      · obtain ⟨v, hv⟩ := range_aboveLevel_map.superset
          (show w ∈ {z : ℝ × ℝ | 1 < z.2} from lt_of_lt_of_le one_lt_two h)
        refine .inr ⟨v, .inr ⟨le_abs'.2 (.inr ?_), ?_⟩, hv⟩
        · refine hg.le_iff_le.1 ?_
          rw [aboveLevel_one]
          exact h.trans_eq (congrArg Prod.snd hv).symm
        · obtain ⟨i, hi⟩ := hj
          exact ⟨i, (congrArg Prod.fst hv).trans hi⟩
  rw [hset] at hglue
  obtain ⟨hA, hA1, hApre⟩ := wide_tangle hS hS1
  have hLFp := hs.isPlanarOver hφ hglue
  rw [hApre] at hLFp
  -- the given drawing, lengthened
  have hB0 := hext 2 one_lt_two hT'
  have hB01 : ∀ w ∈ T' ∪ ⋃ i, graphPiece (fun _ => p i) 1 2, |w.1| < 1 := by
    rintro w (h | h)
    · exact hT'1 w h
    · obtain ⟨-, i, hi⟩ := mem_segments.1 h
      exact hi ▸ hp i
  have hsame : T' ∪ TailEnds.stripTails x p = (T' ∪ ⋃ i, graphPiece (fun _ => p i) 1 2) ∪
      ({w | w.2 ≤ -1 ∧ ∃ i, w.1 = x i} ∪ {w | 2 ≤ w.2 ∧ ∃ j, w.1 = p j}) := by
    ext w
    constructor
    · rintro (h | h | ⟨h, hj⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · rcases le_total w.2 2 with h2 | h2
        exacts [.inl (.inr (mem_segments.2 ⟨⟨h, h2⟩, hj⟩)), .inr (.inr ⟨h2, hj⟩)]
    · rintro ((h | h) | h' | ⟨h, hj⟩)
      · exact .inl h
      · exact .inr (.inr ⟨(mem_segments.1 h).1.1, (mem_segments.1 h).2⟩)
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨one_le_two.trans h, hj⟩)
  rw [hsame] at hL'
  obtain ⟨hB, hB1, hBpre⟩ := wide_tangle hB0 hB01
  have hL'p := hs.isPlanarOver hφ hL'
  rw [hBpre] at hL'p
  have hoff : {z ∈ LF.support | z.proj ∉ range φ'} = {z ∈ L'.support | z.proj ∉ range φ'} := by
    rw [hrange]
    exact (hψ.agreesOff houtU).trans hout
  exact IsPlanarOver.pow_smul_mk (R := R) (A := A) hE hφ' hx hp hxi hm.injective hA hA1 hB hB1
    hLFp hL'p hoff

end Export.BelowRow

namespace Export

open Export.BelowRow

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {K : Type u} [Field K] {A : Kˣ} {δ : K}
  {V : Type*} [AddCommGroup V] [Module K V] (q : Canon.SkeinModule o K A →ₗ[K] V)

/-- **Negligible endomorphisms above drawings.**  Drawings of the diagrams out of no points below
a row, equal outside the coordinates: the combination by a morphism followed by a negligible
endomorphism, each divided by its loop values, is killed. -/
theorem linearCombination_below_row_eq_zero (hE : finrank ℝ E = 3)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : Canon.FramedLink I M) (i : Fin G.numComponents)
      (Q : Fin G.numComponents → K[X]), Q i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Canon.SkeinModule.threadEach o A G Q) = 0)
    {N : ℕ} (x : TLCat.obj K δ 0 ⟶ TLCat.obj K δ N) {z : TLCat.obj K δ N ⟶ TLCat.obj K δ N}
    (hz : TemperleyLiebB.IsNegligible K δ z)
    {φ : Canon.Skein.LineKink.Space → M} (hφ : IsPositiveEmbedding o φ)
    {p : Fin N → ℝ} (hp : ∀ i, |p i| < 1) (hm : StrictMono p)
    {c : Diagram 0 N → ℕ} {T : Diagram 0 N → Set (ℝ × ℝ)}
    {L : Diagram 0 N → Canon.FramedLink I M}
    (hT : ∀ D, IsPlanarTangle Fin.elim0 p (-1) 1 (T D) (Diagram.toMatching D) (c D))
    (hT1 : ∀ D, ∀ w ∈ T D, |w.1| < 1)
    (hL : ∀ D, IsPlanarOver φ (L D) (T D ∪ TailEnds.stripTails Fin.elim0 p))
    (hout : ∀ D D', AgreesOff φ (L D) (L D')) :
    Finsupp.linearCombination K (fun D => (δ ^ c D)⁻¹ • q (Canon.SkeinModule.mk o K A (L D)))
      (show Diagram 0 N →₀ K from x ≫ z) = 0 := by
  set G : Diagram 0 N → V := fun D => (δ ^ c D)⁻¹ • q (Canon.SkeinModule.mk o K A (L D))
  suffices key : ∀ v : Diagram 0 N →₀ K, Finsupp.linearCombination K G
      (TemperleyLiebB.compose δ v (show Diagram N N →₀ K from z)) = 0 from key x
  intro v
  induction v using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero₂, map_zero]
  | add a b ha hb => rw [LinearMap.map_add₂, map_add, ha, hb, add_zero]
  | single D a =>
    -- the row above the drawing
    obtain ⟨ψ, hψ, hs⟩ := exists_isSubChart hφ (f := id) (g := aboveLevel) contDiff_id
      contDiff_aboveLevel (fun t => by simp) deriv_aboveLevel_pos
    have h₀ : IsPlanarOver ψ (L D) (rowLines p) := by
      convert hs.isPlanarOver hφ (hL D) using 1
      ext w
      refine ⟨fun hw => .inr (.inr ⟨(one_lt_aboveLevel _).le, hw⟩), ?_⟩
      rintro (h | ⟨-, i, -⟩ | ⟨-, h⟩)
      · exact absurd ((hT D).level_mem h).2 (not_le.2 (one_lt_aboveLevel _))
      · exact i.elim0
      · exact h
    choose cF LF hLF using fun F : Diagram N N =>
      exists_carriesMatching hψ h₀ hp hm (Diagram.toMatching F)
    have hkill := PlanarNegligible.sum_smul_apply_mk_eq_zero hE hδA hδ hr hA hrK (q := q) hq
      Finset.univ ((TL.basis K δ N).repr z) (fun F => Diagram.toMatching F)
      (isNegligible_toMatching z hz) hψ hp hm h₀ fun F _ => hLF F
    have hterm : ∀ F : Diagram N N, δ ^ c D • (δ ^ D.loops F • G (D.comp F)) =
        (δ ^ cF F)⁻¹ • q (Canon.SkeinModule.mk o K A (LF F)) := by
      intro F
      have h := congrArg q (carried_above_eq (R := K) (A := A) hE hφ (x := Fin.elim0)
        (fun i => i.elim0) (fun i => i.elim0) hp hm (D' := D.comp F) rfl (hT D) (hT1 D) (hT _)
        (hT1 _) (hL D) (hL _) (hout _ _) hs (hLF F))
      rw [show -((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2) = δ by rw [hδA]; ring, map_smul,
        map_smul] at h
      simp only [G, smul_smul]
      rw [← inv_smul_smul₀ (pow_ne_zero (c (D.comp F)) hδ)
        (q (Canon.SkeinModule.mk o K A (LF F))), h, smul_smul, smul_smul]
      congr 1
      rw [pow_add, pow_add]
      field_simp
    have hzero : δ ^ c D • Finsupp.linearCombination K G
        (TemperleyLiebB.compose δ (Finsupp.single D 1) (show Diagram N N →₀ K from z)) = 0 := by
      refine Eq.trans ?_ hkill
      have hcoef : ∀ F, (TL.basis K δ N).repr z F = (show Diagram N N →₀ K from z) F := fun F => rfl
      simp only [hcoef]
      generalize (show Diagram N N →₀ K from z) = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, map_add, smul_add, ha, hb, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun F _ => by rw [Finsupp.add_apply, add_mul, add_smul]
      | single F b =>
        classical
        rw [Finset.sum_eq_single F (fun F' _ hF => by simp [hF.symm])
          (fun h => absurd (Finset.mem_univ F) h), Finsupp.single_eq_same, mul_smul, ← hterm,
          TemperleyLiebB.compose_single_single, Finsupp.linearCombination_single]
        simp only [one_mul, smul_smul]
        ring_nf
    have h1 := (smul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ hδ)
    rw [← Finsupp.smul_single_one D a, LinearMap.map_smul₂, map_smul, h1, smul_zero]

end Export

end
