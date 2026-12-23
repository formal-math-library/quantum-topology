/-
Tests for the span of the closures of oriented tangles in the skein of the annulus.
-/
import Canon.Homfly.AnnulusClosure.Tangle
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Braids
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Closure
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Core
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.SideBySide.Closure
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.SmallCircle
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Winding
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wiring
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.EmptinessForm
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingGrading

/-!
# Tests for closures of oriented tangles in the annulus

Every oriented tangle has a closure, which is unique up to isotopy. Closures of braids are closures
of tangles, and so are the links of the rectangle. A small circle counts as the given scalar, which
needs no new relation when `z` is invertible.

The library's relation `Homfly.NTangle.IsClosure` closes tangles clockwise in a wider annulus. The
closures here are closures in that sense when the annulus is turned over (`exists_wiring`).
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosureSanity

open Set Homfly AnnulusClosure
open Homfly.Annulus (region braidClosure closureSpan)
open Braid.ClosedBraid (cyl)
open Checks.WiringClosure (isEmbeddingFamily_turnOver)
open SkeinCount (windingProj windingProj_mk windingProj_mk_of_ne)

/-- The strip is wrapped with its left edge outermost and its right edge innermost. Its upper and
its lower side meet on the right, and going down means going counterclockwise. -/
theorem wrap_values :
    wrap 2 !₂[0, 1, 4] = !₂[2, 0, 4] ∧ wrap 2 !₂[1, 1, 4] = !₂[5 / 3, 0, 4] ∧
      wrap 2 !₂[1, 1 / 2, 4] = !₂[0, 5 / 3, 4] ∧ wrap 2 !₂[2, 0, 4] = !₂[-(4 / 3), 0, 4] ∧
      wrap 2 !₂[3, -(1 / 2), 4] = !₂[0, -1, 4] ∧ wrap 2 !₂[1, -1, 4] = !₂[5 / 3, 0, 4] := by
  have h : Real.pi * (1 - 2⁻¹) = Real.pi / 2 := by ring
  have h1 : Real.pi * (1 + 2⁻¹) = Real.pi / 2 + Real.pi := by ring
  have h2 : Real.pi * (1 + 1) = 2 * Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [wrap, cyl, h, h1, h2, Real.cos_add_pi, Real.sin_add_pi] <;> norm_num

/-- The vertical segment that runs down at unit speed has the velocity `(0, -1, 0)`. -/
lemma deriv_straight (c s : ℝ) :
    deriv (fun s : ℝ => (!₂[c, -s, 0] : EuclideanSpace ℝ (Fin 3))) s = !₂[0, -1, 0] := by
  have h : (fun s : ℝ => (!₂[c, -s, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun s => !₂[c, 0, 0] + s • !₂[0, -1, 0] := by
    funext s
    ext i
    fin_cases i <;> simp
  rw [h]
  simpa using (((hasDerivAt_id s).smul_const (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3))).const_add
    !₂[c, 0, 0]).deriv

/-- The framed points of the straight strands: the point lies at the height `0` over the vertical
line through a marked point, the tangent points down, and the field points upwards up to a multiple
of the tangent. -/
theorem mem_straightStrands (n : ℕ) (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
    EuclideanSpace ℝ (Fin 3)) : q ∈ straightStrands n ↔ (∃ j : Fin n, q.1 0 = j + 1) ∧ q.1 2 = 0 ∧
      q.2.1 0 = 0 ∧ q.2.1 1 < 0 ∧ q.2.1 2 = 0 ∧ q.2.2 0 = 0 ∧ 0 < q.2.2 2 := by
  constructor
  · intro h
    obtain ⟨j, s, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 h
    simp [deriv_straight, vertical, ha, he]
  · rintro ⟨⟨j, h0⟩, h2, t0, t1, t2, f0, f2⟩
    refine mem_iUnion.2 ⟨j, -(q.1 1), mem_univ _, -(q.2.1 1), q.2.2 2, -(q.2.2 1),
      neg_pos.2 t1, f2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> ext i <;> fin_cases i <;>
      simp [deriv_straight, vertical, h0, h2, t0, t2, f0]

/-! ### Closing is an operation on isotopy classes -/

/-- Every oriented tangle has a closure. -/
theorem exists_closure {n : ℕ} (T : NTangle n) : ∃ L : ClosedLink region, IsClosure T L :=
  exists_isClosure T

/-- The closures of isotopic tangles are isotopic. In particular, a tangle has only one closure up
to isotopy, whatever tangle with straight ends represents it. -/
theorem closure_unique {n : ℕ} {T T' : NTangle n}
    (h : Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ T') {L L' : ClosedLink region}
    (hL : IsClosure T L) (hL' : IsClosure T' L') :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) L = Quot.mk _ L' :=
  hL.mk_eq h hL'

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- So closing is a map on isotopy classes of tangles, and its values in the skein span `C^(n)`. -/
theorem exists_closureMap (n : ℕ) :
    ∃ cl : Quot (FramedCurves.Isotopic (IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n)
        (squareBottom n))) → ClosedSkein region x v z,
      (∀ (T : NTangle n) L, IsClosure T L → cl (Quot.mk _ T) = ClosedSkein.mk x v z L) ∧
      tangleClosureSpan x v z n = Submodule.span R (range cl) := by
  choose L hL using fun T : NTangle n => exists_closure T
  have h : ∀ {T T' : NTangle n} {L'}, Quot.mk _ T = Quot.mk _ T' → IsClosure T' L' →
      ClosedSkein.mk x v z (L T) = ClosedSkein.mk x v z L' := fun e h =>
    ClosedSkein.mk_congr (closure_unique e (hL _) h)
  refine ⟨Quot.lift (fun T => ClosedSkein.mk x v z (L T)) fun T T' e => h (Quot.sound e) (hL T'),
    fun T L' => h rfl, congrArg (Submodule.span R) (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨T, L', hL', rfl⟩
    exact ⟨Quot.mk _ T, h rfl hL'⟩
  · rintro _ ⟨⟨T⟩, rfl⟩
    exact ⟨T, L T, hL T, rfl⟩

/-- The span holds a closure of every tangle that is also a closure by the wiring of the square,
`Homfly.NTangle.IsClosure`, when it is turned over into the wider annulus. -/
theorem exists_wiring {n : ℕ} (T : NTangle n) : ∃ L : ClosedLink region,
    ClosedSkein.mk x v z L ∈ tangleClosureSpan x v z n ∧
      T.IsClosure (isEmbeddingFamily_turnOver.push fun _ => L) := by
  obtain ⟨L, hL⟩ := exists_closure T
  exact ⟨L, Submodule.subset_span ⟨T, L, hL, rfl⟩, isClosure_turnOver hL⟩

/-! ### Links over the rectangle -/

/-- A link over the rectangle without marked points, as an oriented `0`-tangle. -/
def linkTangle (D : ClosedLink (PlanarAlgebra.standardBox 0)) : NTangle 0 :=
  ⟨D.1, by simpa [squareTop, squareBottom] using D.2⟩

/-- A link over the rectangle, wrapped into the annulus. -/
def wrapped (D : ClosedLink (PlanarAlgebra.standardBox 0)) : ClosedLink region :=
  (isEmbeddingFamily_wrap 0).push fun _ => D

/-- Oriented `0`-tangles are the links over the rectangle, and their closures are the same links in
the annulus: closed curves are counted in. -/
theorem link_isClosure (D : ClosedLink (PlanarAlgebra.standardBox 0)) :
    IsClosure (linkTangle D) (wrapped D) := by
  have h0 : straightStrands 0 = ∅ := iUnion_of_empty _
  have hK : IsCompact (⋃ j, (D.1.2.2.2 j).1 '' Icc 0 1) := isCompact_iUnion fun j =>
    isCompact_Icc.image (D.2.2.1 j).1.continuous
  have hm : ∀ q ∈ D.1.points, q.1 ∈ ⋃ j, (D.1.2.2.2 j).1 '' Icc 0 1 := by
    rintro q (h | h) <;> obtain ⟨j, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 h
    · exact (Fin.cast (IsEmbeddingFamily.arcs_eq_zero D.2) j).elim0
    · refine mem_iUnion.2 ⟨j, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
      exact (D.2.2.1 j).2.2.1.sub_int_mul_eq _
  obtain ⟨ε, hε, h⟩ := hK.exists_forall_le' (f := fun p => min (p 1) (1 - p 1)) (a := 0)
    (Continuous.continuousOn (by fun_prop)) fun p hp => by
      obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 hp
      have := ((mem_thickening_standardBox 0).1 (D.2.2.2.2.2.2.2.1 j t)).2
      exact lt_min this.1 (by linarith [this.2])
  refine ⟨linkTangle D, rfl, ⟨ε / 2, by positivity, fun q hD hq => ?_⟩, ?_⟩
  · have := le_min_iff.1 (h _ (hm q hD))
    rcases hq with hq | hq <;> linarith [hq.1, hq.2, this.1, this.2]
  · rw [h0]
    refine (((isEmbeddingFamily_wrap 0).points_pushUnion fun _ => D.2).trans
      (iUnion_const _)).trans ?_
    simp [linkTangle]

/-- So `C^(0)` is spanned by the links over the rectangle, wrapped into the annulus. -/
theorem tangleClosureSpan_zero : tangleClosureSpan x v z 0 =
    Submodule.span R (range fun D => ClosedSkein.mk x v z (wrapped D)) := by
  refine congrArg (Submodule.span R) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨T, L, ⟨T', -, -, hL⟩, rfl⟩
    have hT : IsSurfaceTangle (PlanarAlgebra.standardBox 0) ∅ ∅ T'.1 := by
      simpa [squareTop, squareBottom] using T'.2
    refine ⟨⟨T'.1, hT⟩, ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)⟩
    rw [hL, show straightStrands 0 = ∅ from iUnion_of_empty _]
    refine (((isEmbeddingFamily_wrap 0).points_pushUnion fun _ => hT).trans
      (iUnion_const _)).trans ?_
    simp
  · rintro _ ⟨D, rfl⟩
    exact ⟨_, _, link_isClosure D, rfl⟩

/-- In the quotient by the circle relations a small circle is `δ` times the empty diagram. -/
theorem smallCircle_relation {δ : R} (hδ : z * δ = ↑v⁻¹ - v) : ClosedSkein.mk x v z smallCircle -
    δ • ClosedSkein.mk x v z (ClosedLink.empty region) ∈ circleRelations x v z δ := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := exists_chart_smallCircle
  exact Submodule.subset_span ⟨hδ, φ, _, _, hφ, h1, h2, h3, rfl⟩

/-- The circle relations form an ideal of the algebra `C`: a small circle beside any diagram counts
as `δ`. -/
theorem mul_mem_circleRelations {δ : R} (a : ClosedSkein region x v z)
    {b : ClosedSkein region x v z} (hb : b ∈ circleRelations x v z δ) :
    Annulus.mul x v z a b ∈ circleRelations x v z δ := by
  induction a using ClosedSkein.induction_mk with
  | zero => simp
  | add p q hp hq => simpa using add_mem hp hq
  | smul r E =>
    have hle : circleRelations x v z δ ≤
        (circleRelations x v z δ).comap (Annulus.mul x v z (ClosedSkein.mk x v z E)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨hδ, φ, D, D', hφ, h, h', ha, rfl⟩
      obtain ⟨φ', hφ', hs, ha'⟩ := Annulus.isEmbeddingFamily_halves.exists_chart 1 hφ
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, Annulus.mul_mk, Annulus.mul_mk]
      exact Submodule.subset_span ⟨hδ, φ', _, _, hφ', hs ![E, D] _ h, hs ![E, D'] _ h',
        ha' ![E, D] ![E, D'] (fun j hj => by fin_cases j <;> simp at hj ⊢) ha, rfl⟩
    simpa using Submodule.smul_mem _ r (hle hb)

/-- When `z` is not invertible, the circle relations are new: for `x = v = 1` and `z = 0` over the
integers they hold for no `δ`. -/
theorem circleRelations_ne_bot (δ : ℤ) : circleRelations 1 1 (0 : ℤ) δ ≠ ⊥ := by
  intro h
  have h0 := smallCircle_relation 1 1 0 (δ := δ) (by simp)
  rw [h, Submodule.mem_bot, sub_eq_zero] at h0
  obtain ⟨φ, hφ⟩ := exists_emptinessForm 1 1 (0 : ℤ) region inv_one
  obtain ⟨ψ, hψ⟩ := exists_augmentationForm 1 1 (0 : ℤ) region rfl (by simp)
  have h1 := congrArg φ h0
  have h2 := congrArg ψ h0
  rw [map_smul, hφ, hφ, if_neg points_smallCircle_ne_empty,
    if_pos (by simp [FramedCurves.points, ClosedLink.empty])] at h1
  rw [map_smul, hψ, hψ] at h2
  exact zero_ne_one (h1.trans h2.symm)

/-- For invertible `z` the skein has the circle relations already. -/
theorem circleRelations_eq_bot (w : Rˣ) (δ : R) : circleRelations x v (w : R) δ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
  have hle : circleRelations x v (w : R) δ ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨hδ, φ, D, D', hφ, h, h', ha, rfl⟩
    have hmem : Finsupp.single (Quot.mk _ D) ((↑v⁻¹ : R) - v) -
        Finsupp.single (Quot.mk _ D') (w : R) ∈ circleRelators region v (w : R) :=
      ⟨φ, D, D', hφ, h, h', ha, rfl⟩
    have h1 : ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v (w : R) D =
        (w : R) • ClosedSkein.mk x v (w : R) D' := by
      rw [← sub_eq_zero]
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
      simpa [Finsupp.smul_single] using hmem
    have h2 : (w : R) • (ClosedSkein.mk x v (w : R) D' - δ • ClosedSkein.mk x v (w : R) D) = 0 := by
      rw [smul_sub, smul_smul, hδ, h1, sub_self]
    simpa [smul_smul] using congrArg (fun c => (↑w⁻¹ : R) • c) h2
  exact (Submodule.mem_bot R).1 (hle hc)

/-- For `v⁻¹ = v` the empty diagram is in no `C^(n + 1)`, as every closure of tangles with strands
has points. -/
theorem empty_notMem [Nontrivial R] (hv : v⁻¹ = v) (n : ℕ) :
    ClosedSkein.mk x v z (ClosedLink.empty region) ∉ tangleClosureSpan x v z (n + 1) := by
  obtain ⟨φ, hφ⟩ := exists_emptinessForm x v z region hv
  have hle : tangleClosureSpan x v z (n + 1) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, L, ⟨T', -, -, hL⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, if_neg]
    rw [hL]
    let q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (!₂[1, 0, 0], !₂[0, -1, 0], vertical)
    have h0 : q ∈ straightStrands (n + 1) :=
      (mem_straightStrands _ _).2 ⟨⟨0, by simp [q]⟩, by simp [q, vertical]⟩
    exact (Set.Nonempty.image _ ⟨q, Or.inr ⟨h0, by simp [q]⟩⟩).ne_empty
  intro h
  have h1 := hle h
  rw [LinearMap.mem_ker, hφ, if_pos (by simp [FramedCurves.points, ClosedLink.empty])] at h1
  exact one_ne_zero h1

/-- The closure of the braid of a word, drawn over the rectangle, represents the closure of the
braid in the skein. -/
theorem braid_isClosure {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ (T : NTangle n) (L : ClosedLink region), T.IsBraid ∧ IsClosure T L ∧
      ClosedSkein.mk x v z L = braidClosure x v z (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  refine ⟨_, _, ⟨rfl, fun i => ⟨fun s _ t _ hst => ?_, fun t _ => ⟨1, 0, one_pos, ?_⟩⟩⟩,
    isClosure_restingBraid w, mk_restingLink w x v z⟩
  · simpa [restingBraid, restingStrand] using hst
  · simp [restingBraid]

/-- So the closures of braids lie in `C^(n)`. -/
theorem closureSpan_le_tangleClosureSpan (n : ℕ) :
    closureSpan x v z n ≤ tangleClosureSpan x v z n :=
  closureSpan_le x v z n

/-- The products `A_{m₁} ⋯ A_{m_k}` with `m₁ + ⋯ + m_k = n` lie in `C^(n)`, where `A_m` is the
closure of the braid `σ₁ ⋯ σ_{m - 1}`. -/
theorem prod_mem (l : List ℕ) :
    l.foldr (fun m => Annulus.mul x v z (braidClosure x v z
        ((List.finRange (m - 1)).map (Braid.BraidGroup.σ (n := m))).prod))
      (ClosedSkein.mk x v z (ClosedLink.empty region)) ∈ tangleClosureSpan x v z l.sum := by
  refine closureSpan_le_tangleClosureSpan x v z _ (Submodule.subset_span ?_)
  induction l with
  | nil => exact ⟨1, Annulus.braidClosure_zero x v z⟩
  | cons m l ih =>
    obtain ⟨β, hβ⟩ := ih
    exact ⟨_, (Annulus.mul_braidClosure x v z _ β).symm.trans (congrArg _ hβ)⟩

/-- The product of elements of `C^(m)` and `C^(n)` lies in `C^(m + n)`: the closures of two tangles,
one around the other, form a closure of the two tangles side by side. -/
theorem mul_mem {m n : ℕ} {a b : ClosedSkein region x v z} (ha : a ∈ tangleClosureSpan x v z m)
    (hb : b ∈ tangleClosureSpan x v z n) :
    Annulus.mul x v z a b ∈ tangleClosureSpan x v z (m + n) := by
  have h := Submodule.apply_mem_map₂ (Annulus.mul x v z) ha hb
  rw [tangleClosureSpan, tangleClosureSpan, Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨T₁, L₁, h₁, rfl⟩, _, ⟨T₂, L₂, h₂, rfl⟩, rfl⟩
  obtain ⟨T, L, hL, e⟩ := h₁.exists_stack h₂
  exact Submodule.subset_span
    ⟨T, L, hL, (Annulus.mul_mk x v z L₁ L₂).trans (ClosedSkein.mk_congr e)⟩

/-- The projection of the skein to the part of winding number `n` keeps `C^(n)`. -/
lemma windingProj_eq_self {n : ℕ} {c : ClosedSkein region x v z}
    (hc : c ∈ tangleClosureSpan x v z n) : windingProj x v z n c = c := by
  have h : tangleClosureSpan x v z n ≤ LinearMap.eqLocus (windingProj x v z n) LinearMap.id := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, L, h, rfl⟩
    exact windingProj_mk _ _ _ h.hasWinding
  exact h hc

/-- The sum of the submodules `C^(n)` is direct: the algebra `C⁺` is graded by them. -/
theorem iSupIndep_tangleClosureSpan : iSupIndep (tangleClosureSpan x v z) := by
  refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun c hn hc => ?_
  have h : ⨆ m, ⨆ _ : m ≠ n, tangleClosureSpan x v z m ≤ LinearMap.ker (windingProj x v z n) := by
    refine iSup₂_le fun m hm => Submodule.span_le.2 ?_
    rintro _ ⟨T, L, h, rfl⟩
    exact windingProj_mk_of_ne _ _ _ h.hasWinding (by exact_mod_cast hm)
  exact (windingProj_eq_self x v z hn).symm.trans (h hc)

/-- The closure of a braid on `m` strands lies in `C^(n)` for `n = m` only, if the skein is not
trivial. So each generator `A_m` of `C⁺` lies in one of the submodules. -/
theorem braidClosure_mem_iff [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) {m : ℕ}
    (β : Braid.BraidGroup m) (n : ℕ) :
    braidClosure x v z β ∈ tangleClosureSpan x v z n ↔ n = m := by
  obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
  obtain ⟨T, L, -, hL, e⟩ := braid_isClosure x v z w
  rw [← e]
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
    have h0 := windingProj_eq_self x v z h
    rw [windingProj_mk_of_ne _ _ _ hL.hasWinding (by exact_mod_cast Ne.symm hn)] at h0
    exact zero_ne_one ((map_zero φ).symm.trans ((congrArg φ h0).trans (hφ L)))
  · rintro rfl
    exact Submodule.subset_span ⟨T, L, hL, rfl⟩

/-- Closed curves are counted in, and when `z` is not invertible the circle relations are needed:
for `x = v = 1` and `z = 0` over the integers the circle is in `C^(0)`, but it is no combination of
closures of braids, which are all empty. -/
theorem closureSpan_zero_lt :
    closureSpan 1 1 (0 : ℤ) 0 = Submodule.span ℤ {ClosedSkein.mk 1 1 0 (ClosedLink.empty region)} ∧
      closureSpan 1 1 (0 : ℤ) 0 < tangleClosureSpan 1 1 (0 : ℤ) 0 := by
  have he : closureSpan 1 1 (0 : ℤ) 0 =
      Submodule.span ℤ {ClosedSkein.mk 1 1 0 (ClosedLink.empty region)} := by
    refine congrArg (Submodule.span ℤ) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨β, rfl⟩
      obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
      obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun q _ => q.1.elim0
      exact Annulus.braidClosure_zero 1 1 0
    · rintro _ rfl
      exact ⟨1, Annulus.braidClosure_zero 1 1 0⟩
  refine ⟨he, (closureSpan_le 1 1 0 0).lt_of_ne fun h => ?_⟩
  let D : ClosedLink (PlanarAlgebra.standardBox 0) := ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩
  have hD : ClosedSkein.mk 1 1 (0 : ℤ) (wrapped D) ∈ closureSpan 1 1 (0 : ℤ) 0 :=
    h ▸ Submodule.subset_span ⟨_, _, link_isClosure D, rfl⟩
  rw [he] at hD
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hD
  obtain ⟨φ, hφ⟩ := exists_emptinessForm 1 1 (0 : ℤ) region inv_one
  obtain ⟨ψ, hψ⟩ := exists_augmentationForm 1 1 (0 : ℤ) region rfl (by simp)
  have h1 := congrArg φ hc
  have h2 := congrArg ψ hc
  have hn : (wrapped D).1.points ≠ ∅ := fun h =>
    Nat.one_ne_zero ((AxisStrands.points_eq_empty_iff _).1 h).2
  rw [map_smul, hφ, hφ, if_neg hn, if_pos (by simp [FramedCurves.points, ClosedLink.empty])] at h1
  rw [map_smul, hψ, hψ] at h2
  exact zero_ne_one (h1.symm.trans h2)

/-- Closures run counterclockwise: the core circle of the annulus, run clockwise, lies in none of
the submodules `C^(n)`. -/
theorem clockwiseCore_notMem [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) (n : ℕ) :
    ClosedSkein.mk x v z (clockwiseCore 0) ∉ tangleClosureSpan x v z n := by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
  intro h
  have h0 := windingProj_eq_self x v z h
  rw [windingProj_mk_of_ne _ _ _ (hasWinding_clockwiseCore 0) (by omega)] at h0
  exact zero_ne_one ((map_zero φ).symm.trans ((congrArg φ h0).trans (hφ _)))

/-- The circle relations do not make the skein trivial: for `v = x` and `z = x⁻¹ - x`, where `δ = 1`
fits, and for `v⁻¹ = v`, where `δ = 0` does, the empty diagram is not zero in the quotient. -/
theorem empty_notMem_circleRelations [Nontrivial R] :
    (v = x → z = (↑x⁻¹ : R) - x →
      ClosedSkein.mk x v z (ClosedLink.empty region) ∉ circleRelations x v z 1) ∧
    (v⁻¹ = v → ClosedSkein.mk x v z (ClosedLink.empty region) ∉ circleRelations x v z 0) := by
  refine ⟨fun hv hz => ?_, fun hv => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
    have hle : circleRelations x v z 1 ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨-, _, D, D', -, -, -, -, rfl⟩
      simp [hφ]
    intro h
    have h1 := hle h
    rw [LinearMap.mem_ker, hφ] at h1
    exact one_ne_zero h1
  · obtain ⟨φ, hφ⟩ := exists_emptinessForm x v z region hv
    have hle : circleRelations x v z 0 ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨-, _, D, D', -, -, h', -, rfl⟩
      have : D'.1.points ≠ ∅ := AxisStrands.points_ne_empty_of_shows h'
        ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by
          show |Knot.unknotCurve 0 k| ≤ 3
          fin_cases k <;> simp [Knot.unknotCurve]⟩
      simp [hφ, this]
    intro h
    have h1 := hle h
    rw [LinearMap.mem_ker, hφ, if_pos (by simp [FramedCurves.points, ClosedLink.empty])] at h1
    exact one_ne_zero h1

end ComparisonTheorems.AnnulusClosureSanity

end
