/-
The six pairs of the auxiliary quadruple with their discs.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxTops

/-!
# Discs of the six pairs

For paths whose lenses are counted oddly the pairs of the auxiliary quadruple behave as lenses do:
discs have label zero, the tuples of upper crossings are cycles, a loop at one of the families of
a pair generates each sector from its top, and loop operators keep the sectors.  The standard tops
of the surgery triangle are such tuples, and each pair with one crossing on the torus has as many
generators as any other.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsAuxLensPath`: what is used of a path.
* `FloerAnalysis.Surgery.TriangleFrame.sectorLabel`: zero or one by the sector.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsAuxLensPath.label_eq_zero`, `discSum_eq_zero`,
  `generates`, `generates_even`, `generates_odd`: the facts of the pairs.
* `FloerAnalysis.Surgery.TriangleFrame.exists_indexCount`: the index of the classes from a top.
* `FloerAnalysis.Surgery.TriangleFrame.natCard_gen`: the number of generators.
* `FloerAnalysis.Surgery.TriangleFrame.topFirst_eq_auxTuple`, `topSecond_eq_auxTuple`,
  `topThird_eq_auxTuple`: the standard tops.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real
open FloerAnalysis.Degeneration (Gen Cls Disc)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy Isotopy.LensTable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}

/-- The sector of a tuple of the auxiliary and the middle family, as zero or one. -/
def sectorLabel (ε : ℝ) (x : SymmetricProductSpace S (t + 1)) : ℤ :=
  open Classical in if F.lowCrossing ε ∈ SymmetricProductSpace.points x then 0 else 1

/-- The even labels are those of the sector of the crossing in the window. -/
theorem even_sectorLabel_iff (ε : ℝ) (x : SymmetricProductSpace S (t + 1)) :
    Even (0 + F.sectorLabel ε x) ↔ F.lowCrossing ε ∈ SymmetricProductSpace.points x := by
  rw [zero_add, sectorLabel]
  split_ifs with h <;> simp [h]

section Tops

/-- The first top takes the upper crossings. -/
theorem topFirst_eq_auxTuple (ε : ℝ) :
    F.topFirst ε = F.auxTuple ε 1 2 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 1 2)) := by
  have h : auxWaveShift 1 2 = 0 := by
    rw [auxWaveShift, show auxPhasor 2 - auxPhasor 1 = 1 from Complex.ext (by simp [auxPhasor])
      (by simp [auxPhasor]), Complex.arg_one]
  rw [topFirst, auxTuple]
  refine congrArg SymmetricProductSpace.mk (congrArg₂ (fun u v => Fin.snoc (α := fun _ => S) u v)
    (funext fun i => ?_) (congrArg F.torus ?_))
  · simp [auxBand, h, Isotopy.cornerAngle, auxGraphs]
  · rw [show auxMeetCoord 1 2 = (((0 : ℤ) : ℝ), (3 / 10 : ℝ)) by
      rw [Int.cast_zero]; rfl]
    simp only [squeezePair, squeeze_intCast]
    rw [squeeze_eighth_of_abs_lt (m := 0) (by norm_num [abs_lt])]
    simp [mul_comm]

/-- The second top takes the upper crossings. -/
theorem topSecond_eq_auxTuple (ε : ℝ) :
    F.topSecond ε = F.auxTuple ε 2 3 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 2 3)) := by
  have h : auxWaveShift 2 3 = π / 2 := by
    rw [auxWaveShift, show auxPhasor 3 - auxPhasor 2 = (√3 : ℝ) * Complex.I from
      Complex.ext (by simp [auxPhasor]) (by simp [auxPhasor]),
      Complex.arg_real_mul _ (by positivity), Complex.arg_I]
  rw [topSecond, auxTuple]
  refine congrArg SymmetricProductSpace.mk (congrArg₂ (fun u v => Fin.snoc (α := fun _ => S) u v)
    (funext fun i => ?_) (congrArg F.torus ?_))
  · simp [auxBand, h, Isotopy.cornerAngle, auxGraphs]
  · rw [show auxMeetCoord 2 3 = ((3 / 10 : ℝ), ((0 : ℤ) : ℝ)) by
      rw [Int.cast_zero]; rfl]
    simp only [squeezePair, squeeze_intCast]
    rw [squeeze_eighth_of_abs_lt (m := 0) (by norm_num [abs_lt])]
    simp [mul_comm]

/-- The third top takes the upper crossings. -/
theorem topThird_eq_auxTuple (ε : ℝ) :
    F.topThird = F.auxTuple ε 1 3 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 1 3)) := by
  have h : auxWaveShift 1 3 = π / 3 := by
    rw [auxWaveShift, show auxPhasor 3 - auxPhasor 1 =
        (2 : ℝ) * ((Real.cos (π / 3) : ℝ) + (Real.sin (π / 3) : ℝ) * Complex.I) by
        rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
        exact Complex.ext (by simp [auxPhasor]) (by simp [auxPhasor]; ring),
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_mul_cos_add_sin_mul_I two_pos ⟨by linarith [Real.pi_pos], by
        linarith [Real.pi_pos]⟩]
  rw [topThird, auxTuple]
  refine congrArg SymmetricProductSpace.mk (congrArg₂ (fun u v => Fin.snoc (α := fun _ => S) u v)
    (funext fun i => ?_) (congrArg F.torus ?_))
  · simp [auxBand, h, Isotopy.cornerAngle, auxGraphs]
  · rw [show auxMeetCoord 1 3 = (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) by
      rw [Int.cast_zero]; rfl]
    simp only [squeezePair, squeeze_intCast]
    simp

end Tops

variable [RiemannSurface S]

/-- **Generators are choices**: one crossing of each band and one on the torus. -/
theorem natCard_gen (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius)
    {a b : Fin 4} (hab : a < b) :
    Nat.card (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) =
      2 ^ t * Nat.card ↥(F.auxMeets hε hε' a b) := by
  classical
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr hab
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  rw [show 2 ^ t = Nat.card (Fin t → Bool) by simp, ← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun q : (Fin t → Bool) × ↥(F.auxMeets hε hε' a b) =>
    (⟨_, F.auxTuple_mem hε hε' q.1 q.2.2⟩ :
      Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))) ⟨fun q q' e => ?_, fun x => ?_⟩).symm
  · obtain ⟨s, p⟩ := q
    obtain ⟨s', p'⟩ := q'
    have e' := congrArg Subtype.val e
    simp only at e'
    refine Prod.ext (funext fun i => ?_) ?_
    · have h₁ := hT.count_auxTuple s p (.inl (i, s i))
      rw [e', hT.count_auxTuple] at h₁
      exact (by simpa using h₁ : s' i = s i).symm
    · exact ((hT.mem_auxTuple_meet_iff s' p' p).1
        (e' ▸ (hT.mem_auxTuple_meet_iff s p p).2 rfl)).symm
  · obtain ⟨s, p, h⟩ := hT.exists_eq_auxTuple hd x.2
    exact ⟨(s, p), Subtype.ext h.symm⟩

/-- **The standard pairs with the longitude** have equally many generators. -/
theorem natCard_gen_eq (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) :
    Nat.card (Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)) =
      Nat.card (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)) := by
  have h1 : ∀ a : Fin 4, a < 3 → a ≠ 2 → Nat.card ↥(F.auxMeets hε hε' a 3) = 1 := fun a ha _ => by
    rw [show F.auxMeets hε hε' a 3 = {F.squeezedTorus ε (auxMeetCoord a 3)} from Set.ext fun x =>
      (F.mem_auxMeets_iff hε hε' (by linarith) hr ha).trans (by simp)]
    simp
  rw [F.natCard_gen hε hε' hε20 hr (by decide), F.natCard_gen hε hε' hε20 hr (by decide),
    h1 1 (by decide) (by decide), h1 0 (by decide) (by decide)]

variable [Nonempty S] {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Λ : Type*} [CommRing Λ]

variable (hε hε' hε8 hr hS hconn) in
/-- What is used of a path of two families: lenses counted oddly, finitely many weighted discs
and no negative ones, with the value `U` at the basepoint. -/
def IsAuxLensPath (U : Λ) (a b : Fin 4) (hab : a ≠ b)
    (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) : Prop :=
  ∃ T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)),
    F.IsAuxTable T ∧
      IsLensPair (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T Sum.inl
        (auxValues t U) (F.auxPoints ε) (auxBaseIndex t) J

namespace IsAuxLensPath

variable {F} {U : Λ} {a b : Fin 4} {hab : a ≠ b}
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  (h : F.IsAuxLensPath hε hε' hε8 hr hS hconn U a b hab J)
include h

/-- The discs are non-negative at the points. -/
theorem nonneg (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J x y) (k : Fin (auxCount t))
    (n : ℤ) (hn : IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (F.auxPoints ε k) d.1.1 n) : 0 ≤ n := by
  obtain ⟨T, -, hp⟩ := h
  obtain ⟨f, hf⟩ := exists_isDomain d.1.1
  rw [(hf _ (hp.off k) n).1 hn]
  exact hp.nonneg x y d f hf _ (hp.off k)

/-- **The discs have label zero.** -/
theorem label_eq_zero (hlt : a < b) (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J x y) :
    Plus.labelOf (auxSteps t) (Degeneration.exponent (F.auxFamilies hε hε' a)
      (F.auxFamilies hε hε' b) (F.auxPoints ε) d.1.1) = 0 :=
  F.sum_exponent_label_eq_zero hε hε' (by linarith) hr (F.auxPoints_notMem hε hε' hε8 hr)
    (F.sum_auxSteps ε) hlt d.1.1 (h.nonneg x y d)

/-- **A loop off the pair** has the operator zero. -/
theorem loopOperator_eq_zero {third : Bool} (ha : auxLoopFamily third ≠ a)
    (hb : auxLoopFamily third ≠ b) (i : Fin t) :
    loopOperator (auxValues t U) (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxPoints ε) J (auxLoopValues third i) = 0 :=
  F.loopOperator_auxLoop_eq_zero hε hε' hε8 hr U ha hb h.nonneg i

variable [Algebra (ZMod 2) Λ]

/-- **The tuples of upper crossings are cycles.** -/
theorem discSum_eq_zero {p : S} (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p)
    (y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) :
    discSum (auxValues t U) (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) J
      top y = 0 := by
  obtain ⟨T, hT, hl⟩ := h
  refine hl.discSum_eq_zero (top := top) ?_ y
  have h0 := hT.lowerCount_auxTuple (fun _ => true) ⟨p, hp⟩
  simp only [reduceCtorEq, Finset.filter_false, Finset.card_empty] at h0
  exact htop ▸ h0

/-- **A loop at one of the families generates each sector from its top.** -/
theorem generates [Fintype (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    [DecidableEq (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    (hε20 : ε < 1 / 20) (hlt : a < b) {third : Bool}
    (hc : auxLoopFamily third = a ∨ auxLoopFamily third = b) {p : S}
    (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p) :
    Plus.Generates (fun i => loopOperator (auxValues t U) (F.auxFamilies hε hε' a)
        (F.auxFamilies hε hε' b) (F.auxPoints ε) J (auxLoopValues third i)) {top}
      {x | a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 ↔
        F.lowCrossing ε ∈ SymmetricProductSpace.points top.1)} := by
  obtain ⟨T, hT, hl⟩ := h
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  let : Fintype (Gen ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).lower
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).upper) :=
    ‹Fintype (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))›
  let : DecidableEq (Gen ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).lower
      ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).upper) :=
    ‹DecidableEq (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))›
  refine hl.generates (a := fun i => auxLoopValues third i)
    (X := {x | a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x.1 ↔
      F.lowCrossing ε ∈ SymmetricProductSpace.points top.1)})
    (fun i j => by
      refine (IsAuxTable.sum_lensValue F hT hε20 hlt hc
        (F.sum_auxLoopValues (Λ := Λ) ε third i) j).trans ?_
      by_cases hji : j = i <;> simp [hji])
    (fun x hx y hxy ha hb => ?_) (fun _ _ => Iff.rfl) (fun x hx h0 => Subtype.ext ?_)
    fun x hx i hi => ?_
  · subst ha hb
    obtain ⟨φ⟩ := hxy
    exact (F.lowCrossing_mem_iff_of_class hε hε' hε4 hr φ).symm.trans (hx rfl rfl)
  · refine hT.eq_of_lowerCount_eq_zero hε4 hr hlt hd x.2 top.2 h0 ?_ hx
    have h1 := hT.lowerCount_auxTuple (fun _ => true) ⟨p, hp⟩
    simp only [reduceCtorEq, Finset.filter_false, Finset.card_empty] at h1
    exact htop ▸ h1
  · obtain ⟨y, hy, hflip, hs⟩ := hT.exists_flip hε4 hr hd x.2 hi
    exact ⟨⟨y, hy⟩, fun ha hb => (hs ha hb).trans (hx ha hb), hflip⟩

/-- **The top generates everything** unless the families are the auxiliary and the middle one. -/
theorem generates_univ [Fintype (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    [DecidableEq (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))]
    (hε20 : ε < 1 / 20) (hlt : a < b) (h02 : ¬(a = 0 ∧ b = 2)) {third : Bool}
    (hc : auxLoopFamily third = a ∨ auxLoopFamily third = b) {p : S}
    (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p) :
    Plus.Generates (fun i => loopOperator (auxValues t U) (F.auxFamilies hε hε' a)
      (F.auxFamilies hε hε' b) (F.auxPoints ε) J (auxLoopValues third i)) {top} univ := by
  convert h.generates hε20 hlt hc hp htop using 1
  exact (eq_univ_of_forall fun x ha hb => absurd ⟨ha, hb⟩ h02).symm

end IsAuxLensPath

/-- **The index from the top** of a pair with one sector counts the lower crossings, so it is
twice the multiplicity at the basepoint at the top alone. -/
theorem exists_indexCount (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {a b : Fin 4}
    (hlt : a < b) (h02 : ¬(a = 0 ∧ b = 2)) {p : S} (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p) :
    ∃ D : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) → ℕ,
      (∀ z (φ : Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) top z) μ n,
        IsMaslovIndex (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) φ μ →
        IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
          F.base φ n → μ = D z + 2 * n) ∧ ∀ z, D z = 0 → z = top := by
  have hε8 : ε < 1 / 8 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr hlt
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  have h0 : lowerCount T Sum.inl top.1 = 0 := by
    have h1 := hT.lowerCount_auxTuple (fun _ => true) ⟨p, hp⟩
    simp only [reduceCtorEq, Finset.filter_false, Finset.card_empty] at h1
    exact htop ▸ h1
  refine ⟨fun z => lowerCount T Sum.inl z.1, fun z φ μ n hμ hn => ?_, fun z hz => Subtype.ext
    (hT.eq_of_lowerCount_eq_zero hε4 hr hlt hd z.2 top.2 hz h0
      fun ha hb => absurd ⟨ha, hb⟩ h02)⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfb : f F.base = n := ((hf _ (fun hm => hm.elim
    (fun h => F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a h))
    (fun h => F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr b h))) n).1
      hn).symm
  have key := maslovIndex_eq_lowerCount (n := n)
    (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hlt.ne)
    Sum.inl_injective hT.quarter hT.quarter_other rfl (hT.choice hd top.2) (hT.choice hd z.2) hμ
    hf fun q hq => (F.apply_auxMarked_eq hε hε' hε4 hr φ hf q hq).trans hfb
  rw [key]
  erw [h0]
  simp
  rfl

section Sectors

variable {F} {U : Λ}
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

/-- A loop operator of the auxiliary and the middle family keeps the sectors. -/
theorem sectorLabel_eq_of_loopOperator_ne_zero (hε4 : ε < 1 / 4) {l : ℕ} {u v : Fin l → Λ}
    {w : Fin l → S} {x y : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    (hne : loopOperator u (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) w J v x y ≠ 0)
    (hr : ε ≤ F.radius) : F.sectorLabel ε y.1 = F.sectorLabel ε x.1 := by
  obtain ⟨d⟩ : Nonempty (Disc (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2) J x y) := by
    by_contra hne'
    rw [not_nonempty_iff] at hne'
    exact hne (by rw [loopOperator, Matrix.of_apply]; exact finsum_of_isEmpty _)
  classical
  exact if_congr (F.lowCrossing_mem_iff_of_class hε hε' hε4 hr d.1.1).symm rfl rfl

variable [Algebra (ZMod 2) Λ] {hab : (0 : Fin 4) ≠ 2}
  [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2))]
  [DecidableEq (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2))]
  (h : F.IsAuxLensPath hε hε' hε8 hr hS hconn U 0 2 hab J) (hε20 : ε < 1 / 20)
include h hε20

/-- **The even sector.** -/
theorem IsAuxLensPath.generates_even
    {top : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    (htop : top.1 = F.auxTuple ε 0 2 (fun _ => true) (F.lowCrossing ε)) :
    Plus.Generates (fun i => loopOperator (auxValues t U) (F.auxFamilies hε hε' 0)
        (F.auxFamilies hε hε' 2) (F.auxPoints ε) J (auxLoopValues false i)) {top}
      {x | Even (0 + F.sectorLabel ε x.1)} := by
  have hp := (F.mem_auxMeets_iff hε hε' (a := 0) (b := 2) (by linarith) hr (by decide)).2
    (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)
  obtain ⟨T, hT, -⟩ := id h
  have hlow : F.lowCrossing ε ∈ SymmetricProductSpace.points top.1 :=
    htop ▸ (hT.mem_auxTuple_meet_iff (fun _ => true) ⟨_, hp⟩ ⟨_, hp⟩).2 rfl
  convert h.generates hε20 (by decide) (third := false) (Or.inl rfl) hp htop using 1
  ext x
  simp only [mem_ofPred_eq, F.even_sectorLabel_iff]
  simp [hlow]

/-- **The odd sector.** -/
theorem IsAuxLensPath.generates_odd
    {top : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)}
    (htop : top.1 = F.auxTuple ε 0 2 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 0 2))) :
    Plus.Generates (fun i => loopOperator (auxValues t U) (F.auxFamilies hε hε' 0)
        (F.auxFamilies hε hε' 2) (F.auxPoints ε) J (auxLoopValues false i)) {top}
      {x | ¬ Even (0 + F.sectorLabel ε x.1)} := by
  have hmem : ∀ q : S, q = F.squeezedTorus ε (auxMeetCoord 0 2) ∨ q = F.lowCrossing ε →
      q ∈ F.auxMeets hε hε' 0 2 := fun q hq =>
    (F.mem_auxMeets_iff hε hε' (a := 0) (b := 2) (by linarith) hr (by decide)).2
      (hq.imp_right fun e => ⟨⟨rfl, rfl⟩, e⟩)
  obtain ⟨T, hT, -⟩ := id h
  have hlow : F.lowCrossing ε ∉ SymmetricProductSpace.points top.1 := htop ▸ fun hm =>
    F.auxMeet_ne_lowCrossing hε hε' hr (congrArg Subtype.val
      ((hT.mem_auxTuple_meet_iff (fun _ => true) ⟨_, hmem _ (Or.inl rfl)⟩
        ⟨_, hmem _ (Or.inr rfl)⟩).1 hm))
  convert h.generates hε20 (by decide) (third := false) (Or.inl rfl) (hmem _ (Or.inl rfl)) htop using 1
  ext x
  simp only [mem_ofPred_eq, F.even_sectorLabel_iff]
  simp [hlow]

end Sectors

end FloerAnalysis.Surgery.TriangleFrame

end
