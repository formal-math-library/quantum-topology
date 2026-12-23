/-
The ends of the edges of an ideal triangulation at the punctures, and the central elements.
-/
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.QuantumTeichmuller.Representation

/-!
# The ends of the edges at the punctures

Let `S` be the closed surface `S̄` without its punctures.  Bonahon and Liu (p. 9) count the ends of
a component `e` of an ideal triangulation of `S` that converge to a puncture.  The component is a
closed subset of `S` homeomorphic to a line, so it has two ends, and an end converges to the
puncture `v` when the points of the line tend to `v` in `S̄`.  The combinatorial number `endCount`
is this number, for every parametrisation of the component by the line.

The element of the puncture (p. 12) is then the monomial in the generators, in any order of the
components, with these numbers as exponents and with the factor of the Weyl quantum ordering, and
its powers are the monomials of their Lemma 13.

## Main results

* `Checks.PunctureElements.exists_isClosedEmbedding`: a component is a line.
* `Checks.PunctureElements.endCount_eq`: the number of ends.
* `Checks.PunctureElements.punctureElement_eq`, `Checks.PunctureElements.punctureElement_pow`.
-/

open Filter Function Set Topology

noncomputable section

namespace Checks.PunctureElements

open Surface

/-- The number of ends of a line `γ` in a space that converge to the point `v`.  The line can have
any ordered set of parameters, such as `ℝ` or an open interval. -/
def endsAt {L X : Type*} [Preorder L] [TopologicalSpace X] (γ : L → X) (v : X) : ℕ :=
  open Classical in
  (if Tendsto γ atBot (𝓝 v) then 1 else 0) + if Tendsto γ atTop (𝓝 v) then 1 else 0

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- The side `k` of the ideal triangle. -/
abbrev Side (k : Fin 3) : Type := {x : idealTriangle // (x : Fin 3 → ℝ) (k + 2) = 0}

/-- The side of a triangle is embedded in the punctured surface as a closed subset. -/
theorem isClosedEmbedding_side {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    (f : F) (k : Fin 3) : IsClosedEmbedding fun x : Side k => T.faceMap f x.1 := by
  refine .of_continuous_injective_isClosedMap
    ((T.continuous_faceMap f).comp continuous_subtype_val) (fun x y h => ?_) ?_
  · have hx : T.IsSidePoint f k _ (T.faceMap f x.1) := ⟨x.1, x.2, rfl, rfl⟩
    have hy : T.IsSidePoint f k _ (T.faceMap f x.1) := ⟨y.1, y.2, rfl, h.symm⟩
    refine Subtype.ext (Subtype.ext ?_)
    rw [eq_sideAt x.1.2 x.2, eq_sideAt y.1.2 y.2, hx.param_eq hy]
  · refine (T.isClosedMap_faceMap f).comp (IsClosed.isClosedMap_subtype_val ?_)
    exact isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const

/-- A component of an ideal triangulation is the image of the side of a triangle. -/
theorem range_side {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E) (f : F)
    (k : Fin 3) : range (fun x : Side k => T.faceMap f x.1) = T.edgeSet (T.side f k) := by
  rw [T.edgeSet_side]
  ext s
  exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

/-- **A component is a line**: it is a closed subset of the surface homeomorphic to `ℝ`. -/
theorem exists_isClosedEmbedding {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    (e : E) : ∃ γ : ℝ → S, IsClosedEmbedding γ ∧ range γ = T.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  let j : ℝ → Side k := fun t =>
    ⟨⟨sideAt k t.sigmoid, sideAt_mem k t.sigmoid_pos t.sigmoid_lt_one⟩, sideAt_add_two k _⟩
  have hc : Continuous fun x : Side k => (x.1 : Fin 3 → ℝ) (k + 1) :=
    (continuous_apply (k + 1)).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hj : Continuous j := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have h := continuous_sigmoid
    fin_cases k <;> fin_cases i <;> simp [sideAt] <;> fun_prop
  have hs : Surjective j := fun x => by
    have hx : (x.1 : Fin 3 → ℝ) (k + 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(idealTriangle_pos_of_side x.1.2 x.2).2, idealTriangle_lt_one x.1.2 _⟩
    rw [← Real.range_sigmoid] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
    rw [eq_sideAt x.1.2 x.2, ← ht]
  have he : IsEmbedding j := by
    refine IsEmbedding.of_comp hj hc ?_
    have h : (fun x : Side k => (x.1 : Fin 3 → ℝ) (k + 1)) ∘ j = Real.sigmoid :=
      funext fun t => sideAt_add_one k _
    rw [h]
    refine Real.sigmoid_strictMono.isEmbedding_of_ordConnected ?_
    rw [Real.range_sigmoid]
    exact ordConnected_Ioo
  refine ⟨fun t => T.faceMap f (j t).1,
    (isClosedEmbedding_side T f k).comp ⟨he, hs.range_eq ▸ isClosed_univ⟩, ?_⟩
  rw [← range_side]
  exact hs.range_comp fun x : Side k => T.faceMap f x.1

/-- The point of a side at the parameter `t` depends continuously on `t`. -/
theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  fin_cases k <;> fin_cases i <;> simp [sideAt] <;> fun_prop

/-- **The number of ends.**  For every parametrisation of a component of the ideal triangulation
by the line, `endCount` is the number of its ends that converge to the point. -/
theorem endCount_eq [T2Space Sbar] (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar) {e : E}
    {γ : ℝ → (Pᶜ : Set Sbar)} (hγ : Continuous γ) (hi : Injective γ)
    (hr : range γ = T.toIdealTriangulation.edgeSet e) :
    T.endCount v e = endsAt (fun t => (γ t : Sbar)) v := by
  classical
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  have hs := isClosedEmbedding_side T.toIdealTriangulation f k
  have hr' : range γ = range fun x : Side k => T.toIdealTriangulation.faceMap f x.1 :=
    hr.trans (range_side T.toIdealTriangulation f k).symm
  have hmem : ∀ t, ∃ x : Side k, T.toIdealTriangulation.faceMap f x.1 = γ t := fun t =>
    hr'.subset (mem_range_self t)
  choose x hx using hmem
  have hxc : Continuous x :=
    hs.isInducing.continuous_iff.2 (hγ.congr fun t => (hx t).symm)
  have hxs : Surjective x := fun y => by
    obtain ⟨t, ht⟩ := hr'.superset (mem_range_self y)
    exact ⟨t, hs.injective ((hx t).trans ht)⟩
  have hxi : Injective x := fun s t h => hi (by rw [← hx, ← hx, h])
  let h : ℝ → ℝ := fun t => ((x t).1 : Fin 3 → ℝ) (k + 1)
  have hcoe : ∀ t, ((x t).1 : Fin 3 → ℝ) = sideAt k (h t) := fun t => eq_sideAt (x t).1.2 (x t).2
  have hc : Continuous h :=
    (continuous_apply (k + 1)).comp (continuous_subtype_val.comp (continuous_subtype_val.comp hxc))
  have hinj : Injective h := fun s t e => hxi (Subtype.ext (Subtype.ext (by rw [hcoe, hcoe, e])))
  have hrange : range h = Ioo 0 1 := by
    ext c
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(idealTriangle_pos_of_side (x t).1.2 (x t).2).2, idealTriangle_lt_one (x t).1.2 _⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨t, ht⟩ := hxs ⟨⟨sideAt k c, sideAt_mem k h0 h1⟩, sideAt_add_two k c⟩
      exact ⟨t, by simp only [h, ht, sideAt_add_one]⟩
  -- an end of the line goes to the corner at which its parameter tends
  have key : ∀ (l : Filter ℝ) [l.NeBot] (i : Fin 3) (c : ℝ), Tendsto h l (𝓝 c) →
      sideAt k c = triangleCorner i →
        (Tendsto (fun t => (γ t : Sbar)) l (𝓝 v) ↔ T.cornerPoint f i = v) := by
    intro l _ i c hl hci
    have h1 : Tendsto (fun t => toSimplex (x t).1) l (𝓝 (triangleCorner i)) := by
      rw [tendsto_subtype_rng]
      change Tendsto (fun t => ((x t).1 : Fin 3 → ℝ)) l (𝓝 (triangleCorner i : Fin 3 → ℝ))
      simp only [hcoe, ← hci]
      exact ((continuous_sideAt k).tendsto c).comp hl
    have h2 : Tendsto (fun t => (γ t : Sbar)) l (𝓝 (T.cornerPoint f i)) := by
      refine (((T.continuous_faceMap f).tendsto _).comp h1).congr fun t => ?_
      rw [← hx t, T.coe_toIdealTriangulation_faceMap]
      rfl
    exact ⟨fun h3 => tendsto_nhds_unique h2 h3, fun h3 => h3 ▸ h2⟩
  have e0 : sideAt k 0 = triangleCorner k := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [sideAt, triangleCorner]
  have e1 : sideAt k 1 = triangleCorner (k + 1) := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [sideAt, triangleCorner]
  have hglb : IsGLB (range h) 0 := hrange ▸ isGLB_Ioo one_pos
  have hlub : IsLUB (range h) 1 := hrange ▸ isLUB_Ioo one_pos
  rw [T.endCount_eq v rfl, endsAt]
  rcases hc.strictMono_of_inj hinj with hm | hm
  · simp only [key atBot k 0 (tendsto_atBot_isGLB hm.monotone hglb) e0,
      key atTop (k + 1) 1 (tendsto_atTop_isLUB hm.monotone hlub) e1]
  · simp only [key atTop k 0 (tendsto_atTop_isGLB hm.antitone hglb) e0,
      key atBot (k + 1) 1 (tendsto_atBot_isLUB hm.antitone hlub) e1]
    exact add_comm _ _

section Elements

variable [T2Space Sbar] [Fintype F] [DecidableEq E] {R : Type*} [CommRing R]
  (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar) {n : ℕ} {i : Fin n → E}
  {γ : Fin n → ℝ → (Pᶜ : Set Sbar)}

/-- **The powers of the element of a puncture.**  Let `γ 0, …, γ (n - 1)` parametrise the
components of the ideal triangulation, in any order, and let `k j` be the number of ends of `γ j`
that converge to `v`.  Then the power `N` of the element of `v` is the product of the
`X j ^ (N * k j)` times `q ^ (-N² ∑ j < l, k j * k l * σ j l)`. -/
theorem punctureElement_pow (q : Rˣ) (hi : Bijective i) (hγ : ∀ j, Continuous (γ j))
    (hinj : ∀ j, Injective (γ j))
    (hr : ∀ j, range (γ j) = T.toIdealTriangulation.edgeSet (i j)) (N : ℕ) :
    T.punctureElement q v ^ N =
      ((q ^ (-(N ^ 2 * ∑ j, ∑ l ∈ Finset.Ioi j,
        endsAt (fun t => (γ j t : Sbar)) v * endsAt (fun t => (γ l t : Sbar)) v *
          edgeForm T.side (Pi.single (i j) 1) (Pi.single (i l) 1)) : ℤ) : Rˣ) : R) •
        (List.ofFn fun j => (Skein.ChekhovFock.gen q T.side (i j) : Skein.ChekhovFock R q T.side) ^
          (N * endsAt (fun t => (γ j t : Sbar)) v)).prod := by
  have hk : ∀ j, endsAt (fun t => (γ j t : Sbar)) v = T.endCount v (i j) := fun j =>
    (endCount_eq T v (hγ j) (hinj j) (hr j)).symm
  have hself : ∀ k : E → ℤ, edgeForm T.side k k = 0 := fun k => by
    have := edgeForm_antisymm T.side k k
    omega
  have hpow : T.punctureElement q v ^ N =
      Skein.ChekhovFock.monomial q T.side (N • fun e => (T.endCount v e : ℤ)) := by
    induction N with
    | zero => rw [pow_zero, zero_smul, Skein.ChekhovFock.monomial_zero]
    | succ N ih =>
      rw [pow_succ, ih, PuncturedIdealTriangulation.punctureElement,
        Skein.ChekhovFock.monomial_mul_monomial, map_nsmul, AddMonoidHom.smul_apply, hself,
        smul_zero, zpow_zero, Units.val_one, one_smul, succ_nsmul]
  rw [hpow, Skein.ChekhovFock.monomial_eq_weylOrdering_of_bijective q T.side i hi,
    Skein.weylOrdering]
  simp only [hk, Pi.smul_apply, nsmul_eq_mul]
  refine congrArg₂ (fun (a : ℤ) (b : Skein.ChekhovFock R q T.side) => ((q ^ (-a) : Rˣ) : R) • b)
    ?_ (congrArg List.prod (congrArg List.ofFn (funext fun j => ?_)))
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  · rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **The element of a puncture**: the product of the `X j ^ k j` in any order of the components,
with the factor `q ^ (-∑ j < l, k j * k l * σ j l)`. -/
theorem punctureElement_eq (q : Rˣ) (hi : Bijective i) (hγ : ∀ j, Continuous (γ j))
    (hinj : ∀ j, Injective (γ j))
    (hr : ∀ j, range (γ j) = T.toIdealTriangulation.edgeSet (i j)) :
    T.punctureElement q v =
      ((q ^ (-∑ j, ∑ l ∈ Finset.Ioi j,
        endsAt (fun t => (γ j t : Sbar)) v * endsAt (fun t => (γ l t : Sbar)) v *
          edgeForm T.side (Pi.single (i j) 1) (Pi.single (i l) 1) : ℤ) : Rˣ) : R) •
        (List.ofFn fun j => (Skein.ChekhovFock.gen q T.side (i j) : Skein.ChekhovFock R q T.side) ^
          endsAt (fun t => (γ j t : Sbar)) v).prod := by
  have h := punctureElement_pow T v q hi hγ hinj hr 1
  simpa using h

end Elements

end Checks.PunctureElements
