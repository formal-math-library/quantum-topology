/-
The selected triangles from a generator of a winding triple to the generator beside it.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingComponent
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagDomain
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection

/-!
# The count beside a generator

Let `D` be the points off the circles outside the triangles beside a generator, with the
basepoint.  The product triangle has multiplicity zero on `D`, and for the complex structure it is
the only triangle in the classes with this property.  A class that vanishes on `D` does not jump
across the winding curve outside the band, so it has the difference of multiplicities at the two
basepoints that a selection prescribes; conversely a selected class with a triangle vanishes on
`D`.  So the selected triangles are those of the classes that vanish on `D`, which is the form of
the count that persists from the product triangle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_diag_singleton`: one triangle at the complex
  structure.
* `FloerAnalysis.Surgery.WindingFrame.natCard_trianglePoints_diag`: the selected triangles.
* `FloerAnalysis.Surgery.WindingFrame.exists_bound_diag`: the bound on the classes that vanish at
  the test points.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ} {t : ℝ}
  {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0}

/-- The test points beside a generator in a winding triple: the basepoint and the points off the
circles outside the triangles. -/
def diagTestPoints (a b : ℕ) (σ : Fin d → Circle) (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4)
    (h0 : t ≠ 0) : Set S :=
  range (F.tripleAt a b ht h0).w ∪
    (F.outsideDiag a b σ k ∩ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S)ᶜ)

variable (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)

omit [Nonempty S] in
include hσ hk in
/-- The points outside the triangles form an open set. -/
theorem isOpen_outsideDiag : IsOpen (F.outsideDiag a b σ k) := by
  have : T2Space S := F.isOfType.t2Space
  refine (isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_).isOpen_compl
  obtain ⟨Ψ, hΨ⟩ := F.exists_isDiagTriangle hσ hk j
  rw [← hΨ.bijOn.image_eq]
  exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hΨ.continuousOn).image
    (F.isBand j).contMDiff.continuous

omit [RiemannSurface S] [Nonempty S] in
include hσ hk in
/-- The winding curve outside the band is outside the triangles. -/
theorem winding_mem_outsideDiag {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (1 / 2 : ℝ) (2 * π - 1 / 2)) :
    F.winding a b F.μ (Circle.exp θ₁) ∈ F.outsideDiag a b σ k := by
  intro h
  obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
  have hp1 := F.abs_snd_lt_one_of_mem_diagTriangle hσ hk hp
  have hne : ∀ θ : ℝ, |θ| < 1 / 2 → Circle.exp θ₁ ≠ Circle.exp θ := fun θ hθ h' => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    have hπ := Real.pi_pos
    have e1 : (0 : ℝ) < m := by nlinarith [hθ₁.1]
    have e2 : (m : ℝ) < 1 := by nlinarith [hθ₁.2]
    have e1' : (0 : ℤ) < m := by exact_mod_cast e1
    have e2' : m < (1 : ℤ) := by exact_mod_cast e2
    omega
  rcases F.winding_cases a b F.μ (Circle.exp θ₁) with ⟨h', -⟩ | ⟨-, θ, hθ, hu, -⟩ | ⟨-, -, hl⟩
  · exact h' rfl
  · exact hne θ hθ hu
  rw [hl] at he
  rcases eq_or_ne i F.μ with rfl | hi
  · obtain ⟨hu, -⟩ := F.eq_of_long_eq hp1 he.symm
    obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
    have hθ := (F.windingLevel_eq_iff a b hL).1
    rw [diagTriangle, if_pos rfl] at hp
    have h2 := abs_sub_left_of_mem_uIcc hp.1
    simp only [sub_zero, diagHeight, if_pos] at h2
    exact hne p.2 (h2.trans_lt hθ) hu
  · exact F.long_notMem_band i p _ hi hp1 he.symm

include hσ hk in
/-- **The product triangle.**  It is a triangle of the complex structure in a class with the turns
missed and in excess at the basepoints and zero outside the triangles. -/
theorem exists_diag_class {x : (F.tripleAt a b ht h0).Generator 0 1}
    {y : (F.tripleAt a b ht h0).Generator 1 2} {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) :
    ∃ (ψ₀ : (F.tripleAt a b ht h0).TriClass x y v)
      (u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d)),
      u₀ ∈ triangleModuli 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ ∧
      IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ₀ ((a - k : ℕ) : ℤ) ∧
      IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ₀ ((k - a : ℕ) : ℤ) ∧
      ∀ p ∈ F.outsideDiag a b σ k,
        p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) →
          IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ₀ 0 := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨v, hv'⟩ := v
  subst hx hy hv
  choose Ψ hΨ using F.exists_isDiagTriangle hσ hk (a := a) (b := b)
  obtain ⟨u, hu, hhol, hW⟩ := F.exists_diagDisc hσ hk hΨ
  refine ⟨Quot.mk _ ⟨u, hW⟩, u, ⟨hW, rfl, hhol.1, fun z hz => hhol.2 z hz⟩,
    ⟨u, hW, rfl, F.hasMultiplicity_wPoint hΨ hu hW hσ hk⟩,
    ⟨u, hW, rfl, F.hasMultiplicity_zPoint hΨ hu hW hσ hk⟩, fun p hp hpc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := F.notMem_curves_iff.1 hpc
  exact ⟨u, hW, rfl, F.hasMultiplicity_zero hΨ hu hW h1 h2 h3
    fun j hj => hp (mem_iUnion.2 ⟨j, hj⟩)⟩

/-- The test points are off the circles. -/
theorem diagTestPoints_off {p : S} (hp : p ∈ F.diagTestPoints a b σ k ht h0) :
    p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) := by
  rcases hp with ⟨m, rfl⟩ | hp
  · exact fun h => (mem_iUnion.1 h).elim fun i hi => (F.tripleAt a b ht h0).w_notMem m i hi
  · exact hp.2

include hσ hk in
/-- **Only the product.**  A triangle of the complex structure in a class that vanishes at the
test points is the product triangle. -/
theorem eq_mk_of_zero_diagTestPoints {Ψ : Fin d → ℂ → ℝ × ℝ}
    (hΨ : ∀ j, F.IsDiagTriangle a b σ k j (Ψ j))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) (SymmetricProductSpace.mk fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
      (F.theta a b) (SymmetricProductSpace.mk fun j => F.core j (σ j))}
    (hψ : ∀ p ∈ F.diagTestPoints a b σ k ht h0, IsTriangleMultiplicity p ψ 0)
    (hw : w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ)
    (z : closedBall (0 : ℂ) 1) : w z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) := by
  have hD : (⋃ j, F.band j '' F.diagTriangle a b σ k j)ᶜ ⊆
      closure (F.diagTestPoints a b σ k ht h0) := fun q hq =>
    closure_mono subset_union_right (((F.tripleAt a b ht h0).dense_compl_curves.open_subset_closure_inter
      (F.isOpen_outsideDiag hσ hk)) hq)
  have havoid := fun (z : closedBall (0 : ℂ) 1) (_ : ‖(z : ℂ)‖ < 1) p
    (hp : p ∈ F.diagTestPoints a b σ k ht h0) =>
    notMem_points_of_multiplicity_zero (D := F.diagTestPoints a b σ k ht h0)
      (fun p hp => (F.notMem_curves_iff.1 (F.diagTestPoints_off hp)).1)
      (fun p hp => (F.notMem_curves_iff.1 (F.diagTestPoints_off hp)).2.1)
      (fun p hp => (F.notMem_curves_iff.1 (F.diagTestPoints_off hp)).2.2) hψ hw z hp
  obtain ⟨h, -, hsm, hhol⟩ := hw
  exact F.eq_diagDisc hσ hk hΨ h ⟨hsm, hhol⟩ hD havoid z

include hσ hk in
/-- **One triangle at the complex structure.**  In the classes that vanish at the test points the
triangles of the complex structure are the product triangle alone. -/
theorem exists_diag_singleton (hb : (t = -(1 / 4) ∧ a ≤ k) ∨ (t = 1 / 4 ∧ k ≤ a))
    {x : (F.tripleAt a b ht h0).Generator 0 1}
    {y : (F.tripleAt a b ht h0).Generator 1 2} {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) :
    ∃ u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d),
      {w | ∃ ψ : (F.tripleAt a b ht h0).TriClass x y v,
        (∀ p ∈ F.diagTestPoints a b σ k ht h0,
          IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ 0) ∧
        w ∈ triangleModuli 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀} := by
  obtain ⟨ψ₀, u₀, hu₀, hw₀, hz₀, hO⟩ := F.exists_diag_class hσ hk hx hy hv
  refine ⟨u₀, eq_singleton_iff_unique_mem.2 ⟨⟨ψ₀, fun p hp => ?_, hu₀⟩, fun w hw => ?_⟩⟩
  · rcases hp with ⟨m, rfl⟩ | hp
    · show IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) (F.band F.μ (F.s₀, t)) ψ₀ 0
      rcases hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rwa [show ((a - k : ℕ) : ℤ) = 0 by omega] at hw₀
      · rwa [show ((k - a : ℕ) : ℤ) = 0 by omega] at hz₀
    · exact hO p hp.1 hp.2
  obtain ⟨ψ, hψ, hw⟩ := hw
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨v, hv'⟩ := v
  subst hx hy hv
  choose Ψ hΨ using F.exists_isDiagTriangle hσ hk (a := a) (b := b)
  refine ContinuousMap.ext fun z => (F.eq_mk_of_zero_diagTestPoints hσ hk hΨ hψ hw z).trans
    (F.eq_mk_of_zero_diagTestPoints (ht := ht) (h0 := h0) hσ hk hΨ (fun p hp => ?_) hu₀ z).symm
  rcases hp with ⟨m, rfl⟩ | hp
  · show IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) (F.band F.μ (F.s₀, t)) ψ₀ 0
    rcases hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rwa [show ((a - k : ℕ) : ℤ) = 0 by omega] at hw₀
    · rwa [show ((k - a : ℕ) : ℤ) = 0 by omega] at hz₀
  · exact hO p hp.1 hp.2

variable {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

include hσ hk hW in
/-- A class that vanishes outside the triangles has at the basepoints multiplicities that differ
by the turns in excess. -/
theorem sub_eq_of_zero_outside {x : (F.tripleAt a b ht h0).Generator 0 1}
    {y : (F.tripleAt a b ht h0).Generator 1 2} {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j))
    {ψ : (F.tripleAt a b ht h0).TriClass x y v}
    (hψ : ∀ p ∈ F.outsideDiag a b σ k,
      p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) →
        IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ 0) {nw nz : ℤ}
    (hw : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ nw)
    (hz : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ nz) :
    nz - nw = (k : ℤ) - a := by
  classical
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨v, hv'⟩ := v
  subst hx hy hv
  change TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
    (torus (range ∘ F.core)) (SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (F.theta a b) (SymmetricProductSpace.mk fun j => F.core j (σ j)) at ψ
  obtain ⟨g₀, hg₀⟩ := HS.exists_isTriangleMultiplicities (S := S) (a := F.lower)
    (b := F.winding a b) (c := F.core) ψ
  have hcurve : ∀ {w : S}, (∀ j, w ∉ range (F.lower j)) → (∀ j, w ∉ range (F.winding a b j)) →
      (∀ j, w ∉ range (F.core j)) →
      w ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) := fun h1 h2 h3 =>
    F.notMem_curves_iff.2 ⟨fun h => (mem_iUnion.1 h).elim h1, fun h => (mem_iUnion.1 h).elim h2,
      fun h => (mem_iUnion.1 h).elim h3⟩
  set g : S → ℤ := fun w => if w ∈ F.outsideDiag a b σ k then 0 else g₀ w with hgdef
  have hg : HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ g :=
    fun w h1 h2 h3 => by
      simp only [hgdef]
      split_ifs with h
      · exact hψ w h (hcurve h1 h2 h3)
      · exact hg₀ w h1 h2 h3
  have hval : ∀ {r : ℝ}, |r| ≤ 1 / 4 → r ≠ 0 → ∀ {n : ℤ},
      IsTriangleMultiplicity (F.band F.μ (F.s₀, r)) ψ n → g (F.band F.μ (F.s₀, r)) = n := by
    intro r hr hr0 n hn
    have h1 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.lower i) := fun i h =>
      F.notMem_lower (hr.trans_lt (by norm_num)) (mem_iUnion.2 ⟨i, h⟩)
    have h2 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.winding a b i) := fun i h =>
      F.notMem_winding a b hr (mem_iUnion.2 ⟨i, h⟩)
    have h3 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.core i) := fun i h =>
      F.notMem_core (hr.trans_lt (by norm_num)) hr0 (mem_iUnion.2 ⟨i, h⟩)
    exact (existsUnique_isTriangleMultiplicity h1 h2 h3 ψ).unique (hg _ h1 h2 h3) hn
  obtain ⟨θ₁, hθ₁, hoff⟩ := exists_cutAngle (F := F) a b
  have hjump : HasJump g (F.winding a b F.μ) θ₁ 0 := by
    have h := tendsto_sidePoint (F.winding a b F.μ) θ₁
    have hn : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : ℝ))
    have hO := (F.isOpen_outsideDiag hσ hk).mem_nhds
      (F.winding_mem_outsideDiag hσ hk (Ioo_subset_Icc_self hθ₁))
    filter_upwards [(h.eventually_mem hO).filter_mono nhdsWithin_le_nhds,
      ((h.comp hn).eventually_mem hO).filter_mono nhdsWithin_le_nhds] with ε h1 h2
    simp only [comp_apply] at h2
    simp [hgdef, h1, h2]
  have hpar : torusParam F.core (SymmetricProductSpace.mk fun j => F.core j (σ j)) = σ :=
    (isClosedEmbedding_mk_curves F.isCurveFamily_core).injective (mk_torusParam (c := F.core) hv'.2)
  have e := (triangleClass_level_iff hW hσ hk hv' rfl hg (Ioo_subset_Icc_self hθ₁) hoff).1 hjump
  rw [coreGrading, hpar, show g F.zPoint = nz from hval (by norm_num) (by norm_num) hz,
    show g F.wPoint = nw from hval (by norm_num) (by norm_num) hw] at e
  omega

include hσ hk hW in
/-- **The selected triangles to the generator beside the start.**  Their number is that of the
triangles of index zero in the classes that vanish at the test points. -/
theorem natCard_trianglePoints_diag (hb : (t = -(1 / 4) ∧ a ≤ k) ∨ (t = 1 / 4 ∧ k ≤ a))
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0))
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T : ℝ} {K : (F.tripleAt a b ht h0).FamilyOn}
    (hfam : IsTriangleFamily (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x : (F.tripleAt a b ht h0).Generator 0 1}
    {y : (F.tripleAt a b ht h0).Generator 1 2} {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j))
    {Sel : ∀ x y v, (F.tripleAt a b ht h0).TriClass (i := 0) (j := 1) (l := 2) x y v → Prop}
    (hSel : ∀ ψ : (F.tripleAt a b ht h0).TriClass x y v,
      IsWFreeTriangle (F.tripleAt a b ht h0).w ψ → ∀ nw nz : ℤ,
        IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ nw →
        IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ nz →
        (Sel x y v ψ ↔ nz - nw = (k : ℤ) - a)) :
    Nat.card ((F.tripleAt a b ht h0).TrianglePoints Sel 0
        ((F.tripleAt a b ht h0).ModuliPoints K) x y v) =
      {u | ∃ ψ : (F.tripleAt a b ht h0).TriClass x y v,
        (∀ p ∈ F.diagTestPoints a b σ k ht h0,
          IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ (F.tripleAt a b ht h0).curve 0)
          (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2) ψ μ ↔
            μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ) K ψ}.ncard := by
  obtain ⟨ψ₀, u₀, -, hw₀, hz₀, hO⟩ := F.exists_diag_class hσ hk hx hy hv
  have hmid : ∀ {s : ℝ}, |s| ≤ 1 / 4 → s ≠ 0 →
      F.band F.μ (F.s₀, s) ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) := fun hs hs0 =>
    F.notMem_curves_iff.2 ⟨F.notMem_lower (hs.trans_lt (by norm_num)), F.notMem_winding a b hs,
      F.notMem_core (hs.trans_lt (by norm_num)) hs0⟩
  have hwc := hmid (s := -(1 / 4)) (by norm_num) (by norm_num)
  have hzc := hmid (s := 1 / 4) (by norm_num) (by norm_num)
  have hwD : range (F.tripleAt a b ht h0).w ⊆ F.diagTestPoints a b σ k ht h0 := subset_union_left
  have hψ₀w : IsWFreeTriangle (F.tripleAt a b ht h0).w ψ₀ := (F.tripleAt a b ht h0).isWFreeTriangle_of_zero fun m => by
    show IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) (F.band F.μ (F.s₀, t)) ψ₀ 0
    rcases hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rwa [show ((a - k : ℕ) : ℤ) = 0 by omega] at hw₀
    · rwa [show ((k - a : ℕ) : ℤ) = 0 by omega] at hz₀
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨s.2.1, s.1.1, fun p hp => ?_, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex ((F.tripleAt a b ht h0).isCurveFamily_curve 0)
      ((F.tripleAt a b ht h0).isCurveFamily_curve 1) ((F.tripleAt a b ht h0).isCurveFamily_curve 2) ((F.tripleAt a b ht h0).transverse 0 1 (by decide))
      ((F.tripleAt a b ht h0).transverse 1 2 (by decide)) ((F.tripleAt a b ht h0).transverse 0 2 (by decide)) s.1.1).unique hμ s.1.2.2.1,
      fun hμ => hμ ▸ s.1.2.2.1⟩, s.2.2⟩) ⟨?_, ?_⟩)
  · obtain ⟨⟨ψ, hψw, -, hψS⟩, u⟩ := s
    obtain ⟨nw, hnw, -⟩ := existsUnique_isTriangleMultiplicity ((F.tripleAt a b ht h0).notMem_circle hwc 0)
      ((F.tripleAt a b ht h0).notMem_circle hwc 1) ((F.tripleAt a b ht h0).notMem_circle hwc 2) ψ
    obtain ⟨nz, hnz, -⟩ := existsUnique_isTriangleMultiplicity ((F.tripleAt a b ht h0).notMem_circle hzc 0)
      ((F.tripleAt a b ht h0).notMem_circle hzc 1) ((F.tripleAt a b ht h0).notMem_circle hzc 2) ψ
    have he := (hSel ψ hψw nw nz hnw hnz).1 hψS
    have hboth : nw = ((a - k : ℕ) : ℤ) ∧ nz = ((k - a : ℕ) : ℤ) := by
      have h := hψw ⟨0, one_pos⟩
      rcases hb with ⟨rfl, hka⟩ | ⟨rfl, hka⟩
      · have := (h nw).1 hnw
        omega
      · have := (h nz).1 hnz
        omega
    obtain ⟨rfl, rfl⟩ := hboth
    rcases hp with ⟨m, rfl⟩ | hp
    · exact (hψw m 0).2 rfl
    · exact F.isTriangleMultiplicity_of_diag hσ hk hnull Δ hfam hψ₀w hψw hw₀ hnw hz₀ hnz hO ⟨u⟩
        hp.2 (hO p hp.1 hp.2)
  · rintro ⟨⟨ψ, hψ⟩, u, hu⟩ ⟨⟨ψ', hψ'⟩, u', hu'⟩ h
    obtain rfl : u = u' := congrArg Subtype.val h
    obtain rfl : ψ = ψ' := by
      obtain ⟨_, e, -⟩ := hu
      obtain ⟨_, e', -⟩ := hu'
      exact e.symm.trans e'
    rfl
  · rintro ⟨u, ψ, hψ, hμ, hu⟩
    have hψw : IsWFreeTriangle (F.tripleAt a b ht h0).w ψ := (F.tripleAt a b ht h0).isWFreeTriangle_of_zero fun m => hψ _ (hwD ⟨m, rfl⟩)
    obtain ⟨nw, hnw, -⟩ := existsUnique_isTriangleMultiplicity ((F.tripleAt a b ht h0).notMem_circle hwc 0)
      ((F.tripleAt a b ht h0).notMem_circle hwc 1) ((F.tripleAt a b ht h0).notMem_circle hwc 2) ψ
    obtain ⟨nz, hnz, -⟩ := existsUnique_isTriangleMultiplicity ((F.tripleAt a b ht h0).notMem_circle hzc 0)
      ((F.tripleAt a b ht h0).notMem_circle hzc 1) ((F.tripleAt a b ht h0).notMem_circle hzc 2) ψ
    exact ⟨⟨⟨ψ, hψw, (hμ 0).2 rfl, (hSel ψ hψw nw nz hnw hnz).2
      (F.sub_eq_of_zero_outside hσ hk hW hx hy hv (fun p hp hpc => hψ p (Or.inr ⟨hp, hpc⟩))
        hnw hnz)⟩, u, hu⟩, rfl⟩

include hσ hk hW in
/-- **The bound at the test points.**  The non-negative classes that vanish at the test points
are bounded at the marked points, as both basepoints and the turns in excess fix their
multiplicities there and the surgery's diagram is admissible. -/
theorem exists_bound_diag (hb : t = -(1 / 4) ∨ t = 1 / 4)
    (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0))
    {x : (F.tripleAt a b ht h0).Generator 0 1}
    {y : (F.tripleAt a b ht h0).Generator 1 2} {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) :
    ∃ M : ℕ, ∀ ψ : (F.tripleAt a b ht h0).TriClass x y v,
      (∀ p ∈ F.diagTestPoints a b σ k ht h0,
        IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ 0) →
      (∀ p ∈ Δ.marked, ∀ m, IsTriangleMultiplicity p ψ m → 0 ≤ m) →
      ∀ p ∈ Δ.marked, ∀ m, IsTriangleMultiplicity p ψ m → m ≤ (M : ℤ) := by
  have hmid : ∀ {s : ℝ}, |s| ≤ 1 / 4 → s ≠ 0 →
      F.band F.μ (F.s₀, s) ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) :=
    fun hs hs0 => F.notMem_curves_iff.2 ⟨F.notMem_lower (hs.trans_lt (by norm_num)),
      F.notMem_winding a b hs, F.notMem_core (hs.trans_lt (by norm_num)) hs0⟩
  have hw := hmid (s := -(1 / 4)) (by norm_num) (by norm_num)
  have hz := hmid (s := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := F.exists_multiplicity_bound_triangle hadm Δ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) x y v 0 ((k : ℤ) - a)
  obtain ⟨M₂, hM₂⟩ := F.exists_multiplicity_bound_triangle hadm Δ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) x y v ((a : ℤ) - k) 0
  refine ⟨max M₁ M₂, fun ψ hψ hnn p hp m hm => ?_⟩
  have hψw : IsWFreeTriangle (F.tripleAt a b ht h0).w ψ :=
    (F.tripleAt a b ht h0).isWFreeTriangle_of_zero fun m => hψ _ (Or.inl ⟨m, rfl⟩)
  obtain ⟨nw, hnw, -⟩ := existsUnique_isTriangleMultiplicity
    ((F.tripleAt a b ht h0).notMem_circle hw 0) ((F.tripleAt a b ht h0).notMem_circle hw 1)
    ((F.tripleAt a b ht h0).notMem_circle hw 2) ψ
  obtain ⟨nz, hnz, -⟩ := existsUnique_isTriangleMultiplicity
    ((F.tripleAt a b ht h0).notMem_circle hz 0) ((F.tripleAt a b ht h0).notMem_circle hz 1)
    ((F.tripleAt a b ht h0).notMem_circle hz 2) ψ
  have he := F.sub_eq_of_zero_outside hσ hk hW hx hy hv
    (fun q hq hqc => hψ q (Or.inr ⟨hq, hqc⟩)) hnw hnz
  rcases hb with rfl | rfl
  · obtain rfl : nw = 0 := ((hψw ⟨0, one_pos⟩ nw).1 hnw)
    obtain rfl : nz = (k : ℤ) - a := by omega
    exact (hM₁ ψ hψw hnw hnz hnn p hp m hm).trans (by exact_mod_cast le_max_left M₁ M₂)
  · obtain rfl : nz = 0 := ((hψw ⟨0, one_pos⟩ nz).1 hnz)
    obtain rfl : nw = (a : ℤ) - k := by omega
    exact (hM₂ ψ hψw hnw hnz hnn p hp m hm).trans (by exact_mod_cast le_max_right M₁ M₂)

end FloerAnalysis.Surgery.WindingFrame
