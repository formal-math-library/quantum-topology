/-
The map of the auxiliary tops at the two labels next to the base.
-/
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxUnique
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxTopRegions
import Canon.Lemmas.FloerAnalysis.SURG.Plus.TopClasses

/-!
# The auxiliary map at the labels zero and one

At the labels `(0, 0)` and `(0, 1)` the triangles of the auxiliary family, the meridian and the
longitude at the tops that miss the basepoint are exactly those that vanish off the regions of one
corner: such a triangle has the label of that corner, and one label leaves one domain.  Counted
oddly there, the sum at the top is one modulo the value at the basepoint.  As the loops flip one
band at a time, a submodule invariant under them with this sum is everything.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions.dvd_coeff_labelledTriangles_sub_one`: the
  sum at the top.
* `FloerAnalysis.Surgery.TriangleFrame.eq_top_of_coeff_labelledTriangles_mem`: the generation.
-/

open scoped Manifold ContDiff Matrix
open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen exponentOf_eq)
open FloerAnalysis.Weighted FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

variable (F) in
/-- The triangles at the three auxiliary tops. -/
abbrev AuxTopTriangle (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    (L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) : Type _ :=
  Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) L
    ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩
    ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
    ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩

variable {σ c : ℝ} (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius)
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  (Δ : MultiAnalyticData (F.auxQuadruple hε hε' (by linarith) hr hS hc))
  {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T₀ : ℝ}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' _ hr hS hc).curve 0)
    (range ∘ (F.auxQuadruple hε hε' _ hr hS hc).curve 1)
    (range ∘ (F.auxQuadruple hε hε' _ hr hS hc).curve 3)
    Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T₀ L)
  {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] (U : Λ)

include hε20 hr hS hc Δ hfam in
/-- **The sum at the top is one modulo the value at the basepoint**, at the label of a corner
whose triangles are counted oddly. -/
theorem AuxTopRegions.dvd_coeff_labelledTriangles_sub_one
    (T : F.AuxTopRegions hε hε' σ c) (hσc : IsAuxCorner σ c)
    (hodd : Odd (Nat.card {s : F.AuxTopTriangle hε hε' (by linarith) hr L //
      ∀ q ∈ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ,
        IsTriangleMultiplicity q s.1.1 0}))
    (hfin : (support fun s : F.AuxTopTriangle hε hε' (by linarith) hr L =>
      triangleWeight (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) L s).Finite) :
    U ∣ (labelledTriangles (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) L (auxSteps t)
        ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' (by linarith) hr⟩
        ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
        ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' (by linarith) hr⟩).coeff
          (if σ = 1 then ((0 : ℤ), (1 : ℤ)) else (0, 0)) - 1 := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  have hε8 : ε < 1 / 8 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hfam' := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hw := F.auxPoints_notMem hε hε' hε8 hr
  have hlab : ∀ j a, F.labelPoint ε j ∉ circleSet (F.auxFamilies hε hε' a) := fun j a hm =>
    F.labelPoint_notMem hε hε' hε2 hr j (mem_iUnion.2 ⟨a, hm⟩)
  set E : Set S := (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ with hE
  have hbase : F.base ∈ E := ⟨fun h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a ha),
    T.base_notMem hε20 hr hσc⟩
  obtain ⟨ψ₀, f₀, -, hb₀, hz₀, hf₀, hlab₀⟩ := T.exists_class hε20 hr hσc
  set lab : ℤ × ℤ := if σ = 1 then ((0 : ℤ), (1 : ℤ)) else (0, 0)
  set X := F.AuxTopTriangle hε hε' (by linarith) hr L
  set e : X → Fin (auxCount t) →₀ ℕ := fun s => triangleExponent (F.auxFamilies hε hε' 0)
    (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) (F.auxPoints ε) s.1.1
  -- a triangle of the label that misses the basepoint vanishes off the regions, and conversely
  have key : ∀ s : X, (∑ i, e s i • auxSteps t i = lab ∧ e s (auxBaseIndex t) = 0) ↔
      ∀ q ∈ E, IsTriangleMultiplicity q s.1.1 0 := fun s => by
    obtain ⟨g, hg, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
    have hnn' : ∀ p, p ∉ circleSet (F.auxFamilies hε hε' 0) →
        p ∉ circleSet (F.auxFamilies hε hε' 1) → p ∉ circleSet (F.auxFamilies hε hε' 3) → 0 ≤ g p :=
      fun p h₀ h₁ h₃ => hnn p ⟨⟨trivial, fun h => h.elim h₀ h₁⟩, h₃⟩
    have hval : ∀ i n, IsTriangleMultiplicity (F.auxPoints ε i) s.1.1 n ↔ n = g (F.auxPoints ε i) :=
      fun i => hmult _ (hw i 0) (hw i 1) (hw i 3)
    have hsum : ∑ i, e s i • auxSteps t i = F.label ε g := by
      refine (Plus.sum_exponentOf_smul hval (fun i n hn => ?_) (auxSteps t)).trans
        (F.sum_auxSteps ε g)
      rw [(hval i n).1 hn]
      exact hnn' _ (hw i 0) (hw i 1) (hw i 3)
    have he₀ : e s (auxBaseIndex t) = (g F.base).toNat := by
      simp [e, triangleExponent, exponentOf_eq hval, (F.auxPoints_base ε 0 1).1]
    have hgb : 0 ≤ g F.base := by
      rw [← (F.auxPoints_base ε 0 1).1]
      exact hnn' _ (hw _ 0) (hw _ 1) (hw _ 3)
    rw [hsum, he₀]
    constructor
    · rintro ⟨hl, h0⟩ q ⟨hq, hqK⟩
      have hg0 : g F.base = 0 := by omega
      refine (F.triangleMultiplicity_eq_of_label hS hε hε' hε8 hr hc (i := 0) (j := 1) (l := 3)
        (by decide) (by decide) (by decide) T.toEdgeRegions.isClosed_iUnion
        (T.exists_free_fibres hε20 hr hσc)
        (x := ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' (by linarith) hr⟩)
        (y := ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩)
        (v := ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' (by linarith) hr⟩)
        (ψ := s.1.1) (ψ₀ := ψ₀) ?_ hb₀ (fun p hp n hn => ?_) (fun p _ hpK => hz₀ p hpK)
        (fun j => (hmult _ (hlab j 0) (hlab j 1) (hlab j 3) _).2 rfl) hf₀
        (hl.trans hlab₀.symm) hq 0).2 (hz₀ q hqK)
      · have := (hval (auxBaseIndex t) 0).2 (by rw [(F.auxPoints_base ε 0 1).1, hg0])
        rwa [(F.auxPoints_base ε 0 1).1] at this
      · have h₃ := fun a (h : p ∈ circleSet (F.auxFamilies hε hε' a)) => hp (mem_iUnion.2 ⟨a, h⟩)
        rw [(hmult p (h₃ 0) (h₃ 1) (h₃ 3) n).1 hn]
        exact hnn' p (h₃ 0) (h₃ 1) (h₃ 3)
    · intro hz
      have hoffE : ∀ {p}, p ∈ E → p ∉ circleSet (F.auxFamilies hε hε' 0) ∧
          p ∉ circleSet (F.auxFamilies hε hε' 1) ∧ p ∉ circleSet (F.auxFamilies hε hε' 3) :=
        fun hp => ⟨fun h => hp.1 (mem_iUnion.2 ⟨0, h⟩), fun h => hp.1 (mem_iUnion.2 ⟨1, h⟩),
          fun h => hp.1 (mem_iUnion.2 ⟨3, h⟩)⟩
      have hgE : ∀ {p}, p ∈ E → g p = 0 := fun {p} hp =>
        ((hmult p (hoffE hp).1 (hoffE hp).2.1 (hoffE hp).2.2 0).1 (hz p hp)).symm
      refine ⟨?_, by rw [hgE hbase]; rfl⟩
      refine T.label_eq hε20 hr hσc hg fun p h₀ h₁ h₃ hk => ?_
      -- next to the point there is one off all four families and off the regions
      have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
      have hcl : ∀ a, IsClosed (circleSet (F.auxFamilies hε hε' a)) := fun a =>
        isClosed_iUnion_of_finite fun k => (isCompact_range ((hfam' a).continuous k)).isClosed
      have hp : p ∈ (circleSet (F.auxFamilies hε hε' 0) ∪ circleSet (F.auxFamilies hε hε' 1) ∪
          circleSet (F.auxFamilies hε hε' 3))ᶜ := fun h => h.elim (fun h => h.elim h₀ h₁) h₃
      obtain ⟨q, ⟨hqV, hqK⟩, hq⟩ := (F.auxQuadruple hε hε' hε8 hr hS hc).dense_compl_curves
        |>.inter_open_nonempty _
          (((((hcl 0).union (hcl 1)).union (hcl 3)).isOpen_compl.connectedComponentIn (x := p)).inter
            T.toEdgeRegions.isClosed_iUnion.isOpen_compl)
          ⟨p, mem_connectedComponentIn hp, fun h => by
            obtain ⟨k, hk'⟩ := mem_iUnion.1 h
            exact hk k hk'⟩
      exact (Plus.constant_of_isTriangleDomain hg p hp q hqV).symm.trans (hgE ⟨hq, hqK⟩)
  -- the sum modulo the value at the basepoint
  set I := Ideal.span {U}
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one]
  set π := Ideal.Quotient.mk I
  set f : X → Λ := fun s => if ∑ i, e s i • auxSteps t i = lab then U ^ e s (auxBaseIndex t) else 0
  have hweight : ∀ s, weight (auxValues t U) (e s) = U ^ e s (auxBaseIndex t) := fun s =>
    (Finset.prod_eq_single _ (fun k _ hk => by
      rw [(auxValues_apply t U).2 k hk, one_pow]) fun h => absurd (Finset.mem_univ _) h).trans
        (by rw [(auxValues_apply t U).1])
  have hflt : (support f).Finite := hfin.subset fun s hs h0 => hs (by
    simp only [triangleWeight] at h0
    show (if _ then U ^ e s (auxBaseIndex t) else 0) = 0
    rw [← hweight s, h0, ite_self])
  have hcoeff : (labelledTriangles (auxValues t U) (F.auxFamilies hε hε' 0)
      (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) (F.auxPoints ε) L (auxSteps t)
      ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' (by linarith) hr⟩
      ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
      ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' (by linarith) hr⟩).coeff lab = ∑ᶠ s : X, f s := by
    rw [labelledTriangles, triangleSum,
      coeff_finsum (show (support fun s : X => triangleWeight (labelledValue (auxValues t U)
          (auxSteps t)) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)
          (F.auxPoints ε) L s).Finite from
        finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ _) hfin)]
    refine finsum_congr fun s => ?_
    simp only [triangleWeight, weight_labelledValue, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, f, ← hweight]
    rfl
  have hπ : ∀ s, π (f s) = if s ∈ {s : X | ∀ q ∈ E, IsTriangleMultiplicity q s.1.1 0} then 1 else 0 :=
    fun s => by
    simp only [mem_ofPred_eq, ← key s]
    by_cases h : ∑ i, e s i • auxSteps t i = lab
    · simp only [f, if_pos h, map_pow]
      by_cases h0 : e s (auxBaseIndex t) = 0
      · rw [if_pos ⟨h, h0⟩, h0, pow_zero]
      · rw [if_neg fun h' => h0 h'.2, Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton_self U), zero_pow h0]
    · simp only [f, if_neg h, map_zero, if_neg fun h' => h (And.left h')]
  have hset : {s : X | ∀ q ∈ E, IsTriangleMultiplicity q s.1.1 0}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [← Nat.card_coe_set_eq]; exact hodd.pos.ne')
  rw [hcoeff, show π (∑ᶠ s, f s) = ∑ᶠ s, π (f s) from π.toAddMonoidHom.map_finsum hflt,
    finsum_congr hπ, finsum_eq_sum_of_support_subset _ (s := hset.toFinset) fun s hs => by
      by_contra hn
      exact hs (if_neg fun h => hn (hset.mem_toFinset.2 h)),
    Finset.sum_congr rfl fun s hs => if_pos (hset.mem_toFinset.1 hs), Finset.sum_const,
    ← ncard_eq_toFinset_card _ hset, nsmul_one, ← map_natCast (π.comp (algebraMap (ZMod 2) Λ)),
    ← Nat.card_coe_set_eq]
  exact (congrArg _ (ZMod.natCast_eq_one_iff_odd.2 hodd)).trans (map_one _)

include hε20 hr hS hc Δ hfam in
/-- **The labels zero and one lead to a generating vector**: a submodule invariant under the
loops of the auxiliary family with the labelled sum at one of them is everything. -/
theorem eq_top_of_coeff_labelledTriangles_mem
    {T₁ : F.AuxTopRegions hε hε' (-1) (13 / 20)} {T₂ : F.AuxTopRegions hε hε' 1 (7 / 20)}
    (hodd₁ : Odd (Nat.card {s : F.AuxTopTriangle hε hε' (by linarith) hr L //
      ∀ q ∈ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T₁.K k)ᶜ,
        IsTriangleMultiplicity q s.1.1 0}))
    (hodd₂ : Odd (Nat.card {s : F.AuxTopTriangle hε hε' (by linarith) hr L //
      ∀ q ∈ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T₂.K k)ᶜ,
        IsTriangleMultiplicity q s.1.1 0}))
    (hfin : (support fun s : F.AuxTopTriangle hε hε' (by linarith) hr L =>
      triangleWeight (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
        (F.auxFamilies hε hε' 3) (F.auxPoints ε) L s).Finite)
    {Tab : RegionTable (range ∘ F.auxFamilies hε hε' 0) (range ∘ F.auxFamilies hε hε' 3)
      (F.auxMarked ε 0 3) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' 0 3))}
    (hTab : F.IsAuxTable Tab)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hpair : IsLensPair
      (D := (F.auxQuadruple hε hε' (by linarith) hr hS hc).pair 0 3 (by decide)) Tab Sum.inl
      (auxValues t U) (F.auxPoints ε) (auxBaseIndex t) J)
    [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))] {j : ℤ} (hj : j = 0 ∨ j = 1)
    (p : Submodule Λ (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) → Λ))
    (hv : (fun v => (labelledTriangles (auxValues t U) (F.auxFamilies hε hε' 0)
        (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) (F.auxPoints ε) L (auxSteps t)
        ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' (by linarith) hr⟩
        ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩ v).coeff (0, j)) ∈ p)
    (hinv : ∀ i, ∀ z ∈ p, z ᵥ* loopOperator (auxValues t U) (F.auxFamilies hε hε' 0)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) J (auxLoopValues false i) ∈ p) : p = ⊤ := by
  classical
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0
  let D := (F.auxQuadruple hε hε' (by linarith) hr hS hc).pair 0 3 (by decide)
  let _ : Fintype (Gen D.lower D.upper) := ‹Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))›
  have htop : lowerCount Tab Sum.inl (F.auxTopThird ε) = 0 := by
    refine (hTab.lowerCount_auxTuple (fun _ => true)
      ⟨_, (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl)⟩).trans ?_
    simp
  refine hpair.eq_top_of_dvd (a := fun i => auxLoopValues false i) (fun i j => ?_)
    (top := ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩) htop (fun x hx => Subtype.ext ?_)
    (fun x i hi => ?_) hv ?_ hinv
  · exact (hTab.sum_lensValue F hε20 (by decide) (Or.inl rfl)
      (fun g => F.sum_auxLoopValues (Λ := Λ) ε false i g) j).trans
      (by split_ifs <;> rfl)
  · exact hTab.eq_of_lowerCount_eq_zero hε4 hr (by decide) hd x.2
      (F.auxTopThird_mem hε hε' hε4 hr) hx htop fun _ h => absurd h (by decide)
  · obtain ⟨y, hy, hflip, -⟩ := hTab.exists_flip hε4 hr hd x.2 hi
    exact ⟨⟨y, hy⟩, hflip⟩
  · rw [(auxValues_apply t U).1]
    rcases hj with rfl | rfl
    · have key := T₁.dvd_coeff_labelledTriangles_sub_one hε20 hr hS hc Δ hfam U
        (Or.inr ⟨rfl, rfl⟩) hodd₁ hfin
      rw [if_neg (by norm_num : ¬(-1 : ℝ) = 1)] at key
      exact key
    · have key := T₂.dvd_coeff_labelledTriangles_sub_one hε20 hr hS hc Δ hfam U
        (Or.inl ⟨rfl, rfl⟩) hodd₂ hfin
      rw [if_pos rfl] at key
      exact key

end FloerAnalysis.Surgery.TriangleFrame

end
