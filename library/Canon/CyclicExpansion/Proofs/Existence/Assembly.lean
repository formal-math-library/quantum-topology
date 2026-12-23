import Canon.CyclicExpansion.Proofs.Existence.GraphSum
import Canon.CyclicExpansion.Proofs.Existence.LiftSpan
import Canon.CyclicExpansion.Proofs.Existence.RegionIndex
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Nonzero

/-!
# Cyclic expansions of the threaded values of graph knots

The threaded graph knot is a combination of lifts of curve systems, the value of a lift is a sum
over the colourings of the regions, and the value of a colouring is a product over the regions. So
the threaded values over the value on the empty link are combinations of coloured sums of the
graphs of regions and curves, which have cyclic expansions.

## Main results

* `Canon.CurveSystem.finsum_colourings_eq_graphSum`: colourings are colourings of the graph.
* `Canon.hasCyclicExpansion_of_isGraphKnot`: the expansion.
-/

noncomputable section

open Set Filter Topology Polynomial
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

namespace CurveSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] [ConnectedSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- A point of a region. -/
theorem exists_mem_region {C : CurveSystem X} (V : C.regions) : ∃ x, x ∈ (V : Set X) :=
  (isConnected_region V.2).1.nonempty

open Classical in
/-- The sum over the colourings of a curve system is the coloured sum of its graph. -/
theorem finsum_colourings_eq_graphSum (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    [Fintype C.regions] {l rt : Fin C.numCurves → C.regions}
    (hsides : ∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X),
      C.IsSideColours o σ i (σ x) (σ y) ∧ |σ x - σ y| = 1)
    (hcol : ∀ σ : X → ℤ, (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
      (∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X), |σ x - σ y| = 1) → C.IsColouring σ)
    (b : Fin C.numCurves → ℤ) (n : Set X → ℤ) {A : ℂˣ} {r : ℕ}
    {val : (X → ℤ) → ℂ} {K : ℂ}
    (hval : ∀ σ ∈ C.colourings r, ∀ col : Set X → ℤ,
      (∀ x ∉ C.support, col (connectedComponentIn C.supportᶜ x) = σ x) →
      val σ = K * ∏ᶠ V ∈ C.regions, quantumDim A (col V) ^ n V)
    {L R : (X → ℤ) → Fin C.numCurves → ℤ}
    (hL : ∀ σ i, L σ i = σ (exists_mem_region (l i)).choose)
    (hR : ∀ σ i, R σ i = σ (exists_mem_region (rt i)).choose) :
    ∑ᶠ σ ∈ C.colourings r, (∏ i, windingPhase A (b i) (L σ i) (R σ i)) * val σ =
      K * graphSum l rt b (fun V : C.regions => n V) A r := by
  classical
  let pt : C.regions → X := fun V => (exists_mem_region V).choose
  have hpt : ∀ V : C.regions, pt V ∈ (V : Set X) := fun V => (exists_mem_region V).choose_spec
  have hoff : ∀ V : C.regions, pt V ∉ C.support := fun V => (isConnected_region V.2).2 (hpt V)
  let reg : ∀ x, x ∉ C.support → C.regions := fun x hx =>
    ⟨_, connectedComponentIn_mem_regions hx⟩
  have hreg : ∀ (V : C.regions) (x : X) (hx : x ∈ (V : Set X)) h, reg x h = V :=
    fun V x hx _ => Subtype.ext (eq_connectedComponentIn V.2 hx).symm
  let up : (C.regions → ℤ) → X → ℤ := fun f x =>
    if hx : x ∈ C.support then 0 else f (reg x hx)
  have hup : ∀ f (V : C.regions), ∀ x ∈ (V : Set X), up f x = f V := fun f V x hx => by
    have h := (isConnected_region V.2).2 hx
    simp only [up, dif_neg (show x ∉ C.support from h), hreg V x hx]
  rw [finsum_mem_eq_finite_toFinset_sum _ (C.finite_colourings o r), graphSum, Finset.mul_sum]
  refine Finset.sum_bij' (fun σ _ => fun V => σ (pt V)) (fun f _ => up f) (fun σ hσ => ?_)
    (fun f hf => ?_) (fun σ hσ => funext fun x => ?_) (fun f _ => funext fun V => ?_)
    (fun σ hσ => ?_)
  · rw [Set.Finite.mem_toFinset] at hσ
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun V => ?_, fun i => ?_⟩
    · have := hσ.2.2 _ (hoff V)
      exact Finset.mem_Icc.2 ⟨this.1, by have := this.2; omega⟩
    · exact (hsides σ hσ.1 i _ (hpt _) _ (hpt _)).2
  · rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
    obtain ⟨hf, hstep⟩ := hf
    refine ⟨hcol _ (fun x hx y hy => ?_) fun i x hx y hy => ?_, fun x hx => dif_pos hx,
      fun x hx => ?_⟩
    · rw [hup f (reg x hx) y hy, hup f (reg x hx) x (mem_connectedComponentIn hx)]
    · rw [hup f (l i) x hx, hup f (rt i) y hy]
      exact hstep i
    · simp only [up, dif_neg hx]
      have := Finset.mem_Icc.1 (hf (reg x hx))
      exact ⟨this.1, by omega⟩
  · rw [Set.Finite.mem_toFinset] at hσ
    show up (fun V => σ (pt V)) x = σ x
    by_cases hx : x ∈ C.support
    · simp only [up, dif_pos hx, hσ.2.1 x hx]
    · simp only [up, dif_neg hx]
      exact hσ.1.eqOn_region (reg x hx).2 (hpt _) (mem_connectedComponentIn hx)
  · exact hup f V _ (hpt V)
  · rw [Set.Finite.mem_toFinset] at hσ
    let col : Set X → ℤ := fun V => if hV : V ∈ C.regions then σ (pt ⟨V, hV⟩) else 0
    have hcolV : ∀ x ∉ C.support, col (connectedComponentIn C.supportᶜ x) = σ x := fun x hx => by
      simp only [col, dif_pos (connectedComponentIn_mem_regions hx)]
      exact hσ.1.eqOn_region (connectedComponentIn_mem_regions hx)
        (hpt ⟨_, connectedComponentIn_mem_regions hx⟩)
        (mem_connectedComponentIn hx)
    rw [hval σ hσ col hcolV, ← finprod_set_coe_eq_finprod_mem C.regions,
      finprod_eq_prod_of_fintype]
    simp only [col, Subtype.coe_prop, dite_true, Subtype.coe_eta, hL, hR]
    exact mul_left_comm _ _ _

end CurveSystem

/-- The threaded values of a graph knot in a surface of genus at least two times the circle, over
the value on the empty link, have a cyclic expansion. -/
theorem hasCyclicExpansion_of_isGraphKnot {X : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    {g : ℕ} (hg : 2 ≤ g) (hX : IsSurfaceOfType g 0 X.carrier)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (e : (X.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (X.orientation.prod TQFT.circleOrientation) N.orientation e)
    {x₀ : X.carrier} {γ : FundamentalGroup X.carrier x₀}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)} (hL : IsGraphKnot x₀ γ L) (j : ℕ)
    (hgraph : ∀ C : CurveSystem X.carrier, ∃ l rt : Fin C.numCurves → C.regions,
      (∀ i, ((C.curve i).range ∩ closure (l i : Set X.carrier)).Nonempty ∧
        ((C.curve i).range ∩ closure (rt i : Set X.carrier)).Nonempty) ∧
      (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier),
        C.IsSideColours X.orientation σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) ∧
      (∀ σ : X.carrier → ℤ,
        (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
        (∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier), |σ x - σ y| = 1) →
        C.IsColouring σ) ∧
      ∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w)
    (A : ℕ → ℂˣ) (hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r))
    (hrule : ∀ r, 3 ≤ r → ∀ Φ : SkeinModule N.orientation ℂ (A r) →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) (A r) K v →
        v = Φ (SkeinModule.mk N.orientation ℂ (A r) K)) →
      ∃ val : CurveSystem X.carrier → (X.carrier → ℤ) → ℂ, IsColourRule (A r) r val ∧
        (∀ C : CurveSystem X.carrier, C.numCurves = 0 →
          ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), val C (fun _ => s) =
            Φ (SkeinModule.mk N.orientation ℂ (A r) (FramedLink.emptyLink (𝓡 3) N.carrier))) ∧
        ∀ (C : CurveSystem X.carrier) (b : Fin C.numCurves → ℤ)
          (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)), C.IsLift b L →
          ∀ (l rt : (X.carrier → ℤ) → Fin C.numCurves → ℤ),
            (∀ σ ∈ C.colourings r, ∀ i, C.IsSideColours X.orientation σ i (l σ i) (rt σ i)) →
          Φ (SkeinModule.mk N.orientation ℂ (A r) (L.map e.contMDiff e.injective
              fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) =
            ∑ᶠ σ ∈ C.colourings r, (∏ i, windingPhase (A r) (b i) (l σ i) (rt σ i)) * val C σ)
    (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (φ : ∀ r : ℕ, 3 ≤ r → AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ)
    (hφ : ∀ r hr, φ r hr (AdjoinRoot.root _) = A r)
    (hx : ∀ r (hr : 3 ≤ r), ∀ Φ : SkeinModule N.orientation ℂ (A r) →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) (A r) K v →
        v = Φ (SkeinModule.mk N.orientation ℂ (A r) K)) →
      φ r hr (x (2 * r)) * Φ (SkeinModule.mk N.orientation ℂ (A r) (FramedLink.emptyLink _ _)) =
        Φ (SkeinModule.threadEach N.orientation (A r) (L.map e.contMDiff e.injective
            fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
          fun _ => Chebyshev.S ℂ (j : ℤ))) :
    CyclicExpansion.HasCyclicExpansion x := by
  classical
  obtain ⟨m, a, C, b, L', hlift, hspan⟩ := exists_lift_combination X.orientation hL j
  -- the functionals and the rules
  have ha : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (2 * (2 * r)) := fun r hr => by
    rw [← mul_assoc]
    exact hA r hr
  have hfun : ∀ r, ∃ Φ : SkeinModule N.orientation ℂ (A r) →ₗ[ℂ] ℂ, 3 ≤ r →
      ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) (A r) K v →
        v = Φ (SkeinModule.mk N.orientation ℂ (A r) K) := fun r => by
    by_cases hr : 3 ≤ r
    · obtain ⟨Φ, hΦ, -⟩ := N.exists_pairFunctional (p := 2 * r) (by omega) (ha r hr)
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Φ hΦ using hfun
  choose val₀ hval₀ using fun r (hr : 3 ≤ r) => hrule r hr (Φ r) (hΦ r hr)
  let val : ℕ → CurveSystem X.carrier → (X.carrier → ℤ) → ℂ := fun r =>
    if hr : 3 ≤ r then val₀ r hr else fun _ _ => 0
  have hv : ∀ r (hr : 3 ≤ r), val r = val₀ r hr := fun r hr => dif_pos hr
  obtain ⟨h, K, hh, heven, hidx⟩ :=
    exists_regionIndex X.orientation hg hX A val hA fun r hr => (hv r hr).symm ▸ (hval₀ r hr).1
  choose hfin n hdeg hsum hprod using hidx
  -- the value of the manifold
  set S : ℕ → ℂ := fun r => ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (-(h : ℤ))
  have hempty : ∀ r, 3 ≤ r →
      Φ r (SkeinModule.mk N.orientation ℂ (A r) (FramedLink.emptyLink _ _)) = K r * S r := by
    intro r hr
    let C₀ : CurveSystem X.carrier := ⟨0, fun i => i.elim0, fun i => i.elim0⟩
    have hsupp : C₀.support = ∅ := iUnion_of_empty _
    have hreg : C₀.regions = {univ} := by
      rw [CurveSystem.regions, hsupp, compl_empty]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, -, rfl⟩
        exact eq_univ_of_univ_subset
          (isPreconnected_univ.subset_connectedComponentIn (mem_univ y) Subset.rfl)
      · rintro _ rfl
        exact ⟨Classical.arbitrary _, mem_univ _, eq_univ_of_univ_subset
          (isPreconnected_univ.subset_connectedComponentIn (mem_univ _) Subset.rfl)⟩
    have hn0 : n C₀ univ = -(h : ℤ) := by
      simpa [hreg] using hsum C₀
    rw [← (hval₀ r hr).2.1 C₀ rfl, ← hv r hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Icc.1 hs
    rw [hprod C₀ r hr _ ⟨⟨fun y _ => Eventually.of_forall fun _ => rfl, fun y hy => absurd hy
        (by rw [hsupp]; exact notMem_empty y)⟩, fun y hy => absurd hy
        (by rw [hsupp]; exact notMem_empty y), fun y _ => ⟨hs'.1, by omega⟩⟩ (fun _ => s)
        fun _ _ => rfl, hreg, finprod_mem_singleton, hn0]
  have hK : ∀ r, 3 ≤ r → K r ≠ 0 := fun r hr h0 =>
    TraceClosure.apply_empty_ne_zero e he (p := 2 * r) (by omega) (ha r hr) (Φ r) (hΦ r hr)
      (by rw [hempty r hr, h0, zero_mul])
  -- the graphs
  choose l rt hclos hsides hcol hconn using hgraph
  let ι := {k : Fin m // ∀ i, l (C k) i ≠ rt (C k) i}
  let fin : ∀ C : CurveSystem X.carrier, Fintype C.regions := fun C => (hfin C).fintype
  refine hasCyclicExpansion_of_graphSum (ι := ι) (fun k => a k.1) (fun k => (C k.1).regions)
    (fun k => Fin (C k.1).numCurves) (fun k => l (C k.1)) (fun k => rt (C k.1)) (fun k => b k.1)
    (fun k V => n (C k.1) V) hh heven (fun k => hconn _) (fun k V => ?_) (fun k => ?_) x A hA φ hφ
    ?_
  · have hVdeg := hdeg (C k.1) V V.2
    suffices hle : {i | l (C k.1) i = V}.ncard + {i | rt (C k.1) i = V}.ncard ≤
        (C k.1).degree V by
      omega
    have hd : Disjoint {i | l (C k.1) i = V} {i | rt (C k.1) i = V} :=
      disjoint_left.2 fun i hi hi' => k.2 i (Eq.trans hi (Eq.symm hi'))
    rw [← ncard_union_eq hd]
    refine ncard_le_ncard ?_
    rintro i (rfl | rfl)
    exacts [(hclos (C k.1) i).1, (hclos (C k.1) i).2]
  · rw [← hsum (C k.1), ← finsum_set_coe_eq_finsum_mem (C k.1).regions, finsum_eq_sum_of_fintype]
  refine Eventually.of_forall fun r hr => ?_
  -- the values of the lifts
  have hlv : ∀ k : Fin m, Φ r (SkeinModule.mk N.orientation ℂ (A r)
      ((L' k).map e.contMDiff e.injective
        fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) =
      K r * graphSum (l (C k)) (rt (C k)) (b k) (fun V => n (C k) V) (A r) r := by
    intro k
    rw [(hval₀ r hr).2.2 (C k) (b k) (L' k) (hlift k)
      (fun σ i => σ (CurveSystem.exists_mem_region (l (C k) i)).choose)
      (fun σ i => σ (CurveSystem.exists_mem_region (rt (C k) i)).choose) fun σ hσ i =>
        (hsides (C k) σ hσ.1 i _ (CurveSystem.exists_mem_region _).choose_spec _
          (CurveSystem.exists_mem_region _).choose_spec).1, ← hv r hr]
    exact CurveSystem.finsum_colourings_eq_graphSum X.orientation (C k) (hsides _) (hcol _) (b k)
      (n (C k)) (hprod (C k) r hr) (fun _ _ => rfl) (fun _ _ => rfl)
  have hzero : ∀ k : Fin m, (¬ ∀ i, l (C k) i ≠ rt (C k) i) →
      graphSum (l (C k)) (rt (C k)) (b k) (fun V => n (C k) V) (A r) r = 0 := by
    intro k hk
    push Not at hk
    obtain ⟨i, hi⟩ := hk
    refine Finset.sum_eq_zero fun f hf => ?_
    simp only [Finset.mem_filter] at hf
    simpa [hi] using hf.2 i
  have hthread := hx r hr (Φ r) (hΦ r hr)
  replace hthread := hthread.trans (congrArg (Φ r) ((SkeinModule.threadEach_map (A := A r) L
    (fun _ => Chebyshev.S ℂ (j : ℤ)) e.contMDiff e.injective he).trans
      (congrArg _ (hspan (A r)))))
  rw [map_sum, map_sum, hempty r hr] at hthread
  simp only [map_smul, SkeinModule.map_mk, smul_eq_mul, hlv] at hthread
  refine mul_left_cancel₀ (hK r hr) ?_
  rw [mul_left_comm, hthread, Finset.mul_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin m => ∀ i, l (C k) i ≠ rt (C k) i)
    (by simp) (fun k => K r * (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (A r) (a k) *
      graphSum (l (C k)) (rt (C k)) (b k) (fun V => n (C k) V) (A r) r)),
    Finset.sum_filter_of_ne fun k _ hk =>
      by_contra fun h0 => hk (by rw [hzero k h0, mul_zero, mul_zero])]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end Canon

end
