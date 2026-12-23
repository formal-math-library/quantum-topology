/-
The triangle and the odd count on regions of small translates read in another order.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RotatedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandFrontier
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationClassIndex

/-!
# Small translates read from the second curve

Let disjoint regions of small translates lie at the circles of `c`, `a`, `b` of each index, the
short sides on `c`.  Rotated twice their triangle is one of `(a, b, c)`: it has index zero, it is
the only holomorphic one in the classes that vanish out of the regions, and its factors turn like
triangles with straight sides.  Where a region crossed by further strands of `c` still reaches
its frontier off `c` with either other family, the count near the complex structure is odd.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.offRegions`: the test points.

## Main results

* `FloerAnalysis.HS.exists_rotatedTranslateTriangle`: the triangle.
* `FloerAnalysis.HS.IsTranslateRegion.reachesFrontier`: families that do not enter a region.
* `FloerAnalysis.MultiAnalyticData.hasOddCountAt_rotatedTranslate`: the odd count.
-/

noncomputable section

open Set Filter Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Topology ENNReal Real

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- **The triangle of small translates in the order of the last two curves and the first.**  With
multiplicity zero out of the regions, of index zero, and the only holomorphic one of the classes
with multiplicity zero at points `D` dense there. -/
theorem exists_rotatedTranslateTriangle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hcb : Crosses c b) (hba : Crosses b a)
    (hca : Crosses c a) {K E : Fin d → Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
    {φ : Fin d → OpenPartialHomeomorph S ℂ}
    (hreg : ∀ k, IsTranslateRegion (circleSet c) (c k) (a k) (b k) (K k) (E k) (Φ k) (Ψ k) (φ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ z ∈ K k, z ∈ circleSet a ∪ circleSet b → z ∈ range (a k) ∪ range (b k))
    {x y v : SymmetricProductSpace S d} (hx : x = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hy : y = SymmetricProductSpace.mk fun k => Ψ k I)
    (hv : v = SymmetricProductSpace.mk fun k => Ψ k (-I))
    {D : Set S} (hDdense : (⋃ k, K k)ᶜ ⊆ closure D)
    (hDoff : ∀ p ∈ D, p ∉ circleSet a ∪ circleSet b ∪ circleSet c)
    (hDK : ∀ p ∈ D, ∀ k, p ∉ K k) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (h : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u),
      (∀ z : closedBall (0 : ℂ) 1, u z = SymmetricProductSpace.mk
        fun k => Ψ k (vertexShiftFun (vertexShiftFun z))) ∧
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c)
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) 0 ∧
      (∀ p ∈ D, IsTriangleMultiplicity p (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) 0) ∧
      {w | ∃ χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
        (∀ p ∈ D, IsTriangleMultiplicity p χ 0) ∧
          w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) χ} = {u} := by
  obtain ⟨u₁, h₁, hu₁, hμ₁, hm₁, huniq⟩ := exists_translateTriangle hc ha hb 1 hreg hdisj hother
    hv hx hy hDdense (fun p hp => by
      have := hDoff p hp
      simp only [mem_union, not_or] at this ⊢
      tauto) hDK
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) := rotateTriangle (rotateTriangle u₁)
  have h := h₁.rotate.rotate
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S d)
      (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      StandardDisk.smulI 0 q (StandardDisk.smulI 0 q w) = -w := fun _ _ q w => by
    show Complex.I • Complex.I • (show Fin d → ℂ from w) = -(show Fin d → ℂ from w)
    rw [smul_smul, I_mul_I, neg_one_smul]
  refine ⟨u, h, fun z => ?_, ?_, fun p hp => ?_, ?_⟩
  · rw [rotateTriangle_apply, rotateTriangle_apply, hu₁]
    simp only [coe_vertexShift]
  · exact isTriangleIndex_rotateClass hb hc ha hba hca
      (isTriangleIndex_rotateClass hc ha hb hcb hab hμ₁)
  · exact isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass (hm₁ p hp))
  have hmem₁ : u₁ ∈ {w | ∃ χ : TriangleClass (torus (range ∘ c)) (torus (range ∘ a))
      (torus (range ∘ b)) v x y, (∀ p ∈ D, IsTriangleMultiplicity p χ 0) ∧
        w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) χ} :=
    huniq.symm.subset rfl
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun w hw => ?_⟩
  · obtain ⟨χ, hχ, hmem⟩ := hmem₁
    exact ⟨rotateClass (rotateClass χ), fun p hp =>
      isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass (hχ p hp)),
      rotateTriangle_mem_triangleModuli hJ (rotateTriangle_mem_triangleModuli hJ hmem)⟩
  · obtain ⟨χ, hχ, hmem⟩ := hw
    have e : rotateTriangle w = u₁ := huniq.subset ⟨rotateClass χ, fun p hp =>
      isTriangleMultiplicity_rotateClass (hχ p hp), rotateTriangle_mem_triangleModuli hJ hmem⟩
    show w = rotateTriangle (rotateTriangle u₁)
    rw [← e, rotateTriangle_rotateTriangle_rotateTriangle]

omit [Nonempty S] in
/-- **Curves that do not enter a region**: if in it they lie on its sides and leave a point of
its boundary free, it reaches its frontier off them. -/
theorem IsTranslateRegion.reachesFrontier {A K E P : Set S} {α β γ : Circle → S} {Φ : S → ℂ}
    {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ} (h : IsTranslateRegion A α β γ K E Φ Ψ φ)
    (hP : ∀ q ∈ K, q ∈ P → q ∈ E ∪ (range β ∪ range γ))
    (hedge : ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ z ∉ P) : ReachesFrontier P K :=
  reachesFrontier_of_region h.region (fun z hz hm => by
    have hzb := ball_subset_closedBall hz
    have hKz := h.region.inv_mapsTo hzb
    have h1 : ‖z‖ = 1 := (hP _ hKz hm).elim
      (fun e => by simpa [h.region.right_inv z hzb] using (h.region.side_right _ hKz e).1)
      (fun e => by simpa [h.region.right_inv z hzb] using (h.region.side_left _ hKz e).1)
    exact (mem_ball_zero_iff.1 hz).ne h1) hedge

omit [Nonempty S] [RiemannSurface S] in
/-- **A free point on a long side**: curves that meet the side on `γ` finitely often, or the one
on `β`, leave a point of it. -/
theorem IsTranslateRegion.exists_notMem_edge {A K E P : Set S} {α β γ : Circle → S} {Φ : S → ℂ}
    {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ} (h : IsTranslateRegion A α β γ K E Φ Ψ φ)
    (hfin : (range β ∩ P).Finite ∨ (range γ ∩ P).Finite) : ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ z ∉ P := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, -, hc, hb, -⟩ := h.directions
  -- a half of the left arc
  have key : ∀ (σ : ℝ) (δ : Circle → S), (σ = 1 ∨ σ = -1) → (range δ ∩ P).Finite →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ σ * z.im → Ψ z ∈ range δ) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ z ∉ P := by
    intro σ δ hσ hf hon
    by_contra hall
    push Not at hall
    set f : ℝ → ℂ := fun t => ⟨-Real.sqrt (1 - t ^ 2), σ * t⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hf1 : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ = 1 := fun t ht => by
      have hs := Real.mul_self_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      linear_combination hs + t * t * hσσ
    have hinj : InjOn (fun t => Ψ (f t)) (Ioo 0 1) := fun t ht t' ht' e => by
      have e' := congrArg Complex.im
        (((h.region.right_inv _ (mem_closedBall_zero_iff.2 (hf1 t ht).le)).symm.trans
          ((congrArg Φ e).trans (h.region.right_inv _ (mem_closedBall_zero_iff.2
            (hf1 t' ht').le)))))
      simpa [f, show σ ≠ 0 from fun h0 => by simp [h0] at hσσ] using e'
    refine ((Ioo_infinite zero_lt_one).image hinj) (hf.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hon _ (hf1 t ht) (neg_nonpos.2 (Real.sqrt_nonneg _)) ?_, hall _ (hf1 t ht)⟩
    show 0 ≤ σ * (σ * t)
    rw [← mul_assoc, hσσ, one_mul]
    exact ht.1.le
  rcases hfin with hf | hf
  · refine key (-1) β (Or.inr rfl) hf fun z hz hre him => ⟨σb _, (hb _ ⟨?_, ?_⟩).trans
      (congrArg Ψ (exp_two_pi_sub_arccos_of_im_nonpos hz (by linarith)))⟩ <;>
      linarith [pi_div_two_le_arccos hre, Real.arccos_le_pi z.re]
  · exact key 1 γ (Or.inl rfl) hf fun z hz hre him => ⟨σc _, (hc _ ⟨pi_div_two_le_arccos hre,
      Real.arccos_le_pi _⟩).trans (congrArg Ψ (exp_arccos_of_im_nonneg hz (by linarith)))⟩

end FloerAnalysis.HS

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M)

/-- The test points: off all families and out of the regions. -/
def offRegions (M : MultiDiagram N) (K : Fin M.d → Set M.Surface) : Set M.Surface :=
  {p | (∀ i, p ∉ circleSet (M.curve i)) ∧ ∀ k, p ∉ K k}

/-- They are dense out of closed regions. -/
theorem compl_subset_closure_offRegions {K : Fin M.d → Set M.Surface}
    (hK : ∀ k, IsClosed (K k)) : (⋃ k, K k)ᶜ ⊆ closure (offRegions M K) :=
  (M.dense_compl_curves.open_subset_closure_inter
    (isClosed_iUnion_of_finite hK).isOpen_compl).trans (closure_mono fun p hp => by
      simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists] at hp
      exact ⟨fun i hi => (mem_iUnion.1 hi).elim fun c hc => hp.2 i c hc, hp.1⟩)

/-- **The odd count at regions of small translates read from the second curve.**  Regions of
`(l; i, j)` that miss the basepoints and reach their frontiers off the family `l` with either of
the others give an odd count of the triangles of `(i, j, l)` that vanish at the test points. -/
theorem hasOddCountAt_rotatedTranslate {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {K E : Fin M.d → Set M.Surface} {Φ : Fin M.d → M.Surface → ℂ}
    {Ψ : Fin M.d → ℂ → M.Surface} {χ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (M.curve l)) (M.curve l k) (M.curve i k)
      (M.curve j k) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ q ∈ K k, q ∈ circleSet (M.curve i) ∪ circleSet (M.curve j) →
      q ∈ range (M.curve i k) ∪ range (M.curve j k))
    (hreach_i : ∀ k, HS.ReachesFrontier (circleSet (M.curve i) ∪ circleSet (M.curve l)) (K k))
    (hreach_j : ∀ k, HS.ReachesFrontier (circleSet (M.curve j) ∪ circleSet (M.curve l)) (K k))
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hwK : ∀ m k, M.w m ∉ K k) (hadm : M.IsAdmissible) :
    Surgery.HasOddCountAt Δ i j l x.1 y.1 v.1 (offRegions M K) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hKc : ∀ k, IsClosed (K k) := fun k => ((hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  have hdense := compl_subset_closure_offRegions (M := M) hKc
  have hoff : ∀ q ∈ offRegions M K,
      q ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l) := fun q hq e =>
    e.elim (fun e => e.elim (hq.1 i) (hq.1 j)) (hq.1 l)
  have hw : range M.w ⊆ offRegions M K := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun a ha => (mem_iUnion.1 ha).elim fun c hc => M.w_notMem m a
      (mem_iUnion.2 ⟨c, hc⟩), hwK m⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hij hjl hil 1
  obtain ⟨u, h, hu, -, -, huniq⟩ := HS.exists_rotatedTranslateTriangle (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (M.transverse i j hij)
    (M.transverse l j hjl.symm) (M.transverse j i hij.symm) (M.transverse l i hil.symm)
    hR hdisj hother hx hy hv hdense hoff (fun p hp => hp.2)
  have hcl : ∀ a m, IsClosed ((range ∘ M.curve a) m) := fun a m =>
    (isCompact_range ((M.isCurveFamily_curve a).continuous m)).isClosed
  have hreach : ∀ k, HS.ReachesFrontier (circleSet (M.curve i) ∪ circleSet (M.curve j)) (K k) :=
    fun k => (hR k).reachesFrontier (fun q hq hP => Or.inr (hother k q hq hP)) ⟨1, by simp,
      fun hP => by
        have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
        have h' := ((hR k).region.side_left _ ((hR k).region.inv_mapsTo h1)
          (hother k _ ((hR k).region.inv_mapsTo h1) hP)).2
        rw [(hR k).region.right_inv _ h1] at h'
        norm_num at h'⟩
  have hmeets : ∀ a b : Fin N,
      (∀ k, HS.ReachesFrontier (circleSet (M.curve a) ∪ circleSet (M.curve b)) (K k)) →
      MeetsEveryRegion (range ∘ M.curve a) (range ∘ M.curve b) (offRegions M K) := fun a b h =>
    HS.meetsEveryRegion_of_reachesFrontier (hcl a) (hcl b) hKc hdisj
      (iUnion_union_distrib _ _).symm h hdense
  choose τa τb τc Ma Mb Mc f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 using
    fun k => ((hR k).hasTurns.rotate).rotate
  intro J hJ hlim F hF hFlim
  exact Δ.eventually_odd_productTriangle hij hjl hil (by norm_num) ENNReal.ofNat_ne_top hfred hindex
    (fun k => ((hR k).region.rotate (A' := (∅ : Set M.Surface)) (B' := (∅ : Set M.Surface))
      (fun _ _ h => h.elim) (fun _ _ h => h.elim)).rotate
      (A' := (∅ : Set M.Surface)) (B' := (∅ : Set M.Surface))
      (fun _ _ h => h.elim) (fun _ _ h => h.elim)) hdisj
    (fun k => (hR k).mem_maximalAtlas) (fun k => (hR k).subset_source) h hu hadm hw
    (fun q hq k => ⟨fun hm => hoff q hq (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩)
    (hmeets i j hreach) (hmeets j l hreach_j) (hmeets i l hreach_i) huniq hJ hlim hF hFlim 1 1 1
    (σa := fun t k => τa k t) (σb := fun t k => τb k t) (σc := fun t k => τc k t)
    (La := fun t k => Ma k t) (Lb := fun t k => Mb k t) (Lc := fun t k => Mc k t)
    (fun t ht k => f1 k t ht) (fun t ht k => f2 k t ht) (fun t ht k => f3 k t ht) f4 f5 f6
    (fun t ht k => f7 k t ht) (fun t ht k => f8 k t ht) (fun t ht k => f9 k t ht)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0)
    (fun k => by simpa using f10 k) (fun k => by simpa using f11 k) (fun k => by simpa using f12 k)
    fun _ => rfl

end FloerAnalysis.MultiAnalyticData

end
