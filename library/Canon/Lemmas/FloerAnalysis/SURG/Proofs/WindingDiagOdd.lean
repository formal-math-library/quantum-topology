/-
The odd count of triangles beside a generator of a winding diagram.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagDirections
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity

/-!
# The odd count beside a generator

At the complex structure the product of the triangles beside a generator is the only triangle in
the classes that vanish at the test points.  It is regular and of index zero, as its factors lie
in immersed charts of the bands where their sides turn as straight ones do, the non-negative
classes are bounded and the discs at its vertices are seen at the test points.  So along families
that tend to the complex structure the triangles of index zero in these classes are eventually odd
in number, although the winding triple is not admissible and the band's triangle is not embedded.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hasOddCountAt_diag`: the count.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open scoped Manifold ContDiff Real ENNReal

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ} {t : ℝ}
  {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0} {Hb H : Fin d → ℝ → ℝ}

/-- **The odd count beside a generator.**  Along families that tend to the complex structure the
triangles of index zero at the generator of the winding diagram, the distinguished point and the
generator of the knot's diagram in the classes that vanish at the test points are eventually odd
in number, for the basepoint below the meridian with at least `a` turns and for the one above it
with at most `a`. -/
theorem hasOddCountAt_diag (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hb : (t = -(1 / 4) ∧ a ≤ k) ∨ (t = 1 / 4 ∧ k ≤ a))
    (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {x : (F.tripleAt a b ht h0).Generator 0 1} {y : (F.tripleAt a b ht h0).Generator 1 2}
    {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) :
    HasOddCountAt Δ 0 1 2 x.1 y.1 v.1 (F.diagTestPoints a b σ k ht h0) := by
  intro J hJ hlim K hfam hK
  set D₀ := F.diagTestPoints a b σ k ht h0
  have hbd := F.exists_bound_diag hσ hk hW (hb.imp And.left And.left) hadm Δ hx hy hv
  have hpos₁ := F.hasPositiveDiscsAt_diag_left (ht := ht) (h0 := h0) hσ hk hx
  have hpos₂ := F.hasPositiveDiscsAt_diag_theta (ht := ht) (h0 := h0) hσ hk hy
  have hpos₃ := F.hasPositiveDiscsAt_diag_right (ht := ht) (h0 := h0) hσ hk hv
  obtain ⟨u₀, huniq⟩ := F.exists_diag_singleton hσ hk hb hx hy hv
  obtain ⟨ψ, hψ, hu₀⟩ := huniq.symm.subset rfl
  obtain ⟨h₀, -, hsm, hhol⟩ := id hu₀
  choose Ψ hΨ using F.exists_isDiagTriangle hσ hk (a := a) (b := b)
  -- it is the product
  have hoff : ∀ q ∈ D₀, ∀ m, q ∉ range (F.lower m) ∧ q ∉ range (F.winding a b m) ∧
      q ∉ range (F.core m) := fun q hq m => by
    obtain ⟨h1, h2, h3⟩ := F.notMem_curves_iff.1 (F.diagTestPoints_off hq)
    exact ⟨fun h => h1 (mem_iUnion.2 ⟨m, h⟩), fun h => h2 (mem_iUnion.2 ⟨m, h⟩),
      fun h => h3 (mem_iUnion.2 ⟨m, h⟩)⟩
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨v, hv'⟩ := v
  subst hx hy hv
  have hu : ∀ z, u₀ z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) :=
    F.eq_mk_of_zero_diagTestPoints (ht := ht) (h0 := h0) hσ hk hΨ hψ hu₀
  -- the charts and directions of its factors
  obtain ⟨e, he⟩ := id hσ
  have hlevel : ∀ j, F.diagLevel σ k j ∈ F.level j (e j) := fun j =>
    ((F.isRadial j).mem_iff (e j) (F.diagLevel σ k j, 0) (by simp)).1
      (F.band_diagLevel_zero j ▸ he j)
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb' hmx hmy hmv using
    fun j => F.exists_diagDirections hσ hk (hΨ j) (hlevel j)
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ j, (h j ∘ w j) '' closedBall 0 1 ⊆ F.band j '' bandStrip := fun j =>
    image_subset_iff.2 fun z hz =>
      ⟨Ψ j z, (hΨ j).subset_strip ((hΨ j).bijOn.mapsTo hz), (hhw j z hz).symm⟩
  refine Δ.eventually_odd_immersedTriangle (by decide) (by decide) (by decide) hp hp' hfred hindex
    h₀ subset_union_left hoff huniq hJ hlim hfam hK hχ hwc hwO (fun j j' hjj => ?_)
    (fun z => (hu z).trans (congrArg _ (funext fun j => (hhw j z z.2).symm)))
    hpos₁ hpos₂ hpos₃ hbd e 1 1 (σa := fun s j => σa j s) (σb := fun s j => σb j s)
    (σc := fun s j => σc j s) (La := fun s j => La j s) (Lb := fun s j => Lb j s)
    (Lc := fun s j => Lc j s)
    (fun s hs j => (ha j s hs).1.trans (hhw j _ (hcirc s)).symm)
    (fun s hs j => (hc j s hs).1.trans (hhw j _ (hcirc s)).symm)
    (fun s hs j => (hb' j s hs).1.trans (hhw j _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs j => (ha j s hs).2) (fun s hs j => (hc j s hs).2) (fun s hs j => (hb' j s hs).2)
    hmx hmy hmv fun _ => rfl
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨r, hr, rfl⟩ := himg j hq
  obtain ⟨r', hr', he'⟩ := himg j' hq'
  exact hjj (F.band_disjoint j' j r' r (Isotopy.mem_bandStrip.1 hr') (Isotopy.mem_bandStrip.1 hr)
    he').symm

end FloerAnalysis.Surgery.WindingFrame
