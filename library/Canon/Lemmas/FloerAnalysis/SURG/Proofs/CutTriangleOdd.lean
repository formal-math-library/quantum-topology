/-
The count of the triangles cut off by a falling curve.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CutTriangleDirections
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity

/-!
# The count at a cut triangle

At the complex structure the product of the cut triangles is the only triangle in the classes that
vanish at the test points.  It is regular and of index zero, as its factors lie in immersed charts
of the bands where their sides turn as straight ones do, the discs at its vertices are seen at the
test points, and, when no domain lies outside the triangles, the classes that vanish at the test
points all have its multiplicities, so they are bounded without any admissibility.  So along
families that tend to the complex structure there is eventually one triangle of index zero in these
classes, which is then the only triangle free of basepoints with these vertices.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.eventually_ncard_eq_one`: the count.
* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.rigidTriangles_eq`: they are all of them.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open scoped Manifold ContDiff Real ENNReal

namespace FloerAnalysis.Surgery.WindingFrame

variable {N : ℕ} {M : MultiDiagram N} {F : WindingFrame M.Surface M.d} {σ : Fin M.d → Circle}
  {C : ℝ → ℝ} {L θ : ℝ} {i j l : Fin N} (hP : F.IsCutPosition (M.curve j) σ C L θ)
  (hi : M.curve i = F.lower) (hl : M.curve l = F.core)
  (hw : ∀ k m, M.w k ∉ F.band m '' F.cutRegion σ C L θ m)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hrig : F.IsRigidOutside σ C L θ i j l)
  {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
  (hx : x.1 = SymmetricProductSpace.mk fun m =>
    F.band m (F.cutLevel σ L m, F.cutHeight σ L θ m))
  (hy : y.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutVertex C m, 0))
  (hv : v.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutLevel σ L m, 0))

include hP hi hl hw hij hjl hil hrig hx hy hv in
/-- **The bound at the test points**: the classes that vanish there have the multiplicities of the
product. -/
theorem IsCutPosition.exists_bound (Δ : MultiAnalyticData M) :
    ∃ B : ℕ, ∀ ψ : M.TriClass x y v,
      (∀ p ∈ F.cutTestPoints σ C L θ, IsTriangleMultiplicity p ψ 0) →
      (∀ p ∈ Δ.marked, ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n) →
      ∀ p ∈ Δ.marked, ∀ n, IsTriangleMultiplicity p ψ n → n ≤ (B : ℤ) := by
  classical
  obtain ⟨ψ₀, -, -, -, -, -, -, hO⟩ := hP.exists_class hi hl hx hy hv
  obtain ⟨f, -, hf⟩ := Plus.exists_triangleDomain (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) ψ₀
  have hfin := Δ.marked_finite_and_off.1
  refine ⟨hfin.toFinset.sum fun p => (f p).natAbs, fun ψ hψ _ p hp n hn => ?_⟩
  have hpoff := Δ.marked_finite_and_off.2 p hp
  have hψw : IsWFreeTriangle M.w ψ := M.isWFreeTriangle_of_zero fun m => hψ _ (Or.inl ⟨m, rfl⟩)
  have hn₀ := (hrig.iff_of_nonneg hw hij hjl hil hO hψw (fun q hq hqc n' hn' => by
    have h0 := hψ q (Or.inr ⟨hq, hqc⟩)
    rw [(existsUnique_isTriangleMultiplicity (M.notMem_circle hqc i) (M.notMem_circle hqc j)
      (M.notMem_circle hqc l) ψ).unique hn' h0]) hpoff n).1 hn
  rw [(hf p (fun h => hpoff (mem_iUnion.2 ⟨i, h⟩)) (fun h => hpoff (mem_iUnion.2 ⟨j, h⟩))
    (fun h => hpoff (mem_iUnion.2 ⟨l, h⟩)) n).1 hn₀]
  exact Int.le_natAbs.trans (Int.ofNat_le.2
    (Finset.single_le_sum (f := fun p => (f p).natAbs) (fun _ _ => Nat.zero_le _)
      (hfin.mem_toFinset.2 hp)))

include hP hi hl hw hij hjl hil hrig hx hy hv in
/-- **One triangle.**  Along families that tend to the complex structure there is eventually one
triangle of index zero at the three vertices in the classes that vanish at the test points. -/
theorem IsCutPosition.eventually_ncard_eq_one (Δ : MultiAnalyticData M) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n))
    (hK : Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d))) :
    ∀ᶠ n in atTop, (trianglesVanishingAt M i j l (K n) x.1 y.1 v.1
      (F.cutTestPoints σ C L θ)).ncard = 1 := by
  set D₀ := F.cutTestPoints σ C L θ
  have hbd := hP.exists_bound hi hl hw hij hjl hil hrig hx hy hv Δ
  obtain ⟨u₀, huniq⟩ := hP.exists_singleton hi hl hw hx hy hv
  obtain ⟨ψ, hψ, hu₀⟩ := huniq.symm.subset rfl
  obtain ⟨h₀, -, hsm, hhol⟩ := id hu₀
  choose Ψ hΨ using hP.exists_piece
  have hoff : ∀ q ∈ D₀, ∀ m, q ∉ range (M.curve i m) ∧ q ∉ range (M.curve j m) ∧
      q ∉ range (M.curve l m) := fun q hq m =>
    ⟨fun h => M.notMem_circle (cutTestPoints_subset hw hq).1 i m h,
      fun h => M.notMem_circle (cutTestPoints_subset hw hq).1 j m h,
      fun h => M.notMem_circle (cutTestPoints_subset hw hq).1 l m h⟩
  have hu := hP.eq_product_of_zero hi hl hw hx hy hv hΨ hψ hu₀
  obtain ⟨e, he⟩ := id hP.tuple
  have hlevel : ∀ m, F.cutLevel σ L m ∈ F.level m (e m) := fun m =>
    ((F.isRadial m).mem_iff (e m) (F.cutLevel σ L m, 0) (by simp)).1
      (hP.band_level_zero m ▸ he m)
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb' hmx hmy hmv using
    fun m => hP.exists_directions (M.isCurveFamily_curve j) (hΨ m) (hlevel m)
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ m, (h m ∘ w m) '' closedBall 0 1 ⊆ F.band m '' bandStrip := fun m =>
    image_subset_iff.2 fun z hz =>
      ⟨Ψ m z, (hΨ m).subset_strip ((hΨ m).bijOn.mapsTo hz), (hhw m z hz).symm⟩
  refine FarFloer.Signs.eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred hindex
    h₀ subset_union_left hoff huniq hJ hlim hfam hK hχ hwc hwO (fun m m' hmm => ?_)
    (fun z => (hu z).trans (congrArg _ (funext fun m => (hhw m z z.2).symm)))
    (hP.hasPositiveDiscsAt_start hi hw hx) (hP.hasPositiveDiscsAt_top hl hw hy)
    (hP.hasPositiveDiscsAt_core hi hl hw hv) hbd e 1 1
    (σa := fun s m => σa m s) (σb := fun s m => σb m s)
    (σc := fun s m => σc m s) (La := fun s m => La m s) (Lb := fun s m => Lb m s)
    (Lc := fun s m => Lc m s)
    (fun s hs m => (congrFun (congrFun hi _) _).trans ((ha m s hs).1.trans
      (hhw m _ (hcirc s)).symm))
    (fun s hs m => (congrFun (congrFun hl _) _).trans ((hc m s hs).1.trans
      (hhw m _ (hcirc s)).symm))
    (fun s hs m => (hb' m s hs).1.trans (hhw m _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs m => by rw [hi]; exact (ha m s hs).2) (fun s hs m => by rw [hl]; exact (hc m s hs).2)
    (fun s hs m => (hb' m s hs).2)
    hmx hmy hmv fun _ => rfl
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨r, hr, rfl⟩ := himg m hq
  obtain ⟨r', hr', he'⟩ := himg m' hq'
  exact hmm (F.band_disjoint m' m r' r (Isotopy.mem_bandStrip.1 hr') (Isotopy.mem_bandStrip.1 hr)
    he').symm

include hP hi hl hw hij hjl hil hrig hx hy hv in
/-- **All the rigid triangles at the vertices** are those of index zero in the classes that vanish
at the test points. -/
theorem IsCutPosition.rigidTriangles_eq (Δ : MultiAnalyticData M)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    {T : ℝ} {K : M.FamilyOn}
    (hfam : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) :
    rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
        x.1 y.1 v.1 =
      trianglesVanishingAt M i j l K x.1 y.1 v.1 (F.cutTestPoints σ C L θ) := by
  obtain ⟨ψ₀, -, -, -, -, -, -, hO⟩ := hP.exists_class hi hl hx hy hv
  ext u
  constructor
  · rintro ⟨ψ, hψ, hμ, hu⟩
    refine ⟨ψ, fun q hq => ?_, hμ, hu⟩
    obtain ⟨hqc, hqO⟩ := cutTestPoints_subset hw hq
    exact (hrig.multiplicity_eq hw hij hjl hil Δ hfam hO hψ hu hqc 0).2 (hO q hqO hqc)
  · rintro ⟨ψ, hψ, hμ, hu⟩
    exact ⟨ψ, M.isWFreeTriangle_of_zero fun m => hψ _ (Or.inl ⟨m, rfl⟩), hμ, hu⟩

end FloerAnalysis.Surgery.WindingFrame

end
