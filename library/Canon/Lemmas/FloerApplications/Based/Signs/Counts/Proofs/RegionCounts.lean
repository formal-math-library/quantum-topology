/-
Lemmas only: one rigid triangle at the regions of given pairs of generators of a based
multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies

/-!
# One rigid triangle at given regions

In an admissible triple let given pairs of generators of the outer pairs bound small triangles
through `θ`, and let every multi-periodic domain that is non-negative off them and off the curves
be trivial.  Then for paths near
the complex structure every generic set holds a family with exactly one rigid triangle at each of
these pairs.  This is the count of translates, fingers and thin slides.

## Main results

* `FarFloer.Based.Signs.rigidTriangles_eq_of_rigid`: the rigid triangles at a pair.
* `FarFloer.Based.Signs.exists_nhds_forall_ncard_regions`: the count.
-/

open Set Filter Function Complex HeegaardFloer Manifold3
open scoped Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis FloerAnalysis.HS

namespace Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n}

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- **The rigid triangles at a pair** are those of index zero in the classes that vanish at test
points where a class does, if a multi-periodic domain non-negative there is trivial. -/
theorem rigidTriangles_eq_of_rigid {x : N.Generator i j} {θ : N.Generator j l}
    {v : N.Generator i l} {P : Set N.Surface} (hw : range N.w ⊆ P)
    (hoff : ∀ q ∈ P, q ∉ ⋃ c, circleSet (N.curve c))
    {ψ₀ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 θ.1 v.1}
    (hψ₀ : ∀ q ∈ P, IsTriangleMultiplicity q ψ₀ 0)
    (hzero : ∀ φ, N.IsMultiPeriodicDomain φ → (∀ q ∈ P, 0 ≤ φ q) → ∀ q ∈ P, φ q = 0)
    {Jab Jbc Jac : ℝ → ∀ y : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) y}
    {T : ℝ} {K : ℂ → ∀ y : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) y}
    (hfam : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) :
    rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
        x.1 θ.1 v.1 =
      {u | ∃ ψ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
          (torus (range ∘ N.curve l)) x.1 θ.1 v.1,
        (∀ q ∈ P, IsTriangleMultiplicity q ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ ↔
          μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ} := by
  have hni : ∀ q ∈ P, ∀ c, q ∉ circleSet (N.curve c) := fun q hq c h =>
    hoff q hq (mem_iUnion.2 ⟨c, h⟩)
  ext u
  constructor
  · rintro ⟨ψ, hψ, hμ, hu⟩
    obtain ⟨f, -, -, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
    obtain ⟨A, hAc, halt, hA⟩ := N.exists_triangleDomain_of_class hij hjl hil ψ
    obtain ⟨A₀, hA₀c, halt₀, hA₀⟩ := N.exists_triangleDomain_of_class hij hjl hil ψ₀
    have hA₀P : ∀ q ∈ P, A₀ q = 0 := fun q hq => ((hA₀ q (hoff q hq) 0).1 (hψ₀ q hq)).symm
    have hφ : N.IsMultiPeriodicDomain fun q => A q - A₀ q := by
      refine N.isMultiPeriodicDomain_of_alternating (hAc.sub hA₀c) (fun m => ?_)
        fun a b q κ δ X hab hd => ?_
      · rw [hA₀P _ (hw ⟨m, rfl⟩), sub_zero]
        exact ((hA _ (N.w_notMem_familySet m) 0).1 ((hψ m 0).2 rfl)).symm
      · linear_combination mul_left_cancel₀ two_ne_zero ((halt a b q κ δ X hab hd).trans
          (halt₀ a b q κ δ X hab hd).symm)
    refine ⟨ψ, fun q hq => (hA q (hoff q hq) 0).2 ?_, hμ, hu⟩
    have hz := hzero _ hφ (fun q hq => ?_) q hq
    · simpa [hA₀P q hq] using hz.symm
    · rw [hA₀P q hq, sub_zero, ← (hm q (hni q hq i) (hni q hq j) (hni q hq l) (A q)).1
        ((hA q (hoff q hq) _).2 rfl) |>.symm]
      exact hnn q ⟨⟨trivial, fun h => h.elim (hni q hq i) (hni q hq j)⟩, hni q hq l⟩
  · rintro ⟨ψ, hψ, hμ, hu⟩
    refine ⟨ψ, fun m r => ⟨fun h => ?_, fun h => h ▸ hψ _ (hw ⟨m, rfl⟩)⟩, hμ, hu⟩
    refine (existsUnique_isTriangleMultiplicity (fun c hc => hni _ (hw ⟨m, rfl⟩) i ?_)
      (fun c hc => hni _ (hw ⟨m, rfl⟩) j ?_) (fun c hc => hni _ (hw ⟨m, rfl⟩) l ?_) ψ).unique h
      (hψ _ (hw ⟨m, rfl⟩))
    all_goals exact mem_iUnion.2 ⟨c, hc⟩

/-- The points off given regions and off all curves. -/
def awayFrom (N : MultiDiagram n) (K : Fin N.d → Set N.Surface) : Set N.Surface :=
  (⋃ c, K c)ᶜ ∩ (⋃ c, circleSet (N.curve c))ᶜ

/-- **One rigid triangle at given regions**, for paths near the complex structure. -/
theorem exists_nhds_forall_ncard_regions (hadm : N.IsAdmissible) (θ : N.Generator j l)
    {R : SymmetricProductSpace N.Surface N.d → SymmetricProductSpace N.Surface N.d → Prop}
    (hregions : ∀ (x : N.Generator i j) (v : N.Generator i l), R x.1 v.1 →
      ∃ (τ : Equiv.Perm (Fin N.d)) (K E : Fin N.d → Set N.Surface)
        (Φ : Fin N.d → N.Surface → ℂ) (Ψ : Fin N.d → ℂ → N.Surface)
        (χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ),
        (∀ c, HS.IsTranslateRegion (circleSet (N.curve i)) (N.curve i c) (N.curve j (τ c))
          (N.curve l (τ c)) (K c) (E c) (Φ c) (Ψ c) (χ c)) ∧
        Pairwise (onFun Disjoint K) ∧
        (∀ c, circleSet (N.curve j) ∩ K c ⊆ range (N.curve j (τ c))) ∧
        (∀ c, circleSet (N.curve l) ∩ K c ⊆ range (N.curve l (τ c))) ∧
        x.1 = SymmetricProductSpace.mk (fun c => Ψ c (-I)) ∧
        θ.1 = SymmetricProductSpace.mk (fun c => Ψ c (-1)) ∧
        v.1 = SymmetricProductSpace.mk (fun c => Ψ c I) ∧
        (∀ m c, N.w m ∉ K c) ∧
        ∀ φ, N.IsMultiPeriodicDomain φ → (∀ q ∈ awayFrom N K, 0 ≤ φ q) →
          ∀ q ∈ awayFrom N K, φ q = 0) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ Pr, HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Pr →
          ∃ Kf, Pr Kf ∧ ∀ (x : N.Generator i j) (v : N.Generator i l), R x.1 v.1 →
            (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w Kf
              x.1 θ.1 v.1).ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath (p := 4)
    (by norm_num) (by norm_num) hij hjl hil 1
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine FloerAnalysis.exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    fun J hJ hlim K hK hKlim => ?_
  refine eventually_all.2 fun x => eventually_all.2 fun v => ?_
  by_cases hxv : R x.1 v.1
  swap
  · exact Eventually.of_forall fun _ h => absurd h hxv
  obtain ⟨τ, Kr, E, Φ, Ψ, χ, hR, hd, hoj, hol, hx, hθ, hv, hwK, hzero⟩ :=
    hregions x v hxv
  set P := awayFrom N Kr
  have hPK : ∀ q ∈ P, ∀ c, q ∉ Kr c := fun q hq c h => hq.1 (mem_iUnion.2 ⟨c, h⟩)
  have hPC : ∀ q ∈ P, q ∉ ⋃ c, circleSet (N.curve c) := fun q hq => hq.2
  have hoff : ∀ q ∈ P, q ∉ circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l) :=
    fun q hq h => hPC q hq (h.elim (fun h => h.elim (fun h => mem_iUnion.2 ⟨i, h⟩)
      fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨l, h⟩)
  have hw : range N.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun h => by obtain ⟨c, hc⟩ := mem_iUnion.1 h; exact hwK m c hc,
      fun h => by obtain ⟨c, hc⟩ := mem_iUnion.1 h; exact N.w_notMem m c hc⟩
  have hclosed : IsClosed (⋃ c, Kr c) := isClosed_iUnion_of_finite fun c =>
    ((hR c).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR c).region.inv_continuousOn).isClosed
  have hdense : (⋃ c, Kr c)ᶜ ⊆ closure P :=
    N.dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl
  obtain ⟨u, h, -, -, hψ₀, -⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) τ hR hd
      (fun c q hq hm => hm.imp (fun h => hoj c ⟨h, hq⟩) fun h => hol c ⟨h, hq⟩) hx hθ hv hdense
      hoff hPK
  filter_upwards [eventually_ncard_regionTriangle Δ hij hjl hil (p := 4) (by norm_num)
    (by norm_num) hadm τ hR hd hoj hol hx hθ hv hw hdense hoff hPK hJ hlim hK hKlim] with m hm _
  rwa [rigidTriangles_eq_of_rigid Δ hij hjl hil hw hPC hψ₀ hzero (hK m)]

end Signs

end FarFloer.Based

end
