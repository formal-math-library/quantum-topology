import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossExists
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossSlide
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegDisc
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Small loops round a marked point and the two sides of Figure 18

A linear function of string nets with marked points under which the small loops round a marked point
are their dimensions does not see on which side of the marked point a strand passes.

## Main results

* `BordismPresentation.StringNets.eq_of_isPullAcross`: the two sides of Figure 18 have the same
  value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {N : Type*} [AddCommGroup N] [Module k N]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Φ : Set F}

/-- **The two sides of Figure 18 have the same value** under a linear function of the string nets
for which the small loops round the marked point are their dimensions. -/
theorem eq_of_isPullAcross (Δ : CellDecomposition σ M base) {V : Φ → C} {f : Φ}
    (φ : MarkedSpace k σ P (markedArc Δ) V →ₗ[k] N) {y : Center C} (hy : V f = y.1) (hP : P.Finite)
    (hv : ∀ f : Φ, markedArc Δ f 0 ∈ P)
    (hφ : ∀ (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ), IsLegSquare Δ f h time place τ q →
      ∀ (A : C) (G : MarkedGraph σ P (markedArc Δ) V), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ L : MarkedGraph σ P (markedArc Δ) V,
          IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData →
            φ (markedMk k L) = PivotalCategoryB.scalarDim k A • φ (markedMk k G))
    {G G' : MarkedGraph σ P (markedArc Δ) V}
    (h : IsPullAcross σ P y (markedArc Δ f 0) G.1.toGraphData G'.1.toGraphData) :
    φ (markedMk k G) = φ (markedMk k G') := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hloc := isLocalIn_markedClass (k := k) (σ := σ) (V := V) hP hv
  obtain ⟨g, hg, hgp, hup, hsum⟩ := hloc.exists_sum_crossLoop_eq hy h
  obtain ⟨a, ha, hsq⟩ := exists_isLegSquare_box Δ f hg (hgp.trans (markedArc_zero Δ f))
    hup.frequently (a₁ := 1 / 4) (a₂ := 1 / 2) (b₁ := 7 / 16) (b₂ := 9 / 16) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ρ, ⟨time, place, q, H⟩, hρ⟩ := (hsq.and (Ioo_mem_nhdsGT one_pos)).exists
  set h₀ := shrunkDisc (g ∘ boxMap (1 / 2 - a) (1 / 2 + a) (7 / 16) (9 / 16)) ρ
  obtain ⟨m, hm⟩ := H.leg_time
  have hex := fun (A : C) (G : MarkedGraph σ P (markedArc Δ) V) =>
    exists_isCrossLoop hP H.disc (H.centre.trans (markedArc_zero Δ f).symm) H.leg_place.1 hm
      (fun s hs => H.leg s ⟨hs.1, by linarith [hs.2]⟩) hy A G
  have hev := fun G : MarkedGraph σ P (markedArc Δ) V => eventually_all.2 fun i : SimpleClass C =>
    (hφ h₀ time place _ q H i.out G).and (hex i.out G)
  obtain ⟨r, ⟨h₁, h₂⟩, hr⟩ := (((hev G).and (hev G')).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  choose h₁ L hL using h₁
  choose h₂ L' hL' using h₂
  have hbox : shrunkDisc h₀ r = g ∘ boxMap (1 / 2 - a * (ρ * r)) (1 / 2 + a * (ρ * r))
      (1 / 2 - ρ * r / 16) (1 / 2 + ρ * r / 16) := by
    funext z
    refine congrArg g ?_
    simp only [AffineMap.homothety_apply, boxMap_apply, vsub_eq_sub, vadd_eq_add]
    apply Complex.ext
    · simp
      ring
    · simp
      ring
  have hρr := mul_pos hρ.1 hr.1
  have hρr' : ρ * r < 1 / 8 := by nlinarith [hρ.1, hρ.2, hr.1, hr.2]
  have key := congrArg φ (hsum hbox (by linarith) (by nlinarith [ha.1]) (by nlinarith [ha.2]) L L'
    hL hL')
  simp only [map_sum, map_smul, markedClass_of_isMarkedGraph, h₁ _ _ (hL _), h₂ _ _ (hL' _),
    smul_smul, ← sq, ← Finset.sum_smul] at key
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  exact smul_right_injective N hD key

end BordismPresentation.StringNets
