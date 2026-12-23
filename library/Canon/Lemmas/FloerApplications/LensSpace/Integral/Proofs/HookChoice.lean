/-
Lemmas only: one choice of paths and family for a winding triple with either basepoint.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.WindingDiagOne
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingBreakings

/-!
# Paths and a family beside a path of the knot's diagram

Beside a good path of the knot's diagram near the complex structure there are good paths of the
other two pairs of a winding triple with any generic properties and one regular family over the
triangle, for both basepoints at once, at which every generator has exactly one triangle beside it.

## Main results

* `FarFloer.LensSpace.exists_hook_choice`: the paths and the family.
-/

noncomputable section

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs
open scoped Manifold ContDiff Topology Real ENNReal

namespace FarFloer.LensSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}

/-- **One choice for both basepoints.**  For properties generic for the surgered pair and for the
pair of the winding family and the cores and a neighbourhood of the complex structure for the path
of the latter, every good path of the knot's diagram near the complex
structure has beside it good paths with these properties and a regular family, for either
basepoint, at which the classes that vanish at the test points beside a generator have one
triangle. -/
theorem exists_hook_choice [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hadmW : ((F.tripleW a b).pair 0 1 (by decide)).IsAdmissible)
    (hadmZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    {P₁ P₁₂ : (F.tripleW a b).PathOn → Prop}
    (hP₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (hP₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂)
    {O₁₂ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO₁₂ : O₁₂ ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d))) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∀ J₂ ∈ O, Δ.IsGoodPath 4 0 2 (by decide) J₂ →
        (F.zData Δ hz).IsGoodPath 4 0 2 (by decide) J₂ →
        ∃ J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn, J 0 2 = J₂ ∧ P₁ (J 0 1) ∧ P₁₂ (J 1 2) ∧
          J 1 2 ∈ O₁₂ ∧
          (∀ i j (h : i < j), Δ.IsGoodPath 4 i j h.ne (J i j) ∧
            (F.zData Δ hz).IsGoodPath 4 i j h.ne (J i j)) ∧
          ∃ L, Δ.IsRegularFamily 4 J 0 1 2 L ∧ (F.zData Δ hz).IsRegularFamily 4 J 0 1 2 L ∧
            ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
              IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
              ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
              ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1)
                (y : (F.tripleAt a b hr hr0).Generator 1 2)
                (v : (F.tripleAt a b hr hr0).Generator 0 2),
                x.1 = SymmetricProductSpace.mk (fun j => F.winding a b j
                  (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
                y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
                (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 L x.1 y.1 v.1
                  (F.diagTestPoints a b σ k hr hr0)).ncard = 1 := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨_, hd⟩ := Δ.exists_isNearlySymmetric
  -- one triangle beside each generator for families near the constant one
  have hcount := fun {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
      (Δ' : MultiAnalyticData (F.tripleAt a b hr hr0)) =>
    eventually_forall_ncard_diag F hW hadmZ Δ' hp hp'
      (Δ'.hasTriangleFredholm h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
      (Δ'.hasTriangleFredholmIndex h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
  obtain ⟨O, hO, hfamily⟩ := exists_nhds_forall_generic (hd 0 1).1 (hd 1 2).1
    (Q := fun L => ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j => F.winding a b j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 L x.1 y.1 v.1
          (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
    fun J hJ hlim L hL hLlim => by
      filter_upwards [hcount (r := -(1 / 4)) (by norm_num) (by norm_num) Δ J hJ hlim L hL hLlim,
        hcount (r := 1 / 4) (by norm_num) (by norm_num) (F.zData Δ hz) J hJ hlim L hL hLlim]
        with n hw hz' r hr hr0 σ k hσ hk hb x y v hx hy hv
      rcases hb with ⟨rfl, hka⟩ | ⟨rfl, hka⟩
      · exact hw σ k hσ hk (Or.inl ⟨rfl, hka⟩) x y v hx hy hv
      · exact hz' σ k hσ hk (Or.inr ⟨rfl, hka⟩) x y v hx hy hv
  refine ⟨O, hO, fun J₂ hJ₂O hgW hgZ => ?_⟩
  -- the two other paths
  have hchoose : ∀ (i j : Fin 3) (h : i ≠ j), ((F.tripleW a b).pair i j h).IsAdmissible →
      ((F.tripleZ a b).pair i j h).IsAdmissible → ∀ {P : (F.tripleW a b).PathOn → Prop},
      (Δ.pairData i j h).HoldsForGenericPath P →
      ∃ Q : (F.tripleW a b).PathOn, Q ∈ O ∩ O₁₂ ∧ (Δ.pairData i j h).IsPath Q ∧ P Q ∧
        Δ.IsGoodPath 4 i j h Q ∧ (F.zData Δ hz).IsGoodPath 4 i j h Q := by
    intro i j h hw hz' P hP
    obtain ⟨Q, hQO, hQ, hQP⟩ := (Δ.pairData i j h).exists_generic_near_complexStructure
      ((Δ.pairData i j h).holdsForGenericPath_forall (ι := Fin 3)
        (P := ![P, Δ.IsGoodPath 4 i j h, (F.zData Δ hz).IsGoodPath 4 i j h]) (by
          intro c
          fin_cases c
          exacts [hP, Δ.holdsForGenericPath_isGoodPath hp hp' h hw,
            (F.zData Δ hz).holdsForGenericPath_isGoodPath hp hp' h hz'])) (inter_mem hO hO₁₂)
    exact ⟨Q, hQO, hQ, hQP 0, hQP 1, hQP 2⟩
  obtain ⟨J₁, hJ₁O, hJ₁, hJ₁P, g₁W, g₁Z⟩ := hchoose 0 1 h01 hadmW hadmZ hP₁
  obtain ⟨J₁₂, hJ₁₂O, hJ₁₂, hJ₁₂P, g₁₂W, g₁₂Z⟩ := hchoose 1 2 h12
    (F.isAdmissible_thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num))
    (F.isAdmissible_thetaDiagram a b (t := 1 / 4) (by norm_num) (by norm_num)) hP₁₂
  let J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn :=
    fun i j => if i = 0 then (if j = 1 then J₁ else J₂) else J₁₂
  obtain ⟨L, ⟨hregW, hregZ⟩, hone⟩ := hfamily J₁ hJ₁O.1 J₁₂ hJ₁₂O.1 J₂ hJ₂O hJ₁ hJ₁₂ hgW.path
    (fun L => Δ.IsRegularFamily 4 J 0 1 2 L ∧ (F.zData Δ hz).IsRegularFamily 4 J 0 1 2 L)
    fun T hT => by
      obtain ⟨hex, G, hG, hGd, h⟩ := holdsForGenericTriangleFamily_isRegularFamily Δ h01 h12 h02
        (J := J) hJ₁ hJ₁₂ hgW.path T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨h L hL, h L hL⟩⟩
  refine ⟨J, rfl, hJ₁P, hJ₁₂P, hJ₁₂O.2, fun i j h => ?_, L, hregW, hregZ, hone⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
  exacts [⟨g₁W, g₁Z⟩, ⟨hgW, hgZ⟩, ⟨g₁₂W, g₁₂Z⟩]

end FarFloer.LensSpace

end
