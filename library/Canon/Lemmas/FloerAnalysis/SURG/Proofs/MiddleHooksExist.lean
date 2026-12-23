/-
Paths near the complex structure at which the middle classes of a winding diagram are hooks.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Deformation
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MiddleRanks
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurgeryAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingCycle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagOdd
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingHooks
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingPeriodic

/-!
# The middle classes are hooks near the complex structure

Let paths generic for a winding triple have generic families with even ends for either basepoint,
and let the linearised triangle operator at the complex structure be Fredholm with the index of
its class.  Then, given any property generic for the winding
diagram, every regular path of the knot's diagram near the complex structure has beside it a path
with that property at which every middle class is the hook of the knot complex at its label.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_middle_hooks`: the hooks.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Module HeegaardFloer Manifold3 KnotFloer

open Metric (sphere)

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

/-- The triangles beside every generator are odd in number for families near the constant one. -/
private theorem eventually_hasOddDiagTriangles {a b : ℕ} {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
    (Δ : MultiAnalyticData (F.tripleAt a b hr hr0))
    (hodd : ∀ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ →
      k ≤ a + b → ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        HasOddCountAt Δ 0 1 2 x.1 y.1 v.1 (F.diagTestPoints a b σ k hr hr0))
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.tripleAt a b hr hr0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath
        (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))))
    (K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.tripleAt a b hr hr0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))
    (hK : ∀ n, IsTriangleFamily (range ∘ (F.tripleAt a b hr hr0).curve 0)
      (range ∘ (F.tripleAt a b hr hr0).curve 1) (range ∘ (F.tripleAt a b hr hr0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n))
    (hKlim : Tendsto K atTop (𝓝 fun _ => complexStructure
      (SymmetricProductSpace (F.tripleAt a b hr hr0).Surface (F.tripleAt a b hr hr0).d))) :
    ∀ᶠ n in atTop, F.HasOddDiagTriangles a b hr hr0 (K n) := by
  have : Finite {σ : Fin d → Circle // IsCrossingTuple (range ∘ F.lower) F.core σ} :=
    ((Set.Finite.pi F.finite_core_lower).subset
      fun σ (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) j _ =>
        ⟨hσ.choose j, hσ.choose_spec j⟩).to_subtype
  have := ((F.tripleAt a b hr hr0).pair 0 1 (by decide)).finite_generator
  have := ((F.tripleAt a b hr hr0).pair 1 2 (by decide)).finite_generator
  have := ((F.tripleAt a b hr hr0).pair 0 2 (by decide)).finite_generator
  have h : ∀ᶠ n in atTop, ∀ (s : {σ : Fin d → Circle // IsCrossingTuple (range ∘ F.lower) F.core σ})
      (k : Fin (a + b + 1)) (x : ((F.tripleAt a b hr hr0).pair 0 1 (by decide)).Generator)
      (y : ((F.tripleAt a b hr hr0).pair 1 2 (by decide)).Generator)
      (v : ((F.tripleAt a b hr hr0).pair 0 2 (by decide)).Generator),
      ((r = -(1 / 4) ∧ a ≤ (k : ℕ)) ∨ (r = 1 / 4 ∧ (k : ℕ) ≤ a)) →
      x.1 = SymmetricProductSpace.mk (fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ s.1 k j)) →
      y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (s.1 j)) →
      Odd (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 (K n) x.1 y.1 v.1
        (F.diagTestPoints a b s.1 k hr hr0)).ncard := by
    refine eventually_all.2 fun s => eventually_all.2 fun k => eventually_all.2 fun x =>
      eventually_all.2 fun y => eventually_all.2 fun v => ?_
    simp only [eventually_imp_distrib_left]
    exact fun hb hx hy hv => hodd s.1 k s.2 (Nat.lt_succ_iff.1 k.2) hb x y v hx hy hv J hJ hlim
      K hK hKlim
  exact h.mono fun n hn σ k hσ hk hb x y v hx hy hv =>
    hn ⟨σ, hσ⟩ ⟨k, Nat.lt_succ_iff.2 hk⟩ x y v hb hx hy hv

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The middle classes are hooks near the complex structure**, given even ends of generic
families and the Fredholm property at the complex structure. -/
theorem exists_middle_hooks
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hz : T.IsZeroFramed)
    (hY : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
        (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hbreak : ∀ (a b : ℕ) (Δ : MultiAnalyticData (F.tripleW a b)), F.zPoint ∈ Δ.marked →
      ∃ P : Fin 3 → Fin 3 → (F.tripleW a b).PathOn → Prop,
        (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (P i j)) ∧
        ∀ J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn, (∀ i j, i < j → P i j (J i j)) →
          HoldsForGenericTriangleFamily (range ∘ (F.tripleW a b).curve 0)
            (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) Δ.marked
            Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) fun L =>
              MultiAnalyticData.HasEvenBreakings (D := F.tripleW a b) J 0 1 2 L ∧
                MultiAnalyticData.HasEvenBreakings (D := F.tripleZ a b) J 0 1 2 L)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (a b : ℕ) {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
      (Δ : MultiAnalyticData (F.tripleAt a b hr hr0)),
      HasTriangleFredholm (range ∘ (F.tripleAt a b hr hr0).curve 0)
          (range ∘ (F.tripleAt a b hr hr0).curve 1) (range ∘ (F.tripleAt a b hr hr0).curve 2)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ (F.tripleAt a b hr hr0).curve 0)
          (range ∘ (F.tripleAt a b hr hr0).curve 1) (range ∘ (F.tripleAt a b hr hr0).curve 2)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (C₀ B₀ : ℤ)
    (hE : ∀ a b : ℕ, B₀ < a → B₀ ≤ b → ∀ Hw : Fin d → ℝ → ℝ, F.IsWindingLifts a b M Hw →
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      ∀ t : ℤ, B₀ - t < a → B₀ + t ≤ b →
        ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
            {x // lab x ∈ ({((C₀ - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
          ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
            v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
            t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
            (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
              (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) :
    ∃ B : ℤ, B₀ ≤ B ∧ ∀ a b : ℕ, B < a → B ≤ b → ∀ Hw : Fin d → ℝ → ℝ,
      F.IsWindingLifts a b M Hw →
      (F.windingDiagram a b).IsAdmissible ∧
      ∃ (A₁ : AnalyticData (F.windingDiagram a b))
        (A₂ : AnalyticData ((F.tripleW a b).pair 0 2 (by decide))),
        ∀ P₁, A₁.HoldsForGenericPath P₁ → ∃ P₂, A₂.HoldsForGenericPath P₂ ∧
          ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
            O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
            ∀ J₂ ∈ O, A₂.IsPath J₂ → P₂ J₂ → ∃ J₁, P₁ J₁ ∧
              let lab := fun x : (F.windingDiagram a b).Generator =>
                surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
              ∀ (C : KnotFloer.KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
                (κ : ℤ),
                C.differential = minusDifferential (range ∘ F.lower) (range ∘ F.core)
                  (fun _ : Fin 1 => F.wPoint) J₂ →
                (∀ v, C.alexander v = F.coreGrading Hb v.1 + κ) →
                ∀ t : ℤ, B - t < a → B + t ≤ b →
                  finrank (ZMod 2) (differentialHomology (levelComponent lab lab
                    {((C₀ - a - t : ℤ) : ZMod (a + b + 1))}
                    ((F.windingDiagram a b).hatDifferential J₁))) =
                    finrank (ZMod 2) (hatSurgeryHomology C (t + κ)) := by
  obtain ⟨Q, K', circ, lo, hi, ch, q, hfar, hwQ, hzQ, hband⟩ := hfd
  have hHK : Disjoint F.halfBands K' := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hband j p (abs_le.2 hp.2) hxK
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine ⟨B₀, le_rfl, fun a b ha hb Hw hHw => ?_⟩
  obtain ⟨N, _, _, _, _, o, hN, hDW, hDZ⟩ := hY a b
  have hn : ((a + b + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hadmW : (F.windingDiagram a b).IsAdmissible :=
    isAdmissible_of_isOrientedDehnSurgery hz hn hN hDW rfl
  have hadmZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible :=
    isAdmissible_of_isOrientedDehnSurgery hz hn hN hDZ rfl
  refine ⟨hadmW, ?_⟩
  have hodd : ∀ {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
      (Δ : MultiAnalyticData (F.tripleAt a b hr hr0)) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        HasOddCountAt Δ 0 1 2 x.1 y.1 v.1 (F.diagTestPoints a b σ k hr hr0) :=
    fun hr hr0 Δ _ _ hσ hk hb _ _ _ hx hy hv => F.hasOddCountAt_diag hσ hk hW hb hadmZ Δ hp hp'
      (hfred a b hr hr0 Δ).1 (hfred a b hr hr0 Δ).2 hx hy hv
  obtain ⟨Δ, hmem⟩ := F.exists_data_mem_marked a b
  obtain ⟨P, hP, hbr⟩ := hbreak a b Δ hmem
  let A₁ := Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)
  let A₂ := Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  let A₁₂ := Δ.pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)
  let AZ := (F.zData Δ hmem).pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)
  -- one family for both basepoints and all generators
  obtain ⟨_, hd⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, hfamily⟩ := exists_nhds_forall_generic (hd 0 1).1 (hd 1 2).1
    (Q := fun L => F.HasOddDiagTriangles a b (r := -(1 / 4)) (by norm_num) (by norm_num) L ∧
      F.HasOddDiagTriangles a b (r := 1 / 4) (by norm_num) (by norm_num) L)
    fun J hJ hlim L hL hLlim =>
      (eventually_hasOddDiagTriangles _ _ Δ (hodd _ _ Δ) J hJ hlim L hL hLlim).and
        (eventually_hasOddDiagTriangles _ _ (F.zData Δ hmem) (hodd _ _ (F.zData Δ hmem))
          J hJ hlim L hL hLlim)
  refine ⟨A₁, A₂, fun P₁ hP₁ => ⟨fun J => P 0 2 J ∧
    ((F.tripleW a b).pair 0 2 (by decide)).IsMinusRegular 3 J, ?_, O, hO,
    fun J₂ hJ₂O hJ₂ hJ₂P => ?_⟩⟩
  · obtain ⟨G, hG, hGd, h⟩ := A₂.holdsForGenericPath_forall (ι := Bool)
      (P := fun i => cond i (P 0 2) fun J => A₂.IsPath J ∧
        ((F.tripleW a b).pair 0 2 (by decide)).IsMinusRegular 3 J)
      (Bool.forall_bool.2 ⟨PointedDiagram.holdsForGenericPath_isMinusRegular _ rfl A₂,
        hP 0 2 (by decide)⟩)
    exact ⟨G, hG, hGd, fun J hJ => ⟨h J hJ true, (h J hJ false).2⟩⟩
  obtain ⟨J₁, hJ₁O, hJ₁, hJ₁P⟩ := A₁.exists_generic_near_complexStructure
    (A₁.holdsForGenericPath_forall (ι := Fin 3)
      (P := ![P₁, P 0 1, fun J => (F.windingDiagram a b).IsHatRegular 3 J]) (by
        intro i
        fin_cases i
        exacts [hP₁, hP 0 1 (by decide),
          A₁.holdsForGenericPath_isHatRegular (by norm_num) (by norm_num)])) hO
  have hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CodeCells.CountsPolygons D J := fun D A hD => by
    obtain ⟨G, h1, h2, hG⟩ := counts_in_nice_diagrams_polygonDomain D A hD
    exact ⟨G, h1, h2, fun J hJ x y φ hw hi =>
      ⟨fun f hf hp => ((hG J hJ x y φ hw hi).1 f hf hp).2, (hG J hJ x y φ hw hi).2⟩⟩
  obtain ⟨J₁₂, hJ₁₂O, hJ₁₂, hJ₁₂P⟩ := A₁₂.exists_generic_near_complexStructure
    (A₁₂.holdsForGenericPath_forall (ι := Fin 4)
      (P := ![P 1 2, fun J => ((F.tripleW a b).pair 1 2 (by decide)).IsHatRegular 3 J,
        fun J => CodeCells.CountsPolygons
          (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)) J,
        fun J => CodeCells.CountsPolygons
          (F.thetaDiagram a b (t := 1 / 4) (by norm_num) (by norm_num)) J]) (by
        intro i
        fin_cases i
        exacts [hP 1 2 (by decide),
          A₁₂.holdsForGenericPath_isHatRegular (by norm_num) (by norm_num),
          hcounts _ A₁₂ (F.isNiceDiagram_winding_core a b _ _),
          hcounts _ AZ (F.isNiceDiagram_winding_core a b _ _)])) hO
  let J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn :=
    fun i j => if i = 0 then (if j = 1 then J₁ else J₂) else J₁₂
  have hgenF := hbr J (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    exacts [hJ₁P 1, hJ₂P.1, hJ₁₂P 0])
  obtain ⟨L, ⟨⟨hbW, hbZ⟩, T', hfam⟩, hoW, hoZ⟩ := hfamily J₁ hJ₁O J₁₂ hJ₁₂O J₂ hJ₂O hJ₁ hJ₁₂ hJ₂
    (fun L => (MultiAnalyticData.HasEvenBreakings (D := F.tripleW a b) J 0 1 2 L ∧
      MultiAnalyticData.HasEvenBreakings (D := F.tripleZ a b) J 0 1 2 L) ∧
      ∃ T, IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₁₂ J₂ T L)
    fun T₀ hT₀ => by
      obtain ⟨hex, G, hG, hGd, h⟩ := hgenF T₀ hT₀
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨h L hL, T₀, L.2⟩⟩
  refine ⟨J₁, hJ₁P 0, fun C κ hC hA t h1 h2 => ?_⟩
  obtain ⟨E, hEv⟩ := hE a b ha hb Hw hHw t h1 h2
  have hv := isValid_knotDiagram hK a b
  obtain ⟨M₀, A₀, hMA⟩ := hv.exists_isRelativeGrading
  have hknot := finite_knot_discs Δ (p := 3) (by norm_num) (by norm_num) hJ₂ hJ₂P.2
    (M := M₀) (fun x y φ μ n hμ hn => hMA.sub_two_mul_eq x y φ μ n hμ hn)
    (fun f hf q hq => hv.periodic_null f hf q hq)
  have hcyc := F.theta_cycle a b (hJ₁₂P 2) (hJ₁₂P 3)
  have hcnt := hasSelectedCounts_of_ends Δ (J := J) (K := L) hfam hadmZ hJ₁ hJ₁₂ hJ₂ t hmem hW
    hknot
    (fun x y φ hw hμ => A₁.finite_unparametrizedModuli_of_isHatRegular (by norm_num) (by norm_num)
      hJ₁ (hJ₁P 2) hw hμ)
    (fun x y φ hw hμ => A₁₂.finite_unparametrizedModuli_of_isHatRegular (by norm_num)
      (by norm_num) hJ₁₂ (hJ₁₂P 1) hw hμ)
    hbW hbZ hcyc
  exact finrank_middle_class_eq_hook Δ hmem (J := J) hfam hW hcnt
    (fun f hf => F.eq_zero_of_isPeriodicDomain hz hn hN hDZ hf) hoW hoZ hfar hHK hwQ hzQ
    (F.isAdmissibleDiagram_far (hK a b))
    (fun x y hxy => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := F.windingDiagram a b) (fun x y φ _ => hHw.surgeryLabel_eq φ) hxy) E hEv C hC hA

end FloerAnalysis.Surgery.WindingFrame

end
