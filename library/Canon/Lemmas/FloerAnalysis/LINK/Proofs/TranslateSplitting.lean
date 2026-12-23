/-
The diagonal of the square splits along a small translate of the upper circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleModel
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandMeets
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SquareFactsPath
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TranslateGrading
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs
import Canon.Lemmas.FloerAnalysis.LINK.TranslateModel
import Canon.Lemmas.FloerAnalysis.LINK.TriangleEntries

/-!
# The splitting along a small translate

An admissible diagram with a Maslov rule has a band quadruple about its upper circles with an
odd number of small triangles from every generator to its translate.  At good paths near the
complex structure the three pairs obey the facts about squares, so the diagonal of the square
splits along the translate at any points off the three families that include the basepoints.

## Main results

* `FloerAnalysis.Link.exists_path_splitsAlong`: the splitting.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- Data for a quadruple serve when its last two families are interchanged. -/
abbrev MultiAnalyticData.swapLast {N : MultiDiagram 4} (Δ : MultiAnalyticData N) :
    MultiAnalyticData N.swapLast where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric :=
    let ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
    ⟨J, fun _ _ => hJ _ _⟩
  meetsEveryRegion := by
    rw [show (⋃ i, ⋃ c, range (N.swapLast.curve i c)) = ⋃ i, ⋃ c, range (N.curve i c) from
      (Equiv.swap (2 : Fin 4) 3).surjective.iUnion_comp fun i => ⋃ c, range (N.curve i c)]
    exact Δ.meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure _ := Δ.disjoint_closure _

namespace Link

variable {D : PointedDiagram}

/-- A triple of families of a quadruple has a marked point in every region. -/
theorem exists_marked_mem_triple {N : MultiDiagram 4} (Δ : MultiAnalyticData N) {i j l : Fin 4}
    {p : N.Surface}
    (hp : p ∈ (circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l))ᶜ) :
    ∃ q ∈ Δ.marked, q ∈ connectedComponentIn
      (circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l))ᶜ p := by
  have : LocallyConnectedSpace N.Surface := ChartedSpace.locallyConnectedSpace ℂ N.Surface
  have hcl : ∀ m, IsClosed (circleSet (N.curve m)) := fun m =>
    isClosed_iUnion_of_finite (N.isCurveFamily_curve m).isClosed_range
  have ho := (((hcl i).union (hcl j)).union (hcl l)).isOpen_compl
  obtain ⟨y, hy, hy'⟩ := N.dense_compl_curves.inter_open_nonempty _
    (ho.connectedComponentIn (x := p)) ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨q, hq, hqy⟩ := Δ.meetsEveryRegion y hy'
  refine ⟨q, hq, ?_⟩
  rw [connectedComponentIn_eq hy]
  exact connectedComponentIn_mono y (compl_subset_compl.2 (union_subset (union_subset
    (subset_iUnion (fun m => circleSet (N.curve m)) i)
    (subset_iUnion (fun m => circleSet (N.curve m)) j))
    (subset_iUnion (fun m => circleSet (N.curve m)) l))) hqy

/-- **The splitting in a quadruple**: near the complex structure odd counts of the triangles at a
generator of top degree with periodic classes of all jumps, from every generator of the pair
`(0, 1)` to its image, split the diagonal of the square of that pair along the third family. -/
theorem exists_path_splitsAlong_quadruple [Fact (1 ≤ (3 : ℝ≥0∞))] (hE : TriangleEndsInputs)
    {N : MultiDiagram 4} (Δ : MultiAnalyticData N) (hadm : N.IsAdmissible) {θ : N.Generator 1 2}
    (hθ : HS.HasPrescribedJumps N θ) (htop : MinusMoves.IsTopOfDegree N θ)
    {M₀ : N.Generator 0 1 → ℤ} (hM₀ : IsMaslovRule (N.pair 0 1 (by decide)) M₀)
    {M₂ : N.Generator 1 2 → ℤ} (hM₂ : IsMaslovRule (N.pair 1 2 (by decide)) M₂)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)))
    (e : N.Generator 0 1 ≃ N.Generator 0 2)
    (hodd : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
          (range ∘ N.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1)
          (range ∘ N.curve 2) N.w K x.1 θ.1 (e x).1).ncard) :
    ∃ J : ℝ → ∀ p : SymmetricProductSpace N.Surface N.d,
        TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p,
      (Δ.pairData 0 1 (by decide)).IsPath J ∧ (N.pair 0 1 (by decide)).IsMinusRegular 3 J ∧
      ∀ (l : ℕ) (W : Fin l → N.Surface),
        (∀ a c, W a ∉ range (N.curve 0 c) ∧ W a ∉ range (N.curve 1 c) ∧
          W a ∉ range (N.curve 2 c)) →
        (∀ m, ∃ a, W a = N.w m) →
          SplitsAlong (circleSet (N.curve 0)) (circleSet (N.curve 2)) W
            (squareScalar (N.pair 0 1 (by decide)) J W) := by
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hgood : ∀ i j (hij : i < j), (Δ.pairData i j hij.ne).HoldsForGenericPath fun J =>
      LinkPointed.IsGood ⟨N.pair i j hij.ne, N.w, N.w, N.w_injective, rfl⟩
        (Δ.pairData i j hij.ne) J := fun i j hij => LinkPointed.holdsForGenericPath_isGood
        ⟨N.pair i j hij.ne, N.w, N.w, N.w_injective, rfl⟩ (Δ.pairData i j hij.ne)
  obtain ⟨Js, hJs⟩ := Δ.exists_isNearlySymmetric
  -- one choice of triangles gives the rule of the translated pair
  obtain ⟨J₀, hJ₀⟩ := HS.exists_paths Δ hO
    (fun (_ : Unit) i j hij J => LinkPointed.IsGood
      ⟨N.pair i j hij.ne, N.w, N.w, N.w_injective, rfl⟩ (Δ.pairData i j hij.ne) J)
    fun _ i j hij => hgood i j hij
  obtain ⟨K₀, -, hK₀⟩ := hodd _ (hJ₀ 0 1 (by decide)).1 _ (hJ₀ 1 2 (by decide)).1 _
    (hJ₀ 0 2 (by decide)).1 (hJ₀ 0 1 (by decide)).2.1 (hJ₀ 1 2 (by decide)).2.1
    (hJ₀ 0 2 (by decide)).2.1 (fun _ => True) fun T hT =>
      ⟨exists_isTriangleFamily (hJs 0 1).1 (hJs 1 2).1 (hJ₀ 0 1 (by decide)).2.1
        (hJ₀ 1 2 (by decide)).2.1 (hJ₀ 0 2 (by decide)).2.1 hT,
        univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩
  have hM₁ := exists_maslov_of_topJoined (K := fun _ _ _ => K₀) hθ e
    (fun x => nonempty_of_ncard_ne_zero (hK₀ x).pos.ne') hM₀
  obtain ⟨P, hP, hPQ⟩ := hE N θ hadm hθ htop ⟨M₀, hM₀⟩ ⟨_, hM₁⟩ Δ
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO
    (fun (b : Bool) i j hij J => cond b (LinkPointed.IsGood
      ⟨N.pair i j hij.ne, N.w, N.w, N.w_injective, rfl⟩ (Δ.pairData i j hij.ne) J) (P i j J))
    fun b i j hij => by cases b <;> [exact hP i j hij; exact hgood i j hij]
  have hJp : ∀ i j (hij : i < j), (Δ.pairData i j hij.ne).IsPath (J i j) := fun i j hij =>
    (hJ i j hij).2.1
  obtain ⟨F, hFgen, hFQ⟩ := hPQ (fun i j => J i j) fun i j hij => (hJ i j hij).2.2 false
  obtain ⟨Ks, hKs⟩ := HS.exists_families Δ hJp (fun (_ : Unit) i j l => F i j l) fun _ => hFgen
  obtain ⟨K, ⟨hKF, T, hKT⟩, hKodd⟩ := hodd _ (hJ 0 1 (by decide)).1 _ (hJ 1 2 (by decide)).1 _
    (hJ 0 2 (by decide)).1 (hJp 0 1 (by decide)) (hJp 1 2 (by decide)) (hJp 0 2 (by decide))
    (fun K => F 0 1 2 K ∧ ∃ T, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
      (range ∘ N.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)
    (fun T hT => by
      obtain ⟨hne, S, hS, hd, hSF⟩ := hFgen 0 1 2 (by decide) (by decide) T hT
      exact ⟨hne, S, hS, hd, fun K hK => ⟨hSF K hK, T, K.2⟩⟩)
  set Kf : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then K else Ks i j l with hKf
  have hKfF : ∀ i j l, i < j → j < l → F i j l (Kf i j l) := fun i j l hij hjl => by
    simp only [hKf]
    split_ifs with e₁
    · obtain ⟨rfl, rfl, rfl⟩ := e₁
      exact hKF
    · exact hKs () i j l hij hjl
  have hends := hFQ Kf Kf hKfF hKfF
  simp only [hKf, and_self, if_true] at hends
  have hS : ∀ i j (hij : i < j) (M' : N.Generator i j → ℤ),
      IsMaslovRule (N.pair i j hij.ne) M' → SquareFacts (N.pair i j hij.ne) (J i j) :=
    fun i j hij M' hM' => squareFacts_of_isMinusRegular (Δ.pairData i j hij.ne) h2 h3
      (hadm.pair hij.ne) (J := ⟨J i j, hJp i j hij⟩) ((hJ i j hij).2.2 true).2 hM'
  refine ⟨J 0 1, hJp 0 1 (by decide), ((hJ 0 1 (by decide)).2.2 true).2, fun l W hW hWw => ?_⟩
  exact splitsAlong_of_odd_triangles (M := N) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) hW hWw
    (triangleEnds_of_positive Δ (by decide) (by decide) (by decide) (hJp 0 1 (by decide))
      (hJp 1 2 (by decide)) (hJp 0 2 (by decide)) hKT hW hends)
    (hS 0 1 (by decide) M₀ hM₀) (hS 1 2 (by decide) M₂ hM₂) (hS 0 2 (by decide) _ hM₁)
    θ e hKodd

/-- The splitting along the last family of a quadruple. -/
theorem exists_path_splitsAlong_last [Fact (1 ≤ (3 : ℝ≥0∞))] (hE : TriangleEndsInputs)
    {N : MultiDiagram 4} (Δ : MultiAnalyticData N) (hadm : N.swapLast.IsAdmissible)
    {θ : N.Generator 1 3} (hθ : HS.HasPrescribedJumps N.swapLast θ)
    (htop : MinusMoves.IsTopOfDegree N.swapLast θ)
    {M₀ : N.Generator 0 1 → ℤ} (hM₀ : IsMaslovRule (N.pair 0 1 (by decide)) M₀)
    {M₂ : N.Generator 1 3 → ℤ} (hM₂ : IsMaslovRule (N.pair 1 3 (by decide)) M₂)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)))
    (e : N.Generator 0 1 ≃ N.Generator 0 3)
    (hodd : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
          (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1)
          (range ∘ N.curve 3) N.w K x.1 θ.1 (e x).1).ncard) :
    ∃ J : ℝ → ∀ p : SymmetricProductSpace N.Surface N.d,
        TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p,
      (Δ.pairData 0 1 (by decide)).IsPath J ∧ (N.pair 0 1 (by decide)).IsMinusRegular 3 J ∧
      ∀ (l : ℕ) (W : Fin l → N.Surface),
        (∀ a c, W a ∉ range (N.curve 0 c) ∧ W a ∉ range (N.curve 1 c) ∧
          W a ∉ range (N.curve 3 c)) →
        (∀ m, ∃ a, W a = N.w m) →
          SplitsAlong (circleSet (N.curve 0)) (circleSet (N.curve 3)) W
            (squareScalar (N.pair 0 1 (by decide)) J W) :=
  exists_path_splitsAlong_quadruple hE Δ.swapLast hadm hθ htop hM₀ hM₂ hO e hodd

/-- The splitting along the translate in a band model whose second family lies on the upper
circles, given odd counts of its small triangles. -/
theorem exists_path_splitsAlong_of_bandModel (hE : TriangleEndsInputs)
    {z : Finset D.Surface} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {u₁ u₂ : ℝ × ℝ}
    (H : IsBandModel D (z : Set D.Surface) Q G ![0, u₁, u₂])
    (hcore : ∀ i, range (bandCurve G 0 i) = range (D.upper i))
    {M : D.Generator → ℤ} (hM : IsMaslovRule D M)
    (hsmall : ∀ Δ : MultiAnalyticData (bandQuadruple H),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∃ e : (bandQuadruple H).Generator 0 1 ≃ (bandQuadruple H).Generator 0 3,
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple H).curve 0)
                (range ∘ (bandQuadruple H).curve 1) (range ∘ (bandQuadruple H).curve 3)
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ (bandQuadruple H).curve 0)
                (range ∘ (bandQuadruple H).curve 1) (range ∘ (bandQuadruple H).curve 3) D.w K
                x.1 (bandTop H 0 2).1 (e x).1).ncard) :
    ∃ C B : Set D.Surface, IsClosed C ∧ Dense Cᶜ ∧ (circleSet D.upper ∩ C).Finite ∧ B.Finite ∧
      range D.w ⊆ B ∧
      Disjoint B (circleSet D.lower ∪ circleSet D.upper ∪ C) ∧
      (∀ p ∈ (circleSet D.lower ∪ circleSet D.upper ∪ C)ᶜ, ∃ q ∈ B,
        q ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper ∪ C)ᶜ p) ∧
      ∃ (A : AnalyticData D) (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
        haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
        A.IsPath J ∧ D.IsMinusRegular 3 J ∧
        ∀ (l : ℕ) (W : Fin l → D.Surface),
          (∀ i, W i ∉ circleSet D.lower ∪ circleSet D.upper ∪ C) →
          (∀ m, ∃ i, W i = D.w m) →
            SplitsAlong (circleSet D.lower) C W (squareScalar D J W) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  set N := bandQuadruple H
  obtain ⟨Δ⟩ := N.nonempty_multiAnalyticData
  obtain ⟨O, hO, e, hodd⟩ := hsmall Δ
  have hu : (range ∘ bandCurve G 0) = range ∘ D.upper := funext fun i => hcore i
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, IsMaslovRule (N.pair 0 1 (by decide)) M₀ := by
    let R : (Fin D.d → Set D.Surface) → Prop := fun B =>
      ∃ M₀ : ↥(torus (range ∘ D.lower) ∩ torus B) → ℤ, ∀ x y
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus B) x.1 y.1) (μ : ℤ) (nw : Fin D.k → ℤ),
        IsMaslovIndex (range ∘ D.lower) B φ μ →
          (∀ i, IsClassMultiplicity (range ∘ D.lower) B (D.w i) φ (nw i)) →
            M₀ x - M₀ y = maslovDifference μ nw
    have hR : R (range ∘ bandCurve G 0) := hu ▸ (⟨M, hM⟩ : R (range ∘ D.upper))
    exact hR
  obtain ⟨M₂, hM₂, -⟩ := exists_maslov_bandTop H
  have hadm : N.swapLast.IsAdmissible :=
    bandQuadruple_swap H ▸ isAdmissible_bandQuadruple (isBandModel_swap H)
  obtain ⟨J, hJp, hJr, hsplit⟩ := exists_path_splitsAlong_last hE Δ hadm
    (hasPrescribedJumps_swapLast H _) (isTopOfDegree_swapLast H) hM₀ hM₂ hO e hodd
  -- the translate
  set C : Set D.Surface := circleSet (N.curve 3) with hC
  have hcu : circleSet (N.curve 1) = circleSet D.upper := by
    simp only [circleSet]
    exact iUnion_congr fun i => hcore i
  obtain ⟨J₁, hJ₁⟩ := Δ.exists_isNearlySymmetric
  have hoffΔ : ∀ q ∈ Δ.marked, ∀ m : Fin 4, q ∉ circleSet (N.curve m) := fun q hq m hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact Set.disjoint_left.1 ((hJ₁ m m).1.2.1) hq (mem_iUnion.2 ⟨c, Or.inl hc⟩)
  refine ⟨C, Δ.marked, isClosed_iUnion_of_finite (N.isCurveFamily_curve 3).isClosed_range,
    dense_compl_iUnion_range (N.isCurveFamily_curve 3), ?_, (hJ₁ 0 0).1.1,
    range_subset_iff.2 Δ.w_mem, ?_, ?_, ?_⟩
  · rw [← hcu]
    exact finite_curves_inter (N.isCurveFamily_curve 1) (N.isCurveFamily_curve 3)
      (N.pair 1 3 (by decide)).crosses
  · rw [← hcu]
    exact Set.disjoint_left.2 fun q hq hm =>
      hm.elim (fun hm => hm.elim (hoffΔ q hq 0) (hoffΔ q hq 1)) (hoffΔ q hq 3)
  · rw [← hcu]
    exact fun p hp => exists_marked_mem_triple Δ (i := 0) (j := 1) (l := 3) hp
  -- back to the upper circles
  let R : (Fin D.d → Set D.Surface) → Prop := fun B =>
    ∃ (A₀ : AnalyticData D)
      (J' : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
      A₀.IsPath J' ∧
      (∀ (x y : ↥(torus (range ∘ D.lower) ∩ torus B))
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus B) x.1 y.1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower)) (torus B) x.1 y.1 φ,
          (∃ z, u z ≠ x.1) → TR.IsRegularDisc 3 J' (torus (range ∘ D.lower)) (torus B) x.1 y.1 u) ∧
      ∀ (l : ℕ) (W : Fin l → D.Surface),
        (∀ i, W i ∉ circleSet D.lower ∪ circleSet D.upper ∪ C) →
        (∀ m, ∃ i, W i = D.w m) →
          SplitsAlong (circleSet D.lower) C W fun x : ↥(torus (range ∘ D.lower) ∩ torus B) =>
            minusDifferential (range ∘ D.lower) B W J'
              (minusDifferential (range ∘ D.lower) B W J' (Finsupp.single x 1)) x
  let A₀ : AnalyticData D :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      isData := hu ▸ (Δ.pairData 0 1 (by decide)).isData
      meetsEveryRegion := hu ▸ (Δ.pairData 0 1 (by decide)).meetsEveryRegion
      disjoint_closure := hu ▸ (Δ.pairData 0 1 (by decide)).disjoint_closure
      w_mem := Δ.w_mem }
  have hR : R (range ∘ bandCurve G 0) := by
    refine ⟨A₀, J, hJp, hJr, fun l W hW hWw => hsplit l W (fun a c => ?_) hWw⟩
    exact ⟨fun hm => hW a (Or.inl (Or.inl (mem_iUnion.2 ⟨c, hm⟩))),
      fun hm => hW a (Or.inl (Or.inr (hcu ▸ mem_iUnion.2 ⟨c, hm⟩))),
      fun hm => hW a (Or.inr (mem_iUnion.2 ⟨c, hm⟩))⟩
  obtain ⟨B₀, J', hJ'p, hJ'r, hsplit⟩ := hu ▸ hR
  exact ⟨B₀, J', hJ'p, hJ'r, hsplit⟩

/-- **The splitting along a small translate of the upper circles.** -/
theorem exists_path_splitsAlong (hF : TriangleFredholmInputs) (hE : TriangleEndsInputs)
    (hadm : D.IsAdmissible) {M : D.Generator → ℤ} (hM : IsMaslovRule D M) :
    ∃ C B : Set D.Surface, IsClosed C ∧ Dense Cᶜ ∧ (circleSet D.upper ∩ C).Finite ∧ B.Finite ∧
      range D.w ⊆ B ∧
      Disjoint B (circleSet D.lower ∪ circleSet D.upper ∪ C) ∧
      (∀ p ∈ (circleSet D.lower ∪ circleSet D.upper ∪ C)ᶜ, ∃ q ∈ B,
        q ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper ∪ C)ᶜ p) ∧
      ∃ (A : AnalyticData D) (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
        haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
        A.IsPath J ∧ D.IsMinusRegular 3 J ∧
        ∀ (l : ℕ) (W : Fin l → D.Surface),
          (∀ i, W i ∉ circleSet D.lower ∪ circleSet D.upper ∪ C) →
          (∀ m, ∃ i, W i = D.w m) →
            SplitsAlong (circleSet D.lower) C W (squareScalar D J W) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨Q, G, r, φ, η₀, -, hη₀, -, hcore, h⟩ := exists_bandModel_upper hadm
  have hz : ∀ p ∈ (∅ : Finset D.Surface), p ∉ circleSet D.lower := fun p hp => by simp at hp
  have hsmall := eventually_smallCounts (fun N Δ τ K E Φ Ψ χ x y v P hR hd ho hx hy hv hw hdense
      hoff hK ha r₁ r₂ r₃ J hJ hlim L hL hLlim =>
    Δ.eventually_odd_translateTriangle h2 h3 (hF N Δ 0 1 3 (by decide) (by decide) (by decide)).1
      (hF N Δ 0 1 3 (by decide) (by decide) (by decide)).2 τ K E Φ Ψ χ x y v P hR hd ho hx hy hv
      hw hdense hoff hK ha r₁ r₂ r₃ J hJ hlim L hL hLlim)
    hη₀ hz h (eventually_meetsEveryRegion_bandQuadruple hη₀ h)
  obtain ⟨η, hsmall, hη⟩ := (hsmall.and (Ioo_mem_nhdsGT hη₀)).exists
  exact exists_path_splitsAlong_of_bandModel hE (h η hη) hcore hM fun Δ =>
    let ⟨O, hO, e, _, hodd⟩ := hsmall hη Δ
    ⟨O, hO, e, hodd⟩

end Link

end FloerAnalysis

end
