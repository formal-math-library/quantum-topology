/-
Perturbed families over rectangles regular in all four turns.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartProperty
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEitherFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNearbySections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckMembers
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbedDirections
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSets
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSetsFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedDirections

/-!
# Regular perturbed families over rectangles

Each turn carries the perturbed families to a space with converging coefficients and with
directions reaching the circle at the heights that come from the perturbed interval.  In each of
the four frames the rectangles of these heights, at least a fifth, are exhausted by countably many
compact pieces, so their regularity is generic, and so is regularity in all frames at once
(Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.IsTransversalitySpace`: families with directions and converging coefficients.

## Main results

* `FloerAnalysis.IsTransversalitySpace.turned`: the turn keeps this.
* `FloerAnalysis.IsTransversalitySpace.exists_isGδ_dense_regular`: generic regularity in one frame.
* `FloerAnalysis.MultiAnalyticData.exists_perturbation_isRegularInFrames`: regularity in all.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

universe uS uJ

variable {S : Type uS} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The families `fam` have moved coordinates, agree near the vertices, come `C¹` close with their
parameters and have directions in an open region that reaches the circle at the heights in
`H`. -/
structure IsTransversalitySpace (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (σ : Fin 4 → ℝ → ℝ) {𝒥 : Type uJ} [TopologicalSpace 𝒥] (fam : 𝒥 → RectangleFields S d)
    (O : Set (ℝ × ℂ)) (H : Set ℝ) : Prop where
  /-- They have moved coordinates. -/
  isMovedRectangleFamily : ∀ J, IsMovedRectangleFamily V g P σ (fam J)
  /-- Near the vertices they are one. -/
  agree : ∀ A B : ℝ, 0 < A → ∃ ε > 0, ∀ J K, ∀ t ∈ Icc A B, ∀ (k : Fin 4) (w : ℂ),
    (t, w) ∈ rectangleDomain → ‖w - rectangleCorner t k‖ < ε → fam J (t, w) = fam K (t, w)
  /-- They come close with their parameters. -/
  close : ∀ x₀ {J : ℕ → 𝒥} {K : 𝒥}, Tendsto J atTop (𝓝 K) →
    AreCloseAlong atTop (fun n => fam (J n)) (fam K) x₀
  /-- The region is open. -/
  isOpen_region : IsOpen O
  /-- They have directions. -/
  directions : Nonempty (RectangleDirections.{uS, uJ, uS} V g P σ fam O)
  /-- The region reaches the circle. -/
  reach : ∀ h ∈ H, ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (h, q) ∈ O}

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {𝒥 : Type uJ} [TopologicalSpace 𝒥] {fam : 𝒥 → RectangleFields S d}
  {O : Set (ℝ × ℂ)} {H : Set ℝ}

/-- **The turn keeps this**, for the heights with dual in `H`. -/
theorem IsTransversalitySpace.turned (T : IsTransversalitySpace V g P σ fam O H) :
    IsTransversalitySpace V g (turnedPaths P) (turnedShifts σ) (fun J => turnedFamily (fam J))
      (turnedRegion O) {k | 0 < k ∧ dualHeight k ∈ H} where
  isMovedRectangleFamily J := (T.isMovedRectangleFamily J).turned
  agree l u hl := by
    obtain ⟨A, B, hA, hη⟩ := exists_radius_turn (u := u) hl
    obtain ⟨ε, hε, hc⟩ := T.agree A B hA
    obtain ⟨η, hη0, hnear⟩ := hη ε hε
    exact ⟨η, hη0, fun J K t ht k w hw hd => hc J K _ (hnear t ht k w hw hd).1 _ _
      (rectangleTurn_mem_domain hw) (hnear t ht k w hw hd).2⟩
  close x₀ := fun {_ _} ht => (T.close x₀ ht).turned
  isOpen_region := isOpen_turnedRegion T.isOpen_region
  directions := T.directions.elim fun D => D.nonempty_turned
  reach _ hk := turnedRegion_reach hk.1 (T.reach _ hk.2)

/-- It keeps for fewer heights. -/
theorem IsTransversalitySpace.mono (T : IsTransversalitySpace V g P σ fam O H) {H' : Set ℝ}
    (hH : H' ⊆ H) : IsTransversalitySpace V g P σ fam O H' :=
  { T with reach := fun h hh => T.reach h (hH hh) }

/-- The families of a transversality space have converging coefficients. -/
theorem IsTransversalitySpace.hasConvergingRectangleCoefficients
    {a b c e : Fin d → Circle → S} (T : IsTransversalitySpace V g P σ fam O H) :
    HasConvergingRectangleCoefficients a b c e fam :=
  hasConvergingRectangleCoefficients_of_close T.isMovedRectangleFamily T.agree T.close

/-- The perturbed families are such a space. -/
theorem isTransversalitySpace_perturbedSpace [CompactSpace S] {J₀ : RectangleFields S d}
    {δ : ℝ → ℝ} {l u : ℝ} (hJ₀ : IsRectangleFamily V g P δ J₀) (hl : 0 < l) (hlu : l ≤ u)
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    IsTransversalitySpace V g P ![fun _ => 0, fun _ => 0, δ, fun _ => 0]
      (fun J : PerturbedSpace V g J₀ l u => extendFamily J₀ J.1) (rectangleCore l u) (Ioo l u) where
  isMovedRectangleFamily J := (isRectangleFamily_extendFamily hJ₀ hl J).moved
  agree _ _ _ := ⟨1 / 20, by norm_num, fun J K _ _ _ _ hw hd => by
    rw [extendFamily_eq_of_notMem _ (notMem_rectangleCore_of_near hw hd),
      extendFamily_eq_of_notMem _ (notMem_rectangleCore_of_near hw hd)]⟩
  close x₀ := fun {_ _} ht => areCloseAlong_extendFamily hl hlu ht x₀
  isOpen_region := isOpen_rectangleCore l u
  directions := nonempty_rectangleDirections hJ₀ hl hlu hV hdiag hg
  reach _ hh := rectangleCore_reach hh

/-- The space of perturbed families has the given one. -/
theorem nonempty_perturbedSpace {J₀ : RectangleFields S d} {δ : ℝ → ℝ} {l u : ℝ}
    (hJ₀ : IsRectangleFamily V g P δ J₀) (hl : 0 < l) : Nonempty (PerturbedSpace V g J₀ l u) := by
  refine ⟨⟨fun q => J₀ q, ⟨fun x₀ => (contDiffOn_coefficients_family hJ₀.smooth x₀).mono
    (prod_mono (rectangleBody_subset hl) subset_rfl), fun q hq x => ⟨?_, ?_, fun _ => rfl⟩⟩,
    fun q hq => hJ₀.nearlySymmetric q (rectangleBody_subset hl hq)⟩⟩
  · exact fun v => (hJ₀.nearlySymmetric q (rectangleBody_subset hl hq)).1.1 0
      (left_mem_Icc.2 zero_le_one) x v
  · exact fun hx v => (hJ₀.nearlySymmetric q (rectangleBody_subset hl hq)).2.1 0
      (left_mem_Icc.2 zero_le_one) x hx v

/-- A turned smooth rectangle is one of the turned family, tori and vertices renamed. -/
theorem IsSmoothRectangle.turnPair {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
    {J : RectangleFields S d} {x y z v : SymmetricProductSpace S d}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : IsSmoothRectangle Ta Tb Tc Td J x y z v q.1 q.2) :
    IsSmoothRectangle Tb Tc Td Ta (turnedFamily J) y z v x (turnPair q).1 (turnPair q).2 :=
  isSmoothRectangle_of_mem (turnPair_mem (R := rectangleClassAt (tanh_heights hs.1) q.2 hs.2.1)
    ⟨hs.1, hs.2.1, hs.2.2, rfl⟩)

/-- The union of the closed intervals inside an open one is the open one. -/
theorem iUnion_Icc_shrunk (a b : ℝ) :
    ⋃ n : ℕ, Icc (a + 1 / (n + 1 : ℝ)) (b - 1 / (n + 1)) = Ioo a b := by
  ext h
  simp only [mem_iUnion, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨n, h1, h2⟩
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (h - a) (b - h) from
      lt_min (sub_pos.2 h1) (sub_pos.2 h2))
    exact ⟨n, by linarith [min_le_left (h - a) (b - h)],
      by linarith [min_le_right (h - a) (b - h)]⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {𝒥 : Type uJ} [TopologicalSpace 𝒥] [BaireSpace 𝒥] [FirstCountableTopology 𝒥]
  {fam : 𝒥 → RectangleFields D.Surface D.d} {O : Set (ℝ × ℂ)} {H : ℕ → Set ℝ}

include hij hjl hlo hio hil he hp hp' in
/-- **Generic regularity in one frame**, at heights that are at least a fifth and in one of
countably many closed sets. -/
theorem exists_isGδ_dense_regular_frame
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (T : IsTransversalitySpace Δ.nearDiagonal Δ.metric P σ fam O (⋃ n, H n))
    (hH : ∀ n, IsClosed (H n))
    (hfred : HasRectangleFredholmIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P σ p)
    (hcpt : ∀ K : ℝ, 0 < K → TR.IsSeqCompactFamily fun J => rectanglePieceSet
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) e K (fam J)) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G,
      ∀ (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (x y z v : SymmetricProductSpace D.Surface D.d), 1 / 5 ≤ q.1 → q.1 ∈ ⋃ n, H n →
        IsSmoothRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (fam J) x y z v q.1 q.2 →
        IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p (fam J) q := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin D.d → ℂ) _
  obtain ⟨Dir⟩ := T.directions
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four i j l o
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P σ
  have hconv : HasConvergingRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      fam := T.hasConvergingRectangleCoefficients
  set pieces : ℕ → 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
    fun m J => {q | q ∈ rectanglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) e ((Nat.unpair m).1 + 1) (fam J) ∧
      q.1 ∈ H (Nat.unpair m).2}
  have hmem : ∀ m K, ∀ w ∈ pieces m K, ∃ x y z v, IsSmoothRectangle (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      (fam K) x y z v w.1 w.2 := fun _ _ _ ⟨⟨_, x, y, z, v, hs, _⟩, _⟩ => ⟨x, y, z, v, hs⟩
  have hsec := fun m => Δ.hasNearbyRectangleSections hij hjl hlo hio hP (he i j hij) hp hp'
    T.isMovedRectangleFamily hcoef hconv (pieces m)
  obtain ⟨G, hGδ, hGd, hG⟩ := exists_isGδ_dense_regular_rectangle Dir hp hp'
    (he j i hij.symm).finite_inter (he l j hjl.symm).finite_inter (he o l hlo.symm).finite_inter
    (he o i hio.symm).finite_inter hNc hNo hNd T.isOpen_region
    (((Δ.disjoint_closure i).union_right (Δ.disjoint_closure j)).union_right
      (Δ.disjoint_closure l) |>.union_right (Δ.disjoint_closure o))
    (D.torus_inter_inter_eq_empty hij hjl hil) (Δ.hasRectangleCharts hij hjl hlo hio hP hp' σ)
    hcoef hfred (pieces := pieces) hmem
    (fun m _ w hw => ⟨hw.1.1.1, T.reach _ (mem_iUnion.2 ⟨_, hw.2⟩)⟩) hsec
    (fun m K K₀ hK u hu => by
      obtain ⟨φ, u₀, hφ, hu₀, hlim⟩ := hcpt _ (by positivity) K K₀ hK u fun n => (hu n).1
      exact ⟨φ, u₀, hφ, ⟨hu₀, (hH _).mem_of_tendsto ((continuous_fst.tendsto u₀).comp hlim)
        (Eventually.of_forall fun n => (hu (φ n)).2)⟩, hlim⟩)
    fun m => isRegularityOpen_rectangle hp hp' (he j i hij.symm).finite_inter
      (he l j hjl.symm).finite_inter (he o l hlo.symm).finite_inter
      (he o i hio.symm).finite_inter hNc hNo hNd
      T.isMovedRectangleFamily hcoef hconv (hmem m) (hsec m)
  refine ⟨G, hGδ, hGd, fun J hJ q x y z v hq hqH hs => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hqH
  obtain ⟨k, hk⟩ := Δ.exists_mem_rectanglePieceSet hij hjl hlo hio hP
    (T.isMovedRectangleFamily J) (he i j hij).contMDiff hq hs
  exact hG J hJ (Nat.pair k n) q (by simpa [pieces, Nat.unpair_pair] using And.intro hk hn)

variable (hjo : j ≠ o)

omit W [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] e he 𝒥
  [TopologicalSpace 𝒥] [BaireSpace 𝒥] [FirstCountableTopology 𝒥] fam O H in
include hij hjl hlo hio hil hjo hp hp' in
/-- **A perturbed family regular in all frames.**  Between two heights some perturbation of a
family over rectangles makes every rectangle, between any vertices, regular in each of the four
turns in which its height is at least a fifth. -/
theorem exists_perturbation_isRegularInFrames
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {δ : ℝ → ℝ} {J₀ : RectangleFields D.Surface D.d} {a b : ℝ}
    (hJ₀ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J₀) (ha : 0 < a) (hab : a ≤ b) :
    ∃ J : PerturbedSpace Δ.nearDiagonal Δ.metric J₀ a b,
      ∀ (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (x y z v : SymmetricProductSpace D.Surface D.d), q.1 ∈ Ioo a b →
        IsSmoothRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (extendFamily J₀ J.1) x y z v
          q.1 q.2 →
        IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p
          (extendFamily J₀ J.1) q := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  have := baireSpace_perturbedSpace (J₀ := J₀) ha hab hV hdiag hg
  have := firstCountableTopology_perturbedSpace (V := Δ.nearDiagonal) (g := Δ.metric) (J₀ := J₀)
    ha hab
  have := nonempty_perturbedSpace hJ₀ ha (u := b)
  have T₀ := isTransversalitySpace_perturbedSpace hJ₀ ha hab hV hdiag hg
  set I' : ℕ → Set ℝ := fun n => Icc (a + 1 / (n + 1 : ℝ)) (b - 1 / (n + 1))
  set A : ℕ → Set ℝ := fun n => Ici (1 / 5) ∩ I' n
  set B : ℕ → Set ℝ := fun n => Ici (1 / 5) ∩ dualHeight ⁻¹' I' n
  have hI : ∀ {n h}, h ∈ I' n → h ∈ Ioo a b := fun {n h} hn =>
    (iUnion_Icc_shrunk a b).subset (mem_iUnion.2 ⟨n, hn⟩)
  have hA : ∀ n, IsClosed (A n) := fun n => isClosed_Ici.inter isClosed_Icc
  have hB : ∀ n, IsClosed (B n) := fun n =>
    (contDiffOn_dualHeight.continuousOn.mono fun h (hh : 1 / 5 ≤ h) =>
      lt_of_lt_of_le (by norm_num) hh).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Icc
  have hpos : ∀ {h : ℝ}, 1 / 5 ≤ h → 0 < h := fun h => lt_of_lt_of_le (by norm_num) h
  have hsmτ : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => p) rectangleDomain := contDiffOn_id
  have hsm := fun x₀ => contDiffOn_coefficients_family hJ₀.smooth x₀
  set turn : ℝ × ℂ → ℝ × ℂ := fun p => (dualHeight p.1, rectangleTurn p.1 p.2)
  have hturn : MapsTo turn rectangleDomain rectangleDomain := fun p hp =>
    rectangleTurn_mem_domain hp
  have hτ₂ := contDiffOn_turn.comp contDiffOn_turn hturn
  have hcpt : ∀ {i' j' l' o' : Fin N}, i' ≠ j' → j' ≠ l' → l' ≠ o' → i' ≠ o' → i' ≠ l' →
      ∀ {τ : ℝ × ℂ → ℝ × ℂ}, ContDiffOn ℝ ∞ τ rectangleDomain →
      MapsTo τ rectangleDomain rectangleDomain → ∀ K : ℝ, 0 < K →
      TR.IsSeqCompactFamily fun J : PerturbedSpace Δ.nearDiagonal Δ.metric J₀ a b =>
        rectanglePieceSet (torus (range ∘ D.curve i')) (torus (range ∘ D.curve j'))
          (torus (range ∘ D.curve l')) (torus (range ∘ D.curve o')) e K
          fun p => extendFamily J₀ J.1 (τ p) := fun h1 h2 h3 h4 h5 _ hτ hτm K hK =>
    Δ.isSeqCompactFamily_rectanglePieceSet_extendFamily h1 h2 h3 h4 h5 hτ hτm ha hab
      (fun x₀ => by simpa using hsm x₀) hJ₀.nearlySymmetric he hK
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  have hP₃ := isNearlySymmetricPathFor_turnedPaths hP₂
  obtain ⟨G₀, hG₀, hd₀, hr₀⟩ := Δ.exists_isGδ_dense_regular_frame hij hjl hlo hio hil he hp hp'
    hP (T₀.mono (iUnion_subset fun n _ hh => hI hh.2)) hA
    (Δ.hasRectangleFredholmIndex hij hjl hlo hio hP hp hp' _)
    (hcpt hij hjl hlo hio hil hsmτ (mapsTo_id _))
  obtain ⟨G₁, hG₁, hd₁, hr₁⟩ := Δ.exists_isGδ_dense_regular_frame hjl hlo hio.symm hij.symm hjo he
    hp hp' hP₁ (T₀.turned.mono (iUnion_subset fun n _ hh => ⟨hpos hh.1, hI hh.2⟩)) hB
    (Δ.hasRectangleFredholmIndex hjl hlo hio.symm hij.symm hP₁ hp hp' _)
    (hcpt hjl hlo hio.symm hij.symm hjo contDiffOn_turn hturn)
  obtain ⟨G₂, hG₂, hd₂, hr₂⟩ := Δ.exists_isGδ_dense_regular_frame hlo hio.symm hij hjl.symm
    hil.symm he hp hp' hP₂ (T₀.turned.turned.mono (iUnion_subset fun n h hh =>
      ⟨hpos hh.1, dualHeight_pos (hpos hh.1), by
        rw [dualHeight_dualHeight (hpos hh.1)]; exact hI hh.2⟩)) hA
    (Δ.hasRectangleFredholmIndex hlo hio.symm hij hjl.symm hP₂ hp hp' _)
    (hcpt hlo hio.symm hij hjl.symm hil.symm hτ₂ (hturn.comp hturn))
  obtain ⟨G₃, hG₃, hd₃, hr₃⟩ := Δ.exists_isGδ_dense_regular_frame hio.symm hij hjl hlo.symm
    hjo.symm he hp hp' hP₃ (T₀.turned.turned.turned.mono (iUnion_subset fun n h hh =>
      ⟨hpos hh.1, dualHeight_pos (hpos hh.1), by
        rw [dualHeight_dualHeight (hpos hh.1)]
        exact ⟨hpos hh.1, hI hh.2⟩⟩)) hB
    (Δ.hasRectangleFredholmIndex hio.symm hij hjl hlo.symm hP₃ hp hp' _)
    (hcpt hio.symm hij hjl hlo.symm hjo.symm (hτ₂.comp contDiffOn_turn hturn)
      ((hturn.comp hturn).comp hturn))
  obtain ⟨J, ⟨⟨hJ₀', hJ₁⟩, hJ₂⟩, hJ₃⟩ := ((((hd₀.inter_of_Gδ hG₀ hG₁ hd₁)).inter_of_Gδ
    (hG₀.inter hG₁) hG₂ hd₂).inter_of_Gδ ((hG₀.inter hG₁).inter hG₂) hG₃ hd₃).nonempty
  refine ⟨J, fun q x y z v hq hs => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_Icc_shrunk a b).symm.subset hq)
  have hdd : dualHeight (dualHeight q.1) = q.1 := dualHeight_dualHeight hs.1
  refine ⟨fun h5 => ⟨hr₀ J hJ₀' q x y z v h5 (mem_iUnion.2 ⟨n, h5, hn⟩) hs,
    hr₂ J hJ₂ _ z v x y (by simpa [turnPair, hdd] using h5)
      (mem_iUnion.2 ⟨n, by simpa [turnPair, hdd, A, I'] using And.intro h5 hn⟩)
      hs.turnPair.turnPair⟩,
    fun h5 => ⟨hr₁ J hJ₁ _ y z v x h5 (mem_iUnion.2 ⟨n, h5, by
      simpa [turnPair, hdd, I'] using hn⟩) hs.turnPair,
    hr₃ J hJ₃ _ v x y z (by simpa [turnPair, hdd] using h5)
      (mem_iUnion.2 ⟨n, by simpa [turnPair, hdd, B, I'] using And.intro h5 hn⟩)
      hs.turnPair.turnPair.turnPair⟩⟩

end MultiAnalyticData

end FloerAnalysis
