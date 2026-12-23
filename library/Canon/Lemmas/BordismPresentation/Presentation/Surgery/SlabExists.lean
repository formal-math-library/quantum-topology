/-
The piece of a Morse function with one critical point.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.AboveLevel
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.AboveValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Rules
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabBelt
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabPiece
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperUnique
import Canon.Lemmas.Bordism.Dagger

/-!
# Existence and uniqueness of the piece of a slab

A Morse function with one critical point on a bordism has a piece on the class of the bordism,
and any two have the same index and the same circles, hence the same value under every system of
rules of surgery.  For existence the function is made quadratic at the point, so little that a
given circle above the critical value keeps its class.

## Main results

* `BordismPresentation.Surgery.exists_isSlabPiece`: the piece.
* `BordismPresentation.Surgery.Rules.el_eq_el_of_isSlabPiece`: its value is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Module CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

/-- Circles which are the same are the same inside every set which contains the image. -/
theorem SameCircle.sameCircleOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {γ γ' : C(Circle, X)} (h : SameCircle γ γ') (g : C(X, Y)) {S : Set Y} (hS : ∀ x, g x ∈ S) :
    SameCircleOn S (g.comp γ) (g.comp γ') :=
  let G : C(X, S) := ⟨fun x => ⟨g x, hS x⟩, g.continuous.subtype_mk _⟩
  ⟨G.comp γ, G.comp γ', fun _ => rfl, fun _ => rfl, h.map G⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {f : W → ℝ} {p : W} {k l : ℕ}

/-- Subtracting from a constant exchanges the two dimensions. -/
theorem HasIndexAt.const_sub (h : HasIndexAt I f p k l) (s : ℝ) :
    HasIndexAt I (fun x => s - f x) p l k := by
  refine ⟨h.2.imp fun _ hδ => (hδ.add_const s).congr (Eventually.of_forall fun x => ?_),
    h.1.imp fun _ hδ => (hδ.add_const (-s)).congr (Eventually.of_forall fun x => ?_)⟩
  all_goals ring

/-- Upper circles of a constant minus the function are those of the opposite function. -/
theorem IsUpperCircle.neg_of_const_sub {σ : C(Circle, W)} {s : ℝ}
    (h : IsUpperCircle I (fun x => s - f x) p σ) : IsUpperCircle I (fun x => -f x) p σ := by
  have h' := h.add_const (-s)
  rwa [show (fun x => s - f x + -s) = fun x => -f x from funext fun x => by ring] at h'

end General

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ}
  {p : W.carrier}

/-- The reverse of a Morse function with one critical point has the same one. -/
theorem criticalPoints_reverse (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    (s : ℝ) :
    {x : W.reverse.carrier | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => s - f x) x} = {p} :=
  (Set.ext fun _ => Manifold.isCriticalPoint_const_sub_iff _).trans hC

/-- A Morse function with one critical point of the given index can be made quadratic of that
index, as little as one wishes. -/
theorem exists_quadratic_of_hasIndexAt (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) {k l : ℕ} (hkl : k + l = 2 + 1)
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p k l) {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : W.carrier → ℝ, IsMorseFunctionOn W g a b ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x} = {p} ∧ g p = f p ∧
      (∀ x, |g x - f x| < η) ∧
      (∀ x, |g x - f x| ≤ ε * ‖extChartAt (𝓡∂ (2 + 1)) p x -
        extChartAt (𝓡∂ (2 + 1)) p p‖ ^ 2) ∧
      HasQuadraticChart (𝓡∂ (2 + 1)) g p k l := by
  obtain ⟨δ, hδ⟩ := hi.1
  obtain ⟨δ', hδ'⟩ := hi.2
  obtain ⟨ε₁, hε₁, R₁, -, -, -, htr₁⟩ := hδ.exists_transfer
  obtain ⟨ε₂, hε₂, R₂, -, -, -, htr₂⟩ := hδ'.exists_transfer
  obtain ⟨g, hg, hgC, hgp, -, hlt, hle, k', l', hkl', hq⟩ := h.exists_quadratic_eqOn hC
    isClosed_empty (notMem_empty p) hη (lt_min hε (lt_min hε₁ hε₂))
  have hmono : ∀ {e : ℝ}, min ε (min ε₁ ε₂) ≤ e → ∀ x, |g x - f x| ≤
      e * ‖extChartAt (𝓡∂ (2 + 1)) p x - extChartAt (𝓡∂ (2 + 1)) p p‖ ^ 2 := fun he x =>
    (hle x).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hgi : HasIndexAt (𝓡∂ (2 + 1)) g p k l :=
    ⟨⟨δ, (htr₁ g hgp (hmono ((min_le_right _ _).trans (min_le_left _ _)))).1⟩,
      ⟨δ', (htr₂ (fun x => -g x) (congrArg (- ·) hgp) fun x => by
        rw [← abs_neg]
        refine le_of_eq_of_le ?_ (hmono ((min_le_right _ _).trans (min_le_right _ _)) x)
        congr 1
        ring).1⟩⟩
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g p := hgC.ge (mem_singleton p)
  obtain ⟨rfl, rfl⟩ := hgi.unique hg.contMDiff (hg.isInteriorPoint hp) hp
    (hasIndexAt_of_hasQuadraticChart hq) (hkl.trans finrank_euclideanSpace_fin.symm)
    (hkl'.trans finrank_euclideanSpace_fin.symm)
  exact ⟨g, hg, hgC, hgp, hlt, hmono (min_le_left _ _), hq⟩

/-- A Morse function with one critical point, of index zero, is a birth. -/
theorem isBirth_of_hasIndexAt (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 0 3) : IsBirth (Hom.mk W : L ⟶ M) := by
  obtain ⟨g, hg, hgC, -, -, -, hq⟩ :=
    exists_quadratic_of_hasIndexAt h hC (k := 0) (l := 3) rfl hi one_pos one_pos
  obtain ⟨X, χ, ρ, hS, hχ⟩ := hg.exists_isSlab hgC hq
  obtain ⟨η, D⟩ := Handle.exists_isHandleDatum hS hχ
  exact ⟨W, rfl, D.isZeroHandle⟩

/-- A Morse function with one critical point, of index one, has a belt which is an upper circle
of the function. -/
theorem exists_isBelt_of_hasIndexAt (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 1 2) :
    ∃ γ : C(Circle, M.carrier), IsBelt (Hom.mk W : L ⟶ M) γ ∧
      IsUpperCircle (𝓡∂ (2 + 1)) f p (W.outEnd.comp γ) := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_singleton p)
  have hfpb : f p < b := (h.mem_Ioo p fun hb =>
    ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint p).1 (h.isInteriorPoint hp) hb).2
  obtain ⟨δ, hδ⟩ := hi.1
  obtain ⟨ε, hε, R, hR, hδc, hfδ, htr⟩ := hδ.exists_transfer
  have hn : ∀ u, R • (discBoundary u : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun u => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_discBoundary, mul_one,
      Real.norm_of_nonneg hR.le]
  have hbc : ∀ r : ℝ, Continuous fun u => r • (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    fun r => (continuous_const_smul r).comp
      (continuous_subtype_val.comp continuous_discBoundary)
  let σ : C(Circle, W.carrier) := ⟨fun u => δ (R • (discBoundary u : EuclideanSpace ℝ (Fin 2))),
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => R • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
        (hδc _ (hn u)) (hbc R).continuousAt⟩
  have hσ : ∀ u, f p < f (σ u) := fun u => hfδ _ (hn u) fun e => by
    have h1 := congrArg norm e
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hR.le, norm_zero] at h1
    exact hR.ne' h1
  obtain ⟨u₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (h.contMDiff.continuous.comp σ.continuous).continuousOn
  obtain ⟨η, hη, hση⟩ : ∃ η : ℝ, 0 < η ∧ ∀ u, f p + η ≤ f (σ u) :=
    ⟨f (σ u₀) - f p, sub_pos.2 (hσ u₀), fun u => by
      have : f (σ u₀) ≤ f (σ u) := hmin (mem_univ u)
      linarith⟩
  obtain ⟨g, hg, hgC, hgp, hlt, hle, hq⟩ :=
    exists_quadratic_of_hasIndexAt h hC (k := 1) (l := 2) rfl hi
      (show 0 < η / 4 by positivity) hε
  obtain ⟨hgδ, hgR⟩ := htr g hgp hle
  obtain ⟨γ, hbelt, hγ⟩ := exists_isBelt_isUpperCircle hg hgC hq
  -- the circle of the end to which the given circle flows
  obtain ⟨X, χ, ρ, hS, -⟩ := hg.exists_isSlab hgC hq
  obtain ⟨r, hr⟩ := exists_flowLine_outEnd hS
  have hclose : ∀ x, f x - η / 4 < g x ∧ g x < f x + η / 4 := fun x => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hlt x)
    constructor <;> linarith
  have hσg : ∀ u, f p + 3 * η / 4 ≤ g (σ u) := fun u => by
    linarith [(hclose (σ u)).1, hση u]
  have hσg' : ∀ u, g p < g (σ u) := fun u => by linarith [hσg u]
  let γ' : C(Circle, M.carrier) :=
    r.comp ⟨fun u => ⟨σ u, hσg' u⟩, σ.continuous.subtype_mk hσg'⟩
  have hflow : SameCircleOn {x | f p + 3 * η / 4 ≤ g x} σ (W.outEnd.comp γ') :=
    sameCircleOn_outEnd_of_flowLine hS hσg fun u => hr ⟨σ u, hσg' u⟩
  have hsmall : ∀ {F : W.carrier → ℝ}, (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      v ≠ 0 → F p < F (δ v)) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c : C(Circle, W.carrier),
      (∀ u, c u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      SameCircleOn {x | F p < F x} c σ := fun {F} hF => by
    filter_upwards [Ioc_mem_nhdsGT hR] with s hs
    refine ⟨⟨fun u => δ (s • (discBoundary u : EuclideanSpace ℝ (Fin 2))),
      continuous_iff_continuousAt.2 fun u =>
        ContinuousAt.comp (f := fun u => s • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
          (hδc _ (mem_closedBall_zero_iff.2 ?_)) (hbc s).continuousAt⟩, fun u => rfl,
      sameCircleOn_of_radial hδc hF hs ⟨hR, le_rfl⟩ (fun u => rfl) fun u => rfl⟩
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hs.1.le]
    exact hs.2
  have hsub : {x | f p + 3 * η / 4 ≤ g x} ⊆ {x | g p < g x} ∩ {x | f p < f x} :=
    fun x (hx : f p + 3 * η / 4 ≤ g x) =>
      ⟨show g p < g x by linarith, show f p < f x by linarith [(hclose x).2]⟩
  have hgpc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g p := hgC.ge (mem_singleton p)
  have hsame : SameCircle γ' γ := sameCircle_of_isUpperCircle hg hgC
    (hasIndexAt_of_hasQuadraticChart hq)
    (IsUpperCircle.of_sameCircleOn (σ := σ) ⟨δ, hgδ, hsmall hgR⟩
      (hflow.mono fun x hx => (hsub hx).1)) hγ
  exact ⟨γ, hbelt, IsUpperCircle.of_sameCircleOn (σ := σ) ⟨δ, hδ, hsmall hfδ⟩
    ((hflow.mono fun x hx => (hsub hx).2).trans
      (hsame.sameCircleOn W.outEnd fun y => by
        show f p < f (W.outEnd y)
        rw [show f (W.outEnd y) = b from h.isPart_id.apply_outEnd y]
        exact hfpb))⟩

/-- **The piece of a slab.**  A Morse function with one critical point has a piece. -/
theorem exists_isSlabPiece (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) :
    ∃ P : Piece (Hom.mk W : L ⟶ M), IsSlabPiece W f p P := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_singleton p)
  obtain ⟨k, l, hkl, hi⟩ := exists_hasIndexAt h.contMDiff (h.nondegenerate p hp)
  rw [finrank_euclideanSpace_fin] at hkl
  have hC' := criticalPoints_reverse hC (a + b)
  have hi' := hi.const_sub (a + b)
  obtain rfl : l = 3 - k := by omega
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact ⟨.zero (isBirth_of_hasIndexAt h hC hi), rfl, hi,
      fun γ hγ => by simp [Piece.inCircle] at hγ, fun γ hγ => by simp [Piece.outCircle] at hγ⟩
  · obtain ⟨γ, hb, hγ⟩ := exists_isBelt_of_hasIndexAt h hC hi
    refine ⟨.one γ hb, rfl, hi, fun γ' hγ' => by simp [Piece.inCircle] at hγ', fun γ' hγ' => ?_⟩
    obtain rfl : γ = γ' := by simpa [Piece.outCircle] using hγ'
    exact hγ
  · obtain ⟨γ, hb, hγ⟩ := exists_isBelt_of_hasIndexAt h.reverse hC' hi'
    refine ⟨.two γ hb, rfl, hi, fun γ' hγ' => ?_, fun γ' hγ' => by
      simp [Piece.outCircle] at hγ'⟩
    obtain rfl : γ = γ' := by simpa [Piece.inCircle] using hγ'
    exact hγ.neg_of_const_sub
  · exact ⟨.three (isBirth_of_hasIndexAt h.reverse hC' hi'), rfl, hi,
      fun γ hγ => by simp [Piece.inCircle] at hγ, fun γ hγ => by simp [Piece.outCircle] at hγ⟩

/-- Two pieces of one function at its critical point have the same index and the same circles, so
the same value. -/
theorem Rules.el_eq_el_of_isSlabPiece {D : Type*} [Category D] (R : Rules D) {x : L ⟶ M}
    {P Q : Piece x} (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) (hP : IsSlabPiece W f p P)
    (hQ : IsSlabPiece W f p Q) : R.el P = R.el Q := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_singleton p)
  have hPi := P.index_le_three
  have hQi := Q.index_le_three
  have hidx : P.index = Q.index := (hP.hasIndexAt.unique h.contMDiff (h.isInteriorPoint hp) hp
    hQ.hasIndexAt (by rw [finrank_euclideanSpace_fin]; omega)
    (by rw [finrank_euclideanSpace_fin]; omega)).1
  refine R.el_congr P Q hidx ?_ ?_ <;> rcases P with _ | ⟨γ, hb⟩ | ⟨γ, hb⟩ | _ <;>
    rcases Q with _ | ⟨γ', hb'⟩ | ⟨γ', hb'⟩ | _ <;> simp [Piece.index] at hidx <;>
    simp only [Piece.inCircle, Piece.outCircle] <;> first | exact Option.Rel.none | skip
  · refine Option.Rel.some (sameCircle_of_isUpperCircle (W := W.reverse) h.reverse
      (criticalPoints_reverse hC (a + b)) (hP.hasIndexAt.const_sub (a + b)) ?_ ?_)
    · have h1 := (hP.inCircle γ rfl).add_const (a + b)
      rwa [show (fun x => -f x + (a + b)) = fun x => a + b - f x from funext fun x => by ring]
        at h1
    · have h1 := (hQ.inCircle γ' rfl).add_const (a + b)
      rwa [show (fun x => -f x + (a + b)) = fun x => a + b - f x from funext fun x => by ring]
        at h1
  · exact Option.Rel.some (sameCircle_of_isUpperCircle h hC hP.hasIndexAt (hP.outCircle γ rfl)
      (hQ.outCircle γ' rfl))

end BordismPresentation.Surgery
