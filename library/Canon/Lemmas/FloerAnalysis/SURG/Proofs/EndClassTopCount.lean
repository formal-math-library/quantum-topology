/-
The triangles at the tops of a step are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTriangle

/-!
# The count at the tops of a step

The regions of windows of three crossings are triangles with straight sides in disjoint charts, so
once the linearised equation of a triangle is Fredholm with the index of the class their product
is counted oddly in an admissible multi-diagram.  As its class lists the domains at the tops of a
step, the product of the tops has coefficient one at the third top.

## Main results

* `FloerAnalysis.Surgery.hasOddCountAt_topRegion`: the odd count at the windows.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_stepTriangle_coefficient`: the
  coefficient of a step.
-/

noncomputable section

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Topology ENNReal Real TensorProduct

namespace FloerAnalysis.Surgery

open Isotopy (wave)

variable {N : ℕ} {M : MultiDiagram N} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The count at the windows**, at points dense outside the regions and off the three
families. -/
theorem hasOddCountAt_topRegion (Δ : MultiAnalyticData M) (hadm : M.IsAdmissible) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    {G : Fin M.d → ℝ × ℝ → M.Surface} {u q p φ₁ φ₂ ρ : Fin M.d → ℝ} {g h : Fin M.d → ℝ → ℝ}
    (W : ∀ k, IsTopWindow (G k) (M.curve i) (M.curve j) (M.curve l) k (u k) (q k) (p k) (φ₁ k)
      (φ₂ k) (ρ k) (g k) (h k))
    (hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j)
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t)
    {θ : M.Generator i j} {θ' : M.Generator j l} {θ'' : M.Generator i l}
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)))
    (hθ' : θ'.1 = SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)))
    (hθ'' : θ''.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (q k)))
    {P : Set M.Surface} (hwP : range M.w ⊆ P) (hdense : (topRegion G u q p g h)ᶜ ⊆ closure P)
    (hPX : Disjoint P (topRegion G u q p g h))
    (hoff : ∀ x ∈ P, x ∉ circleSet (M.curve i) ∧ x ∉ circleSet (M.curve j) ∧
      x ∉ circleSet (M.curve l)) :
    HasOddCountAt Δ i j l θ.1 θ'.1 θ''.1 P := by
  intro J hJ hlim L hL hLlim
  obtain ⟨Φ, Ψ, χ, σa, σb, σc, La, Lb, Lc, hR, hdR, hχ, hsrc, he, hsa, hsb, hsc, hx, hy, hv⟩ :=
    exists_topRegions (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
      (M.isCurveFamily_curve l) (M.pair i j hij).crosses (M.pair i l hil).crosses
      (M.pair j l hjl).crosses W hdisj hpos
  have sA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve i) :=
    fun z h1 h2 => ⟨_, fun k => hsa k z h1 h2, rfl⟩
  have sB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve j) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsb k z h1 h2 h3, rfl⟩
  have sC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve l) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsc k z h1 h2 h3, rfl⟩
  have hPK : ∀ x ∈ P, ∀ k, x ∉ Isotopy.strandRegion (G k) (u k) (q k) (p k) (g k) (h k) :=
    fun x hx k hk => disjoint_left.1 hPX hx (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨u₀, hu, huniq⟩ := setOf_smallTriangle_eq (a := range ∘ M.curve i)
    (b := range ∘ M.curve j) (c := range ∘ M.curve l) hR sA sB sC
    (hθ.trans (congrArg _ (funext hx))) (hθ'.trans (congrArg _ (funext hy)))
    (hθ''.trans (congrArg _ (funext hv))) hdR hdense (fun x hx => (hoff x hx).1)
    (fun x hx => (hoff x hx).2.1) (fun x hx => (hoff x hx).2.2) hPK
  obtain ⟨-, -, h₀, -⟩ := huniq.superset rfl
  obtain ⟨hr₁, hr₂, hr₃⟩ := MultiAnalyticData.meetsEveryRegion_smallTriangles
    (D := M) (i := i) (j := j) (l := l) hjl hR hdR
    (fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hsb k z h1 h2 h3⟩)
    (fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hsc k z h1 h2 h3⟩) hdense
  exact Δ.eventually_odd_edgeTurns (x := θ) (y := θ') (v := θ'') hij hjl hil hr hr' hfred hindex
    hR hdR hχ hsrc h₀ hu hadm hwP
    (fun x hx k => ⟨fun e => (hoff x hx).1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff x hx).2.1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff x hx).2.2 (mem_iUnion.2 ⟨k, e⟩)⟩)
    hr₁ hr₂ hr₃ huniq hJ hlim hL hLlim he

namespace WindingFrame.IsLongitudeBand

/-- **The coefficient of a step.**  In an admissible multi-diagram with the three families of a
step, once the linearised equation of a triangle is Fredholm with the index of the class, for
paths near the complex structure the product of the first two tops has coefficient one at the
third in every generic set of families. -/
theorem exists_stepTriangle_coefficient {F : WindingFrame M.Surface M.d} {κ : ℝ}
    {L : ℝ × ℝ → M.Surface} (hL : F.IsLongitudeBand κ L) (hadm : M.IsAdmissible) (a b : ℕ)
    {e ψ c η A φ ρ : ℝ} (he : |e| ≤ 1 / 128) (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo 0 ρ)
    (hA : A ∈ Ioo 0 ρ) (hρ : ρ < 1)
    (hρ₀ : ρ ≤ windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hρ₁ : ρ ≤ 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hφ : |φ| < 1 / 4) (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2)
    (hηs : η ≤ 1 - stepTurns (-(11 / 32))) {i j l : Fin N} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hi : M.curve i = F.winding a (b + 1))
    (hj : M.curve j = F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
    (hl : M.curve l =
      F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ)))
    (hw : ∀ m, M.w m = F.wPoint) :
    ∃ (u p φ₁ φ₂ : Fin M.d → ℝ) (g : Fin M.d → ℝ → ℝ),
      (∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (M.curve i) (M.curve j) (M.curve l) k (u k)
        φ (p k) (φ₁ k) (φ₂ k) ρ (g k) (wave (A * Real.cos φ, -(A * Real.sin φ)))) ∧
      ∃ (θ : M.Generator i j) (θ' : M.Generator j l) (θ'' : M.Generator i l),
        θ.1 = SymmetricProductSpace.mk (fun k => M.curve i k (Circle.exp (u k))) ∧
        θ'.1 = SymmetricProductSpace.mk (fun k => M.curve j k (Circle.exp (p k))) ∧
        θ''.1 = SymmetricProductSpace.mk (fun k => M.curve i k (Circle.exp φ)) ∧
        ∀ Δ : MultiAnalyticData M, 2 < r → r ≠ ⊤ →
          HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 r →
          HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 r →
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
            ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
              IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
              IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
              IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
              ∀ Q, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
                  (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
                ∃ K, Q K ∧ triangleMap (range ∘ M.curve i) (range ∘ M.curve j)
                  (range ∘ M.curve l) M.w K (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1)
                    θ'' = 1 := by
  obtain ⟨u, p, φ₁, φ₂, g, hW, θ, θ', θ'', X, ψ₀, u₀, hθ, hθ', hθ'', hX, hXc, hXw, -, -, -, -,
    hcoef⟩ := hL.exists_stepTriangle a b he hc hη hA hρ hρ₀ hρ₁ hφ hψ hψ' hηs hij hil hjl hi hj
      hl hw
  refine ⟨u, p, φ₁, φ₂, g, hW, θ, θ', θ'', hθ, hθ', hθ'', fun Δ hr hr' hfred hindex => ?_⟩
  -- the lower graph is positive after the middle crossing
  have hpos : ∀ k, ∀ t ∈ Ioc φ (p k), 0 < wave (A * Real.cos φ, -(A * Real.sin φ)) t := by
    intro k t ht
    have W := hW k
    have hh : ∀ s, wave (A * Real.cos φ, -(A * Real.sin φ)) s = A * Real.sin (s - φ) :=
      fun s => by simp [wave, Real.sin_sub]; ring
    have h2 : 0 < Real.sin (φ₂ k - φ) := pos_of_mul_pos_right
      ((hh _).symm ▸ W.right.1.trans W.right.2.1) hA.1.le
    have hp : φ < p k := W.strand.lt_right
    have hlt : φ₂ k - φ < π := by
      by_contra hcon
      rw [← Real.sin_sub_two_pi] at h2
      have h3 : φ₂ k - φ - 2 * π ≤ 0 := by linarith [W.turn, W.lt_left, W.strand.lt_left]
      have h4 : -π ≤ φ₂ k - φ - 2 * π := by linarith [not_lt.1 hcon]
      exact absurd h2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le h3 h4).not_gt
    rw [hh]
    exact mul_pos hA.1 (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2, W.lt_right]))
  set P : Set M.Surface := {x | x ∉ X ∧ x ∉ circleSet (M.curve i) ∧ x ∉ circleSet (M.curve j) ∧
    x ∉ circleSet (M.curve l)}
  have hsub : ∀ {a : Fin N} {x : M.Surface}, x ∈ circleSet (M.curve a) →
      x ∈ ⋃ i, ⋃ c, range (M.curve i c) := fun h =>
    let ⟨c, hc⟩ := mem_iUnion.1 h
    mem_iUnion₂.2 ⟨_, c, hc⟩
  have hPd : Xᶜ ⊆ closure P :=
    (M.dense_compl_curves.open_subset_closure_inter hXc.isOpen_compl).trans <| closure_mono
      fun x hx => ⟨hx.1, fun h => hx.2 (hsub h), fun h => hx.2 (hsub h), fun h => hx.2 (hsub h)⟩
  have hPw : range M.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun h => disjoint_left.1 hXw h (mem_range_self m), M.w_notMem m i, M.w_notMem m j,
      M.w_notMem m l⟩
  have hPX : Disjoint P X := disjoint_left.2 fun x hx hx' => hx.1 hx'
  refine (hcoef P hPw hPX hPd fun x hx => hx.2).2 Δ ?_
  exact hasOddCountAt_topRegion Δ hadm hij hjl hil hr hr' hfred hindex hW hL.windingBand_disjoint
    hpos hθ hθ' hθ'' hPw (hX ▸ hPd) (hX ▸ hPX) fun x hx => hx.2

end WindingFrame.IsLongitudeBand

end FloerAnalysis.Surgery

end
