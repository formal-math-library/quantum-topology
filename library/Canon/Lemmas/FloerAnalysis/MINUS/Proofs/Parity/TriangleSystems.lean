/-
Three systems through a common tuple, the third pushed off it along one of the other two.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.PlanarPush
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.StraightTriple
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# Three pushed systems

Three cut systems through a common tuple, whose lines follow one another counterclockwise at its
entries, are carried to a Riemann surface.  About each entry there are coordinates in which they
are the axes and the diagonal.  Two diffeomorphisms supported there push the diagonals to one curve:
one keeps the circles of the second system, the other those of the first.  So each pair of the three
resulting families is the image of a pair of systems, and near each entry the three bound a small
triangle.

## Main definitions

* `FloerAnalysis.MinusParity.IsPushedTriple θ a b c G g`: the families near the entries.

## Main results

* `FloerAnalysis.MinusParity.exists_pushedTriple`: the three families and the three maps.
-/

noncomputable section

open Set Function Filter Topology Metric Canon HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.MinusParity

open HS (bandArea)

/-! ### Orientation -/

/-- The area changes sign with the order of the vectors. -/
theorem area_swap {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F) (p : F)
    (u v : EuclideanSpace ℝ (Fin 2)) : area o p v u = -area o p u v := by
  rw [area, area, show ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 by ext i; fin_cases i <;> rfl,
    AlternatingMap.map_swap _ _ (by decide)]

section Transfer

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {C : Target} {o : ManifoldOrientation (𝓡 2) F}
  {e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface}

/-- A positive map keeps the sign of an area. -/
theorem IsPositive.mul_signedArea_pos (he : IsPositive o e) {p : F}
    {u v : EuclideanSpace ℝ (Fin 2)} (h : area o p u v ≠ 0) :
    0 < area o p u v * signedArea (differential (𝓡 2) 𝓘(ℝ, ℂ) e p u)
      (differential (𝓡 2) 𝓘(ℝ, ℂ) e p v) := by
  rcases h.lt_or_gt with h | h
  · have := he p v u (by rw [area_swap]; linarith)
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
    refine mul_pos_of_neg_of_neg h ?_
    rw [signedArea]
    linarith
  · have := he p u v h
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
    refine mul_pos h ?_
    rw [signedArea]
    linarith

/-- A positive map stays positive after a map of the surface with positive Jacobian. -/
theorem IsPositive.trans_surface (he : IsPositive o e)
    {g : C.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface}
    (hg : ∀ x, 0 < signedArea (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x (1 : ℂ))
      (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x Complex.I)) :
    IsPositive o (e.trans g) := by
  intro p u v huv
  rw [show differential (𝓡 2) 𝓘(ℝ, ℂ) (⇑(e.trans g)) p =
      (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e p)).comp (differential (𝓡 2) 𝓘(ℝ, ℂ) e p) from
    mfderiv_comp p (g.contMDiff.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _)]
  set L : ℂ →L[ℝ] ℂ := differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e p)
  set u' : ℂ := differential (𝓡 2) 𝓘(ℝ, ℂ) e p u
  set v' : ℂ := differential (𝓡 2) 𝓘(ℝ, ℂ) e p v
  have h0 : 0 < (conj u' * v').im := he p u v huv
  show 0 < (conj (L u') * L v').im
  have h1 := signedArea_clm L u' v'
  have h2 : 0 < signedArea (L 1) (L Complex.I) := hg (e p)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
  rw [signedArea] at h1
  rw [signedArea.eq_1 u' v'] at h1
  nlinarith [mul_pos (show 0 < u'.re * v'.im - u'.im * v'.re by linarith) h2]

/-- A simple closed curve read on the Riemann surface as a smoothly embedded circle. -/
theorem exists_circle_image (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) (α : SimpleClosedCurve (𝓡 2) F) :
    ∃ c : Circle → C.Surface,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c = e '' α.range := by
  have := SmoothEmbedding.isManifold_real C.Surface
  have : T2Space F := e.toHomeomorph.symm.t2Space
  obtain ⟨g, hg, hgr⟩ := MOV.exists_circle α
  refine ⟨e ∘ g, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (e.contMDiff.comp hg.contMDiff) (e.injective.comp hg.isEmbedding.injective) fun u => ?_,
    by rw [range_comp, hgr]⟩
  rw [mfderiv_comp u (e.mdifferentiable (by simp) _) (hg.contMDiff.mdifferentiableAt (by simp))]
  exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
    (hg.isImmersion.injective_mfderiv (by simp) u)

/-- The velocity of a circle over the image of a curve is a multiple of the image of the velocity
of the curve. -/
theorem exists_velocity_eq (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) {α : SimpleClosedCurve (𝓡 2) F}
    {c : Circle → C.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hr : range c = e '' α.range) (s : Circle) :
    ∃ u μ : ℝ, μ ≠ 0 ∧ e (α u) = c s ∧ HeegaardFloer.velocity c s =
      μ • (differential (𝓡 2) 𝓘(ℝ, ℂ) e (α u) (α.velocity u) : ℂ) := by
  have : T2Space F := e.toHomeomorph.symm.t2Space
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  set t : ℝ := θ / (2 * π)
  have ht : 2 * π * t = θ := mul_div_cancel₀ _ (by positivity)
  have hrange : (circleCurve e hc).range = α.range :=
    e.injective.image_injective ((image_range_circleCurve e hc).trans hr)
  obtain ⟨u, k, hk, hu, hv⟩ := SimpleClosedCurve.exists_velocity_eq_smul hrange t
  have hd := differential_velocity_circleCurve e hc t
  rw [hv, map_smul, ← hu, ht] at hd
  refine ⟨u, (2 * π)⁻¹ * k, mul_ne_zero (by positivity) hk, ?_, ?_⟩
  · rw [hu]
    show e (e.symm (c (Circle.exp (2 * π * t)))) = _
    rw [e.apply_symm_apply, ht]
  · rw [mul_smul, hd]
    exact (inv_smul_smul₀ (by positivity : (2 * π : ℝ) ≠ 0) _).symm

/-- Transverse curves have crossing images. -/
theorem crosses_of_isTransverse {n : ℕ} {α β : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : ∀ i j, (α i).IsTransverse (β j)) (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)
    {a b : Fin n → Circle → C.Surface}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (har : ∀ i, range (a i) = e '' (α i).range)
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbr : ∀ i, range (b i) = e '' (β i).range) : CurveFamily.Crosses a b := by
  intro i j s t hst
  obtain ⟨u, μ, hμ, hu, hus⟩ := exists_velocity_eq e (ha i) (har i) s
  obtain ⟨v, ν, hν, hv, hvt⟩ := exists_velocity_eq e (hb j) (hbr j) t
  have huv : α i u = β j v := e.injective (hu.trans (hst.trans hv.symm))
  rw [← huv] at hvt
  have hspan := h i j u v huv
  set p := (α i).velocity u
  set q := (β j).velocity v
  set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e (α i u)
  have hA : Surjective A := ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).2
  have hcomb : ∀ z : ℂ, ∃ x y : ℝ, x • (A p : ℂ) + y • (A q : ℂ) = z := fun z => by
    obtain ⟨w, hw⟩ := hA z
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 (hspan.ge (Submodule.mem_top (x := w)))
    exact ⟨x, y, hw ▸ by rw [← hxy, map_add, map_smul, map_smul]⟩
  obtain ⟨x, y, hxy⟩ := hcomb 1
  obtain ⟨x', y', hxy'⟩ := hcomb Complex.I
  rw [hus, hvt]
  set P : ℂ := A p
  set Q : ℂ := A q
  intro h0
  have h1 : (x * y' - y * x') * (P.re * Q.im - P.im * Q.re) = 1 := by
    have a1 := congrArg Complex.re hxy
    have a2 := congrArg Complex.im hxy
    have a3 := congrArg Complex.re hxy'
    have a4 := congrArg Complex.im hxy'
    simp at a1 a2 a3 a4
    calc (x * y' - y * x') * (P.re * Q.im - P.im * Q.re)
        = (x * P.re + y * Q.re) * (x' * P.im + y' * Q.im) -
          (x * P.im + y * Q.im) * (x' * P.re + y' * Q.re) := by ring
      _ = 1 := by rw [a1, a2, a3, a4]; ring
  have h2 : μ * ν * (P.re * Q.im - P.im * Q.re) = 0 := by
    simp at h0
    linear_combination h0
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exact mul_ne_zero hμ hν h2
  · rw [h2, mul_zero] at h1
    exact zero_ne_one h1

/-- The lines of three curves that follow one another counterclockwise at a point do so after a
positive map. -/
theorem signedArea_turn_neg (he : IsPositive o e) {α β γ : SimpleClosedCurve (𝓡 2) F}
    {a b c : Circle → C.Surface} (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (har : range a = e '' α.range) (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hbr : range b = e '' β.range) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcr : range c = e '' γ.range) {p : F}
    (hturn : ∀ r s t, α r = p → β s = p → γ t = p →
      turn o p (α.velocity r) (β.velocity s) (γ.velocity t) < 0)
    {r s t : Circle} (hr : a r = e p) (hs : b s = e p) (ht : c t = e p) :
    signedArea (HeegaardFloer.velocity a r) (HeegaardFloer.velocity b s) *
      signedArea (HeegaardFloer.velocity b s) (HeegaardFloer.velocity c t) *
      signedArea (HeegaardFloer.velocity c t) (HeegaardFloer.velocity a r) < 0 := by
  obtain ⟨r', μ, hμ, h1, ea⟩ := exists_velocity_eq e ha har r
  obtain ⟨s', ν, hν, h2, eb⟩ := exists_velocity_eq e hb hbr s
  obtain ⟨t', ξ, hξ, h3, ec⟩ := exists_velocity_eq e hc hcr t
  have p1 : α r' = p := e.injective (h1.trans hr)
  have p2 : β s' = p := e.injective (h2.trans hs)
  have p3 : γ t' = p := e.injective (h3.trans ht)
  have hneg := hturn r' s' t' p1 p2 p3
  rw [p1] at ea
  rw [p2] at eb
  rw [p3] at ec
  rw [turn] at hneg
  obtain ⟨⟨n1, n2⟩, n3⟩ : (area o p (α.velocity r') (β.velocity s') ≠ 0 ∧
      area o p (β.velocity s') (γ.velocity t') ≠ 0) ∧
      area o p (γ.velocity t') (α.velocity r') ≠ 0 := by
    simpa [mul_eq_zero, not_or] using hneg.ne
  have k1 := he.mul_signedArea_pos n1
  have k2 := he.mul_signedArea_pos n2
  have k3 := he.mul_signedArea_pos n3
  rw [ea, eb, ec]
  set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e p
  set P : ℂ := A (α.velocity r')
  set Q : ℂ := A (β.velocity s')
  set R : ℂ := A (γ.velocity t')
  have hprod : signedArea P Q * signedArea Q R * signedArea R P < 0 := by
    have h123 := mul_pos (mul_pos k1 k2) k3
    by_contra hle
    nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hneg.le, not_lt.1 hle⟩)]
  have e1 : signedArea (μ • P) (ν • Q) * signedArea (ν • Q) (ξ • R) * signedArea (ξ • R) (μ • P) =
      (μ * ν * ξ) ^ 2 * (signedArea P Q * signedArea Q R * signedArea R P) := by
    simp [signedArea]
    ring
  rw [e1]
  exact mul_neg_of_pos_of_neg (by positivity) hprod

end Transfer

/-! ### Implants -/

section Implant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- The differential of a map of the plane is its derivative in the chart at the point. -/
theorem mfderiv_plane {G : ℝ × ℝ → S} {q : ℝ × ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G q) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G q v : ℂ) =
      fderiv ℝ (fun r => chartAt ℂ (G q) (G r)) q v := by
  rw [hG.mfderiv]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

variable {n : ℕ} {G : Fin n → ℝ × ℝ → S} {g : Fin n → S → ℝ × ℝ}

/-- **A move of the plane in all coordinate domains.**  Its implant is a diffeomorphism with
positive Jacobian, the identity outside the domains. -/
theorem exists_implants (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i))
    (ho : ∀ i, IsOpen (range (G i))) (hg : ∀ i q, g i (G i q) = q)
    (hgs : ∀ i, ∀ x ∈ range (G i), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (g i) x)
    (hd : Pairwise fun i j => Disjoint (range (G i)) (range (G j)))
    (hpos : ∀ i q, 0 < bandArea (G i) (G i q) q) {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : IsPlanarMove Φ) :
    ∃ f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, (∀ i q, f (G i q) = G i (Φ q)) ∧
      (∀ x ∉ ⋃ i, range (G i), f x = x) ∧
      ∀ x, 0 < signedArea (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (1 : ℂ))
        (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x Complex.I) := by
  classical
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨k, hk, hkl, hkr⟩ := hΦ.exists_inverse
  have hone : ∀ i, ∃ f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, (∀ q, f (G i q) = G i (Φ q)) ∧
      ∀ x ∉ G i '' closedBall 0 5, f x = x := fun i => by
    obtain ⟨φ, -, hφ⟩ := Manifold.exists_diffeomorph_implant (V := ℝ) (hG i) (ho i) (hg i) (hgs i)
      (isCompact_closedBall (0 : ℝ × ℝ) 5) (h := fun p => Φ p.2) (hΦ.contDiff.comp contDiff_snd)
      (fun _ => hΦ.eq_self) fun _ => ⟨k, hk, hkl, hkr⟩
    exact ⟨φ 0, fun q => by rw [hφ, Manifold.implant_apply (hg i)],
      fun x hx => by rw [hφ, Manifold.implant_of_notMem_image (hg i) hΦ.eq_self hx]⟩
  choose f hf hf' using hone
  have hcomp : ∀ s : Finset (Fin n), ∃ F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ i ∈ s, ∀ q, F (G i q) = G i (Φ q)) ∧
      ∀ x, (∀ i ∈ s, x ∉ G i '' closedBall 0 5) → F x = x := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨Diffeomorph.refl _ _ _, fun i hi => by simp at hi, fun x _ => rfl⟩
    | @insert j s hj ih =>
      obtain ⟨F, hF, hF'⟩ := ih
      refine ⟨F.trans (f j), fun i hi q => ?_, fun x hx => ?_⟩
      · show f j (F (G i q)) = _
        rcases Finset.mem_insert.1 hi with rfl | his
        · rw [hF' _ fun l hl hm => disjoint_left.1 (hd (show i ≠ l from fun e => hj (e ▸ hl)))
            (mem_range_self q) (image_subset_range _ _ hm), hf]
        · rw [hF i his, hf' j _ fun hm => disjoint_left.1
            (hd (show i ≠ j from fun e => hj (e ▸ his))) (mem_range_self _)
            (image_subset_range _ _ hm)]
      · show f j (F x) = _
        rw [hF' x fun i hi => hx i (Finset.mem_insert_of_mem hi),
          hf' j x (hx j (Finset.mem_insert_self j s))]
  obtain ⟨F, hF, hF'⟩ := hcomp Finset.univ
  refine ⟨F, fun i q => hF i (Finset.mem_univ i) q,
    fun x hx => hF' x fun i _ hm => hx (mem_iUnion.2 ⟨i, image_subset_range _ _ hm⟩), fun x => ?_⟩
  by_cases hx : x ∈ ⋃ i, range (G i)
  · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hx
    have hGd : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G i) r := fun r =>
      (hG i).mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ q :=
      hΦ.contDiff.contMDiff.mdifferentiableAt (by simp)
    have hsame : ⇑F ∘ G i = G i ∘ Φ := funext fun r => hF i (Finset.mem_univ i) r
    have hd1 := mfderiv_comp q (F.mdifferentiable (by simp) _) (hGd q)
    rw [hsame, mfderiv_comp q (hGd _) hΦd, mfderiv_eq_fderiv] at hd1
    set L : ℂ →L[ℝ] ℂ := differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (G i q)
    set M : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G i) q
    set M' : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G i) (Φ q)
    have hLM : ∀ v, L (M v) = M' (fderiv ℝ Φ q v) := fun v => (DFunLike.congr_fun hd1 v).symm
    have hM : 0 < signedArea (M (1, 0)) (M (0, 1)) := by
      have := hpos i q
      rwa [bandArea, ← mfderiv_plane (hGd q), ← mfderiv_plane (hGd q)] at this
    have hM' : 0 < signedArea (M' (1, 0)) (M' (0, 1)) := by
      have := hpos i (Φ q)
      rwa [bandArea, ← mfderiv_plane (hGd _), ← mfderiv_plane (hGd _)] at this
    have e1 := signedArea_clm L (M (1, 0)) (M (0, 1))
    rw [hLM, hLM, Isotopy.signedArea_map M'] at e1
    show 0 < signedArea (L 1) (L Complex.I)
    have := mul_pos (hΦ.det_pos q) hM'
    rw [e1] at this
    exact pos_of_mul_pos_right this hM.le
  · have hK : IsClosed (⋃ i, G i '' closedBall (0 : ℝ × ℝ) 5) :=
      isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (hG i).continuous).isClosed
    have hev : ⇑F =ᶠ[𝓝 x] id :=
      eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hx
        (iUnion_mono (fun i => image_subset_range _ _) h))
        fun y hy => hF' y fun i _ hm => hy (mem_iUnion.2 ⟨i, hm⟩)
    show 0 < signedArea (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑F) x (1 : ℂ) : ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑F) x Complex.I : ℂ)
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < signedArea (1 : ℂ) Complex.I
    simp [signedArea]

omit [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace S] in
/-- The image of a set under a map that reads as `Φ` in the coordinate domains and fixes the
other points. -/
theorem image_eq_of_implants {f : S → S} {Φ : ℝ × ℝ → ℝ × ℝ} (hf : ∀ i q, f (G i q) = G i (Φ q))
    (hf' : ∀ x ∉ ⋃ i, range (G i), f x = x) {X : Set S} {P : Fin n → Set (ℝ × ℝ)}
    (hP : ∀ i q, G i q ∈ X ↔ q ∈ P i) :
    f '' X = (X \ ⋃ i, range (G i)) ∪ ⋃ i, G i '' (Φ '' P i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h : x ∈ ⋃ i, range (G i)
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, Φ q, mem_image_of_mem Φ ((hP i q).1 hx), (hf i q).symm⟩)
    · rw [hf' x h]
      exact Or.inl ⟨hx, h⟩
  · rintro (⟨hy, h⟩ | h)
    · exact ⟨y, hy, hf' y h⟩
    · obtain ⟨i, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨G i q, (hP i q).2 hq, hf i q⟩

end Implant

/-! ### The pushed triple -/

/-- Three families near the entries of a tuple: in disjoint positive coordinate domains the first
two are the axes and, over `[-θ, 2 θ]`, the third is the translate of the diagonal by `θ`. -/
structure IsPushedTriple {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {n : ℕ} (θ : ℝ) (a b c : Fin n → Circle → S) (G : Fin n → ℝ × ℝ → S)
    (g : Fin n → S → ℝ × ℝ) : Prop where
  /-- The translation is positive. -/
  pos : 0 < θ
  /-- The coordinates are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i)
  /-- The domains are open. -/
  isOpen_range : ∀ i, IsOpen (range (G i))
  /-- The coordinates have a left inverse. -/
  left_inv : ∀ i q, g i (G i q) = q
  /-- It is smooth. -/
  contMDiffAt_inv : ∀ i, ∀ x ∈ range (G i), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (g i) x
  /-- The domains are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (G i)) (range (G j))
  /-- The coordinates are positive. -/
  bandArea_pos : ∀ i q, 0 < bandArea (G i) (G i q) q
  /-- The first family is the vertical axes. -/
  mem_first : ∀ i j q, G i q ∈ range (a j) ↔ j = i ∧ q.1 = 0
  /-- The second family is the horizontal axes. -/
  mem_second : ∀ i j q, G i q ∈ range (b j) ↔ j = i ∧ q.2 = 0
  /-- The third family is the translated diagonals. -/
  mem_third : ∀ i j q, q.1 ∈ Icc (-θ) (2 * θ) →
    (G i q ∈ range (c j) ↔ j = i ∧ q.2 = q.1 - θ)

section Exists

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {C : Target} {n : ℕ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The complement of the images of a cut system is connected. -/
theorem isConnected_compl_images (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)
    {α : Fin n → SimpleClosedCurve (𝓡 2) F} (hα : IsCutSystem α)
    {a : Fin n → Circle → C.Surface} (ha : ∀ i, range (a i) = e '' (α i).range) :
    IsConnected (⋃ i, range (a i))ᶜ := by
  rw [iUnion_congr ha, ← image_iUnion,
    ← Set.image_compl_eq (show Bijective ⇑e from e.bijective)]
  exact hα.2.image _ e.continuous.continuousOn

omit [IsManifold (𝓡 2) ∞ F] in
/-- The images of a cut system are a family of curves. -/
theorem isImageFamily_of_isCutSystem (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)
    {α : Fin n → SimpleClosedCurve (𝓡 2) F} (hα : IsCutSystem α)
    {a : Fin n → Circle → C.Surface}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (har : ∀ i, range (a i) = e '' (α i).range) : IsImageFamily e α a := by
  refine ⟨Diag.isCurveFamily_of_isSmoothEmbedding ha fun i j hij => ?_, har⟩
  show Disjoint (range (a i)) (range (a j))
  rw [har, har]
  exact (Set.disjoint_image_iff e.injective).2 (hα.1 hij)

variable {o : ManifoldOrientation (𝓡 2) F}

/-- **The pushed triple.** -/
theorem exists_pushedTriple {e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface} (he : IsPositive o e)
    {α β γ : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
    (hab : IsTransversePair α β Z) (hbc : IsTransversePair β γ Z) (hac : IsTransversePair α γ Z)
    (hpts : ∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z)
    (hturn : HasOneTurn o α β γ Z) :
    ∃ (e₁ e₂ : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) (a b c : Fin n → Circle → C.Surface) (θ : ℝ)
      (G : Fin n → ℝ × ℝ → C.Surface) (g : Fin n → C.Surface → ℝ × ℝ),
      IsPositive o e₁ ∧ IsPositive o e₂ ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      IsImageFamily e α a ∧ IsImageFamily e β b ∧ IsImageFamily e₁ β b ∧ IsImageFamily e₁ γ c ∧
      IsImageFamily e₂ α a ∧ IsImageFamily e₂ γ c ∧
      CurveFamily.Crosses a b ∧ CurveFamily.Crosses b c ∧ CurveFamily.Crosses a c ∧
      IsConnected (⋃ i, range (a i))ᶜ ∧ IsConnected (⋃ i, range (b i))ᶜ ∧
      IsConnected (⋃ i, range (c i))ᶜ ∧
      (∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) ∧
      (∀ i, G i (10, -20) ∉ (⋃ j, range (a j)) ∪ (⋃ j, range (b j)) ∪ ⋃ j, range (c j)) ∧
      IsPushedTriple θ a b c G g ∧
      (∀ i, e (Z i) = G i (0, 0)) ∧ (∀ i, e₁ (Z i) = G i (θ, 0)) ∧
      ∀ i, e₂ (Z i) = G i (0, -θ) := by
  classical
  have := SmoothEmbedding.isManifold_real C.Surface
  have : T2Space F := e.toHomeomorph.symm.t2Space
  choose a ha har using fun i => exists_circle_image e (α i)
  choose b hb hbr using fun i => exists_circle_image e (β i)
  choose c₀ hc₀ hc₀r using fun i => exists_circle_image e (γ i)
  have hA := isImageFamily_of_isCutSystem e hab.left ha har
  have hB := isImageFamily_of_isCutSystem e hab.right hb hbr
  have hC₀ := isImageFamily_of_isCutSystem e hbc.right hc₀ hc₀r
  set p : Fin n → C.Surface := fun i => e (Z i)
  have hpa : ∀ i, p i ∈ range (a i) := fun i =>
    har i ▸ mem_image_of_mem e (hab.common i).1
  have hpb : ∀ i, p i ∈ range (b i) := fun i =>
    hbr i ▸ mem_image_of_mem e (hab.common i).2
  have hpc : ∀ i, p i ∈ range (c₀ i) := fun i =>
    hc₀r i ▸ mem_image_of_mem e (hbc.common i).2
  have hpinj : Injective p := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hA.isCurveFamily.disjoint hij) (hpa i) (h ▸ hpa j)
  -- the domains
  obtain ⟨W, hW, hWd⟩ := (finite_range p).t2_separation
  set other : Fin n → Set C.Surface := fun i =>
    ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (a j) ∪ range (b j) ∪ range (c₀ j)
  have hother : ∀ i, IsClosed (other i) ∧ p i ∉ other i := fun i =>
    ⟨(toFinite _).isClosed_biUnion fun j _ =>
      (((isCompact_range (hA.isCurveFamily.continuous j)).isClosed.union
        (isCompact_range (hB.isCurveFamily.continuous j)).isClosed).union
        (isCompact_range (hC₀.isCurveFamily.continuous j)).isClosed), fun h => by
      simp only [other, mem_iUnion₂, mem_union] at h
      obtain ⟨j, hj, (h | h) | h⟩ := h
      · exact disjoint_left.1 (hA.isCurveFamily.disjoint hj) h (hpa i)
      · exact disjoint_left.1 (hB.isCurveFamily.disjoint hj) h (hpb i)
      · exact disjoint_left.1 (hC₀.isCurveFamily.disjoint hj) h (hpc i)⟩
  choose ra hra using hpa
  choose sb hsb using hpb
  choose tc htc using hpc
  have hex : ∀ i, ∃ (G : ℝ × ℝ → C.Surface) (g : C.Surface → ℝ × ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G ∧ IsOpen (range G) ∧ range G ⊆ W (p i) \ other i ∧
      (∀ q, g (G q) = q) ∧ (∀ x ∈ range G, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ g x) ∧
      G 0 = b i (sb i) ∧ (∀ q, 0 < bandArea G (G q) q) ∧
      ∀ q, (G q ∈ range (a i) ↔ q.1 = 0) ∧ (G q ∈ range (b i) ↔ q.2 = 0) ∧
        (G q ∈ range (c₀ i) ↔ q.1 = q.2) := fun i =>
    exists_straightTriple ((ha i).comp_circleExp (by simp)).1 (ha i).isEmbedding.continuous
      (ha i).isEmbedding.injective ((hb i).comp_circleExp (by simp)).1
      (hb i).isEmbedding.continuous (hb i).isEmbedding.injective
      ((hc₀ i).comp_circleExp (by simp)).1 (hc₀ i).isEmbedding.continuous
      (hc₀ i).isEmbedding.injective ((hra i).trans (hsb i).symm) ((htc i).trans (hsb i).symm)
      (signedArea_turn_neg he (ha i) (har i) (hb i) (hbr i) (hc₀ i) (hc₀r i)
        (hturn i) (hra i) (hsb i) (htc i))
      ((hW (p i)).2.sdiff (hother i).1) (by rw [hsb i]; exact ⟨(hW (p i)).1, (hother i).2⟩)
  choose G g hG hGo hGV hgG hgs hG0 hGpos hGiff using hex
  have hdisj : Pairwise fun i j => Disjoint (range (G i)) (range (G j)) := fun i j hij =>
    (hWd (mem_range_self i) (mem_range_self j) (hpinj.ne hij)).mono
      ((hGV i).trans sdiff_subset) ((hGV j).trans sdiff_subset)
  have hnot : ∀ i j q, j ≠ i →
      G i q ∉ range (a j) ∪ range (b j) ∪ range (c₀ j) := fun i j q hji h =>
    (hGV i (mem_range_self q)).2 (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from hji) h)
  have hGa : ∀ i j q, G i q ∈ range (a j) ↔ j = i ∧ q.1 = 0 := fun i j q => by
    refine ⟨fun h => ?_, fun ⟨e', h⟩ => e' ▸ (hGiff i q).1.2 h⟩
    obtain rfl : j = i := by_contra fun hji => hnot i j q hji (Or.inl (Or.inl h))
    exact ⟨rfl, (hGiff j q).1.1 h⟩
  have hGb : ∀ i j q, G i q ∈ range (b j) ↔ j = i ∧ q.2 = 0 := fun i j q => by
    refine ⟨fun h => ?_, fun ⟨e', h⟩ => e' ▸ (hGiff i q).2.1.2 h⟩
    obtain rfl : j = i := by_contra fun hji => hnot i j q hji (Or.inl (Or.inr h))
    exact ⟨rfl, (hGiff j q).2.1.1 h⟩
  have hGc : ∀ i j q, G i q ∈ range (c₀ j) ↔ j = i ∧ q.1 = q.2 := fun i j q => by
    refine ⟨fun h => ?_, fun ⟨e', h⟩ => e' ▸ (hGiff i q).2.2.2 h⟩
    obtain rfl : j = i := by_contra fun hji => hnot i j q hji (Or.inr h)
    exact ⟨rfl, (hGiff j q).2.2.1 h⟩
  have hp0 : ∀ i, G i 0 = p i := fun i => (hG0 i).trans (hsb i)
  -- the two maps
  obtain ⟨θ, Φ, Ψ, hpush⟩ := exists_isTrianglePush
  obtain ⟨f₁, hf₁, hf₁', hf₁p⟩ := exists_implants hG hGo hgG hgs hdisj hGpos hpush.move_fst
  obtain ⟨f₂, hf₂, hf₂', hf₂p⟩ := exists_implants hG hGo hgG hgs hdisj hGpos hpush.move_snd
  obtain ⟨k₁, -, -, hk₁r⟩ := hpush.move_fst.exists_inverse
  obtain ⟨k₂, -, -, hk₂r⟩ := hpush.move_snd.exists_inverse
  have hfixb : ∀ j, f₁ '' range (b j) = range (b j) := fun j => by
    rw [image_eq_of_implants hf₁ hf₁' (P := fun i => {q | j = i ∧ q.2 = 0})
      fun i q => hGb i j q]
    conv_rhs => rw [← image_id (range (b j)),
      image_eq_of_implants (G := G) (f := id) (Φ := id) (fun _ _ => rfl) (fun _ _ => rfl)
        (P := fun i => {q | j = i ∧ q.2 = 0}) fun i q => hGb i j q]
    refine congrArg _ (iUnion_congr fun i => congrArg _ ?_)
    rw [image_id]
    refine Subset.antisymm ?_ fun q hq => ⟨k₁ q, ⟨hq.1, ?_⟩, hk₁r q⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq.1, (hpush.snd_eq q).trans hq.2⟩
    · rw [← hpush.snd_eq, hk₁r q]
      exact hq.2
  have hfixa : ∀ j, f₂ '' range (a j) = range (a j) := fun j => by
    rw [image_eq_of_implants hf₂ hf₂' (P := fun i => {q | j = i ∧ q.1 = 0})
      fun i q => hGa i j q]
    conv_rhs => rw [← image_id (range (a j)),
      image_eq_of_implants (G := G) (f := id) (Φ := id) (fun _ _ => rfl) (fun _ _ => rfl)
        (P := fun i => {q | j = i ∧ q.1 = 0}) fun i q => hGa i j q]
    refine congrArg _ (iUnion_congr fun i => congrArg _ ?_)
    rw [image_id]
    refine Subset.antisymm ?_ fun q hq => ⟨k₂ q, ⟨hq.1, ?_⟩, hk₂r q⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq.1, (hpush.fst_eq q).trans hq.2⟩
    · rw [← hpush.fst_eq, hk₂r q]
      exact hq.2
  set e₁ := e.trans f₁
  set e₂ := e.trans f₂
  set c : Fin n → Circle → C.Surface := fun i => f₁ ∘ c₀ i
  have hcemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i) := fun i =>
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (f₁.contMDiff.comp (hc₀ i).contMDiff) (f₁.injective.comp (hc₀ i).isEmbedding.injective)
      fun u => by
        rw [show c i = ⇑f₁ ∘ c₀ i from rfl, mfderiv_comp u (f₁.mdifferentiable (by simp) _)
          ((hc₀ i).contMDiff.mdifferentiableAt (by simp))]
        exact ((f₁.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
          ((hc₀ i).isImmersion.injective_mfderiv (by simp) u)
  have hPc : ∀ j i q, G i q ∈ range (c₀ j) ↔ q ∈ {q : ℝ × ℝ | j = i ∧ q.1 = q.2} :=
    fun j i q => hGc i j q
  have hcr : ∀ j, range (c j) = (range (c₀ j) \ ⋃ i, range (G i)) ∪
      ⋃ i, G i '' (Φ '' {q | j = i ∧ q.1 = q.2}) := fun j => by
    rw [show range (c j) = f₁ '' range (c₀ j) from range_comp f₁ (c₀ j)]
    exact image_eq_of_implants hf₁ hf₁' (hPc j)
  have hdiag : ∀ j i : Fin n, Φ '' {q : ℝ × ℝ | j = i ∧ q.1 = q.2} =
      Ψ '' {q : ℝ × ℝ | j = i ∧ q.1 = q.2} := fun j i => by
    rcases em (j = i) with h | h
    · have e' : {q : ℝ × ℝ | j = i ∧ q.1 = q.2} = range (fun w : ℝ => (w, w)) := by
        ext q
        refine ⟨fun hq => ⟨q.1, Prod.ext rfl hq.2⟩, ?_⟩
        rintro ⟨w, rfl⟩
        exact ⟨h, rfl⟩
      rw [e']
      exact hpush.diag
    · simp [h]
  have hc2 : ∀ j, range (c j) = f₂ '' range (c₀ j) := fun j => by
    rw [hcr, image_eq_of_implants hf₂ hf₂' (hPc j)]
    exact congrArg _ (iUnion_congr fun i => by rw [hdiag])
  have hGc' : ∀ i j q, G i q ∈ range (c j) ↔ j = i ∧ q ∈ Φ '' range fun w => (w, w) := by
    intro i j q
    rw [hcr]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact absurd (mem_iUnion.2 ⟨i, mem_range_self q⟩) h
      · obtain ⟨l, _, ⟨r, ⟨hr1, hr2⟩, rfl⟩, hl⟩ := mem_iUnion.1 h
        obtain rfl : l = i := by_contra fun hne =>
          disjoint_left.1 (hdisj hne) ⟨_, hl⟩ (mem_range_self q)
        have e' := congrArg (g l) hl
        rw [hgG, hgG] at e'
        exact ⟨hr1, e' ▸ ⟨r, ⟨r.1, Prod.ext rfl hr2⟩, rfl⟩⟩
    · rintro ⟨rfl, _, ⟨w, rfl⟩, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨j, Φ (w, w), ⟨(w, w), ⟨rfl, rfl⟩, rfl⟩, rfl⟩)
  have hcr1 : ∀ i, range (c i) = e₁ '' (γ i).range := fun i => by
    rw [show range (c i) = f₁ '' range (c₀ i) from range_comp f₁ (c₀ i), hc₀r, ← image_comp]
    rfl
  have hcr2 : ∀ i, range (c i) = e₂ '' (γ i).range := fun i => by
    rw [hc2, hc₀r, ← image_comp]
    rfl
  have hbr1 : ∀ i, range (b i) = e₁ '' (β i).range := fun i => by
    conv_lhs => rw [← hfixb i, hbr, ← image_comp]
    rfl
  have har2 : ∀ i, range (a i) = e₂ '' (α i).range := fun i => by
    conv_lhs => rw [← hfixa i, har, ← image_comp]
    rfl
  have hθ := hpush.pos
  refine ⟨e₁, e₂, a, b, c, θ, G, g, he.trans_surface hf₁p, he.trans_surface hf₂p, ha, hb, hcemb,
    hA, hB, isImageFamily_of_isCutSystem e₁ hab.right hb hbr1,
    isImageFamily_of_isCutSystem e₁ hbc.right hcemb hcr1,
    isImageFamily_of_isCutSystem e₂ hab.left ha har2,
    isImageFamily_of_isCutSystem e₂ hbc.right hcemb hcr2,
    crosses_of_isTransverse hab.transverse e ha har hb hbr,
    crosses_of_isTransverse hbc.transverse e₁ hb hbr1 hcemb hcr1,
    crosses_of_isTransverse hac.transverse e₂ ha har2 hcemb hcr2,
    isConnected_compl_images e hab.left har, isConnected_compl_images e hab.right hbr,
    isConnected_compl_images e₁ hbc.right hcr1, fun i j k => ?_, fun i h => ?_,
    ⟨hθ, hG, hGo, hgG, hgs, hdisj, hGpos, hGa, hGb, fun i j q hq => ?_⟩,
    fun i => (hp0 i).symm, fun i => ?_, fun i => ?_⟩
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨hxa, hxb⟩, hxc⟩ => ?_
    by_cases hx : x ∈ ⋃ l, range (G l)
    · obtain ⟨l, q, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨-, h1⟩ := (hGa l i q).1 hxa
      obtain ⟨-, h2⟩ := (hGb l j q).1 hxb
      obtain ⟨-, _, ⟨w, rfl⟩, rfl⟩ := (hGc' l k q).1 hxc
      have := congrArg Prod.snd (hpush.meets_snd w h1)
      rw [h2] at this
      linarith
    · rw [hcr] at hxc
      rcases hxc with ⟨hxc, -⟩ | hxc
      · rw [har] at hxa
        rw [hbr] at hxb
        rw [hc₀r] at hxc
        obtain ⟨y, hy, rfl⟩ := hxa
        obtain ⟨l, rfl⟩ := hpts i j k ⟨⟨hy, e.injective.mem_set_image.1 hxb⟩,
          e.injective.mem_set_image.1 hxc⟩
        exact hx (mem_iUnion.2 ⟨l, 0, hp0 l⟩)
      · obtain ⟨l, q, -, hl⟩ := mem_iUnion.1 hxc
        exact hx (mem_iUnion.2 ⟨l, q, hl⟩)
  · simp only [mem_union, mem_iUnion] at h
    rcases h with (⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩
    · simpa using ((hGa i j _).1 h).2
    · simpa using ((hGb i j _).1 h).2
    · obtain ⟨-, _, ⟨w, rfl⟩, hw⟩ := (hGc' i j _).1 h
      obtain ⟨k₀, -, hk₀l, -⟩ := hpush.move_fst.exists_inverse
      have hout : ((10 : ℝ), (-20 : ℝ)) ∉ closedBall (0 : ℝ × ℝ) 5 := by
        simp [Prod.norm_def]
        norm_num
      have := hk₀l.injective (hw.trans (hpush.move_fst.eq_self _ hout).symm)
      simp only [Prod.mk.injEq] at this
      linarith [this.1, this.2]
  · rw [hGc']
    refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact hpush.translate _ hq w rfl
    · have e' : q = (q.1, q.1 - θ) := Prod.ext rfl h
      rw [e']
      exact hpush.mem_translate _ hq
  · show f₁ (p i) = _
    rw [← hp0, hf₁, hpush.fst_zero]
  · show f₂ (p i) = _
    rw [← hp0, hf₂, hpush.snd_zero]

end Exists

end FloerAnalysis.MinusParity

end
