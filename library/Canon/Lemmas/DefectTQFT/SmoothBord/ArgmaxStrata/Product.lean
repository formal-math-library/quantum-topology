/-
The strata of the largest functions on a product with the line.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic
import Canon.Lemmas.OrientedStratified.ManifoldProduct

/-!
# Strata of the largest functions on a product with the line

Functions on an oriented manifold that are transverse to each other stay so on the product of the
manifold with the line, and the oriented strata of their largest members there are the products of
those on the manifold with the line.

## Main results

* `OrientedStratified.IsTransverseAt.prodLine`: transversality on the product.
* `OrientedStratified.isOrientedIsoAt_prodLine_ofLargest`: the strata of the product.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace OrientedStratified

variable {n j : ℕ} {M : Type u} [TopologicalSpace M] {V : Type v} [Fintype V] {l : M → V → ℝ}
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

theorem IsTransverseAt.prodLine {x : M} (h : IsTransverseAt a l x) (t : (univ : Set ℝ)) :
    IsTransverseAt a.prodLine (fun p => l p.1) (x, t) := by
  obtain ⟨hV, c, hc, hx, g, hg, hlg, hi⟩ := h
  let π : (Fin (n + 1) → ℝ) →L[ℝ] Fin n → ℝ :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp ((snocEquiv n).symm : _ →L[ℝ] _)
  have hπ : ∀ z s, π (snocEquiv n (z, s)) = z := fun z s =>
    congrArg Prod.fst ((snocEquiv n).symm_apply_apply (z, s))
  have hC : ∀ p : M × (univ : Set ℝ), π ((MaximalAtlas.prodChart univ c p).2 : Fin (n + 1) → ℝ) =
      ((c p.1).2 : Fin n → ℝ) := fun p => hπ _ _
  have hCx := hC (x, t)
  refine ⟨hV, MaximalAtlas.prodChart univ c, MaximalAtlas.prodChart_mem_prodLine hc,
    ⟨⟨hx, trivial⟩, trivial⟩, g ∘ π, ?_, ?_, ?_⟩
  · have h1 := π.continuous.continuousAt.eventually (hCx.symm ▸ hg)
    exact h1.mono fun z hz => hz.comp z π.contDiff.contDiffAt
  · filter_upwards [continuous_fst.continuousAt.eventually hlg] with p hp
    exact hp.trans (congrArg g (hC p).symm)
  · let T : ((Fin n → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      { toFun φ := φ.comp π
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hT : Function.Injective T := fun φ φ' h => ContinuousLinearMap.ext fun w => by
      have := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L (snocEquiv n (w, 0))) h
      exact (congrArg φ (hπ w 0)).symm.trans (this.trans (congrArg φ' (hπ w 0)))
    refine (congrArg (AffineIndependent ℝ) (funext fun v => ?_)).mpr (hi.map' T.toAffineMap hT)
    have h1 : DifferentiableAt ℝ (fun z => g z v) (c x).2 :=
      (contDiffAt_pi.1 hg.self_of_nhds v).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun z => g z v) (fderiv ℝ (fun z => g z v) (c x).2)
        (π ((MaximalAtlas.prodChart univ c (x, t)).2 : Fin (n + 1) → ℝ)) := by
      rw [hCx]
      exact h1.hasFDerivAt
    exact (h2.comp _ π.hasFDerivAt).fderiv

variable [LinearOrder V] {s : ℤˣ} {c : OpenPartialHomeomorph M (SignedModel (fullSpace n))}

theorem IsAdapted.prodLine (h : IsAdapted s l j c) :
    IsAdapted (n := n + 1) s (fun p : M × (univ : Set ℝ) => l p.1) (j + 1)
      (MaximalAtlas.prodChart univ c) := by
  obtain ⟨hj, e, μ, he, h⟩ := h
  refine ⟨by omega, e, fun p => μ p.1, by rwa [Nat.add_sub_add_right], fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h p.1 hp.1.1
  refine ⟨h1.comp continuousAt_fst, h2, by rwa [Nat.add_sub_add_right], fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i' : Fin n, i = i'.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  exact (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _).trans
    (h4 i (by simpa [← add_assoc] using hi))

theorem resize_snocEquiv (hj : j ≤ n) (z : Fin n → ℝ) (t : ℝ) :
    resize (n + 1) (j + 1) (snocEquiv n (z, t)) = snocEquiv j (resize n j z, t) := by
  ext i
  rw [resize_apply_of_le _ (by omega)]
  rw [snocEquiv_apply, snocEquiv_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    convert Fin.snoc_last (α := fun _ => ℝ) t z using 2
    simp [Fin.ext_iff]
    omega
  · rw [Fin.snoc_castSucc]
    refine Eq.trans ?_ (resize_apply_of_le z (by omega)).symm
    convert Fin.snoc_castSucc (α := fun _ => ℝ) t z _ using 2
    simp [Fin.ext_iff]
    omega

variable [T2Space M] [SecondCountableTopology M]

/-- The product of the strata of the largest functions with the line. -/
theorem isOrientedIsoAt_prodLine_ofLargest (h : ∀ x, IsTransverseAt a l x)
    (p : M × (univ : Set ℝ)) :
    (Stratification.ofLargest s a l h).prodLine.IsOrientedIsoAt
      (.ofLargest s a.prodLine (fun p => l p.1) fun p => (h p.1).prodLine p.2) id p := by
  have h' : ∀ p : M × (univ : Set ℝ), IsTransverseAt a.prodLine (fun p => l p.1) p :=
    fun p => (h p.1).prodLine p.2
  have hl x := (h x).card_largest_le
  have hF : ∀ (q : M × (univ : Set ℝ)) j, q ∈ largestSkeleton (n + 1) (fun p => l p.1) j ↔
      q ∈ Stratification.prodSkeleton (largestSkeleton n l) univ j := fun q j => by
    cases j with
    | zero =>
      have := hl q.1
      simp only [largestSkeleton, mem_ofPred_eq, Stratification.prodSkeleton, mem_empty_iff_false,
        iff_false]
      omega
    | succ j =>
      simp only [largestSkeleton, mem_ofPred_eq, Stratification.prodSkeleton, mem_preimage]
      omega
  refine ⟨?_, .of_forall hF, fun j hp => ?_⟩
  · obtain ⟨c, hc, hx⟩ := a.exists_mem_source p.1
    exact ⟨_, MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n univ)) a.topological
      (fun _ => liftPartial_mem_degreeGroupoid univ) (a.subset_topological hc), _,
      a.prodLine.subset_topological (MaximalAtlas.prodChart_mem_prodLine hc),
      ⟨⟨hx, trivial⟩, trivial⟩, fun _ hq => hq, fun _ _ => rfl⟩
  cases j with
  | zero => exact absurd hp.1 id
  | succ j =>
    have hT : ∀ q, q ∈ stratumOf (largestSkeleton (n + 1) fun p : M × (univ : Set ℝ) => l p.1)
        (j + 1) ↔ q ∈ stratumOf (Stratification.prodSkeleton (largestSkeleton n l) univ) (j + 1) :=
      fun q => by simp only [stratumOf, mem_ofPred_eq, hF]
    let ψ := Stratification.prodStratumHomeomorph (largestSkeleton n l) univ j
    obtain ⟨c, ⟨hc, hca⟩, hxc⟩ := (isSlice s h j).exists_mem_source p.1 (ψ ⟨p, hp⟩).1.2
    let C : OpenPartialHomeomorph (M × (univ : Set ℝ)) (SignedModel (fullSpace (n + 1))) :=
      MaximalAtlas.prodChart univ c
    have hC : C ∈ a.prodLine.charts := MaximalAtlas.prodChart_mem_prodLine hc
    let d := MaximalAtlas.sliceChart hca.1 (hca.isSliceChart hl) (ψ ⟨p, hp⟩).1
    let D := MaximalAtlas.sliceChart hca.prodLine.1
      (hca.prodLine.isSliceChart fun q => (hl q.1).trans (by omega)) ⟨p, (hT p).2 hp⟩
    let A := (MaximalAtlas.slice (isSlice s h j)).prod univ
      (G' := smoothGroupoid (lastIn j (univ : Set ℝ))) fun _ => liftPartial_mem_smoothGroupoid univ
    have hd : d ∈ (MaximalAtlas.slice (isSlice s h j)).charts :=
      MaximalAtlas.subset_generate _ _ ⟨c, ⟨hc, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
    have h1 : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ d) ∈
        ((Stratification.ofLargest s a l h).prodLine.strataAtlas (j + 1)).charts := by
      show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
      unfold MaximalAtlas.comap
      exact MaximalAtlas.subset_generate _ _ ⟨_, MaximalAtlas.prodChart_mem_prod _ _ hd,
        fun q hq => hq.2, fun _ _ => rfl⟩
    have hD : D ∈ (MaximalAtlas.slice (isSlice s h' (j + 1))).charts :=
      MaximalAtlas.subset_generate _ _ ⟨C, ⟨hC, hca.prodLine⟩, fun _ hy => hy, fun _ _ => rfl⟩
    exact ⟨fun q => ⟨q, (hT q).2 q.2⟩, .of_forall fun _ => rfl, _, h1, D, hD,
      ⟨trivial, ⟨hxc, trivial⟩, trivial⟩, fun q hq => ⟨⟨hq.2.1.1, trivial⟩, trivial⟩,
      fun q hq => Prod.ext rfl (Subtype.ext (resize_snocEquiv hca.1 _ _))⟩

end OrientedStratified

end
