/-
A labelling of the torus, and the trace of a capped surface on it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.CappedSteps
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Squeeze
import Canon.Lemmas.Surface.Circle
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Separation.Connected

/-!
# The torus at the start and at the end of the reduction

A vertex fixed by the loops of a connected set labels that set, which gives the first surface, off
the boundary; seen in the filling it is capped without any disc. At the end a capped surface
meets the torus in meridian circles, and none of them bounds a disc in the torus.

## Main results

* `Manifold3.CyclicSurgery.nonempty_labelling_of_fixed`
* `Manifold3.CyclicSurgery.IsTubeExterior.exists_cappedSurface_of_disjoint`
* `Manifold3.CyclicSurgery.IsTubeExterior.not_exists_boundaryDisc`
* `Manifold3.CyclicSurgery.exists_fixed_of_component`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff unitInterval

namespace Manifold3.CyclicSurgery

open Canon Path

section Labels

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  [MulAction (FundamentalGroup M x₀) V]

/-- A vertex fixed by the loops of a path connected set at one of its points labels the set. -/
theorem nonempty_labelling_of_fixed {B : Set M} (hB : IsPathConnected B) {b : M} (hb : b ∈ B)
    (p₀ : Homotopic.Quotient x₀ b) {v : V}
    (hv : ∀ l : Path b b, (∀ t, l t ∈ B) →
      FundamentalGroup.fromPath ((p₀.trans (.mk l)).trans p₀.symm) • v = v) :
    Nonempty (Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) B) := by
  choose β hβ using fun x (hx : x ∈ B) => hB.joinedIn b hb x hx
  let back : ∀ x (hx : x ∈ B), Homotopic.Quotient x₀ x → FundamentalGroup M x₀ := fun x hx p =>
    FundamentalGroup.fromPath ((p.trans (Homotopic.Quotient.mk (β x hx)).symm).trans p₀.symm)
  refine ⟨⟨fun x hx p => (back x hx p)⁻¹ • v, fun x hx g p => ?_, fun x y hx hy p η hη => ?_⟩⟩
  · show (back x hx (g.toPath.trans p))⁻¹ • v = g⁻¹ • (back x hx p)⁻¹ • v
    rw [smul_smul, ← mul_inv_rev]
    congr 2
    simp only [back, Homotopic.Quotient.trans_assoc]
    rfl
  · set l := ((β x hx).trans η).trans (β y hy).symm
    have hl : ∀ t, l t ∈ B := fun t => by
      simp only [l, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hβ _ _ _, hη _, hβ _ _ _]
    have key : back y hy (p.trans (.mk η)) =
        FundamentalGroup.fromPath ((p₀.trans (.mk l)).trans p₀.symm) * back x hx p := by
      show _ = FundamentalGroup.fromPath
        (((p.trans (Homotopic.Quotient.mk (β x hx)).symm).trans p₀.symm).trans
          ((p₀.trans (.mk l)).trans p₀.symm))
      simp only [back, l, Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
        Homotopic.Quotient.trans_assoc]
      rw [← Homotopic.Quotient.trans_assoc p₀.symm p₀, Homotopic.Quotient.symm_trans,
        Homotopic.Quotient.refl_trans,
        ← Homotopic.Quotient.trans_assoc (Homotopic.Quotient.mk (β x hx)).symm
          (Homotopic.Quotient.mk (β x hx)),
        Homotopic.Quotient.symm_trans, Homotopic.Quotient.refl_trans]
    show (back y hy (p.trans (.mk η)))⁻¹ • v = (back x hx p)⁻¹ • v
    rw [key, mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (hv l hl).symm]

/-- Pushed off along a collar, the loops of a component of a surface fix a label of its
complement. -/
theorem exists_fixed_of_component {S : Set M}
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ) {x : M}
    {c : connectedComponentIn S x × ℝ → M} (hc : IsOpenEmbedding c)
    (hc₀ : ∀ u : connectedComponentIn S x, c (u, 0) = u)
    (hcS : range c ∩ S ⊆ connectedComponentIn S x) {y : M} (hy : y ∈ connectedComponentIn S x)
    (p : Homotopic.Quotient x₀ y) :
    ∃ v : V, ∀ l : Path y y, (∀ t, l t ∈ connectedComponentIn S x) →
      FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v := by
  have hoff : ∀ (u : connectedComponentIn S x) (s : ℝ), s ≠ 0 → c (u, s) ∈ Sᶜ :=
    fun u s hs hmem => by
    have hC : c (u, s) ∈ connectedComponentIn S x := hcS ⟨mem_range_self _, hmem⟩
    exact hs (congrArg Prod.snd (hc.injective (hc₀ ⟨_, hC⟩))).symm
  let δ : Path y (c (⟨y, hy⟩, 1)) := ⟨⟨fun t : I => c (⟨y, hy⟩, (t : ℝ)),
    hc.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩,
    (congrArg (fun s : ℝ => c (⟨y, hy⟩, s)) Icc.coe_zero).trans (hc₀ _),
    congrArg (fun s : ℝ => c (⟨y, hy⟩, s)) Icc.coe_one⟩
  refine ⟨L.toFun _ (hoff _ 1 one_ne_zero) (p.trans (.mk δ)), fun l hl => ?_⟩
  let l' : Path (c (⟨y, hy⟩, 1)) (c (⟨y, hy⟩, 1)) := ⟨⟨fun t => c (⟨l t, hl t⟩, 1),
    hc.continuous.comp ((l.continuous.subtype_mk hl).prodMk continuous_const)⟩,
    by simp only [l.source], by simp only [l.target]⟩
  let f : C(I × I, M) := ⟨fun q => c (⟨l q.1, hl q.1⟩, (q.2 : ℝ)), hc.continuous.comp
    (((l.continuous.comp continuous_fst).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  let bot : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  have h00 : y = f (0, 0) := by
    show y = c (⟨l 0, _⟩, ((0 : I) : ℝ))
    rw [Icc.coe_zero, hc₀]
    exact l.source.symm
  have h11 : c (⟨y, hy⟩, 1) = f (1, 1) := by
    show _ = c (⟨l 1, _⟩, ((1 : I) : ℝ))
    simp only [l.target, Icc.coe_one]
  have hsquare : (l.trans δ).Homotopic (δ.trans l') := by
    have h1 : l.trans δ = ((bot.trans right).map f.continuous).cast h00 h11 := Path.ext <| by
      funext t
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs
      · show l _ = c (⟨l _, _⟩, ((0 : I) : ℝ))
        rw [Icc.coe_zero, hc₀]
        rfl
      · show c (⟨y, hy⟩, _) = c (⟨l 1, _⟩, _)
        simp only [l.target]
        rfl
    have h2 : δ.trans l' = ((left.trans top).map f.continuous).cast h00 h11 := Path.ext <| by
      funext t
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs
      · show c (⟨y, hy⟩, _) = c (⟨l 0, _⟩, _)
        simp only [l.source]
        rfl
      · rfl
    rw [h1, h2]
    have : ContractibleSpace ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      ((convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace ⟨(0, 0), by simp⟩
    have : ContractibleSpace (I × I) :=
      (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).symm.contractibleSpace
    obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic (bot.trans right) (left.trans top)).map f
    exact ⟨F.pathCast h00 h11⟩
  set g := FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm)
  have h1 : g.toPath.trans (p.trans (.mk δ)) = (p.trans (.mk δ)).trans (.mk l') := by
    show ((p.trans (.mk l)).trans p.symm).trans (p.trans (.mk δ)) = _
    simp only [Homotopic.Quotient.trans_assoc]
    rw [← Homotopic.Quotient.trans_assoc p.symm p, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.refl_trans, ← Homotopic.Quotient.mk_trans, ← Homotopic.Quotient.mk_trans,
      Homotopic.Quotient.eq.2 hsquare]
  have h2 := L.map_loop _ (hoff _ 1 one_ne_zero) g (p.trans (.mk δ))
  rw [h1, L.map_path _ _ (hoff _ 1 one_ne_zero) (hoff _ 1 one_ne_zero) _ l'
    fun t => hoff _ 1 one_ne_zero] at h2
  exact eq_inv_smul_iff.1 h2

end Labels

namespace IsTubeExterior

variable {W M : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [T2Space W] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {j : C(M, W)} {ν : Circle × ℂ → W}

omit [T2Space W] in
/-- The boundary is the preimage of the torus. -/
theorem image_boundary (h : IsTubeExterior j ν) :
    j '' (𝓡∂ 3).boundary M = ν '' (univ ×ˢ sphere 0 1) := by
  rw [h.boundary_eq, image_preimage_eq_of_subset]
  rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
  exact h.tube_mem_range z (mem_sphere_zero_iff_norm.1 hw)

omit [T2Space W] in
/-- The boundary is path connected. -/
theorem isPathConnected_boundary (h : IsTubeExterior j ν) :
    IsPathConnected ((𝓡∂ 3).boundary M) := by
  rw [h.isEmbedding.isInducing.isPathConnected_iff, h.image_boundary]
  refine ((?_ : IsPathConnected (univ : Set Circle)).prod ?_).image h.isOpenEmbedding.continuous
  · rw [← Circle.exp_surjective.range_eq]
    exact isPathConnected_range Circle.exp.continuous
  · exact isPathConnected_sphere (by simp) 0 zero_le_one

/-- A surface off the boundary is a capped surface without discs of the filling. -/
theorem exists_cappedSurface_of_disjoint [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] (h : IsTubeExterior j ν) {S : Set M} (hS : IsSmoothTwoSidedSurface S)
    (hd : Disjoint S ((𝓡∂ 3).boundary M)) : IsCappedSurface ν (j '' S) ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · refine ⟨isSmoothTwoSidedSurface_spaceHalfCharts_iff.2 ⟨by simp, ∅, fun _ => 0, isOpen_empty,
      fun y hy => hy.elim, by simp, fun y hy => absurd hy (by simp)⟩, finite_empty, 2, one_lt_two,
      fun z w _ => by simp⟩
  have : Nonempty M := ⟨s⟩
  obtain ⟨hSc, U, f, hU, hf, hSU, hreg⟩ := id hS
  set O := U ∩ (𝓡∂ 3).interior M
  have hint : ∀ x ∈ S, x ∈ (𝓡∂ 3).interior M := fun x hx => by
    rw [← ModelWithCorners.compl_boundary]
    exact disjoint_left.1 hd hx
  have hO : IsOpen O := hU.inter ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))
  obtain ⟨G, hGF, hG, hGreg⟩ := h.exists_push hO inter_subset_right (hf.mono inter_subset_left)
  have hK : IsCompact (j '' S) := hSc.isCompact.image j.continuous
  refine ⟨isSmoothTwoSidedSurface_spaceHalfCharts_iff.2 ⟨hK.isClosed, j '' O, G,
    h.isOpen_image hO inter_subset_right, hG, ?_, ?_⟩, finite_empty,
    exists_isCapped_congr (A := ∅) h.isOpenEmbedding one_lt_two (fun z w _ => by simp) hK ?_
      fun x hx => by simp [hx]⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨(hSU.le hx).1, hint x hx⟩, rfl⟩, (hGF x).trans (hSU.le hx).2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h0⟩
      exact ⟨x, hSU.ge ⟨hx.1, (hGF x).symm.trans h0⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, -, hv⟩ := hreg x hx
    exact hGreg x ⟨(hSU.le hx).1, hint x hx⟩ v hv
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact disjoint_left.1 hd hx ((h.mem_boundary_iff x).2 hmem)

omit [T2Space W] in
/-- A capped set leaves meridian circles on the boundary. -/
theorem preimage_inter_boundary (h : IsTubeExterior j ν) {A : Set W} {Z : Set Circle} {ρ : ℝ}
    (hρ : 1 < ρ) (hA : IsCapped ν A Z ρ) :
    j ⁻¹' A ∩ (𝓡∂ 3).boundary M = j ⁻¹' (ν '' (Z ×ˢ sphere 0 1)) := by
  rw [h.boundary_eq, ← preimage_inter]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(z, w), ⟨(hA z w ((mem_sphere_zero_iff_norm.1 hw).trans_lt hρ)).1 hy, hw⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    exact ⟨(hA z w ((mem_sphere_zero_iff_norm.1 hw).trans_lt hρ)).2 hz, (z, w), ⟨mem_univ _, hw⟩,
      rfl⟩

omit [T2Space W] in
/-- No disc of the boundary has its rim in finitely many meridian circles. -/
theorem not_exists_boundaryDisc (h : IsTubeExterior j ν) {Z : Set Circle} (hZ : Z.Finite)
    (f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) (hf : IsEmbedding f)
    (hfb : range f ⊆ (𝓡∂ 3).boundary M)
    (hrim : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      j (f p) ∈ ν '' (Z ×ˢ sphere 0 1)) : False := by
  set τ := h.isOpenEmbedding.toOpenPartialHomeomorph ν
  have hτ : ∀ q, τ.symm (ν q) = q := fun q => τ.left_inv (by simp [τ])
  set iso := Complex.orthonormalBasisOneI.repr
  let g : closedBall (0 : ℂ) 1 → M := fun z => f ⟨iso z, by
    rw [mem_closedBall_zero_iff, iso.norm_map]
    exact mem_closedBall_zero_iff.1 z.2⟩
  have hg : Continuous g := hf.continuous.comp
    ((iso.continuous.comp continuous_subtype_val).subtype_mk _)
  have hgi : Injective g := fun a b hab =>
    Subtype.ext (iso.injective (congrArg Subtype.val (hf.injective hab)))
  have hgb : ∀ z, ∃ (a : Circle) (w : ℂ), ‖w‖ = 1 ∧ j (g z) = ν (a, w) := fun z => by
    have := h.boundary_eq.le (hfb (mem_range_self _ : g z ∈ range f))
    obtain ⟨⟨a, w⟩, ⟨-, hw⟩, he⟩ := this
    exact ⟨a, w, mem_sphere_zero_iff_norm.1 hw, he.symm⟩
  have hco : Continuous fun z => τ.symm (j (g z)) :=
    τ.continuousOn_symm.comp_continuous (j.continuous.comp hg) fun z => by
      obtain ⟨a, w, -, he⟩ := hgb z
      rw [he]
      exact τ.map_source (by simp [τ])
  have hw1 : ∀ z, ‖(τ.symm (j (g z))).2‖ = 1 := fun z => by
    obtain ⟨a, w, hw, he⟩ := hgb z
    rw [he, hτ]
    exact hw
  let dir : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => ⟨(τ.symm (j (g z))).2, mem_sphere_zero_iff_norm.2 (hw1 z)⟩,
      (hco.snd).subtype_mk _⟩
  have hZmem : ∀ u : Circle, (τ.symm (j (g (Circle.toClosedBall u)))).1 ∈ Z := fun u => by
    obtain ⟨⟨a, w⟩, ⟨ha, -⟩, he⟩ := hrim ⟨iso (u : ℂ), by
      rw [mem_closedBall_zero_iff, iso.norm_map, Circle.norm_coe]⟩
      (by rw [iso.norm_map, Circle.norm_coe])
    show (τ.symm (j (g _))).1 ∈ Z
    rw [show j (g (Circle.toClosedBall u)) = ν (a, w) from he.symm, hτ]
    exact ha
  have hconst : ∀ u v : Circle, (τ.symm (j (g (Circle.toClosedBall u)))).1 =
      (τ.symm (j (g (Circle.toClosedBall v)))).1 := fun u v => by
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    have hpre := isPreconnected_range
      (hco.fst.comp Circle.toClosedBall.continuous)
    exact (not_nontrivial_iff.1 fun hn => (hpre.infinite_of_nontrivial hn)
      (hZ.subset (range_subset_iff.2 hZmem))) (mem_range_self u) (mem_range_self v)
  have hbij : Bijective (dir ∘ Circle.toClosedBall) := by
    refine ⟨fun u v huv => ?_, surjective_of_injective_circle
      (dir.continuous.comp Circle.toClosedBall.continuous) fun u v huv => ?_⟩
    all_goals
      have h2 : τ.symm (j (g (Circle.toClosedBall u))) = τ.symm (j (g (Circle.toClosedBall v))) :=
        Prod.ext (hconst u v) (congrArg Subtype.val huv)
      obtain ⟨a, w, -, he⟩ := hgb (Circle.toClosedBall u)
      obtain ⟨a', w', -, he'⟩ := hgb (Circle.toClosedBall v)
      rw [he, he', hτ, hτ] at h2
      exact Circle.isEmbedding_toClosedBall.injective
        (hgi (h.isEmbedding.injective (he.trans ((congrArg ν h2).trans he'.symm))))
  let H : Circle ≃ₜ Circle := (dir.continuous.comp
    Circle.toClosedBall.continuous).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  exact Circle.not_exists_disc_of_retraction Circle.toClosedBall Circle.isEmbedding_toClosedBall
    ((⟨H.symm, H.symm.continuous⟩ : C(Circle, Circle)).comp dir) (fun u => H.symm_apply_apply u)
    ⟨id, IsEmbedding.id, by rw [image_id, Circle.range_toClosedBall]⟩

end IsTubeExterior

end Manifold3.CyclicSurgery

end
