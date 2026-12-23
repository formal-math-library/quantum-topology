/-
Chains have no interior points near the threefold in directions along which they do not leave it.
-/
import Canon.Lemmas.BareCurves.ChainHits
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Parts of a curve without hits near the threefold

A chain leaves the threefold in the directions `N V` and `-N V`.  Where a function vanishes that is
zero on the threefold and has a derivative in the direction `N V`, there are no interior points of
the chain near the threefold.  So a curve near a node does not meet the chains, as long as it lies
in the plane of two flat coordinates to which `V` is not tangent.

## Main results

* `BareCurves.ChainSystem.eventually_mem_boundary`: the function and the chains.
* `BareCurves.ChainSystem.exists_forall_mem_boundary`: the plane in flat coordinates.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A function that vanishes at the boundary, with a derivative in the normal direction, has no
zeros in the interior nearby. -/
theorem eventually_mem_boundary_of_eq_zero {n : ℕ} [NeZero n] {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace n) D] [IsManifold (𝓡∂ n) ∞ D] {h : ℝ × D → ℝ}
    {O : Set (ℝ × D)} (hO : IsOpen O) (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ) ∞ h O)
    {r₀ : ℝ} {p : D} (hpO : (r₀, p) ∈ O) (hp : p ∈ (𝓡∂ n).boundary D)
    (hb : ∀ᶠ q in 𝓝 (r₀, p), q.2 ∈ (𝓡∂ n).boundary D → h q = 0)
    (hd : (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => h (r₀, x)) p
      (EuclideanSpace.single 0 (1 : ℝ))) ≠ 0) :
    ∀ᶠ q in 𝓝 (r₀, p), h q = 0 → q.2 ∈ (𝓡∂ n).boundary D := by
  classical
  obtain ⟨U, V, hU, hV, hrU, hpV, hUV⟩ := isOpen_prod_iff.1 hO r₀ p hpO
  have hsm (r : ℝ) (hr : r ∈ U) : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (fun x => h (r, x)) V :=
    hh.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => hUV ⟨hr, hx⟩
  let f' (r : ℝ) (x : D) : ℝ := if r ∈ U then h (r, x) else 0
  have h1 : (fun r x => h (r, x)) =ᶠ[𝓝 r₀] f' := by
    filter_upwards [hU.mem_nhds hrU] with r hr using funext fun x => (if_pos hr).symm
  have h2 : TendsC1 (𝓡∂ n) 𝓘(ℝ, ℝ) (𝓝 r₀) f' (fun x => h (r₀, x)) V :=
    (tendsC1_of_contMDiffAt (f := fun r x => h (r, x)) (fun x hx => ((hh.contMDiffAt (hO.mem_nhds
      (hUV ⟨hrU, hx⟩))).of_le (by simp))) tendsto_id).congr' h1
  have h3 := h2.eventually_exists_foot hV (fun r => ?_) hpV hp
    (P := fun q => q.2 ∈ (𝓡∂ n).boundary D → h q = 0) (by rwa [← nhds_prod_eq])
    (half_pos (abs_pos.2 hd))
  · rw [← nhds_prod_eq] at h3
    filter_upwards [h3, continuousAt_fst.eventually (hU.mem_nhds hrU)] with q
      ⟨b, hb, y, hy, hy0, hq, hqy⟩ hqU hq0
    have h4 (x : D) : f' q.1 x = h (q.1, x) := if_pos hqU
    rw [h4, h4, hq hb, hq0, sub_zero, zero_sub, norm_neg, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg hy, Real.norm_eq_abs] at hqy
    have h5 := abs_pos.2 hd
    exact hy0 (by nlinarith) ▸ hb
  · unfold f'
    split_ifs with hr
    exacts [hsm r hr, contMDiffOn_const]

section Wall

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room} {P : Set U}
  {V : U → R3} {o : Manifold.Orientation (𝓡∂ 4) W} {edge : U ⊕ U → W} {g : W → Room}

/-- A function that vanishes at the boundary of a chain has a derivative in the normal direction, if
it has one. -/
theorem IsWall.mfderiv_ne_zero (h : IsWall j N P V o edge g) {m : U ⊕ U} {f : W → ℝ}
    (hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) f (edge m)) (h0 : f ∘ edge =ᶠ[𝓝 m] 0)
    {ν : EuclideanSpace ℝ (Fin 4)}
    (hν : (show ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) f (edge m) ν) ≠ 0) :
    (show ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) f (edge m) (EuclideanSpace.single 0 (1 : ℝ))) ≠ 0 := by
  obtain ⟨h1, -, h2, h3, -⟩ := h.isBoundary
  have h4 : MDifferentiableAt (𝓡 3) (𝓡∂ 4) edge m := (h1 m).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) f (edge m)
  let D : R3 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡∂ 4) edge m
  have h5 : L.comp D = 0 := (mfderiv_comp m hf h4).symm.trans (h0.mfderiv_eq.trans mfderiv_const)
  intro h6
  have h7 : LinearMap.range (D : R3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      LinearMap.ker (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h5 x
    · have h8 := LinearMap.finrank_range_add_finrank_ker (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ)
      have h9 := LinearMap.finrank_range_of_inj (f := (D : R3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
        (h3 m)
      have h10 : LinearMap.range (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) = ⊤ :=
        LinearMap.range_eq_top.2 (LinearMap.surjective (f := (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ))
          fun h => hν (DFunLike.congr_fun h ν))
      rw [h10] at h8
      simp at h8 h9
      omega
  have h8 : edge m ∈ (𝓡∂ 4).boundary W := h2 ▸ mem_range_self m
  refine ((Manifold.isOutwardPointing_iff_apply_zero_neg (edge m)
    (-EuclideanSpace.single 0 (1 : ℝ))).2 ⟨h8, by simp⟩).notMem_range_mfderiv
      BoundarylessManifold.isInteriorPoint h4 ?_
  obtain ⟨x, hx⟩ := h7.ge h6
  exact ⟨-x, (map_neg D x).trans (congrArg Neg.neg hx)⟩

end Wall

namespace ChainSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type}
  {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X} (C : ChainSystem part J i)

include C

/-- The embedding in six-space is a local diffeomorphism at the threefold. -/
theorem isLocalDiffeomorphAt_room (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (hE : Module.finrank ℝ E ≤ 6)
    (m : thickening F) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ C.room (i m) := by
  have hm : m.1 ∈ C.piece (part m) := (C.mem_piece_iff m m.2 _).2 rfl
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 ((C.isCore 0 (part m)).det_neg ⟨m, hm⟩).ne
  set A : R3 × R3 →L[ℝ] Room := (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room)
    (fun m : C.piece (part m) => C.room (i ⟨m, C.piece_le _ m.2⟩)) ⟨m, hm⟩).coprod
      (normalMap C.room (J 0) i m) with hA
  have h2 : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    refine LinearMap.ker_eq_bot'.1 (not_not.1 h1) x ?_
    exact (congrArg halves hx).trans (map_zero _)
  have h3 : Function.Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : R3 × R3 →ₗ[ℝ] Room)) (by simp)).1 h2
  let L : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room (i m)
  have h4 : Function.Surjective L := fun y => by
    obtain ⟨x, rfl⟩ := h3 y
    have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ fun m : C.piece (part m) => i ⟨m, C.piece_le _ m.2⟩ :=
      hi.comp (contMDiff_inclusion (C.piece_le _))
    have h6 := mfderiv_comp (⟨m, hm⟩ : C.piece (part m))
      (C.contMDiff_room.mdifferentiableAt (by simp)) (h5.mdifferentiableAt (by simp))
    let x₁ : E := mfderiv (𝓡 3) 𝓘(ℝ, E) (fun m : C.piece (part m) => i ⟨m, C.piece_le _ m.2⟩)
      ⟨m, hm⟩ x.1
    let x₂ : E := J 0 (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m x.2)
    exact ⟨x₁ + x₂, (map_add L _ _).trans (congrArg (· + L x₂) (DFunLike.congr_fun h6 x.1).symm)⟩
  have h5 : Module.finrank ℝ E = Module.finrank ℝ Room := le_antisymm (hE.trans_eq (by simp))
    (LinearMap.finrank_le_finrank_of_surjective (f := (L : E →ₗ[ℝ] Room)) h4)
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => C.contMDiff_room.contMDiffAt)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : E →ₗ[ℝ] Room)) h5).2 h4, h4⟩

variable {C}

/-- **No hits near the threefold**: where a function `a` vanishes that vanishes on the threefold and
grows in the direction of the chains, these have no interior points nearby. -/
theorem eventually_mem_boundary (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (hE : Module.finrank ℝ E ≤ 6)
    (k : ι) {η : R3} (hη : η ∈ ball 0 1) {τ : ℝ → ℝ} {T : Set ℝ} (hT : IsOpen T)
    (hτ : ContDiffOn ℝ ∞ τ T) {r₀ : ℝ} (hr : r₀ ∈ T) {O : Set (ℝ × X)} (hO : IsOpen O)
    {a : ℝ × X → ℝ} (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ a O) {m : thickening F}
    (hm : (r₀, i m) ∈ O) (h0 : ∀ q ∈ O, q.2 ∈ range i → a q = 0)
    (hd : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) (i m)
      (J (τ r₀) (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (τ r₀, η) m)))) ≠ 0) :
    ∀ᶠ q in 𝓝 (r₀, i m), a q = 0 → ∀ w, C.toFun k (τ q.1, η) w = C.room q.2 →
      w ∈ (𝓡∂ 4).boundary (C.carrier k) := by
  obtain ⟨Φ, hmΦ, hΦ⟩ := C.isLocalDiffeomorphAt_room hi hE m
  have hroom (x) (hx : x ∈ Φ.source) : Φ.symm (C.room x) = x := by
    rw [hΦ hx]
    exact Φ.left_inv hx
  let G (q : ℝ × C.carrier k) : Room := C.toFun k (τ q.1, η) q.2
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ G (T ×ˢ univ) :=
    (contMDiff_toFun k hη).comp_contMDiffOn ((hτ.contMDiffOn.comp contMDiffOn_fst fun q hq =>
      hq.1).prodMk contMDiffOn_snd)
  let ψ (q : ℝ × C.carrier k) : ℝ × X := (q.1, Φ.symm (G q))
  have hO₁ : IsOpen ((T ×ˢ univ) ∩ G ⁻¹' Φ.target) :=
    hG.continuousOn.isOpen_inter_preimage (hT.prod isOpen_univ) Φ.open_target
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ ψ
      ((T ×ˢ univ) ∩ G ⁻¹' Φ.target) :=
    contMDiffOn_fst.prodMk (Φ.contMDiffOn_invFun.comp (hG.mono inter_subset_left) fun q hq => hq.2)
  have hO₂ : IsOpen ((T ×ˢ univ) ∩ G ⁻¹' Φ.target ∩ ψ ⁻¹' O) :=
    hψ.continuousOn.isOpen_inter_preimage hO₁ hO
  have key (w : C.carrier k) (hw : C.toFun k (τ r₀, η) w = C.room (i m)) :
      ∀ᶠ q in 𝓝 (r₀, w), a (ψ q) = 0 → q.2 ∈ (𝓡∂ 4).boundary (C.carrier k) := by
    have hk : part m = k := by_contra fun h => C.notMem k _ η hη w m h hw
    have hW := C.isWall k (τ r₀) η hη
    obtain ⟨m₁, hm₁⟩ := hW.mem_range w ⟨⟨m, (C.mem_piece_iff m m.2 k).2 hk⟩, mem_univ _, hw.symm⟩
    have hwb : w ∈ (𝓡∂ 4).boundary (C.carrier k) := hW.isBoundary.2.2.1 ▸ ⟨m₁, hm₁⟩
    have hwO : (r₀, w) ∈ (T ×ˢ univ) ∩ G ⁻¹' Φ.target ∩ ψ ⁻¹' O := by
      have h1 : G (r₀, w) = Φ (i m) := hw.trans (hΦ hmΦ)
      refine ⟨⟨⟨hr, mem_univ _⟩, ?_⟩, ?_⟩
      · exact (congrArg (· ∈ Φ.target) h1).mpr (Φ.map_source hmΦ)
      · exact (congrArg (fun x => (r₀, x) ∈ O) ((congrArg Φ.symm hw).trans (hroom _ hmΦ))).mpr hm
    have hb : ∀ᶠ q in 𝓝 (r₀, w), q.2 ∈ (𝓡∂ 4).boundary (C.carrier k) → a (ψ q) = 0 := by
      filter_upwards [hO₂.mem_nhds hwO] with q hq hqb
      obtain ⟨m', hm'⟩ := mem_range_core hη (t := τ q.1) hqb
      refine h0 _ hq.2 ⟨⟨m', C.piece_le k m'.2⟩, C.isOpenEmbedding_room.injective (hm'.trans ?_)⟩
      exact ((hΦ (Φ.map_target hq.1.2)).trans (Φ.right_inv hq.1.2)).symm
    refine eventually_mem_boundary_of_eq_zero hO₂ (ha.comp (hψ.mono inter_subset_left) fun q hq =>
      hq.2) hwO hwb hb ?_
    let P (x : C.carrier k) : X := Φ.symm (C.toFun k (τ r₀, η) x)
    have hP : P w = i m := (congrArg Φ.symm hw).trans (hroom _ hmΦ)
    have hPd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, E) P w :=
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hwO.1.2)).mdifferentiableAt
        (by simp)).comp w (hW.contMDiff.mdifferentiableAt (by simp))
    have hrP : C.room ∘ P =ᶠ[𝓝 w] C.toFun k (τ r₀, η) := by
      filter_upwards [hW.contMDiff.continuous.continuousAt.eventually
        (Φ.open_target.mem_nhds hwO.1.2)] with x hx
      exact (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
    have had : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) (i m) :=
      ((ha.contMDiffAt (hO.mem_nhds hm)).comp (i m)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    obtain ⟨ν, s, hs, hν⟩ : ∃ ν : EuclideanSpace ℝ (Fin 4), ∃ s : ℝ, s ≠ 0 ∧
        (show Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) (C.toFun k (τ r₀, η)) w ν) =
          s • normalMap C.room (J (τ r₀)) i m (C.direction (τ r₀, η) m) := by
      have h1 := (C.isCore 0 k).isEmbedding.injective (a₁ := Sum.elim id id m₁)
        (a₂ := ⟨m, (C.mem_piece_iff m m.2 k).2 hk⟩) ((hW.apply_edge m₁).symm.trans (hm₁ ▸ hw))
      obtain ⟨ν, -, hν⟩ := hW.exists_ray m₁ (mem_univ _)
      rw [hm₁] at hν
      rcases m₁ with m₁ | m₁ <;> obtain rfl := h1
      · exact ⟨ν, -1, by simp, hν.trans (neg_one_smul ℝ _).symm⟩
      · exact ⟨ν, 1, one_ne_zero, hν.trans (one_smul ℝ _).symm⟩
    let L : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room (i m)
    have hL : Function.Injective L :=
      ((C.isLocalDiffeomorphAt_room hi hE m).mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 (x : X) (hx : P w = x) :
        (show Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) (C.room ∘ P) w ν) =
          (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room x)
            (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) P w ν) := by
      subst hx
      exact DFunLike.congr_fun (mfderiv_comp w (C.contMDiff_room.mdifferentiableAt (by simp)) hPd) ν
    have h2 (x : X) (hx : P w = x) (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) x) :
        (show ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) ((fun x => a (r₀, x)) ∘ P) w ν) =
          (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) x)
            (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) P w ν) := by
      subst hx
      exact DFunLike.congr_fun (mfderiv_comp w h hPd) ν
    have hPν : (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) P w ν) =
        s • J (τ r₀) (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (τ r₀, η) m)) := by
      exact hL ((h1 _ hP).symm.trans ((DFunLike.congr_fun hrP.mfderiv_eq ν).trans
        (hν.trans (map_smul L s _).symm)))
    let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) (i m)
    have h3 := (h2 _ hP had).trans ((congrArg A hPν).trans (map_smul A s _))
    have h4 (x : X) (hx : P w = x) (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => a (r₀, x)) x) :
        MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ((fun x => a (r₀, x)) ∘ P) w := by
      subst hx
      exact h.comp w hPd
    subst hm₁
    refine hW.mfderiv_ne_zero (f := (fun x => a (r₀, x)) ∘ P) (ν := ν) (h4 _ hP had) ?_
      (ne_of_eq_of_ne h3 (mul_ne_zero hs hd))
    have h5 : ContinuousAt (fun m' => (r₀, C.edge k (τ r₀) m')) m₁ :=
      continuousAt_const.prodMk hW.isBoundary.1.continuous.continuousAt
    filter_upwards [h5.eventually hb] with m' hm'
    exact hm' (hW.isBoundary.2.2.1 ▸ mem_range_self m')
  obtain ⟨Z, hZ, hmZ, hZr⟩ := exists_compact_subset C.isOpenEmbedding_room.isOpen_range
    (mem_range_self (i m))
  obtain ⟨Y, hY, hZY⟩ := C.exists_isCompact k (closedBall (τ r₀) 1) (isCompact_closedBall _ 1) Z hZr
    hZ
  have hτr : ContinuousAt τ r₀ := hτ.continuousOn.continuousAt (hT.mem_nhds hr)
  have h1 : ∀ᶠ q in 𝓝 (r₀, i m), ∀ w ∈ Y, a q = 0 → C.toFun k (τ q.1, η) w = C.room q.2 →
      w ∈ (𝓡∂ 4).boundary (C.carrier k) := by
    refine hY.eventually_forall_of_forall_eventually fun w _ => ?_
    have h2 : ContinuousAt (fun q : (ℝ × X) × C.carrier k => G (q.1.1, q.2)) ((r₀, i m), w) :=
      (hG.continuousOn.continuousAt ((hT.prod isOpen_univ).mem_nhds ⟨hr, mem_univ w⟩)).comp
        (f := fun q : (ℝ × X) × C.carrier k => (q.1.1, q.2)) (by fun_prop)
    have h3 : ContinuousAt (fun q : (ℝ × X) × C.carrier k => C.room q.1.2) ((r₀, i m), w) :=
      (C.contMDiff_room.continuous.comp (by fun_prop)).continuousAt
    by_cases hw : C.toFun k (τ r₀, η) w = C.room (i m)
    · have h4 : ContinuousAt (fun q : (ℝ × X) × C.carrier k => (q.1.1, q.2)) ((r₀, i m), w) := by
        fun_prop
      have h5 : ContinuousAt (fun q : (ℝ × X) × C.carrier k => q.1.2) ((r₀, i m), w) := by fun_prop
      filter_upwards [h4.eventually (key w hw), h5.eventually (Φ.open_source.mem_nhds hmΦ)] with q
        h6 h7 h8 h9
      have h10 : ψ (q.1.1, q.2) = q.1 := Prod.ext rfl ((congrArg Φ.symm h9).trans (hroom _ h7))
      exact h6 (h10 ▸ h8)
    · filter_upwards [(h2.ne_iff_eventually_ne h3).1 hw] with q h4 _ h5
      exact absurd h5 h4
  filter_upwards [h1, (hτr.comp continuousAt_fst).eventually (closedBall_mem_nhds (τ r₀) one_pos),
    (C.contMDiff_room.continuous.continuousAt.comp continuousAt_snd).eventually
      (mem_interior_iff_mem_nhds.1 hmZ)] with q h1 h2 h3 h4 w hw
  exact h1 w (hZY _ h2 η hη w (hw ▸ h3)) h4 hw

/-- **No hits near a node**: in flat coordinates, the chains have no interior points near the node
in the plane of the first two coordinates, if the vector field is not tangent to it. -/
theorem exists_forall_mem_boundary (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (k : ι) {η : R3}
    (hη : η ∈ ball 0 1) {τ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hτ : ContDiffOn ℝ ∞ τ (ball 0 δ))
    {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} (h : IsFlatChart (fun r => J (τ r)) i φ U)
    {m : thickening F} (hm : (0, i m) ∈ U) (hφ : φ 0 (i m) = 0)
    (hd : (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ 0) (i m)
      (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (τ 0, η) m))) 2 ≠ 0) :
    ∃ ε > 0, ∀ r x, |r| < ε → (r, x) ∈ U → ‖φ r x‖ < ε → φ r x 2 = 0 →
      ∀ w, C.toFun k (τ r, η) w = C.room x → w ∈ (𝓡∂ 4).boundary (C.carrier k) := by
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ 0) (i m)
  have hE : Module.finrank ℝ E ≤ 6 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := (D : E →ₗ[ℝ] (Fin 3 → ℂ)))
      (h.injective_mfderiv _ hm)
    rw [Module.finrank_pi_fintype] at h1
    simpa using h1
  have hE' : Module.finrank ℝ E = 6 := by
    have h1 := ((C.isLocalDiffeomorphAt_room hi hE m).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq
    exact h1.trans (show Module.finrank ℝ Room = 6 by simp)
  have : Nonempty X := ⟨i m⟩
  obtain ⟨Z, ψ, hZ, hψ, h1, h2⟩ := h.exists_inverse hE'
  -- the imaginary part of the third coordinate
  let A : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj 2)
  have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X => A (φ q.1 q.2)) U :=
    A.contMDiff.comp_contMDiffOn h.contMDiffOn
  have h3 := eventually_mem_boundary (C := C) hi hE k hη isOpen_ball hτ (mem_ball_self hδ) h.isOpen
    ha hm (fun q hq hq' => (h.mem_range_iff q hq).1 hq' 2) ?_
  · have h4 : Tendsto (fun z : ℝ × (Fin 3 → ℂ) => (z.1, ψ z.1 z.2)) (𝓝 (0, φ 0 (i m)))
        (𝓝 (0, ψ 0 (φ 0 (i m)))) :=
      continuousAt_fst.prodMk (hψ.continuousOn.continuousAt (hZ.mem_nhds (h2 _ hm).1))
    rw [show ψ 0 (φ 0 (i m)) = i m from (h2 _ hm).2, hφ] at h4
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 (h4.eventually h3)
    refine ⟨ε, hε, fun r x hr hx hx' hx0 => ?_⟩
    have h8 := h7 (r, φ r x) (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt hr hx')
    rw [(h2 _ hx).2] at h8
    exact h8 (by simp [A, hx0])
  · have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => A (φ 0 x)) (i m) = A.comp D :=
      (A.hasMFDerivAt.comp (i m) (h.mdifferentiableAt hm).hasMFDerivAt).mfderiv
    let y : E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (τ 0, η) m)
    have h5 : (D y 2).im = 0 := h.im_mfderiv_eq_zero hm (hi.mdifferentiableAt (by simp)) _ 2
    have h6 : A (D (J (τ 0) (i m) y)) = (D y 2).re := by
      rw [show D (J (τ 0) (i m) y) = Complex.I • D y from h.mfderiv_structure _ hm y]
      simp [A]
    refine fun h7 => hd (Complex.ext ?_ h5)
    exact h6.symm.trans ((congrArg (fun L : E →L[ℝ] ℝ => L (J (τ 0) (i m) y)) h4).symm.trans h7)

end ChainSystem

end BareCurves
