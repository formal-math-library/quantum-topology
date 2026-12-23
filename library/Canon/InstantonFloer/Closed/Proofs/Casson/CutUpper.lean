/-
The velocity fields of the second side of a cut.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.ClassMap
import Canon.InstantonFloer.Closed.Proofs.Casson.CutLower

/-!
# Velocities of the second side

A continuous family of connections which agree above the layers with a smooth family of flat
connections, whose levels have the values of curves of free tuples of the second side, has
velocity fields linear in the velocities of the tuples.  Above the layers they solve the
linearised equation and are closed; on the generators of a higher level their periods are the
differential of the restriction, the orbit of a vector gives covariant derivatives, and on the
loops of the side they take all periods.  These are the data of the upper side of the cut complex.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_upperVelocities`: the fields.
-/

open Set Filter Topology Matrix InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {g : ℕ} (C : CollarLayers o g)

omit [T2Space M] in
/-- What is above a height decreases with it. -/
private theorem above_antitone {a m : ℝ} (h : m ≤ a) : C.above a ⊆ C.above m :=
  compl_subset_compl.2 (union_subset_union_right _
    (image_mono (prod_mono subset_rfl (Icc_subset_Icc_right h))))

/-- Where a connection is flat above a height, each transport of a higher level has the tuple
given through the pieces above. -/
private theorem levelTuple_eq_of_pieces {m r : ℝ} (hm : 0 ≤ m) (hmr : m < r) {A : Form M}
    (hA : IsConnection A) (hflat : ∀ z ∈ C.above m, ∀ c, starCurvature e A c z = 0)
    {u : SUTwoTuple (Fin g)}
    (h : ∀ τ : PathTransport (C.above m) (unitary ℍ[ℝ]), IsFlatTransport e A Subtype.val τ →
      ∀ l : C(C.surface, ↥(C.above m)), (∀ p, (l p : M) = C.collar (p, r)) →
        C.levelTuple (τ.comap l) = restriction C.rightWord u)
    {τ : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, r)) τ) :
    C.levelTuple τ = restriction C.rightWord u := by
  have hmem : ∀ p, C.collar (p, r) ∈ C.above m := fun p => (C.collar_mem_above hm).2 hmr
  have hj : Continuous fun p : C.surface => C.collar (p, r) :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (e := e) hA
    (continuous_subtype_val (p := (· ∈ C.above m))) fun p =>
      mem_of_superset ((C.isOpen_above m).mem_nhds p.2) hflat
  let l : C(C.surface, ↥(C.above m)) :=
    ⟨fun p => ⟨C.collar (p, r), hmem p⟩, hj.subtype_mk hmem⟩
  rw [hτ.unique hA hj (fun p => mem_of_superset ((C.isOpen_above m).mem_nhds (hmem p)) hflat)
    (hσ.comap l)]
  exact h σ hσ l fun p => rfl

/-- On loops of the second side pushed above a height the transports have the free tuple, when
the words of the surface generate. -/
private theorem loopTuple_eq (hV : Subgroup.closure (range C.rightWord) = ⊤) {a m r : ℝ}
    (hm : 0 ≤ m) (hma : m ≤ a) (har : a < r) {A : Form M} (hA : IsConnection A)
    (hflat : ∀ z ∈ C.above m, ∀ c, starCurvature e A c z = 0) {u : SUTwoTuple (Fin g)}
    (h : ∀ τ : PathTransport (C.above m) (unitary ℍ[ℝ]), IsFlatTransport e A Subtype.val τ →
      ∀ l : C(C.surface, ↥(C.above m)), (∀ p, (l p : M) = C.collar (p, r)) →
        C.levelTuple (τ.comap l) = restriction C.rightWord u)
    {R : C(↥C.V, ↥(C.above a))} (hR : ∀ p, (R (C.rightInclusion p) : M) = C.collar (p, r))
    {p : Fin g → Path (Set.inclusion inter_subset_right (C.inclusion C.base) : C.V)
      (Set.inclusion inter_subset_right (C.inclusion C.base))}
    (hp : ∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i)) =
      C.freeRight (FreeGroup.of i))
    {σ : PathTransport (C.above a) (unitary ℍ[ℝ])} (hσ : IsFlatTransport e A Subtype.val σ)
    (i : Fin g) : unitaryMatrix (σ.toFun ((p i).map R.continuous))⁻¹ = u i := by
  have hf : IsFlatTransport e A (fun q => C.collar (q, r))
      ((σ.comap R).comap C.rightInclusion) := by
    convert (hσ.comap R).comap C.rightInclusion using 1
    exact funext fun q => (hR q).symm
  have hy := (C.levelTuple_comap C.freeRight C.rightWord (σ.comap R) C.rightInclusion rfl
    fun j => C.freeRight.apply_symm_apply _).symm.trans
      (C.levelTuple_eq_of_pieces hm (hma.trans_lt har) hA hflat h hf)
  have hi := congrFun (restriction_injective hV hy) i
  rw [← hp i] at hi
  exact hi

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {Q : Type*} [TopologicalSpace Q]
  {N : ℕ} {T : Fin N → SU2Rep.TwistCurve g} {P : PerturbationFamily e} {π : Q → P.Element}
  {s : Q → Fin N → ℝ} {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hgrad : ∀ q B, IsConnection B → ∀ c x, P.gradient (π q) B c x = ∑ k, s q k • ν k B c x)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
include hν hgrad

/-- **The velocities of the second side.**  The velocity fields of a family `G` along the
directions `L`, read at connections `B` which agree with it above `m`, for tuples which the
levels `r` of the connections on the lines restrict. -/
theorem exists_upperVelocities (hV : Subgroup.closure (range C.rightWord) = ⊤)
    {W₀ : Set W} (hW₀ : IsOpen W₀) {G : W → Form M} (hG : ∀ v ∈ W₀, IsConnection (G v))
    (hGs : ∀ c, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : W × M => G p.1 c p.2) (W₀ ×ˢ univ))
    {θ : Q → W} (hθ : Continuous θ) (hθ₀ : ∀ q, θ q ∈ W₀)
    {L : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] W} (hL : ∀ f, Continuous fun q => L q f)
    {B : Q → Form M} (hB : ∀ q, IsConnection (B q)) {m r : ℝ} (hm0 : 0 ≤ m)
    (hm : 2 * N - 1 / 2 ≤ m) (hmr : m < r)
    (hBG : ∀ q, ∀ z ∈ C.above m, ∀ c, B q c z = G (θ q) c z)
    (hflat : ∀ v ∈ W₀, ∀ z ∈ C.above m, ∀ c, starCurvature e (G v) c z = 0)
    {y : Q → SUTwoTuple (Fin g)}
    (htup : ∀ q f, ∃ tup : ℝ → SUTwoTuple (Fin g), HasTangents tup ∧ tup 0 = y q ∧
      velocity tup = f ∧ ∀ t : ℝ, θ q + t • L q f ∈ W₀ →
        ∀ τ : PathTransport (C.above m) (unitary ℍ[ℝ]),
          IsFlatTransport e (G (θ q + t • L q f)) Subtype.val τ →
            ∀ l : C(C.surface, ↥(C.above m)), (∀ p, (l p : M) = C.collar (p, r)) →
              C.levelTuple (τ.comap l) = restriction C.rightWord (tup t)) :
    ∃ vel : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] formFields e,
      (∀ f, Continuous fun p : Q × M => (vel p.1 f).1 p.2) ∧
      (∀ q f, ∀ x ∈ C.above m, (formHessian P (π q) (hB q) (vel q f)).1 x = 0 ∧
        ∀ c, starCovCurl e (B q) (toPair (vel q f).1).2 c x = 0) ∧
      (∀ q f (hr : Continuous fun p => C.collar (p, r))
        (τ : PathTransport C.surface (unitary ℍ[ℝ])),
        IsFlatTransport e (B q) (fun p => C.collar (p, r)) τ →
        ∀ p : Fin g × Fin 2 → Path C.base C.base,
          (∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j) →
          ∀ j, period e (B q) (toPair (vel q f).1).2 ((p j).map hr) =
            transportVector (τ.toFun (p j)) (imQuaternion fun l =>
              (differentialMatrix (restriction C.rightWord) (y q) *ᵥ f) (j, l))) ∧
      (∀ q, ∀ η : ℍ[ℝ], η.re = 0 → ∃ ψ, ψ (C.collar (C.base, r)) = η ∧
        IsPrimitiveOn e (B q) (toPair (vel q (orbitMatrix (y q) *ᵥ imCoords η)).1).2
          (C.above m) ψ) ∧
      ∀ a, m ≤ a → a < r → ∃ (xV : C.above a) (p : Fin g → Path xV xV),
        Subgroup.closure (range fun i =>
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤ ∧
        ∀ q (η : Fin g → ℍ[ℝ]), (∀ i, (η i).re = 0) → ∃ f, ∀ i,
          period e (B q) (toPair (vel q f).1).2 ((p i).map continuous_subtype_val) = η i := by
  obtain ⟨vel, hvel, hc⟩ := exists_velocityFields e hW₀ hG hGs hθ hθ₀ hL
  have hop := C.isOpen_above m
  have hBflat : ∀ q, ∀ z ∈ C.above m, ∀ c, starCurvature e (B q) c z = 0 := fun q z hz c => by
    rw [starCurvature_congr_germ e (fun c' => eventually_of_mem (hop.mem_nhds hz) fun x hx =>
      hBG q x hx c') c]
    exact hflat _ (hθ₀ q) z hz c
  have hout : ∀ x ∈ C.above m, ∀ k : Fin N,
      x ∉ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ Metric.closedBall 0 (1 / 2)) :=
    fun x hx k hk => Set.disjoint_left.1 (C.disjoint_layer_above T hm k) hk hx
  have hgrad0 : ∀ q A, IsConnection A → ∀ x ∈ C.above m, ∀ c, P.gradient (π q) A c x = 0 :=
    fun q A hA x hx c => by
      rw [hgrad q A hA c x, Finset.sum_eq_zero fun k _ => by
        rw [IsLayer.gradient_eq_zero _ hA (hν k A hA) (hout x hx k) c, smul_zero]]
  have hess : ∀ q f, ∀ x ∈ C.above m, (formHessian P (π q) (hB q) (vel q f)).1 x = 0 :=
    fun q f x hx => formHessian_velocity_eq_zero_of_eqOn hW₀ hG hGs (hB q) (hθ₀ q) hop (hBG q)
      (hvel q f) hx
      (fun t ht c => by rw [hflat _ ht x hx c, hgrad0 q _ (hG _ ht) x hx c, add_zero])
      fun A A' hA hA' _ c => by rw [hgrad0 q A hA x hx c, hgrad0 q A' hA' x hx c]
  -- the periods on loops of the side pushed above a height
  have hloops : ∀ {a}, m ≤ a → a < r →
      ∃ (xV : C.above a) (p : Fin g → Path xV xV), (xV : M) = C.collar (C.base, r) ∧
        Subgroup.closure (range fun i =>
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤ ∧
        ∀ q (σ : PathTransport (C.above a) (unitary ℍ[ℝ])),
          IsFlatTransport e (B q) Subtype.val σ →
          (fun i => unitaryMatrix (σ.toFun (p i))⁻¹) = y q ∧
          ∀ f i, period e (B q) (toPair (vel q f).1).2 ((p i).map continuous_subtype_val) =
            star (σ.toFun (p i) : ℍ[ℝ]) * imQuaternion (fun l => f (i, l)) *
              (σ.toFun (p i) : ℍ[ℝ]) := by
    intro a hma har
    obtain ⟨R, p, hR, hp, hgen⟩ := C.exists_upperLoops (hm0.trans hma) har
    have hsub := above_antitone C hma
    refine ⟨_, fun i => (p i).map R.continuous, hR C.base, hgen, fun q σ hσ => ⟨?_, fun f => ?_⟩⟩
    · obtain ⟨tup, -, h0, -, htr⟩ := htup q 0
      have hσG := hσ.congr (hB q) continuous_subtype_val
        (fun x => mem_of_superset (hop.mem_nhds (hsub x.2)) (hBflat q)) (hG _ (hθ₀ q))
        fun x => eventually_of_mem (hop.mem_nhds (hsub x.2)) fun z hz c => (hBG q z hz c).symm
      exact funext fun i => (C.loopTuple_eq hV hm0 hma har (hG _ (hθ₀ q)) (hflat _ (hθ₀ q))
        (u := y q) (by simpa [h0, hθ₀ q] using htr 0) hR hp hσG i)
    · obtain ⟨tup, htan, h0, hvf, htr⟩ := htup q f
      obtain ⟨-, h⟩ := period_velocity_line hW₀ hG hGs (hB q) (hθ₀ q) (ξ := L q f) hop
        (hBG q) (fun t ht => hflat _ ht) continuous_subtype_val (fun x => hsub x.2)
        (fun i => (p i).map R.continuous)
        (φ := fun u => u) (fun i => isSmoothValue_apply i) htan fun t ht τ hτ i =>
          C.loopTuple_eq hV hm0 hma har (hG _ ht) (hflat _ ht) (htr t ht) hR hp hτ i
      rw [← hvel q f] at h
      intro i
      rw [h σ hσ i, differentialMatrix_id_mulVec htan, hvf]
  refine ⟨vel, hc, fun q f x hx => ⟨hess q f x hx, fun c => ?_⟩, fun q f hr τ hτ p hp j => ?_,
    fun q η hη => ?_, fun a hma har => ?_⟩
  · have h := (C.formHessian_apply_eq_iff hν (hgrad q) (hB q) (v := (0 : formFields e))
      (hout x hx)).1 (hess q f x hx) c
    exact h.trans (by simp)
  · obtain ⟨tup, htan, h0, hvf, htr⟩ := htup q f
    have hmem : ∀ p, C.collar (p, r) ∈ C.above m := fun p => (C.collar_mem_above hm0).2 hmr
    obtain ⟨-, h⟩ := period_velocity_line hW₀ hG hGs (hB q) (hθ₀ q) (ξ := L q f) hop (hBG q)
      (fun t ht => hflat _ ht) hr hmem p
      (φ := restriction C.rightWord) (isSmoothFamily_wordMap C.rightWord) htan
      fun t ht τ' hτ' i => by
        have hj := congrFun (C.levelTuple_eq_of_pieces hm0 hmr (hG _ ht) (hflat _ ht) (htr t ht)
          hτ') i
        rw [levelTuple, ← hp i] at hj
        exact hj
    rw [← hvel q f] at h
    rw [h τ hτ j, h0, hvf]
    rfl
  · obtain ⟨x₀, p, hx₀, hgen, hper⟩ := hloops le_rfl hmr
    have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : PathConnectedSpace ↥(C.above m) := isPathConnected_iff_pathConnectedSpace.1
      (hop.isConnected_iff_isPathConnected.1 (C.isConnected_above hm0))
    obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (e := e) (hB q)
      (continuous_subtype_val (p := (· ∈ C.above m))) fun x =>
        mem_of_superset (hop.mem_nhds x.2) (hBflat q)
    obtain ⟨hy, hf⟩ := hper q σ hσ
    set b := (toPair (vel q (orbitMatrix (y q) *ᵥ imCoords η)).1).2
    obtain ⟨ψ, hψ, hprim⟩ := C.exists_isPrimitiveOn_above T (0 : Fin N → ℝ) hν (hB q) (b := b)
      (isSmoothPair_toPair _).2.2 hη hm0 le_rfl hm
      (fun x hx c => by simp [hBflat q x hx c]) (hBflat q) x₀ p hgen hσ
      (fun i => by rw [hy]; exact hf _ i) fun x hx c => by
        have h := (C.formHessian_apply_eq_iff hν (hgrad q) (hB q) (v := (0 : formFields e))
          (hout x hx)).1 (hess q (orbitMatrix (y q) *ᵥ imCoords η) x hx) c
        simpa [b] using h
    exact ⟨ψ, hx₀ ▸ hψ, hprim⟩
  · obtain ⟨xV, p, -, hgen, hper⟩ := hloops hma har
    refine ⟨xV, p, hgen, fun q η hη => ?_⟩
    obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (e := e) (hB q)
      (continuous_subtype_val (p := (· ∈ C.above a))) fun x =>
        mem_of_superset (hop.mem_nhds (above_antitone C hma x.2)) (hBflat q)
    obtain ⟨-, hf⟩ := hper q σ hσ
    obtain ⟨f, hf'⟩ := exists_period_eq (fun i => σ.toFun (p i)) hη
    exact ⟨f, fun i => (hf f i).trans (hf' i)⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end
