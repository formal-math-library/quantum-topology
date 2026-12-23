/-
The velocities of both sides of the cut of a clamped critical family.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutDecompose
import Canon.InstantonFloer.Closed.Proofs.Casson.CutDirections
import Canon.InstantonFloer.Closed.Proofs.Casson.CutLower
import Canon.InstantonFloer.Closed.Proofs.Casson.CutUpper
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteComplex
import Canon.InstantonFloer.Closed.Proofs.Casson.PrimitiveFields
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic

/-!
# The velocities of a cut critical family

Along a family of critical connections of layers which agrees below and above a slab with smooth
families of the two sides, the slots of the surface move the values of the two sides by given
velocities.  So they give velocity fields of both sides which are covariant derivatives on the
orbit, whose jump on the level of the slab has the periods of the differential of the pair, and
up to which closed pairs are based exact.

## Main definitions

* `FarTopology.InstantonClosed.Casson.slotHalves`: the slots as pairs of halves.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_cutVelocities`: the velocities.
-/

open Set Filter Topology Matrix InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- The two halves of a vector of the slots, one for each side. -/
def slotHalves : Slots g ≃ₗ[ℝ] (Fin g × Fin 3 → ℝ) × (Fin g × Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ _).trans <| (LinearEquiv.funCongrLeft ℝ ℝ pairSlot.symm).trans <|
    LinearEquiv.sumArrowLequivProdArrow _ _ _ _

/-- The halves are read through the slots. -/
theorem slotHalves_apply (v : Slots g) :
    slotHalves v = (fun p => v.ofLp (pairSlot.symm (Sum.inl p)),
      fun p => v.ofLp (pairSlot.symm (Sum.inr p))) :=
  rfl

/-- The halves of the orbit of the pair are the two orbits. -/
theorem slotHalves_pairOrbit (a b : SUTwoTuple (Fin g)) (v : EuclideanSpace ℝ (Fin 3)) :
    slotHalves (toEuclideanLin (pairOrbit a b) v) =
      (orbitMatrix a *ᵥ v.ofLp, orbitMatrix b *ᵥ v.ofLp) := by
  rw [slotHalves_apply]
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;>
    simp [pairOrbit, toLpLin_apply, mulVec, dotProduct]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}

namespace CollarLayers

variable {N : ℕ} (C : CollarLayers o g) {T : Fin N → TwistCurve g} {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  {Q : Type*} [TopologicalSpace Q] {P : PerturbationFamily e} {π : Q → P.Element}
  {u : Q → Fin N → ℝ}
  (hgrad : ∀ q B, IsConnection B → ∀ a x,
    P.gradient (π q) B a x = ∑ k, C.signedTimes e T (u q) k • ν k B a x)
include hν hgrad

/-- **The velocities of a cut critical family**, at the level `2 N + 2`. -/
theorem exists_cutVelocities (hp : IsSplittingPair C.leftWord C.rightWord)
    {A G : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) → Form M}
    (hA : ∀ v, IsConnection (A v))
    (hAs : ∀ c, ContMDiff (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3))
      𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => A p.1 c p.2)
    (hAeq : ∀ v, ∃ μ : Fin N → Form M,
      (∀ k : Fin N, IsGradient e
        ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) (A v) (μ k)) ∧
      ∀ z ∈ C.below (2 * N + 4), ∀ c, starCurvature e (A v) c z +
        ∑ k, (C.bandSign e (T k) * v.2.2.2 k) • μ k c z = 0)
    (hline : ∀ v h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A v c z = 0)
    {O : Set (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ))} (hO : IsOpen O)
    (hG : ∀ v ∈ O, IsConnection (G v))
    (hGs : ∀ c, ContMDiffOn
      (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => G p.1 c p.2)
      (O ×ˢ univ))
    (hGf : ∀ v ∈ O, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (G v) c z = 0)
    {β : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) → SUTwoTuple (Fin g)}
    (hGl : ∀ v ∈ O, ∀ a : ℝ, 0 ≤ a → ∀ τ : PathTransport (C.above a) (unitary ℍ[ℝ]),
      IsFlatTransport e (G v) Subtype.val τ → ∀ l : C(C.surface, ↥(C.above a)),
        (∀ p, (l p : M) = C.collar (p, 2 * N + 2)) →
          C.levelTuple (τ.comap l) = restriction C.rightWord (β v))
    {α α' : Fin g → ℝ → ℍ[ℝ]} (hα : ∀ i t, ‖α i t‖ = 1 ∧ ‖α' i t‖ = 1)
    (hαA : ∀ v, ∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val τ →
      ∀ i, (C.leftTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
        Quaternion.toMatrix (α i v.1 * NormedSpace.exp (v.2.1 i).im))
    (hαG : ∀ v i, (β v i : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toMatrix (α' i v.1 * NormedSpace.exp (v.2.2.1 i).im))
    {θ : Q → ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)} {x y : Q → SUTwoTuple (Fin g)}
    (hθ : Continuous θ)
    (hθp : ∀ q, θ q ∈ O ∧ (θ q).2.2.2 = u q ∧ (∀ i, ‖(θ q).2.1 i‖ < 1) ∧
      (∀ i, ‖(θ q).2.2.1 i‖ < 1) ∧ β (θ q) = y q ∧
      ∀ τ : PathTransport C.U (unitary ℍ[ℝ]),
        IsFlatTransport e (A (θ q)) Subtype.val τ → C.leftTuple τ = x q)
    {B : Q → Form M} (hB : ∀ q, B q ∈ criticalSet P (π q))
    (hBA : ∀ q, ∀ z ∈ C.below (2 * N + 5 / 2), ∀ c, B q c z = A (θ q) c z)
    (hBG : ∀ q, ∀ z ∈ C.above (2 * N + 3 / 2), ∀ c, B q c z = G (θ q) c z)
    {coord : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {vec : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ[ℝ]}
    (hcv : ∀ v, coord (vec v) = v) (hvec : ∀ v, vec v = imQuaternion v.ofLp) :
    ∃ velU velV : Q → Slots g →ₗ[ℝ] formFields e,
      (∀ f, Continuous fun p : Q × M => (velU p.1 f).1 p.2) ∧
      (∀ f, Continuous fun p : Q × M => (velV p.1 f).1 p.2) ∧
      (∀ q v, ∃ ψ, ψ (C.collar (C.base, 2 * N + 2)) = vec v ∧ IsPrimitiveOn e (B q)
        (toPair (velU q (toEuclideanLin (pairOrbit (x q) (y q)) v)).1).2
        (C.below (2 * N + 5 / 2)) ψ) ∧
      (∀ q v, ∃ ψ, ψ (C.collar (C.base, 2 * N + 2)) = vec v ∧ IsPrimitiveOn e (B q)
        (toPair (velV q (toEuclideanLin (pairOrbit (x q) (y q)) v)).1).2
        (C.above (2 * N + 3 / 2)) ψ) ∧
      (∀ q f, ∀ z ∈ C.heights (Ioo (2 * (N : ℝ) + 3 / 2) (2 * N + 5 / 2)), ∀ c,
        starCovCurl e (B q) (toPair (velU q f).1).2 c z = 0 ∧
        starCovCurl e (B q) (toPair (velV q f).1).2 c z = 0) ∧
      (∀ q f (hr : Continuous fun p => C.collar (p, 2 * N + 2))
        (τ : PathTransport C.surface (unitary ℍ[ℝ])),
        IsFlatTransport e (B q) (fun p => C.collar (p, 2 * N + 2)) τ →
        ∀ p : Fin g × Fin 2 → Path C.base C.base,
          (∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j) →
          ∀ j, period e (B q) (toPair (velU q f).1).2 ((p j).map hr) -
              period e (B q) (toPair (velV q f).1).2 ((p j).map hr) =
            transportVector (τ.toFun (p j)) (imQuaternion fun l =>
              (pairDifferential (layerWord T (u q) ∘ restriction C.leftWord)
                (restriction C.rightWord) (x q) (y q) *ᵥ f.ofLp) (j, l))) ∧
      ∀ a b, 2 * (N : ℝ) + 3 / 2 < a → a < 2 * N + 2 → 2 * (N : ℝ) + 2 < b →
        b < 2 * N + 5 / 2 → ∀ q, ∀ w w' : formFields e,
        (∀ z ∈ C.below b, (formHessian P (π q) (hB q).1 w).1 z = 0) →
        (∀ z ∈ C.above a, (formHessian P (π q) (hB q).1 w').1 z = 0) →
        ∃ γU γV f, fieldValue coord (C.collar (C.base, 2 * N + 2)) γU = 0 ∧
          fieldValue coord (C.collar (C.base, 2 * N + 2)) γV = 0 ∧
          (∀ z ∈ C.below b, w.1 z = (gaugeEnd (hB q).1 γU + velU q f).1 z) ∧
          ∀ z ∈ C.above a, w'.1 z = (gaugeEnd (hB q).1 γV + velV q f).1 z := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨L, hLc, hLt, hL⟩ := exists_slotDirections hθ (fun q => (hθp q).2.2.1)
    fun q => (hθp q).2.2.2.1
  let L₁ : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) :=
    fun q => L q ∘ₗ slotHalves.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  let L₂ : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) :=
    fun q => L q ∘ₗ slotHalves.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  -- the tuples of the first side
  choose τ hτ using fun v => exists_isFlatTransport_of_flat (e := e) (hA v)
    (continuous_subtype_val (p := (· ∈ C.U))) fun z => eventually_of_mem
      ((C.isOpen_below (by norm_num : (0 : ℝ) < 1 / 2)).mem_nhds (Or.inl z.2)) fun z hz c => by
    obtain ⟨μ, hμ, heq⟩ := hAeq v
    refine C.starCurvature_eq_zero_of_height e (hA v) hμ (heq z ?_) (fun p r hzr hr => ?_) c
    · exact hz.imp id fun h => image_mono (prod_mono subset_rfl
        (Iio_subset_Iio (by linarith))) h
    · rw [hzr, C.collar_mem_below (by norm_num)] at hz
      linarith [hr.1]
  have htupU : ∀ q f, ∃ tup : ℝ → SUTwoTuple (Fin g), HasTangents tup ∧ tup 0 = x q ∧
      velocity tup = f ∧ ∀ t : ℝ,
        (∀ z ∈ C.below (2 * N + 5 / 2), ∀ c, starCurvature e (A (θ q + t • L₁ q f)) c z +
          ∑ k, C.signedTimes e T (u q) k • ν k (A (θ q + t • L₁ q f)) c z = 0) ∧
        ∀ σ : PathTransport C.U (unitary ℍ[ℝ]),
          IsFlatTransport e (A (θ q + t • L₁ q f)) Subtype.val σ → C.leftTuple σ = tup t :=
    fun q f => by
    obtain ⟨htan, hvel⟩ := (hL q (slotHalves.symm (f, 0)) (fun i => α i (θ q).1)
        (fun i => (hα i _).1)
      fun t => C.leftTuple (τ (θ q + t • L₁ q f))).1 fun t i => by
        rw [hαA _ _ (hτ _), show θ q + t • L₁ q f = θ q + t • L q (slotHalves.symm (f, 0)) from rfl,
          (hLt q _ t).1]
    refine ⟨_, htan, ?_, hvel.trans (congrArg Prod.fst ((slotHalves_apply _).symm.trans
      (slotHalves.apply_symm_apply (f, 0)))), fun t => ⟨fun z hz c => ?_, ?_⟩⟩
    · exact (hθp q).2.2.2.2.2 _ (by simpa using hτ (θ q + (0 : ℝ) • L₁ q f))
    · obtain ⟨μ, hμ, heq⟩ := hAeq (θ q + t • L₁ q f)
      have h := heq z (hz.imp id fun h => image_mono (prod_mono subset_rfl
        (Iio_subset_Iio (by linarith))) h) c
      simp only [show (θ q + t • L₁ q f).2.2.2 = u q from ((hLt q _ t).2).trans (hθp q).2.1,
        fun k => eq_of_isGradient (hμ k) (hν k _ (hA _))] at h
      exact h
    · exact fun σ hσ => funext fun i => Subtype.ext <| by rw [hαA _ _ hσ, hαA _ _ (hτ _)]
  obtain ⟨vU, hUc, hUsol, hUflat, hUper, hUorb, hUall⟩ :=
    C.exists_lowerVelocities hν hgrad hp.relator_left (fun q k => rfl) hA hAs hline hθ
      (L := L₁) (fun f => hLc _) (fun q => (hB q).1) (by linarith) (by linarith) hBA htupU
  -- the tuples of the second side
  have habove : ∀ z ∈ C.above (2 * (N : ℝ) + 3 / 2), z ∈ C.heights (Ioi (-1)) ∪ C.V :=
    fun z hz => Or.inr ((C.splitting.union_eq_univ.ge (mem_univ z)).resolve_left
      fun h => hz (Or.inl h))
  have htupV : ∀ q f, ∃ tup : ℝ → SUTwoTuple (Fin g), HasTangents tup ∧ tup 0 = y q ∧
      velocity tup = f ∧ ∀ t : ℝ, θ q + t • L₂ q f ∈ O →
        ∀ σ : PathTransport (C.above (2 * (N : ℝ) + 3 / 2)) (unitary ℍ[ℝ]),
          IsFlatTransport e (G (θ q + t • L₂ q f)) Subtype.val σ →
            ∀ l : C(C.surface, ↥(C.above (2 * (N : ℝ) + 3 / 2))),
              (∀ p, (l p : M) = C.collar (p, 2 * N + 2)) →
              C.levelTuple (σ.comap l) = restriction C.rightWord (tup t) := fun q f => by
    obtain ⟨htan, hvel⟩ := (hL q (slotHalves.symm (0, f)) (fun i => α' i (θ q).1)
        (fun i => (hα i _).2)
      fun t => β (θ q + t • L₂ q f)).2 fun t i => by
        rw [hαG, show θ q + t • L₂ q f = θ q + t • L q (slotHalves.symm (0, f)) from rfl,
          (hLt q _ t).1]
    exact ⟨_, htan, by simpa using (hθp q).2.2.2.2.1, hvel.trans (congrArg Prod.snd
      ((slotHalves_apply _).symm.trans (slotHalves.apply_symm_apply (0, f)))),
      fun t ht σ hσ l hl => hGl _ ht _ (by linarith) σ hσ l hl⟩
  obtain ⟨vV, hVc, hVsol, hVper, hVorb, hVall⟩ :=
    C.exists_upperVelocities hν hgrad hp.closure_range_right hO hG hGs hθ
      (fun q => (hθp q).1) (L := L₂) (fun f => hLc _) (fun q => (hB q).1) (by linarith)
      (by linarith) (r := 2 * N + 2) (by linarith) hBG (fun v hv z hz => hGf v hv z (habove z hz))
      htupV
  -- the fields on the slots
  have hvq : ∀ v, imCoords (vec v) = v.ofLp := fun v => by rw [hvec, imCoords_imQuaternion]
  have hre : ∀ v, (vec v).re = 0 := fun v => by rw [hvec]; rfl
  let half₁ : Slots g →ₗ[ℝ] Fin g × Fin 3 → ℝ :=
    LinearMap.fst ℝ _ _ ∘ₗ slotHalves.toLinearMap
  let half₂ : Slots g →ₗ[ℝ] Fin g × Fin 3 → ℝ :=
    LinearMap.snd ℝ _ _ ∘ₗ slotHalves.toLinearMap
  refine ⟨fun q => vU q ∘ₗ half₁, fun q => vV q ∘ₗ half₂,
    fun f => hUc _, fun f => hVc _, fun q v => ?_, fun q v => ?_, fun q f z hz c => ⟨?_, ?_⟩,
    fun q f hr σ hσ p hpj j => ?_, fun a b ha har hrb hb q w w' hw hw' => ?_⟩
  · obtain ⟨ψ, h0, h⟩ := hUorb q (vec v) (hre v) (2 * N + 2) (by linarith) (by linarith)
    refine ⟨ψ, h0, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, slotHalves_pairOrbit,
      LinearMap.fst_apply, ← hvq v, half₁]
    exact h
  · obtain ⟨ψ, h0, h⟩ := hVorb q (vec v) (hre v)
    refine ⟨ψ, h0, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, slotHalves_pairOrbit,
      LinearMap.snd_apply, ← hvq v, half₂]
    exact h
  · exact hUflat q _ _ (by linarith) z hz c
  · have hz' : z ∈ C.above (2 * (N : ℝ) + 3 / 2) := by
      obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := hz
      exact (C.collar_mem_above (by linarith)).2 hh.1
    exact (hVsol q _ z hz').2 c
  · simp only [LinearMap.comp_apply]
    rw [hUper q _ _ hr (by linarith) (by linarith) (by linarith) σ hσ p hpj j,
      hVper q _ hr σ hσ p hpj j, ← transportVector_sub, ← map_sub, pairDifferential_mulVec]
    rfl
  -- closed pairs
  obtain ⟨xU, pU, hgenU, hsurjU⟩ := hUall (1 / 2) (by norm_num) le_rfl (by linarith)
  obtain ⟨xV, pV, hgenV, hsurjV⟩ := hVall a ha.le har
  have hsubA : C.above a ⊆ C.above (2 * (N : ℝ) + 3 / 2) := compl_subset_compl.2
    (union_subset_union_right _ (image_mono (prod_mono subset_rfl (Icc_subset_Icc_right ha.le))))
  have hsubB : C.below b ⊆ C.below (2 * N + 5 / 2) :=
    union_subset_union_right _ (image_mono (prod_mono subset_rfl (Iio_subset_Iio hb.le)))
  obtain ⟨parU, hparU₀, hparU₁, -, -⟩ := exists_primitiveFields e
    (C.isOpen_below (show (0 : ℝ) < 2 * N + 5 / 2 by linarith))
    (C.isConnected_below (by linarith)).isPreconnected (C.isOpen_above b).isClosed_compl
    (K := (C.above b)ᶜ) (fun z hz => by
      rcases not_not.1 hz with h | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exacts [Or.inl h, Or.inr (C.collar_mem_heights.2 (show t < _ by linarith [ht.2]))])
    (A := fun _ : Unit => B q) (fun _ => (hB q).1) (fun c =>
      ((hB q).1 c).1.continuous.comp continuous_snd)
    (b := fun _ => vU q ∘ₗ half₁ ∘ₗ toEuclideanLin (pairOrbit (x q) (y q)))
    (fun v => ((hUc _).comp (continuous_const.prodMk continuous_snd)).continuousOn)
    (x₀ := C.collar (C.base, 2 * N + 2))
    (fun h => (C.collar_mem_above (by linarith)).1 h |>.not_gt hrb)
    (η := fun _ => vec) (fun _ => continuous_const) fun _ v => by
      obtain ⟨ψ, h0, h⟩ := hUorb q (vec v) (hre v) (2 * N + 2) (by linarith) (by linarith)
      refine ⟨ψ, h0, ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, slotHalves_pairOrbit,
        LinearMap.fst_apply, ← hvq v, half₁]
      exact h
  obtain ⟨parV, hparV₀, hparV₁, -, -⟩ := exists_primitiveFields e
    (C.isOpen_above (2 * (N : ℝ) + 3 / 2))
    (C.isConnected_above (by linarith)).isPreconnected
    (C.isOpen_below (show (0 : ℝ) < a by linarith)).isClosed_compl
    (K := (C.below a)ᶜ) (fun z hz hz' => by
      rcases hz' with h | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exacts [hz (Or.inl h), hz (Or.inr (C.collar_mem_heights.2 (show t < a by linarith [ht.2])))])
    (A := fun _ : Unit => B q) (fun _ => (hB q).1) (fun c =>
      ((hB q).1 c).1.continuous.comp continuous_snd)
    (b := fun _ => vV q ∘ₗ half₂ ∘ₗ toEuclideanLin (pairOrbit (x q) (y q)))
    (fun v => ((hVc _).comp (continuous_const.prodMk continuous_snd)).continuousOn)
    (x₀ := C.collar (C.base, 2 * N + 2))
    (fun h => ((C.collar_mem_below (by linarith)).1 h).not_gt har)
    (η := fun _ => vec) (fun _ => continuous_const) fun _ v => by
      obtain ⟨ψ, h0, h⟩ := hVorb q (vec v) (hre v)
      refine ⟨ψ, h0, ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, slotHalves_pairOrbit,
        LinearMap.snd_apply, ← hvq v, half₂]
      exact h
  refine C.exists_decomposition hν (hgrad q) (hB q) (parU := parU ()) (parV := parV ())
    (val := fieldValue coord (C.collar (C.base, 2 * N + 2)))
    (J := toEuclideanLin (pairOrbit (x q) (y q)))
    (velU := vU q ∘ₗ half₁) (velV := vV q ∘ₗ half₂)
    (by norm_num) le_rfl (by linarith) (show 0 ≤ a by linarith) (by linarith) xU pU hgenU xV pV
    hgenV (fun c => (congrArg coord (hparU₀ () c)).trans (hcv c))
    (fun c => (congrArg coord (hparV₀ () c)).trans (hcv c))
    (fun c z hz => hparU₁ () c z fun h => ?_) (fun c z hz => hparV₁ () c z fun h => ?_)
    (fun f z hz => hUsol q _ z (hsubB hz)) (fun f z hz => (hVsol q _ z (hsubA hz)).1)
    (fun η hη => ?_) (fun η hη => ?_) (fun f f' => ?_) w w' hw hw'
  · rcases hz with h' | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exacts [h (Or.inl h'), ((C.collar_mem_above (by linarith)).1 h).not_gt ht]
  · rcases h with h' | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exacts [hz (Or.inl h'), ((C.collar_mem_above (by linarith)).1 hz).not_gt ht]
  · obtain ⟨f, hf⟩ := hsurjU q η hη
    exact ⟨slotHalves.symm (f, 0), fun i => by simpa [half₁] using hf i⟩
  · obtain ⟨f, hf⟩ := hsurjV q η hη
    exact ⟨slotHalves.symm (0, f), fun i => by simpa [half₂] using hf i⟩
  · refine ⟨slotHalves.symm ((slotHalves f).1, (slotHalves f').2), fun z _ => ?_, fun z _ => ?_⟩ <;>
      simp [half₁, half₂]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
