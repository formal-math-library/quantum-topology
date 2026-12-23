/-
The jump of the velocities on the slab of a cut family.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutLoops
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteComplex
import Canon.InstantonFloer.Closed.Proofs.Casson.GapFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PrescribedPeriods
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The jump on the slab

The periods of the velocities of the two sides on a level of the slab differ by the two
differentials at a meeting.  So forms on the slab with given periods on the generators of the
surface, whose curl is read through the differential of the relator, are closed at these values
and take up the jump up to a based covariant derivative, and forms told apart by these periods
have injective periods: the slab clauses of a cut family of cones.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabJump`: the primitive of a jump.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_cutJump`: the clauses of a cut family.
-/

open Set Filter Topology Matrix InstantonFloer.Closed Canon Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion unitInterval

noncomputable section

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {g : ℕ}
  (C : CollarLayers o g) {t₀ : ℝ} (hr : Continuous fun y => C.collar (y, t₀))

variable [CompactSpace M] {A : Form M} {a₁ l h b₁ : ℝ}

/-- **The primitive of a jump on a slab.**  Closed forms whose periods on loops of the generators
at a level differ by those of a third, given only about the slab, differ from it by the covariant
derivative of a function based on the level. -/
theorem exists_slabJump (hA : IsConnection A) (ha₁ : a₁ < l) (hb₁ : h < b₁) (ht₀ : t₀ ∈ Ioo l h)
    (hflat : ∀ x ∈ C.heights (Ioo l h), ∀ c, starCurvature e A c x = 0)
    {p : Fin g × Fin 2 → Path C.base C.base}
    (hp : ∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j)
    {bU bV w : Form M} (hbU : IsConnection bU) (hbV : IsConnection bV)
    (hws : ∀ c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w c) (C.heights (Ioo a₁ b₁)))
    (hwre : ∀ c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w c x).re = 0)
    (hcU : ∀ x ∈ C.heights (Ioo l h), ∀ c, starCovCurl e A bU c x = 0)
    (hcV : ∀ x ∈ C.heights (Ioo l h), ∀ c, starCovCurl e A bV c x = 0)
    (hcw : ∀ x ∈ C.heights (Ioo l h), ∀ c, starCovCurl e A w c x = 0)
    (hper : ∀ j, period e A bU ((p j).map hr) - period e A bV ((p j).map hr) =
      period e A w ((p j).map hr)) :
    ∃ ψ, ψ (C.collar (C.base, t₀)) = 0 ∧
      IsPrimitiveOn e A (bU - bV - w) (C.heights (Ioo l h)) ψ := by
  set O := C.heights (Ioo l h)
  have hO : IsOpen O := C.isOpen_heights isOpen_Ioo
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.1
    (hO.isConnected_iff_isPathConnected.1
      (C.isConnected_heights (isConnected_Ioo (ht₀.1.trans ht₀.2))))
  -- the third form cut off about the slab
  obtain ⟨l', hal, hll⟩ := exists_between ha₁
  obtain ⟨h', hhh, hhb⟩ := exists_between hb₁
  have hlh : l < h := ht₀.1.trans ht₀.2
  have hcl : ∀ l h : ℝ, IsClosed (C.heights (Icc l h)) := fun _ _ =>
    ((isCompact_univ.prod isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hsub : C.heights (Icc l h) ⊆ C.heights (Ioo l' h') :=
    image_mono (prod_mono subset_rfl (Icc_subset_Ioo hll hhh))
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (C.isOpen_heights isOpen_Ioo).isClosed_compl (hcl l h)
    (disjoint_compl_left.mono_right hsub)
  set bz : Form M := fun c x => χ x • w c x
  have hbz : IsConnection bz := fun c => by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ C.heights (Icc l' h')
      · exact χ.contMDiff.contMDiffAt.smul ((hws c).contMDiffAt
          ((C.isOpen_heights isOpen_Ioo).mem_nhds
            (image_mono (prod_mono subset_rfl (Icc_subset_Ioo hal hhb)) hx)))
      · exact (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
          (mem_of_superset ((hcl l' h').isOpen_compl.mem_nhds hx) fun y hy => by
            show χ y • w c y = 0
            rw [hχ0 fun hy' => hy (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hy'),
              Pi.zero_apply, zero_smul])
    · by_cases hx : x ∈ C.heights (Ioo a₁ b₁)
      · simp [bz, hwre c x hx]
      · simp [bz, show χ x = 0 from hχ0 fun hx' =>
          hx (image_mono (prod_mono subset_rfl (Ioo_subset_Ioo hal.le hhb.le)) hx')]
  have heq : ∀ x ∈ O, ∀ c, bz c x = w c x := fun x hx c => by
    show χ x • w c x = w c x
    rw [hχ1 (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hx), Pi.one_apply, one_smul]
  -- generating loops of the slab
  obtain ⟨ι, p', hι, hp', hgen⟩ := C.exists_slabGenerators ht₀.1 ht₀.2
  have hclass : (fun j => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p j).map ι.continuous))) = fun j => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p' j).map ι.continuous)) := funext fun j =>
    congrArg (FundamentalGroup.map ι C.base) ((hp j).trans (hp' j).symm)
  have hpath : ∀ (b : Form M) j, period e A b
      (((p j).map ι.continuous).map continuous_subtype_val) = period e A b ((p j).map hr) := by
    intro b j
    have hcast : ∀ {x y x' y' : M} (q : Path x y) (q' : Path x' y'), x = x' → y = y' →
        (∀ t, q t = q' t) → period e A b q = period e A b q' := by
      rintro x y x' y' q q' rfl rfl hq
      rw [Path.ext (funext hq)]
    exact hcast _ _ (hι _) (hι _) fun t => hι _
  obtain ⟨ψ, hψ0, hψ⟩ := exists_jump_primitive hO hA hflat hbU hbV hbz hcU hcV
    (fun x hx c => by
      rw [starCovCurl_congr_germ (b' := w) fun k =>
        eventually_of_mem (hO.mem_nhds hx) fun y hy => heq y hy k, hcw x hx c])
    (ι C.base) (fun j => (p j).map ι.continuous) (hclass ▸ hgen) fun j => by
      rw [period_congr (b₀ := bz) (b₁ := w) (p := ((p j).map ι.continuous).map
          continuous_subtype_val) hA hA hO (fun _ _ _ => rfl) heq fun t => (ι _).2,
        hpath, hpath, hpath, hper]
  refine ⟨ψ, by rw [← hι]; exact hψ0, fun x hx' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hψ x hx'
  exact ⟨h1, h2, fun c => (h3 c).trans (by simp [heq x hx' c])⟩

variable {Q : Type*} {N : ℕ}

/-- **The slab clauses of a cut family.**  Over meetings of a layered splitting pair, the forms
with the values of the slots as periods on the generators and the relator in their curl take up
the jump of velocities whose periods are the two differentials, and their periods tell them
apart. -/
theorem exists_cutJump {T : Fin N → TwistCurve g}
    {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)} (hs : IsSplittingPair wU wV)
    {u : Q → Fin N → ℝ} {a b : Q → SUTwoTuple (Fin g)}
    (hab : ∀ q, layerWord T (u q) (restriction wU (a q)) = restriction wV (b q))
    {A : Q → Form M} (hA : ∀ q, IsConnection (A q)) (ha₁ : a₁ < l) (hb₁ : h < b₁)
    (ht₀ : t₀ ∈ Ioo l h)
    (hflat : ∀ q, ∀ x ∈ C.heights (Ioo l h), ∀ c, starCurvature e (A q) c x = 0)
    {τ : Q → PathTransport C.surface (unitary ℍ[ℝ])}
    {p : Fin g × Fin 2 → Path C.base C.base}
    (hp : ∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j)
    {w : Q → Slots g →ₗ[ℝ] Form M}
    (hws : ∀ q z c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q z c) (C.heights (Ioo a₁ b₁)))
    (hwre : ∀ q z c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w q z c x).re = 0)
    {β : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Form M}
    {R : Q → Slots g →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ q, R q = toEuclideanLin (relatorDifferential (restriction wV (b q))))
    (hcurl : ∀ q z, ∀ x ∈ C.heights (Ioo l h), ∀ c,
      starCovCurl e (A q) (w q z) c x = β q (R q z) c x)
    (hperw : ∀ q z j, period e (A q) (w q z) ((p j).map hr) =
      transportVector ((τ q).toFun (p j)) (imQuaternion fun m => z.ofLp (j, m)))
    {velU velV : Q → Slots g →ₗ[ℝ] formFields e}
    (hcU : ∀ q f, ∀ x ∈ C.heights (Ioo l h), ∀ c,
      starCovCurl e (A q) (toPair (velU q f).1).2 c x = 0)
    (hcV : ∀ q f, ∀ x ∈ C.heights (Ioo l h), ∀ c,
      starCovCurl e (A q) (toPair (velV q f).1).2 c x = 0)
    (hperD : ∀ q f j, period e (A q) (toPair (velU q f).1).2 ((p j).map hr) -
        period e (A q) (toPair (velV q f).1).2 ((p j).map hr) =
      transportVector ((τ q).toFun (p j)) (imQuaternion fun m =>
        (pairDifferential (layerWord T (u q) ∘ restriction wU) (restriction wV) (a q) (b q) *ᵥ
          f.ofLp) (j, m)))
    {D : Q → Slots g →ₗ[ℝ] Slots g}
    (hD : ∀ q, D q = toEuclideanLin (pairDifferential (layerWord T (u q) ∘ restriction wU)
      (restriction wV) (a q) (b q))) :
    (∀ q f, ∃ ψ, ψ (C.collar (C.base, t₀)) = 0 ∧ IsPrimitiveOn e (A q)
      ((toPair (velU q f).1).2 - (toPair (velV q f).1).2 - w q (D q f))
      (C.heights (Ioo l h)) ψ) ∧
    ∀ q z, (∀ j, period e (A q) (w q z) ((p j).map hr) = 0) → z = 0 := by
  refine ⟨fun q f => ?_, fun q z hz => ?_⟩
  · refine C.exists_slabJump hr (hA q) ha₁ hb₁ ht₀ (hflat q) hp
      (isSmoothPair_toPair (velU q f).1).2.2 (isSmoothPair_toPair (velV q f).1).2.2
      (hws q _) (hwre q _) (hcU q f) (hcV q f) (fun x hx c => ?_) fun j => ?_
    · rw [hcurl q _ x hx c, hR, hD, toEuclideanLin_toEuclideanLin_eq_zero
        (relatorDifferential_mul_pairDifferential_layerWord hs T (u q) (hab q)), map_zero]
      rfl
    · rw [hperD, hperw]
      refine congrArg (fun v => transportVector _ (imQuaternion v)) (funext fun m => ?_)
      simp [hD, toLpLin_apply]
  · ext ⟨j, m⟩
    have hk := Unitary.mem_iff.1 ((τ q).toFun (p j)).2
    have h0 : imQuaternion (fun m => z.ofLp (j, m)) = 0 := by
      have h1 := congrArg (transportVector ((τ q).toFun (p j))⁻¹) ((hperw q z j).symm.trans (hz j))
      rwa [← transportVector_mul, mul_inv_cancel, transportVector_one,
        show transportVector ((τ q).toFun (p j))⁻¹ (0 : ℍ[ℝ]) = 0 by simp [transportVector]] at h1
    have h2 := congrArg imCoords h0
    have key : ∀ v : Fin 3 → ℝ, imCoords (imQuaternion v) = v := fun v => by
      funext k
      fin_cases k <;> rfl
    rw [key] at h2
    exact (congrFun h2 m).trans (by fin_cases m <;> rfl)

end FarTopology.InstantonClosed.Casson.CollarLayers

end
