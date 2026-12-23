/-
Periods of a family of flat connections on a slab less the line over a puncture.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.InstantonFloer.Closed.Proofs.Casson.DiscPeriod
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTuple
import Canon.InstantonFloer.Closed.Proofs.Casson.SideVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PrescribedPeriods
import Canon.Lemmas.Port.Manifold.SurfaceComplexity.Puncture

/-!
# Periods on a punctured slab

A slab less the line over the puncture has the free group of the punctured surface, so a
continuous family of connections flat on it has periods with every value on the free generators,
continuous in the parameter.  The values are translated to the starts of the loops, as the
differentials of tuples are, so the period along the clockwise circle about the disc is the
differential of the relator.

## Main results

* `FarTopology.InstantonClosed.Casson.eq_imQuaternion_differentialMatrix`: cocycles of free groups
  are differentials of word maps.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_puncturedPeriods`: the periods.
-/

open Set Function Filter Topology Matrix InstantonFloer.Closed Canon Canon.CassonHeegaard
open Canon.CharacterVariety (toCoords ofCoords)
open scoped Manifold ContDiff Quaternion unitInterval

noncomputable section

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The differential of a word map at a product. -/
private theorem differentialMatrix_word_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : SUTwoTuple ι) (k : unitary ℍ[ℝ]) (v w : FreeGroup ι)
    (hk : FreeGroup.lift a w = unitaryMatrix k) (x : ι × Fin 3 → ℝ) :
    imQuaternion (fun l => (differentialMatrix (wordMap fun _ : Unit => v * w) a *ᵥ x) ((), l)) =
      transportVector k (imQuaternion fun l =>
          (differentialMatrix (wordMap fun _ : Unit => v) a *ᵥ x) ((), l)) +
        imQuaternion fun l => (differentialMatrix (wordMap fun _ : Unit => w) a *ᵥ x) ((), l) := by
  have hcol : ∀ (i : ι) (m : Fin 3),
      imQuaternion (fun l => differentialMatrix (wordMap fun _ : Unit => v * w) a ((), l) (i, m)) =
        transportVector k (imQuaternion fun l =>
            differentialMatrix (wordMap fun _ : Unit => v) a ((), l) (i, m)) +
          imQuaternion fun l =>
            differentialMatrix (wordMap fun _ : Unit => w) a ((), l) (i, m) := by
    intro i m
    set c : ℝ → SUTwoTuple ι := fun t => update a i (a i * oneParameter m t)
    have hc : HasTangents c := hasTangents_update a i m
    have hc0 : c 0 = a := by simp [c, oneParameter_zero]
    obtain ⟨F, hF⟩ := (isSmoothFamily_wordMap fun _ : Unit => v).hasTangents_comp (0 : ℝ) hc ()
    obtain ⟨H, hH⟩ := (isSmoothFamily_wordMap fun _ : Unit => w).hasTangents_comp (0 : ℝ) hc ()
    simp only [wordMap] at hF hH
    set P : SUTwoGroup := FreeGroup.lift a v
    have hvF : ∀ l, differentialMatrix (wordMap fun _ : Unit => v) a ((), l) (i, m) =
        toCoords (star (P : Matrix (Fin 2) (Fin 2) ℂ) * F) l := fun l =>
      (velocity_eq (c := fun t => wordMap (fun _ : Unit => v) (c t)) (D := fun _ => F)
        (fun _ => hF) () l).trans (by simp [wordMap, hc0, P])
    have hvH : ∀ l, differentialMatrix (wordMap fun _ : Unit => w) a ((), l) (i, m) =
        toCoords (star (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ) * H) l := fun l =>
      (velocity_eq (c := fun t => wordMap (fun _ : Unit => w) (c t)) (D := fun _ => H)
        (fun _ => hH) () l).trans (by simp [wordMap, hc0, hk])
    have hvM : ∀ l, differentialMatrix (wordMap fun _ : Unit => v * w) a ((), l) (i, m) =
        toCoords (star ((P * unitaryMatrix k : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) *
          (F * (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ) +
            (P : Matrix (Fin 2) (Fin 2) ℂ) * H)) l := fun l => by
      refine (velocity_eq (c := fun t => wordMap (fun _ : Unit => v * w) (c t))
        (D := fun _ => F * (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ) +
          (P : Matrix (Fin 2) (Fin 2) ℂ) * H) (fun _ => ?_) () l).trans (by
            simp [wordMap, hc0, hk, P])
      simpa [wordMap, hc0, hk, P] using hF.mul hH
    simp only [funext hvF, funext hvH, funext hvM]
    have hP : star (P : Matrix (Fin 2) (Fin 2) ℂ) * F =
        ofCoords (toCoords (star (P : Matrix (Fin 2) (Fin 2) ℂ) * F)) := by
      simpa [hc0, P] using hF.ofCoords_toCoords.symm
    have h1 : star ((P * unitaryMatrix k : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) *
          (F * (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ) +
            (P : Matrix (Fin 2) (Fin 2) ℂ) * H) =
        ofCoords (adCoords (unitaryMatrix k)⁻¹
            (toCoords (star (P : Matrix (Fin 2) (Fin 2) ℂ) * F))) +
          star (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ) * H := by
      rw [ofCoords_adCoords, ← hP, coe_inv, star_star, coe_mul, star_mul, mul_add,
        mul_assoc (star (unitaryMatrix k : Matrix (Fin 2) (Fin 2) ℂ)) _ (_ * H),
        ← mul_assoc (star (P : Matrix (Fin 2) (Fin 2) ℂ)) _ H,
        Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 P.2).1, one_mul]
      simp only [mul_assoc]
    rw [h1, map_add, CharacterVariety.toCoords_ofCoords, map_add]
    congr 1
    have hq : toQuaternion (unitaryMatrix k) = (k : ℍ[ℝ]) := by
      ext <;> simp [toQuaternion_apply, matrixQuaternion, Quaternion.toMatrix_apply]
    rw [show adCoords (unitaryMatrix k)⁻¹ (toCoords (star (P : Matrix (Fin 2) (Fin 2) ℂ) * F)) =
        adMatrix (unitaryMatrix k)⁻¹ *ᵥ toCoords (star (P : Matrix (Fin 2) (Fin 2) ℂ) * F) from
      (LinearMap.toMatrix'_mulVec _ _).symm, imQuaternion_adMatrix, toQuaternion_inv, hq,
      star_star]
    rfl
  have hlin : ∀ (M : Matrix (Unit × Fin 3) (ι × Fin 3) ℝ),
      imQuaternion (fun l => (M *ᵥ x) ((), l)) =
        ∑ r, x r • imQuaternion fun l => M ((), l) r := fun M => by
    rw [show (fun l => (M *ᵥ x) ((), l)) = ∑ r, x r • fun l => M ((), l) r from funext fun l => by
      simp [Matrix.mulVec, dotProduct, mul_comm], map_sum]
    simp only [map_smul]
  simp only [hlin, transportVector, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hcol r.1 r.2, smul_add, transportVector, mul_smul_comm, smul_mul_assoc]

/-- **Cocycles of free groups are differentials of word maps**, both translated to the start. -/
theorem eq_imQuaternion_differentialMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : FreeGroup ι →* unitary ℍ[ℝ]) {c : FreeGroup ι → ℍ[ℝ]}
    (hc : ∀ v w, c (v * w) = transportVector (h w) (c v) + c w) (x : ι × Fin 3 → ℝ)
    (hx : ∀ i, c (FreeGroup.of i) = imQuaternion fun l => x (i, l)) (w : FreeGroup ι) :
    c w = imQuaternion fun l => (differentialMatrix (wordMap fun _ : Unit => w)
      (fun i => unitaryMatrix (h (FreeGroup.of i))) *ᵥ x) ((), l) := by
  set a : SUTwoTuple ι := fun i => unitaryMatrix (h (FreeGroup.of i))
  have hlift : FreeGroup.lift a = unitaryMatrix.comp h := FreeGroup.ext_hom _ _ fun i => by simp [a]
  let D : FreeGroup ι → ℍ[ℝ] := fun w =>
    imQuaternion fun l => (differentialMatrix (wordMap fun _ : Unit => w) a *ᵥ x) ((), l)
  have hD : ∀ v w, D (v * w) = transportVector (h w) (D v) + D w := fun v w =>
    differentialMatrix_word_mul a (h w) v w (by rw [hlift]; rfl) x
  have hof : ∀ i, D (FreeGroup.of i) = imQuaternion fun l => x (i, l) := fun i => by
    refine congrArg imQuaternion (funext fun l => ?_)
    have hv : ∀ r : ι × Fin 3,
        differentialMatrix (wordMap fun _ : Unit => FreeGroup.of i) a ((), l) r =
        Pi.single (M := fun _ : ι × Fin 3 => ℝ) r 1 (i, l) := fun r => by
      rw [← velocity_update a r.1 r.2]
      simp [differentialMatrix, velocity, wordMap]
    simp [Matrix.mulVec, dotProduct, hv, Pi.single_apply]
  have hone : ∀ {d : FreeGroup ι → ℍ[ℝ]},
      (∀ v w, d (v * w) = transportVector (h w) (d v) + d w) → d 1 = 0 := fun hd => by
    have h1 := hd 1 1
    rw [mul_one, map_one, transportVector_one] at h1
    exact left_eq_add.1 h1
  show c w = D w
  induction w using FreeGroup.induction_on with
  | C1 => rw [hone hc, hone hD]
  | of i => exact (hx i).trans (hof i).symm
  | inv_of i hi =>
    have hinv : ∀ {d : FreeGroup ι → ℍ[ℝ]},
        (∀ v w, d (v * w) = transportVector (h w) (d v) + d w) →
          d (FreeGroup.of i)⁻¹ = -transportVector (h (FreeGroup.of i)⁻¹) (d (FreeGroup.of i)) :=
      fun hd => eq_neg_of_add_eq_zero_right (by rw [← hd, mul_inv_cancel, hone hd])
    rw [hinv hc, hinv hD, hi]
  | mul v w hv hw => rw [hc, hD, hv, hw]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o'} {Q : Type*} [TopologicalSpace Q] {g : ℕ}

namespace CollarLayers

variable (C : CollarLayers o g)

/-- **Periods on a punctured slab.**  There are loops at height `t₀` lifting the free generators of
the punctured surface, a path `w` to the clockwise circle `γ` of radius one, all missing a closed
disc, and for every continuous family of values on the generators periods on all paths: on the
generators the values carried along the loops, on the circle the differential of the relator
carried along `w`. -/
theorem exists_puncturedPeriods {A : Q → Form M} (hA : ∀ q, IsConnection (A q)) {l t₀ h : ℝ}
    (ht₀ : t₀ ∈ Ioo l h)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ C.heights (Ioo l h)))
    (hflat : ∀ q, ∀ x ∈ C.heights (Ioo l h), ∀ a, starCurvature e (A q) a x = 0) :
    let U : Set M := C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l h)
    ∃ (x₀ c₁ : U) (τ : Q → PathTransport U (unitary ℍ[ℝ])) (p : Fin g × Fin 2 → Path x₀ x₀)
      (w : Path x₀ c₁) (γ : Path c₁ c₁) (ρ : ℝ),
      IsOpen U ∧ IsPathConnected U ∧ U ⊆ C.heights (Ioo l h) ∧
      (x₀ : M) = C.collar (C.base, t₀) ∧ ρ ∈ Ioo 0 1 ∧
      (∀ q, IsFlatTransport e (A q) Subtype.val (τ q)) ∧
      (∀ j t, (p j t : M) ∈ C.collar '' ((C.disc '' Metric.closedBall 0 ρ)ᶜ ×ˢ {t₀})) ∧
      (∀ t, (w t : M) ∈ C.collar '' ((C.disc '' Metric.closedBall 0 ρ)ᶜ ×ˢ {t₀})) ∧
      (∀ t : I, (γ t : M) = C.collar (C.disc (discCircle 1 (-(2 * Real.pi * t))), t₀)) ∧
      (∀ j, ∃ r : Path C.base C.base,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) = C.generators j ∧
          ∀ t, (p j t : M) = C.collar (r t, t₀)) ∧
      (∀ q τ', IsFlatTransport e (A q) (fun y => C.collar (y, t₀)) τ' →
        C.levelTuple τ' = fun j => unitaryMatrix ((τ q).toFun (p j))⁻¹) ∧
      (∀ q, (τ q).toFun γ = 1) ∧
      ∀ z : Q → (Fin g × Fin 2) × Fin 3 → ℝ, Continuous z →
        ∃ P : Q → ∀ {a b : U}, Path a b → ℍ[ℝ],
          (∀ {a b : U} (r : Path a b), Continuous fun q => P q r) ∧ ∀ q,
          (∀ {a b : U} (r : Path a b), (P q r).re = 0) ∧
          (∀ {a b d : U} (r : Path a b) (r' : Path b d),
            P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r') ∧
          (∀ {a b : U} {r r' : Path a b}, r.Homotopic r' → P q r = P q r') ∧
          (∀ j, P q (p j) =
            transportVector ((τ q).toFun (p j)) (imQuaternion fun i => z q (j, i))) ∧
          P q γ = transportVector ((τ q).toFun w) (imQuaternion
            (relatorDifferential (fun j => unitaryMatrix ((τ q).toFun (p j))⁻¹) *ᵥ z q)) := by
  intro U
  -- the punctured surface and the punctured slab
  let Y : Set C.surface := {C.disc 0}ᶜ
  have hbase : C.base ∈ Y := fun h => C.base_notMem_disc
    ⟨0, Metric.mem_closedBall_self zero_le_one, (mem_singleton_iff.1 h).symm⟩
  have : LocallyPathConnectedSpace C.surface :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface
  have : PathConnectedSpace C.surface :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hYc : IsPathConnected Y :=
    (Port.isPathConnected_compl_point_and_surjective
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) _, mem_chart_source _ _⟩).1
  have hcol : Continuous C.collar := C.isLocalDiffeomorph.contMDiff.continuous
  have hemb : IsOpenEmbedding C.collar :=
    C.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective C.injective
  have hUo : IsOpen U := hemb.isOpenMap _ (isOpen_compl_singleton.prod isOpen_Ioo)
  have hUsub : U ⊆ C.heights (Ioo l h) := image_mono (prod_mono (subset_univ _) subset_rfl)
  have hUc : IsPathConnected U :=
    (hYc.prod ((convex_Ioo l h).isPathConnected ⟨t₀, ht₀⟩)).image hcol
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  let jY : C(Y, U) := ⟨fun y => ⟨C.collar (y.1, t₀), mem_image_of_mem _ ⟨y.2, ht₀⟩⟩, by fun_prop⟩
  let hom : (C.surface × ℝ) ≃ₜ range C.collar := hemb.isEmbedding.toHomeomorph
  let back : C(U, C.surface × ℝ) :=
    ⟨fun x => hom.symm ⟨x.1, image_subset_range _ _ x.2⟩, by fun_prop⟩
  have hback : ∀ x, C.collar (back x) = x.1 := fun x =>
    congrArg Subtype.val (hom.apply_symm_apply ⟨x.1, image_subset_range _ _ x.2⟩)
  have hmem : ∀ x, back x ∈ Y ×ˢ Ioo l h := fun x => by
    obtain ⟨z, hz, he⟩ := x.2
    rwa [← C.injective ((hback x).trans he.symm)] at hz
  let proj : C(U, Y) := ⟨fun x => ⟨(back x).1, (hmem x).1⟩, by fun_prop⟩
  let y₀ : Y := ⟨C.base, hbase⟩
  let x₀ : U := jY y₀
  have hback₀ : ∀ y, back (jY y) = ((y : C.surface), t₀) := fun y => C.injective (hback (jY y))
  have hproj : ∀ y, proj (jY y) = y := fun y => Subtype.ext (congrArg Prod.fst (hback₀ y))
  -- transports and their holonomies
  choose τ hτ using fun q => exists_isFlatTransport_of_flat (X := U) (e := e) (hA q)
    continuous_subtype_val fun x => eventually_of_mem (hUo.mem_nhds x.2)
      fun y hy => hflat q y (hUsub hy)
  have hτc : ∀ {a b : U} (r : Path a b), Continuous fun q => ((τ q).toFun r : ℍ[ℝ]) := fun r =>
    continuous_toFun hA hUo (fun a => (hAc a).mono (prod_mono subset_rfl hUsub))
      (fun q z hz => hflat q z (hUsub hz)) hτ r
  let up : FreeGroup (Fin g × Fin 2) →* FundamentalGroup U x₀ :=
    (FundamentalGroup.map jY y₀).comp C.puncturedBasis.toMonoidHom
  let down : FundamentalGroup U x₀ →* FreeGroup (Fin g × Fin 2) :=
    C.puncturedBasis.symm.toMonoidHom.comp (FundamentalGroup.mapOfEq proj (hproj y₀))
  have hud : ∀ c, up (down c) = c := fun c => by
    induction c using Path.Homotopic.Quotient.ind with
    | mk r =>
      have h1 : down (Path.Homotopic.Quotient.mk r) = C.puncturedBasis.symm
          (Path.Homotopic.Quotient.mk ((r.map proj.continuous).cast (hproj y₀).symm
            (hproj y₀).symm)) := congrArg C.puncturedBasis.symm
              ((FundamentalGroup.mapOfEq_apply proj (hproj y₀) _).trans rfl)
      simp only [up, MonoidHom.comp_apply, h1, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      show Path.Homotopic.Quotient.mk ((((r.map proj.continuous).cast (hproj y₀).symm
          (hproj y₀).symm)).map jY.continuous) = Path.Homotopic.Quotient.mk r
      refine Path.Homotopic.Quotient.eq.2 ⟨
        { toFun := fun s => ⟨C.collar ((back (r s.2)).1,
              (1 - (s.1 : ℝ)) * t₀ + s.1 * (back (r s.2)).2),
            mem_image_of_mem _ ⟨(hmem _).1, (convex_Ioo l h) ht₀ (hmem _).2
              (sub_nonneg.2 s.1.2.2) s.1.2.1 (sub_add_cancel 1 _)⟩⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun t => Subtype.ext (by simp [jY, proj])
          map_one_left := fun t => Subtype.ext (by simpa using hback (r t))
          prop' := fun s t ht => ?_ }⟩
      have hx : back x₀ = (C.base, t₀) := hback₀ y₀
      rcases ht with rfl | rfl <;>
        exact Subtype.ext (by simp [hx]; ring_nf; rfl)
  have hdu : ∀ v, down (up v) = v := fun v => by
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (C.puncturedBasis v)
    have h2 : up v = Path.Homotopic.Quotient.mk (r.map jY.continuous) := by
      show FundamentalGroup.map jY y₀ (C.puncturedBasis v) = _
      rw [← hr]
      rfl
    rw [h2, show down (Path.Homotopic.Quotient.mk (r.map jY.continuous)) = C.puncturedBasis.symm
      (Path.Homotopic.Quotient.mk (((r.map jY.continuous).map proj.continuous).cast
        (hproj y₀).symm (hproj y₀).symm)) from congrArg C.puncturedBasis.symm
          ((FundamentalGroup.mapOfEq_apply proj (hproj y₀) _).trans rfl)]
    rw [show ((r.map jY.continuous).map proj.continuous).cast (hproj y₀).symm (hproj y₀).symm = r
      from Path.ext (funext fun t => hproj (r t)), hr, MulEquiv.symm_apply_apply]
  -- the loops, the path to the circle and a disc they miss
  choose r hr using fun j : Fin g × Fin 2 =>
    (Path.Homotopic.Quotient.mk_surjective (C.puncturedBasis (FreeGroup.of j)) :
      ∃ r : Path y₀ y₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) = _)
  have hdisc : ∀ z : Circle, C.disc !₂[(z : ℂ).re, -(z : ℂ).im] ∈ Y := fun z hz => by
    have h0 := C.injective_disc (mem_singleton_iff.1 hz)
    have h1 := congrArg (fun v : E2 => v 0) h0
    have h2 := congrArg (fun v : E2 => v 1) h0
    simp at h1 h2
    exact Circle.coe_ne_zero z (Complex.ext h1 h2)
  let circle : C(Circle, Y) := ⟨fun z => ⟨_, hdisc z⟩, by
    have := C.isLocalDiffeomorph_disc.contMDiff.continuous
    fun_prop⟩
  obtain ⟨q₁, hq₁⟩ := C.representsLoop_puncturedBasis circle fun z => rfl
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path y₀ y₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      C.puncturedBasis (SurfaceWord.orientableWord g) := Path.Homotopic.Quotient.mk_surjective _
  let γ : Path (jY (circle 1)) (jY (circle 1)) :=
    (FundamentalGroup.circleLoop circle).map jY.continuous
  let w : Path x₀ (jY (circle 1)) := q₁.map jY.continuous
  let K : Set C.surface := (range fun t => (q₁ t : C.surface)) ∪
    ⋃ j, range fun t => (r j t : C.surface)
  have hK : IsCompact K := (isCompact_range (by fun_prop)).union
    (isCompact_iUnion fun j => isCompact_range (by fun_prop))
  have hdc : Continuous C.disc := C.isLocalDiffeomorph_disc.contMDiff.continuous
  have h0K : C.disc 0 ∉ K := by
    rintro (⟨t, ht⟩ | hm)
    · exact (q₁ t).2 (mem_singleton_iff.2 ht)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hm
      exact (r j t).2 (mem_singleton_iff.2 ht)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage hdc) 0 h0K
  have hmiss : ∀ y ∈ K, y ∉ C.disc '' Metric.closedBall 0 (min (ε / 2) (1 / 2)) := by
    rintro y hy ⟨v, hv, rfl⟩
    exact hball (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hv) hy
  -- the circle
  let L : Path x₀ x₀ := ℓ.map jY.continuous
  have hcirc : γ.Homotopic (w.symm.trans (L.trans w)) := by
    have h2 := hq₁
    rw [← hℓ] at h2
    have h3 : Path.Homotopic.Quotient.mk (q₁.symm.trans (ℓ.trans q₁)) =
        Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop circle) := by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      exact h2
    have h4 := (Path.Homotopic.Quotient.eq.1 h3).map jY
    rw [Path.map_trans, Path.map_trans] at h4
    exact h4.symm
  have hL : up (SurfaceWord.orientableWord g) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L) := by
    show FundamentalGroup.map jY y₀ (C.puncturedBasis (SurfaceWord.orientableWord g)) = _
    rw [← hℓ]
    rfl
  have hone : ∀ q, (τ q).toFun L = 1 := fun q => by
    obtain ⟨τ', hτ'⟩ := exists_isFlatTransport_of_flat (X := C.surface) (e := e) (hA q)
      (j := fun y => C.collar (y, t₀)) (by fun_prop) fun y => eventually_of_mem
        ((C.isOpen_heights isOpen_Ioo).mem_nhds (C.collar_mem_heights.2 ht₀)) (hflat q)
    let val : C(Y, C.surface) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : τ'.comap val = (τ q).comap jY :=
      ((hτ q).comap jY).unique (hA q) (hcol.comp (continuous_subtype_val.prodMk continuous_const))
        (fun y => eventually_of_mem (hUo.mem_nhds (jY y).2) fun x hx => hflat q x (hUsub hx))
        (hτ'.comap val) |>.symm
    show ((τ q).comap jY).toFun ℓ = 1
    rw [← h1]
    have hrel : FundamentalGroup.map val y₀
        (C.puncturedBasis (SurfaceWord.orientableWord g)) = 1 := by
      have hh : (FundamentalGroup.map val y₀).comp C.puncturedBasis.toMonoidHom =
          FreeGroup.lift fun p : Fin g × Fin 2 =>
            ![C.generators (p.1, 0), C.generators (p.1, 1)] p.2 :=
        FreeGroup.ext_hom _ _ fun ⟨i, m⟩ => by
          rw [FreeGroup.lift_apply_of]
          fin_cases m <;> exact C.map_puncturedBasis _
      refine (DFunLike.congr_fun hh _).trans (MonoidHom.mem_ker.1 ?_)
      rw [C.isStandard_generators.ker_eq]
      exact Subgroup.subset_normalClosure rfl
    rw [← hℓ] at hrel
    have h2 := congrArg (τ'.holonomyHom C.base) hrel
    rw [map_one] at h2
    exact inv_eq_one.1 h2
  have hτγ : ∀ q, (τ q).toFun γ = 1 := fun q => by
    rw [(τ q).map_homotopic hcirc, (τ q).map_trans, (τ q).map_trans, hone, one_mul,
      (τ q).toFun_symm, inv_mul_cancel]
  refine ⟨x₀, jY (circle 1), τ, fun j => (r j).map jY.continuous, w, γ,
    min (ε / 2) (1 / 2), hUo, hUc, hUsub, rfl,
    ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, hτ,
    fun j t => ⟨(_, t₀), ⟨hmiss _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)), rfl⟩, rfl⟩,
    fun t => ⟨(_, t₀), ⟨hmiss _ (Or.inl ⟨t, rfl⟩), rfl⟩, rfl⟩, fun t => ?_, fun j => ?_,
    fun q τ' hτ' => ?_, hτγ, fun z hz => ?_⟩
  · have hpt : discCircle 1 (-(2 * Real.pi * t)) =
        !₂[((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re,
          -((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im] := by
      simp [discCircle, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
    rw [hpt]
    rfl
  · refine ⟨(r j).map continuous_subtype_val, ?_, fun t => rfl⟩
    rw [← C.map_puncturedBasis j, ← hr j]
    rfl
  · funext j
    let val : C(Y, C.surface) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : τ'.comap val = (τ q).comap jY :=
      ((hτ q).comap jY).unique (hA q) (hcol.comp (continuous_subtype_val.prodMk continuous_const))
        (fun y => eventually_of_mem (hUo.mem_nhds (jY y).2) fun x hx => hflat q x (hUsub hx))
        (hτ'.comap val) |>.symm
    show unitaryMatrix (τ'.holonomyHom C.base (C.generators j)) = _
    rw [← C.map_puncturedBasis j, ← hr j]
    exact congrArg (fun k => unitaryMatrix k⁻¹)
      (congrArg (fun (sg : PathTransport Y (unitary ℍ[ℝ])) => sg.toFun (r j)) h1)
  -- the cocycles
  let hol : Q → FreeGroup (Fin g × Fin 2) →* unitary ℍ[ℝ] :=
    fun q => ((τ q).holonomyHom x₀).comp up
  have hholc : ∀ v, Continuous fun q => (hol q v : ℍ[ℝ]) := fun v => by
    obtain ⟨s, hs⟩ := Path.Homotopic.Quotient.mk_surjective (up v)
    refine (hτc s).star.congr fun q => ?_
    show star ((τ q).toFun s : ℍ[ℝ]) = ((τ q).holonomyHom x₀ (up v) : ℍ[ℝ])
    rw [← hs]
    rfl
  choose c hcre hcof hclaw using fun q => exists_freeTwistedCocycle (hol q)
    (fun j => imQuaternion fun i => z q (j, i)) fun j => re_imQuaternion _
  have hcc : ∀ v, Continuous fun q => c q v := continuous_freeTwistedCocycle hholc
    (fun j => by
      simp only [hcof]
      exact imQuaternion.continuous_of_finiteDimensional.comp
        (continuous_pi fun i => (continuous_apply (j, i)).comp hz)) hclaw
  obtain ⟨P, hPc, hP⟩ := exists_periodTransport τ hτc x₀ (c := fun q s => c q (down s))
    (fun q s => hcre q _) (fun s => hcc _) fun q s s' => by
      rw [map_mul, hclaw]
      simp only [hol, MonoidHom.comp_apply, hud]
  refine ⟨P, hPc, fun q => ⟨(hP q).1, (hP q).2.1, (hP q).2.2.1, fun j => ?_, ?_⟩⟩
  · rw [(hP q).2.2.2, ← hcof q j]
    congr 2
    rw [← hdu (FreeGroup.of j)]
    show down _ = down (FundamentalGroup.map jY y₀ (C.puncturedBasis (FreeGroup.of j)))
    rw [← hr j]
    rfl
  have hcL : c q (down (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))) = imQuaternion
      (relatorDifferential (fun j => unitaryMatrix ((τ q).toFun ((r j).map jY.continuous))⁻¹) *ᵥ
        z q) := by
    rw [← hL, hdu, eq_imQuaternion_differentialMatrix (hol q) (hclaw q) (z q) (hcof q)]
    refine congrArg imQuaternion (funext fun i => ?_)
    have ha : (fun j => unitaryMatrix (hol q (FreeGroup.of j))) =
        fun j => unitaryMatrix ((τ q).toFun ((r j).map jY.continuous))⁻¹ := funext fun j => by
      show unitaryMatrix ((τ q).holonomyHom x₀
        (FundamentalGroup.map jY y₀ (C.puncturedBasis (FreeGroup.of j)))) = _
      rw [← hr j]
      rfl
    rw [ha]
    simp only [Matrix.mulVec, dotProduct, relatorDifferential_eq]
  have hrefl : P q (w.symm.trans w) = 0 := by
    rw [(hP q).2.2.1 ⟨(Path.Homotopy.reflSymmTrans w).symm⟩]
    have h0 := (hP q).2.1 (Path.refl (jY (circle 1))) (Path.refl _)
    rw [(τ q).map_refl, transportVector_one, Path.refl_trans_refl] at h0
    exact left_eq_add.1 h0
  rw [(hP q).2.1] at hrefl
  rw [(hP q).2.2.1 hcirc, (hP q).2.1, (hP q).2.1 L w, (τ q).map_trans, hone, one_mul,
    (hP q).2.2.2 L, hone, transportVector_one, hcL, add_comm, add_assoc, add_comm (P q w),
    hrefl, add_zero]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
