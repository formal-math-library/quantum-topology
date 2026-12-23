import Canon.Bridge.Proofs.Manifold3.YFiltration.Transfer
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Skein.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# Standard tubes from an isotopy of the six curves

An embedding of `ℝ × ℂ` in space carries the six solid tori of the flat Y-clasper to Seifert-framed
tubes. When their cores move by a smooth isotopy inside the standard handlebody to the six
standard curves, an ambient isotopy that fixes everything outside the handlebody carries these
tubes to standard tubes, so that the two filtrations by Y-graphs agree.

## Main results

* `Clasper.isSeifertFramedTube_comp_flatYTube`: the tubes are Seifert framed.
* `Clasper.map_yFiltration_eq_of_isotopy`: the two filtrations agree.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The symmetry of `ℝ × ℂ` that carries the standard solid torus to the one of the flat
Y-clasper at a place. -/
def flatYPlaceMap (c : Bool × Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  flatYChart (endConstituent (flatYPlace c)) (slotRot (endSlot (flatYPlace c)) p)

/-- On the closed unit disc a solid torus of the flat Y-clasper is the standard one, moved. -/
theorem flatYTube_eq_placeMap (c : Bool × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    flatYTube c (t, w) = flatYPlaceMap c (stdTube (t, w)) :=
  placeTube_of_norm_le_one _ isDiscCompression_discCompress _ _ hw

/-- The symmetry at a place is injective. -/
theorem injective_flatYPlaceMap (c : Bool × Fin 3) : Injective (flatYPlaceMap c) := by
  have h : ∀ d, Injective (flatYChart d) := by
    rintro (k | d | v)
    · intro p q e
      have h1 := slotRot_injective k e
      simpa [stdFlip, Prod.ext_iff] using h1
    · exact d.elim0
    · exact fun p q e => e
  exact (h _).comp (slotRot_injective _)

/-- The symmetry at a place is continuous. -/
theorem continuous_flatYPlaceMap (c : Bool × Fin 3) : Continuous (flatYPlaceMap c) := by
  have h : ∀ d, Continuous (flatYChart d) := by
    rintro (k | d | v)
    · exact (contDiff_slotRot k).continuous.comp
        (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    · exact d.elim0
    · exact continuous_id
  exact (h _).comp (contDiff_slotRot _).continuous

/-- **The solid tori of the flat Y-clasper are Seifert framed in every embedded copy of
`ℝ × ℂ`.**  The longitude, raised, lies in a half space off the core. -/
theorem isSeifertFramedTube_comp_flatYTube {g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hg : Continuous g) (hinj : Injective g) (c : Bool × Fin 3)
    (hτ : Canon.IsOrientedTube (Canon.standardOrientation 3)
      (Canon.coreCircle (g ∘ tubeCircleForm flatYTube c)) (g ∘ tubeCircleForm flatYTube c)) :
    Canon.IsSeifertFramedTube (Canon.standardOrientation 3)
      (Canon.coreCircle (g ∘ tubeCircleForm flatYTube c)) (g ∘ tubeCircleForm flatYTube c) := by
  refine ⟨hτ, ?_⟩
  let S := Canon.coreCircle (g ∘ tubeCircleForm flatYTube c)
  let G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := g ∘ flatYPlaceMap c
  have hG : Continuous G := hg.comp (continuous_flatYPlaceMap c)
  have hGi : Injective G := hinj.comp (injective_flatYPlaceMap c)
  have hval : ∀ (z : Circle) (r : ℝ), |r| ≤ 1 → g (tubeCircleForm flatYTube c (z, (r : ℂ))) =
      G (-(((z : ℂ) ^ 3).im / 4), 1 + ((2 + r / 20 : ℝ) : ℂ) * z) := fun z r hr => by
    rw [tubeCircleForm, flatYTube_eq_placeMap c _ (by simpa using hr), stdTube_arg]
    simp [G]
  have hoff : ∀ p : ℝ × ℂ, (1 / 2 < p.1 ∨ ‖p.2 - 1‖ ≠ 2) → G p ∉ S := by
    rintro p hp ⟨z, hz⟩
    have h0 : g (tubeCircleForm flatYTube c (z, ((0 : ℝ) : ℂ))) = G p := by simpa using hz
    rw [hval z 0 (by simp)] at h0
    obtain rfl := hGi h0
    rcases hp with hp | hp
    · have h1 : |((z : ℂ) ^ 3).im| ≤ ‖(z : ℂ) ^ 3‖ := Complex.abs_im_le_norm _
      rw [norm_pow, Circle.norm_coe, one_pow, abs_le] at h1
      linarith [h1.1]
    · exact hp (by simp [Circle.norm_coe])
  -- the raised longitude lies in a half space
  let H : Set (ℝ × ℂ) := {p | 1 / 2 < p.1}
  have hH : Convex ℝ H := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℂ).isLinear _
  have := hH.contractibleSpace ⟨((1 : ℝ), (0 : ℂ)), by norm_num [H]⟩
  have hi : ∀ z : Circle, ((1 : ℝ), 1 + ((41 / 20 : ℝ) : ℂ) * (z : ℂ)) ∈ H := fun z => by
    norm_num [H]
  let i : C(Circle, ↥H) := ⟨fun z => ⟨_, hi z⟩,
    Continuous.subtype_mk (by fun_prop) hi⟩
  let f : C(↥H, ↥Sᶜ) := ⟨fun p => ⟨G p.1, hoff p.1 (Or.inl p.2)⟩,
    (hG.comp continuous_subtype_val).subtype_mk _⟩
  refine (Canon.isNullHomologousCurve_of_factor i f).of_homotopic (ContinuousMap.Homotopic.symm ?_)
  have hn : ∀ z : Circle, ‖((41 / 20 : ℝ) : ℂ) * (z : ℂ)‖ ≠ 2 := fun z => by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  exact ⟨
    { toFun := fun q => ⟨G ((1 - (q.1 : ℝ)) * -(((q.2 : ℂ) ^ 3).im / 4) + q.1,
        1 + ((41 / 20 : ℝ) : ℂ) * q.2), hoff _ (Or.inr (by simpa using hn q.2))⟩
      continuous_toFun := (hG.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        show G _ = g (tubeCircleForm flatYTube c (z, 1))
        rw [show ((1 : ℂ)) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm, hval z 1 (by simp)]
        norm_num)
      map_one_left := fun z => Subtype.ext (by
        show G _ = G _
        simp [i]) }⟩

/-- An embedding of the region covered by the charts of the flat Y-clasper in space carries its
solid tori to disjoint oriented tubes. -/
theorem isFramedLinkTubes_comp_flatYTube {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hinj : InjOn K flatYDomain) (hK : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ K flatYDomain)
    (hor : ∀ y ∈ flatYDomain, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y) :
    Canon.IsFramedLinkTubes (Canon.standardOrientation 3)
      fun c => K ∘ tubeCircleForm flatYTube c := by
  have h₀ := isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)
  have hsub : ∀ c, ∀ p ∈ chartDomain c, flatYChart c p ∈ flatYDomain := fun c p hp =>
    mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
  have h := h₀.mapOn (γ' := (∅ : Set (EuclideanSpace ℝ (Fin 3)))) hsub
    (fun x hx => hK.contMDiffAt (isOpen_flatYDomain.mem_nhds hx)) hinj hor
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ _ => Iff.rfl
  obtain ⟨n, e, L, T, hT, hTo⟩ := h.exists_tube isDiscCompression_discCompress
  have hl := T.isFramedLinkTubes_circleTube hTo
  rw [Manifold.Orientation.toOther_euclidean] at hl
  let ε : Bool × Fin 3 ≃ Fin n := flatYPlace.trans (flatYEnds.trans e.symm)
  have he : (fun c => T.circleTube (ε c)) = fun c => K ∘ tubeCircleForm flatYTube c := by
    funext c p
    show T (ε c) (_, p.2) = K (flatYTube c (_, p.2))
    rw [hT]
    simp [ε, placeTube, flatYTube]
  rw [← he]
  exact ⟨fun c => hl.tube _, fun a b hab => hl.disjoint (ε.injective.ne hab), inferInstance⟩

/-- **The two filtrations agree once the six curves are isotopic in the handlebody.**  An
embedding `K` of `ℝ × ℂ` in space carries the region of the flat Y-clasper into the handlebody;
`H` moves the images of the six cores, inside the handlebody, to the standard curves; `J₀` carries
the handlebody back into the region and undoes `K` on the solid tori. -/
theorem map_yFiltration_eq_of_isotopy {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hKinj : Injective K) (hK : ContDiff ℝ ∞ K)
    (hKo : ∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y)
    (hKD : MapsTo K flatYDomain Canon.yGraphDomain)
    {J₀ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ} (hJinj : InjOn J₀ Canon.yGraphDomain)
    (hJ : ContDiffOn ℝ ∞ J₀ Canon.yGraphDomain)
    (hJo : ∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt stdOr J₀ p)
    (hJD : MapsTo J₀ Canon.yGraphDomain flatYDomain)
    (hJK : ∀ c q, J₀ (K (flatYTube c q)) = flatYTube c q)
    {π : Bool × Fin 3 ≃ Bool × Fin 3} {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t → c = d ∧ ∃ k : ℤ, t = s + k)
    (hH0 : ∀ c t, H c 0 t = K (flatYTube (π c) (2 * Real.pi * t, 0)))
    (hH1 : ∀ c, range (H c 1) = Canon.yGraphComponent c) (R : Type) [CommRing R] (d : ℕ) :
    (Manifold3.yFiltration R d).map
        (Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration R d := by
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin (Bool × Fin 3)
  -- the ambient isotopy, fixed outside the handlebody
  let track : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ c, (uncurry (H c)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have htrack : IsCompact track :=
    isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image (hH c).continuous
  have hmem : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ track := fun c u hu t => by
    obtain ⟨s, hs, e⟩ := (hHp c u).exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨c, ⟨(u, s), ⟨hu, Ico_subset_Icc_self hs⟩, e.symm⟩⟩
  obtain ⟨ψ, hψ, hfix⟩ := Canon.Link.exists_ambientIsotopy_of_family_fixing
    (H := fun i => H (η.symm i)) (fun i => hH _) (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      refine ⟨⟨n, fun i => H (η.symm i) u, fun i => (hH _).comp (contDiff_prodMk_right u),
        fun i => hHp _ u, fun i => hHd _ u hu, fun i j s t e => ?_⟩, Equiv.refl _, fun i => rfl⟩
      obtain ⟨h1, h2⟩ := hHi u hu _ _ s t e
      exact ⟨η.symm.injective h1, h2⟩)
    (F := Canon.yGraphDomainᶜ) (U := trackᶜ) Canon.isOpen_yGraphDomain.isClosed_compl
    htrack.isClosed.isOpen_compl
    (compl_subset_compl.2 fun p hp => by
      obtain ⟨c, ⟨u, t⟩, ⟨hu, -⟩, rfl⟩ := mem_iUnion.1 hp
      exact hHD c u hu t)
    (fun i u hu t h => absurd (hmem _ u (by rwa [uIcc_of_le zero_le_one] at hu) t) h)
  let Φ := ψ.toFun 1
  let Ψ := ψ.invFun 1
  have hΦ : ContDiff ℝ ∞ Φ := ψ.smooth.comp (contDiff_prodMk_right 1)
  have hΨ : ContDiff ℝ ∞ Ψ := ψ.smooth_inv.comp (contDiff_prodMk_right 1)
  have hΦo : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) Φ p := fun p =>
    (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.det_fderiv_pos 1 p)
  have hΨo : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) Ψ p := fun p =>
    (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.symm.det_fderiv_pos 1 p)
  have hΦD : ∀ p ∈ Canon.yGraphDomain, Φ p ∈ Canon.yGraphDomain := fun p hp => by
    by_contra h
    have e : Φ p = p := by
      have := congrArg Ψ (hfix _ h)
      simpa [Φ, Ψ, ψ.left_inv] using this
    exact h (e.symm ▸ hp)
  have hΨD : ∀ p ∈ Canon.yGraphDomain, Ψ p ∈ Canon.yGraphDomain := fun p hp => by
    by_contra h
    have e : Φ (Ψ p) = Ψ p := hfix _ h
    rw [show Φ (Ψ p) = p from ψ.right_inv 1 p] at e
    exact h (e ▸ hp)
  have hΦi : Injective Φ := fun p q e => by
    simpa [Φ, Ψ, ψ.left_inv] using congrArg Ψ e
  -- the standard tubes
  let K' : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := Φ ∘ K
  have hK' : ContDiff ℝ ∞ K' := hΦ.comp hK
  have hK'i : Injective K' := hΦi.comp hKinj
  have hK'o : ∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K' y := fun y =>
    Manifold.Orientation.PreservesAt.comp (hΦo _) (hKo y)
      (hΦ.contMDiff.mdifferentiableAt (by simp)) (hK.contMDiff.mdifferentiableAt (by simp))
  let θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun c =>
    K' ∘ tubeCircleForm flatYTube (π c)
  have hl := isFramedLinkTubes_comp_flatYTube hK'i.injOn hK'.contMDiff.contMDiffOn
    fun y _ => hK'o y
  have hcore : ∀ c, Canon.coreCircle (θ c) = Canon.yGraphComponent c := fun c => by
    have e : ∀ t, H c 1 t = K' (flatYTube (π c) (2 * Real.pi * t, 0)) := fun t => by
      have := hψ (η c) t
      simp only [Equiv.symm_apply_apply] at this
      rw [← this, hH0]
      rfl
    rw [← hH1, Canon.coreCircle]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
      rw [e, mul_div_cancel₀ _ (by positivity)]
      rfl
    · rintro _ ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
      rw [e]
      exact congrArg K' (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _)
  have hθ : Canon.IsStandardYGraphTubes θ := by
    refine ⟨fun c => ⟨hcore c ▸ isSeifertFramedTube_comp_flatYTube hK'.continuous hK'i (π c)
      (hl.tube (π c)), ?_⟩, fun a b hab => hl.disjoint (π.injective.ne hab)⟩
    rintro _ ⟨q, rfl⟩
    exact hΦD _ (hKD (flatYTube_mem_flatYDomain _ _))
  refine le_antisymm (map_yFiltration_le (J := J₀ ∘ Ψ) (π := π) hθ ?_ ?_ ?_ ?_ ?_ R d)
    (yGraphFiltration_le_map (K := K') (π := π) hθ hK'i.injOn hK'.contMDiff.contMDiffOn
      (fun y _ => hK'o y) (fun y hy => hΦD _ (hKD hy)) (fun c q => rfl) R d)
  · exact fun p hp q hq e => ψ.symm.left_inv 1 p ▸ ψ.symm.left_inv 1 q ▸
      congrArg Φ (hJinj (hΨD p hp) (hΨD q hq) e)
  · exact (hJ.comp hΨ.contDiffOn hΨD).contMDiffOn
  · exact fun p hp => Manifold.Orientation.PreservesAt.comp (hJo _ (hΨD p hp)) (hΨo p)
      ((hJ.contDiffAt (Canon.isOpen_yGraphDomain.mem_nhds (hΨD p hp))).contMDiffAt.mdifferentiableAt
        (by simp))
      (hΨ.contMDiff.mdifferentiableAt (by simp))
  · exact fun p hp => hJD (hΨD p hp)
  · intro c q
    show J₀ (Ψ (Φ (K _))) = _
    rw [show ∀ x, Ψ (Φ x) = x from fun x => ψ.left_inv 1 x]
    exact hJK _ _

end Clasper

end
