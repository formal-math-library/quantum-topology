import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.Higher.FramedPointCount
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.CobordismProgram.ObjectModel
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The signed count of the framed cobordism category in dimension one

An object of the cobordism category of framed one-manifolds is a time with finitely many signed
points.  In a family of objects the numbers of points of either sign are constant, the slices
being finite coverings of the parameters, and the two ends of a bordism have the same signed
number, a bordism being a framed curve cut near its ends.  So the signed number is a function on
the components of the classifying space, and a framed point is not joined to the empty object.

## Main results

* `CobordismProgram.signedCount_eq_of_bordism`: the two ends of a bordism have equal counts.
* `CobordismProgram.exists_signedCount_π₀`: the count is a function of the component.
* `CobordismProgram.exists_mk_ne_mk_classifyingSpace`: a framed point is not joined to the empty
  object.
-/

open CategoryTheory Simplicial Bundle HigherBord Filter Topology Set
open scoped ContDiff

noncomputable section

namespace CobordismProgram

/-- The trivial line bundle over a point: a structure with values in it is a framing. -/
abbrev FramingBundle : PUnit.{1} → Type :=
  Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))

/-- The families of objects of the framed cobordism category in dimension one. -/
abbrev FramedObj (l : ℕ) : Type :=
  CobObj (EuclideanSpace ℝ (Fin 1)) FramingBundle 1 l

/-- The classifying space of the framed cobordism category in dimension one. -/
abbrev framedClassifyingSpace : SSet.{0} :=
  cobordismClassifyingSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle 1

variable {r l : ℕ}

/-- The unit vector in the direction of time. -/
private def timeVector (r : ℕ) : (Fin r → ℝ) × (Fin 1 → ℝ) :=
  (0, fun _ => 1)

/-- A point is moved in time. -/
private def timeShift (t : ℝ) (x : Total r 1 l) : Total r 1 l :=
  (x.1, fun i => x.2.1 i + t, x.2.2)

/-- Where the translates in time of a point stay in a set, the direction of time is vertical. -/
private theorem timeVector_mem {M : Set (Total r 1 l)} {x : Total r 1 l}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), timeShift t x ∈ M) : timeVector r ∈ verticalSpace M x := by
  change ((0, fun _ => 1, 0) : Ambient r 1 l) ∈ tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t : ℝ => ((x.1, (fun i => x.2.1 i + t), x.2.2.1) : Ambient r 1 l)) ?_ (by
      simp [Total.toAmbient]) (h.mono fun t ht => ⟨_, ht, rfl⟩)
  exact (hasDerivAt_const 0 x.1).prodMk
    ((hasDerivAt_pi.2 fun i => (hasDerivAt_id 0).const_add (x.2.1 i)).prodMk
      (hasDerivAt_const 0 _))

/-- A family with the direction of time vertical at a point has height and parameters as
coordinates there. -/
private theorem exists_bijective_prod_heightChart {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)}
    {M : Set (Total r 1 l)} (hM : IsFamily 1 Ω M) {x : Total r 1 l} (hx : x ∈ M)
    (hv : timeVector r ∈ verticalSpace M x) :
    ∃ (c : ℕ) (F : Ambient r 1 l → Fin c → ℝ),
      c + (1 + l) = Module.finrank ℝ (Ambient r 1 l) ∧
      IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
        Function.Bijective ((fderiv ℝ F x.toAmbient).prod (heightChart r l)) := by
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := hM.submersion x hx
  refine ⟨c, F, hc, hF, ?_⟩
  have hw : fderiv ℝ F x.toAmbient ((0, fun _ => 1, 0) : Ambient r 1 l) = 0 :=
    tangentSpace_le_ker hF hv
  have hsurj : Function.Surjective ((fderiv ℝ F x.toAmbient).prod (heightChart r l)) := by
    rintro ⟨y, τ, v⟩
    obtain ⟨e₁, rfl⟩ := hF.2.1 y
    let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (v i - Ambient.simplexChart r 1 l e₁ i))
      (fun i => v i - Ambient.simplexChart r 1 l e₁ i)
    have hh : h ∈ simplexDirection l := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc]
      simp [h]
    obtain ⟨e₂, he₂, hpe₂⟩ := hT h hh
    refine ⟨e₁ + e₂ + (τ - e₁.2.1 0 - e₂.2.1 0) • ((0, fun _ => 1, 0) : Ambient r 1 l),
      Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))⟩
    · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, ContinuousLinearMap.prod_apply,
        he₂, hw, smul_zero, add_zero]
    · show e₁.2.1 0 + e₂.2.1 0 + (τ - e₁.2.1 0 - e₂.2.1 0) * 1 = τ
      ring
    · have h1 : e₂.2.2 (Fin.castSucc i) = v i - Ambient.simplexChart r 1 l e₁ i := by
        refine (congrFun (show e₂.2.2 = h from hpe₂) (Fin.castSucc i)).trans ?_
        simp [h]
      show e₁.2.2 (Fin.castSucc i) + e₂.2.2 (Fin.castSucc i) +
        (τ - e₁.2.1 0 - e₂.2.1 0) * 0 = v i
      rw [h1, Ambient.simplexChart_apply]; ring
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ F x.toAmbient).prod (heightChart r l)).toLinearMap) ?_).2 hsurj, hsurj⟩
  rw [← hc]
  simp [Module.finrank_prod]

/-- Over a connected base a proper local homeomorphism from a Hausdorff space has fibres of one
size. -/
private theorem ncard_fibre_eq {Z B : Type*} [TopologicalSpace Z] [T2Space Z] [TopologicalSpace B]
    [T2Space B] [CompactlyCoherentSpace B] [PreconnectedSpace B] {p : Z → B} (hc : Continuous p)
    (hl : IsLocalHomeomorph p) (hp : ∀ ⦃K⦄, IsCompact K → IsCompact (p ⁻¹' K)) (s s' : B) :
    (p ⁻¹' {s}).ncard = (p ⁻¹' {s'}).ncard := by
  have hcl : IsClosedMap p := (isProperMap_iff_isCompact_preimage.2 ⟨hc, hp⟩).isClosedMap
  have hfin : ∀ b, (p ⁻¹' {b}).Finite := fun b =>
    (hp isCompact_singleton).finite (.of_openPartialHomeomorph p subset_rfl fun e _ => by
      obtain ⟨φ, hφ, h⟩ := hl e
      exact ⟨φ, hφ, h.symm⟩)
  have hcov : IsCoveringMapOn p univ :=
    hcl.isCoveringMapOn_of_isLocalHomeomorphOn (fun b _ => hfin b) hl.isLocalHomeomorphOn
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun b => (p ⁻¹' {b}).ncard) ((IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_) s s'
  obtain ⟨-, U, hbU, hU, -, H, hH⟩ := hcov b trivial
  have hcard : ∀ b' ∈ U, (p ⁻¹' {b'}).ncard = Nat.card (p ⁻¹' {b}) := fun b' hb' => by
    have hmem : ∀ z : p ⁻¹' {b'}, z.1 ∈ p ⁻¹' U := fun z => by
      rw [mem_preimage, show p z.1 = b' from z.2]
      exact hb'
    have hinv : ∀ i, (H.symm (⟨b', hb'⟩, i)).1 ∈ p ⁻¹' {b'} := fun i => by
      have h := hH (H.symm (⟨b', hb'⟩, i))
      rw [H.apply_symm_apply] at h
      exact h.symm
    refine (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr
      { toFun := fun z => (H ⟨z.1, hmem z⟩).2
        invFun := fun i => ⟨(H.symm (⟨b', hb'⟩, i)).1, hinv i⟩
        left_inv := fun z => Subtype.ext ?_
        right_inv := fun i => ?_ })
    · have h := hH ⟨z.1, hmem z⟩
      have h' : (H ⟨z.1, hmem z⟩).1 = ⟨b', hb'⟩ :=
        Subtype.ext (h.trans z.2)
      change (H.symm (⟨b', hb'⟩, (H ⟨z.1, hmem z⟩).2)).1 = z.1
      rw [← h']
      exact congrArg Subtype.val (H.symm_apply_apply _)
    · simp [Subtype.coe_eta]
  filter_upwards [hU.mem_nhds hbU] with b' hb'
  rw [hcard b' hb', hcard b hbU]

/-- The numbers of points of either sign of a translation invariant graph do not depend on the
height. -/
theorem ncard_signedPoints_translate (A : FramedObj l) (t : ℝ) (s : ExtSimplex l) (b : Bool) :
    (GraphInf.signedPoints A.cylinder t s b).ncard =
      (GraphInf.signedPoints A.cylinder 0 s b).ncard := by
  let e : ℝ → TotalInf 1 l → TotalInf 1 l := fun t y => (y.1, fun i => y.2.1 i + t, y.2.2)
  have he : ∀ t t' y, e t (e t' y) = e (t' + t) y := fun t t' y =>
    Prod.ext rfl (Prod.ext (funext fun i => add_assoc _ _ _) rfl)
  have he0 : ∀ y, e 0 y = y := fun y => Prod.ext rfl (Prod.ext (funext fun i => add_zero _) rfl)
  have hinj : Function.Injective (e t) := fun y y' h => by
    have := congrArg (e (-t)) h
    rwa [he, he, add_neg_cancel, he0, he0] at this
  rw [← ncard_image_of_injective (GraphInf.signedPoints A.cylinder 0 s b) hinj]
  congr 1
  ext y
  constructor
  · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
    refine ⟨e (-t) z.1.1, ⟨?_, hs, _, A.translate_mem (-t) z hz, rfl, hsign⟩,
      by rw [he, neg_add_cancel, he0]⟩
    show z.1.1.2.1 0 + -t = 0
    rw [ht, add_neg_cancel]
  · rintro ⟨y, ⟨ht, hs, z, hz, rfl, hsign⟩, rfl⟩
    refine ⟨?_, hs, _, A.translate_mem t z hz, rfl, hsign⟩
    show z.1.1.2.1 0 + t = t
    rw [ht, zero_add]

/-- In a translation invariant family of framed points in one euclidean space the numbers of
points of either sign are constant. -/
theorem ncard_signedPoints_eq_of_isFamily {C : Set (LineGraph l)}
    (htranslate : ∀ (c : ℝ), ∀ z ∈ C, graphTranslate c z ∈ C) {M : Set (Total r 1 l)}
    {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle}
    (hM : IsFamily 1 univ M) (hf : IsBundleMap (EuclideanSpace ℝ (Fin 1)) M f)
    (hG : bundleGraph f = C) (s s' : ExtSimplex l) (b : Bool) :
    (GraphInf.signedPoints C 0 s b).ncard = (GraphInf.signedPoints C 0 s' b).ncard := by
  obtain ⟨hfc, hL⟩ := hf
  have hshift : ∀ x ∈ M, ∀ t, timeShift t x ∈ M := by
    intro x hx t
    obtain ⟨z, hz, hzx⟩ : x.toInf ∈ (fun z : LineGraph l => z.1.1) '' C := by
      rw [← hG, image_bundleGraph]
      exact ⟨x, hx, rfl⟩
    have h : (fun z : LineGraph l => z.1.1) (graphTranslate t z) ∈
        (fun z : LineGraph l => z.1.1) '' C :=
      mem_image_of_mem _ (htranslate t z hz)
    rw [← hG, image_bundleGraph] at h
    refine Total.toInf_injective.mem_set_image.1 ?_
    convert h using 1
    change (extendZero r x.1, (fun i => x.2.1 i + t), x.2.2) =
      (z.1.1.1, (fun i => z.1.1.2.1 i + t), z.1.1.2.2)
    rw [show z.1.1 = x.toInf from hzx]
    rfl
  have hv : ∀ x ∈ M, timeVector r ∈ verticalSpace M x := fun x hx =>
    timeVector_mem (Eventually.of_forall (hshift x hx))
  let Z : Set (Total r 1 l) := {x | x ∈ M ∧ x.2.1 0 = 0}
  let val : Z → ℝ := fun z =>
      ((f ⟨(z.1, timeVector r), z.2.1, hv _ z.2.1⟩).2 : (EuclideanSpace ℝ (Fin 1))) 0
  have hval : Continuous val :=
    (PiLp.continuous_apply 2 _ 0).comp ((continuous_snd.comp
      (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 1))).continuous).comp
        (hfc.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)))
  have hprod : ∀ (x : Total r 1 l) (hx : x ∈ Z), val ⟨x, hx⟩ ≠ 0 ∧
      ((∃ q : verticalBundle M, q.1.1 = x ∧
          HasSign b (q.1.2.2 0 * ((f q).2 : (EuclideanSpace ℝ (Fin 1))) 0)) ↔
        HasSign b (val ⟨x, hx⟩)) := by
    intro x hx
    obtain ⟨u, L, hLu⟩ := hL ⟨x, hx.1⟩
    have hval' : ∀ w : verticalSpace M x,
        ((f ⟨(x, w.1), hx.1, w.2⟩).2 : (EuclideanSpace ℝ (Fin 1))) 0 =
            (L w : (EuclideanSpace ℝ (Fin 1))) 0 :=
      fun w => by rw [hLu w]
    have hext : ∀ a a' : (EuclideanSpace ℝ (Fin 1)), a 0 = a' 0 → a = a' := fun a a' h => by
      ext i; rw [Fin.fin_one_eq_zero i]; exact h
    have hT0 : (L ⟨timeVector r, hv x hx.1⟩ : (EuclideanSpace ℝ (Fin 1))) 0 ≠ 0 := fun h0 => by
      have h1 := congrArg Subtype.val ((map_eq_zero_iff L L.injective).1
        (hext (L ⟨timeVector r, hv x hx.1⟩) 0 (by simpa using h0)))
      exact one_ne_zero (α := ℝ) (congrFun (congrArg Prod.snd h1) 0)
    have hv0 : val ⟨x, hx⟩ = (L ⟨timeVector r, hv x hx.1⟩ : (EuclideanSpace ℝ (Fin 1))) 0 :=
      hval' ⟨timeVector r, hv x hx.1⟩
    refine ⟨hv0 ▸ hT0, ?_, fun h => ⟨⟨(x, timeVector r), hx.1, hv x hx.1⟩, rfl, by
      show HasSign b (1 * val ⟨x, hx⟩)
      rwa [one_mul]⟩⟩
    rintro ⟨⟨⟨x', w⟩, hx', hw⟩, (rfl : x' = x), h⟩
    have h' : HasSign b (w.2 0 * (L ⟨w, hw⟩ : (EuclideanSpace ℝ (Fin 1))) 0) := by
      rw [← hval' ⟨w, hw⟩]; exact h
    set c := (L ⟨w, hw⟩ : (EuclideanSpace ℝ (Fin 1))) 0 /
        (L ⟨timeVector r, hv _ hx.1⟩ : (EuclideanSpace ℝ (Fin 1))) 0 with hc
    have hwc : (⟨w, hw⟩ : verticalSpace M x') = c • ⟨timeVector r, hv _ hx.1⟩ :=
      L.injective (hext _ _ (by
        rw [map_smul]
        exact (div_mul_cancel₀ _ hT0).symm))
    have hw2 : w.2 0 = c := by
      rw [show w = c • timeVector r from congrArg Subtype.val hwc]
      simp [timeVector]
    rw [hwc, map_smul, hw2, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← hv0] at h'
    cases b
    · exact neg_of_mul_neg_right h' (mul_self_nonneg c)
    · exact pos_of_mul_pos_right h' (mul_self_nonneg c)
  let S : Set Z := {z | HasSign b (val z)}
  have hSo : IsOpen S := by
    cases b
    · exact isOpen_lt hval continuous_const
    · exact isOpen_lt continuous_const hval
  have hSc : IsClosed S := by
    have : S = {z | if b then 0 ≤ val z else val z ≤ 0} := by
      ext ⟨x, hx⟩
      have h0 := (hprod x hx).1
      cases b
      · exact ⟨fun h => le_of_lt (show val ⟨x, hx⟩ < 0 from h),
          fun h => lt_of_le_of_ne (show val ⟨x, hx⟩ ≤ 0 from h) h0⟩
      · exact ⟨fun h => le_of_lt (show 0 < val ⟨x, hx⟩ from h),
          fun h => lt_of_le_of_ne (show 0 ≤ val ⟨x, hx⟩ from h) h0.symm⟩
    rw [this]
    cases b
    · exact isClosed_le hval continuous_const
    · exact isClosed_le continuous_const hval
  let p : Z → ExtSimplex l := fun z => z.1.2.2
  have hp : Continuous p := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hK : ∀ ⦃K⦄, IsCompact K → IsCompact (p ⁻¹' K) := fun K hK => by
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert hM.isCompact_inter (({fun _ => 0} : Set (Fin 1 → ℝ)) ×ˢ K) (subset_univ _)
      (isCompact_singleton.prod hK) using 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, hy0⟩, hyK, rfl⟩
      exact ⟨hy, funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hy0, hyK⟩
    · rintro ⟨hx, hx0, hxK⟩
      exact ⟨⟨x, hx, congrFun hx0 0⟩, hxK, rfl⟩
  have hl : IsLocalHomeomorph p := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_
    obtain ⟨c, F, -, hF, hbij⟩ := exists_bijective_prod_heightChart hM z.2.1 (hv _ z.2.1)
    obtain ⟨V, B, ψ, hV, hzV, hB, -, -, hψ, hmem, huniq, -⟩ :=
      hF.exists_graph ⟨z.1, z.2.1, rfl⟩ (heightChart r l) hbij
    let g : ExtSimplex l → ℝ × (Fin l → ℝ) := fun s => ((0 : ℝ), fun i => s.1 (Fin.castSucc i))
    have hg : Continuous g := continuous_const.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val)
    let U : Set Z := {y | Total.toAmbient y.1 ∈ V}
    have hU : IsOpen U := hV.preimage (Total.continuous_toAmbient.comp continuous_subtype_val)
    have hgp : ∀ y : Z, heightChart r l y.1.toAmbient = g (p y) := fun y => Prod.ext y.2.2 rfl
    have hto : ∀ y : U, g (p y.1) ∈ B ∧ ψ (g (p y.1)) = y.1.1.toAmbient := fun y =>
      hgp y.1 ▸ huniq _ ⟨⟨_, y.1.2.1, rfl⟩, y.2⟩
    have hback : ∀ s : g ⁻¹' B, ∃ y : U, p y.1 = s.1 ∧ y.1.1.toAmbient = ψ (g s.1) := by
      rintro ⟨s, hs⟩
      obtain ⟨⟨⟨x, hx, hxψ⟩, hxV⟩, hP⟩ := hmem _ hs
      rw [← hxψ] at hP hxV
      exact ⟨⟨⟨x, hx, congrArg Prod.fst hP⟩, hxV⟩,
        ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd hP) i, hxψ⟩
    choose back hb₁ hb₂ using hback
    let H : U ≃ₜ g ⁻¹' B :=
      { toFun := fun y => ⟨p y.1, (hto y).1⟩
        invFun := back
        left_inv := fun y => Subtype.ext (Subtype.ext (Total.toAmbient_injective
          ((hb₂ _).trans (hto y).2)))
        right_inv := fun s => Subtype.ext (hb₁ s)
        continuous_toFun := (hp.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          refine Topology.IsInducing.subtypeVal.continuous_iff.2
            (Topology.IsInducing.subtypeVal.continuous_iff.2
              (Total.isInducing_toAmbient.continuous_iff.2 ?_))
          exact ((hψ.continuousOn.comp hg.continuousOn (mapsTo_preimage g B)).domRestrict).congr
            fun s => (hb₂ s).symm }
    exact ⟨U, hU.mem_nhds hzV, (hB.preimage hg).isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding⟩
  have hcount : ∀ s, (GraphInf.signedPoints C 0 s b).ncard =
      ((fun z : S => p z.1) ⁻¹' {s}).ncard := fun s => by
    have hinj : Function.Injective fun z : S => z.1.1.toInf :=
      fun z z' h => Subtype.ext (Subtype.ext (Total.toInf_injective h))
    rw [← ncard_image_of_injective _ hinj]
    congr 1
    ext y
    constructor
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      rw [← hG] at hz
      obtain ⟨q, rfl⟩ := hz
      exact ⟨⟨⟨q.1.1, q.2.1, ht⟩, (hprod _ ⟨q.2.1, ht⟩).2.1 ⟨q, rfl, hsign⟩⟩, hs, rfl⟩
    · rintro ⟨⟨⟨x, hx⟩, hS⟩, hs, rfl⟩
      obtain ⟨q, hq, hsign⟩ := (hprod x hx).2.2 hS
      exact ⟨hx.2, hs, ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q),
        hG ▸ mem_range_self q, congrArg Total.toInf hq, hsign⟩
  have := ExtSimplex.preconnectedSpace l
  rw [hcount, hcount]
  exact ncard_fibre_eq (hp.comp continuous_subtype_val)
    (hl.comp hSo.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (fun K hK' => hSc.isClosedEmbedding_subtypeVal.isCompact_preimage (hK hK')) s s'

/-- In a family of objects the numbers of points of either sign are constant. -/
theorem ncard_signedPoints_eq (A : FramedObj l) (s s' : ExtSimplex l) (b : Bool) :
    (GraphInf.signedPoints A.cylinder 0 s b).ncard =
      (GraphInf.signedPoints A.cylinder 0 s' b).ncard := by
  let P : (Fin 2 → ℝ) → Fin (l + 1) → ℝ := fun x i =>
    (x 0 + x 1) * s.1 i + Real.smoothTransition (x 1) * (s'.1 i - s.1 i)
  have hPs : ContDiff ℝ ∞ P := contDiff_pi.2 fun i =>
    (((contDiff_apply ℝ ℝ 0).add (contDiff_apply ℝ ℝ 1)).mul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)
  have hP : ∀ x, ∑ j, P x j = ∑ i, x i := fun x => by
    simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, s.2, s'.2,
      Fin.sum_univ_two]
    ring
  set ψ : ExtSimplex 1 → ExtSimplex l := ExtSimplex.reparam P hP with hψ
  let seg : ℝ → ExtSimplex l := fun t =>
    ⟨fun i => s.1 i + t * (s'.1 i - s.1 i), by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, s.2, s'.2]⟩
  have hK : IsCompact (seg '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  have hψK : ∀ u, ψ u ∈ seg '' Icc 0 1 := fun u =>
    ⟨Real.smoothTransition (u.1 1),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ExtSimplex.ext (funext fun i => by
        have h : u.1 0 + u.1 1 = 1 := by rw [← Fin.sum_univ_two u.1]; exact u.2
        simp [seg, ψ, P, ExtSimplex.reparam, h])⟩
  obtain ⟨U, -, hKU, r, M, f, hM, hf, hfG⟩ := A.isFamily.exists_of_isCompact isOpen_univ hK
  obtain ⟨M', g, hM', hg, hgG⟩ := IsStructuredFamily.exists_reparam hPs hP hM hf
  have hdom : (fun q : (Fin 1 → ℝ) × ExtSimplex 1 => (q.1, ExtSimplex.reparam P hP q.2)) ⁻¹'
      (univ ∩ Prod.snd ⁻¹' U) = univ :=
    eq_univ_of_forall fun q => ⟨trivial, hKU (hψK q.2)⟩
  have hgC : bundleGraph g = reparamGraph P hP ⁻¹' A.cylinder := by
    rw [hgG, hfG]
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hKU (hψK z.1.1.2.2)⟩⟩
  have hM'' : IsFamily 1 ((fun q : (Fin 1 → ℝ) × ExtSimplex 1 =>
      (q.1, ExtSimplex.reparam P hP q.2)) ⁻¹' (univ ∩ Prod.snd ⁻¹' U)) M' := hM'
  rw [hdom] at hM''
  have hconst := ncard_signedPoints_eq_of_isFamily (C := reparamGraph P hP ⁻¹' A.cylinder)
    (fun c _ hz => A.translate_mem c _ hz)
    hM'' hg hgC (ExtSimplex.vertex 0) (ExtSimplex.vertex 1) b
  let e : TotalInf 1 1 → TotalInf 1 l := fun y => (y.1, y.2.1, ψ y.2.2)
  have hcount : ∀ u, (GraphInf.signedPoints (reparamGraph P hP ⁻¹' A.cylinder) 0 u b).ncard =
      (GraphInf.signedPoints A.cylinder 0 (ψ u) b).ncard := fun u => by
    rw [← Set.InjOn.ncard_image (f := e) fun y hy y' hy' h => ?_]
    · congr 1
      ext y
      constructor
      · rintro ⟨y', ⟨ht, hu, z, hz, rfl, hsign⟩, rfl⟩
        exact ⟨ht, congrArg ψ hu, _, hz, rfl, hsign⟩
      · rintro ⟨ht, hu, z, hz, rfl, hsign⟩
        refine ⟨(z.1.1.1, z.1.1.2.1, u), ⟨ht, rfl, (((z.1.1.1, z.1.1.2.1, u), z.1.2), z.2), ?_,
          rfl, hsign⟩, Prod.ext rfl (Prod.ext rfl hu.symm)⟩
        have he : reparamGraph P hP
            ((((z.1.1.1, z.1.1.2.1, u), z.1.2), z.2) : LineGraph 1) = z :=
          Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hu.symm)) rfl) rfl
        rw [mem_preimage, he]
        exact hz
    · exact Prod.ext (congrArg Prod.fst h :)
        (Prod.ext (congrArg (fun y : TotalInf 1 l => y.2.1) h :) (hy.2.1.trans hy'.2.1.symm))
  have h0 : ψ (ExtSimplex.vertex 0) = s :=
    ExtSimplex.ext (funext fun i => by simp [ψ, P, ExtSimplex.reparam, ExtSimplex.vertex])
  have h1 : ψ (ExtSimplex.vertex 1) = s' :=
    ExtSimplex.ext (funext fun i => by simp [ψ, P, ExtSimplex.reparam, ExtSimplex.vertex])
  rwa [hcount, hcount, h0, h1] at hconst

/-- The signed count of an object does not depend on the height. -/
theorem signedCount_translate (A : FramedObj l) (t : ℝ) (s : ExtSimplex l) :
    GraphInf.signedCount A.cylinder t s = GraphInf.signedCount A.cylinder 0 s := by
  simp only [GraphInf.signedCount, ncard_signedPoints_translate A t s]

/-- In a family of objects the signed count is constant. -/
theorem signedCount_param (A : FramedObj l) (s s' : ExtSimplex l) :
    GraphInf.signedCount A.cylinder 0 s = GraphInf.signedCount A.cylinder 0 s' := by
  simp only [GraphInf.signedCount, ncard_signedPoints_eq A s s']

set_option maxHeartbeats 400000 in
/-- **The two ends of a bordism have the same signed number of points.** -/
theorem signedCount_eq_of_bordism {A B : FramedObj 0} (W : Bordism A B) (s : ExtSimplex 0) :
    GraphInf.signedCount A.cylinder 0 s = GraphInf.signedCount B.cylinder 0 s := by
  have hsub : ∀ u, u = s := fun u => Subsingleton.elim u s
  obtain ⟨ε, -, hpos, hl⟩ := W.collar_left
  obtain ⟨ε', -, hpos', hr⟩ := W.collar_right
  set a := A.time s with ha
  set c := B.time s with hc
  have hac : a < c := W.time_lt s
  set δ := min (min (ε s) (ε' s)) (c - a) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min (hpos s) (hpos' s)) (sub_pos.2 hac))
  have hδε : δ < ε s := by
    have := min_le_left (min (ε s) (ε' s)) (c - a)
    have := min_le_left (ε s) (ε' s)
    linarith
  have hδε' : δ < ε' s := by
    have := min_le_left (min (ε s) (ε' s)) (c - a)
    have := min_le_right (ε s) (ε' s)
    linarith
  have hδc : δ + δ ≤ c - a := by
    have := min_le_right (min (ε s) (ε' s)) (c - a)
    linarith
  let I : IntSimplex 1 0 :=
    { a := ![fun _ => a, fun _ => c - δ]
      b := ![fun _ => a + δ, fun _ => c]
      smooth_a := fun j => by fin_cases j <;> exact ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
      smooth_b := fun j => by fin_cases j <;> exact ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
      lt := fun j u => by fin_cases j <;> simp <;> linarith
      a_mono := fun i j h u => by
        fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd h (by decide) |
          (show a ≤ c - δ; linarith)
      b_mono := fun i j h u => by
        fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd h (by decide) |
          (show a + δ ≤ c; linarith) }
  obtain ⟨r, M, f, hM, ⟨hfc, hL⟩, hG⟩ := W.isFamily.exists_isFamily_zero
  have hslab : timeSlab A.time B.time = boxFamily fun _ : Fin 1 => I := by
    ext ⟨q, u⟩
    simp only [timeSlab, boxFamily, mem_ofPred_eq, hsub u, Fin.forall_fin_one]
    exact Iff.rfl
  have himage : ∀ x : Total r 1 0, x ∈ M ↔
      x.toInf ∈ (fun z : LineGraph 0 => z.1.1) ''
          (W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time}) :=
    fun x => by rw [← hG, image_bundleGraph, Total.toInf_injective.mem_set_image]
  have hcollar : ∀ x ∈ M, a ≤ x.2.1 0 ∧ x.2.1 0 ≤ a + δ ∨ c - δ ≤ x.2.1 0 ∧ x.2.1 0 ≤ c →
      ∀ᶠ t in 𝓝 (0 : ℝ), timeShift t x ∈ M := by
    intro x hx hside
    obtain ⟨z, ⟨hz, hzs⟩, hzx⟩ := (himage x).1 hx
    have hzt : graphTime z = x.2.1 0 :=
      congrArg (fun y : TotalInf 1 0 => y.2.1 0) hzx
    have hs' := hsub (graphParam z)
    have hzu : a < graphTime z ∧ graphTime z < c := by
      have h : A.time (graphParam z) < graphTime z ∧ graphTime z < B.time (graphParam z) := hzs
      rwa [hs'] at h
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), graphTime (graphTranslate t z) ∈ Ioo a c := by
      have h : Continuous fun t => graphTime z + t := continuous_const.add continuous_id
      exact h.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hzu))
    have hgraph : ∀ᶠ t in 𝓝 (0 : ℝ), graphTranslate t z ∈ W.graph := by
      rcases hside with ⟨-, h2⟩ | ⟨h1, -⟩
      · have hzA : z ∈ A.cylinder := (hl z (by rw [hs']; exact hzu.1.le)
          (by rw [hs', hzt]; linarith)).1 hz
        have h : ∀ᶠ t in 𝓝 (0 : ℝ), graphTime z + t ∈ Ioo a (a + ε s) :=
          (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds (show graphTime z + 0 ∈ Ioo a (a + ε s) by
              rw [add_zero]; exact ⟨hzu.1, by linarith⟩))
        filter_upwards [h] with t ht
        exact (hl _ (by rw [show graphParam (graphTranslate t z) = s from hsub _]; exact ht.1.le)
          (by rw [show graphParam (graphTranslate t z) = s from hsub _]; exact ht.2)).2
            (A.translate_mem t z hzA)
      · have hzB : z ∈ B.cylinder := (hr z (by rw [hs']; exact hzu.2.le)
          (by rw [hs', hzt]; linarith)).1 hz
        have h : ∀ᶠ t in 𝓝 (0 : ℝ), graphTime z + t ∈ Ioo (c - ε' s) c :=
          (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds (show graphTime z + 0 ∈ Ioo (c - ε' s) c by
              rw [add_zero]; exact ⟨by linarith, hzu.2⟩))
        filter_upwards [h] with t ht
        exact (hr _ (by rw [show graphParam (graphTranslate t z) = s from hsub _]; exact ht.2.le)
          (by rw [show graphParam (graphTranslate t z) = s from hsub _]; exact ht.1)).2
            (B.translate_mem t z hzB)
    refine (hev.and hgraph).mono fun t ⟨ht, hgt⟩ => (himage _).2 ⟨graphTranslate t z, ⟨hgt, ?_⟩, ?_⟩
    · show A.time (graphParam z) < _ ∧ _ < B.time (graphParam z)
      rw [hs']
      exact ht
    · show (z.1.1.1, (fun i => z.1.1.2.1 i + t), z.1.1.2.2) = _
      rw [show z.1.1 = x.toInf from hzx]
      rfl
  have hbdd : Bornology.IsBounded (Prod.fst '' M) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro i
    have hmid : IsCompact (M ∩ Prod.snd ⁻¹'
        ((Icc (fun _ : Fin 1 => a + δ / 2) fun _ => c - δ / 2) ×ˢ
            (univ : Set (ExtSimplex 0)))) := by
      refine hM.isCompact_inter _ ?_ (isCompact_Icc.prod Set.subsingleton_univ.isCompact)
      rintro ⟨q, u⟩ ⟨⟨h1, h2⟩, -⟩
      show A.time u < q 0 ∧ q 0 < B.time u
      rw [hsub u]
      exact ⟨lt_of_lt_of_le (by linarith) (h1 0), lt_of_le_of_lt (h2 0) (by linarith)⟩
    have hcyl : ∀ A' : FramedObj 0, Bornology.IsBounded
        ((fun z : LineGraph 0 => z.1.1.1 i) '' A'.cylinder) := by
      intro A'
      obtain ⟨r', M', f', hM', -, hG'⟩ := A'.isFamily.exists_isFamily_zero
      have h0 := hM'.isCompact_inter (({fun _ => 0} : Set (Fin 1 → ℝ)) ×ˢ univ) (subset_univ _)
        (isCompact_singleton.prod Set.subsingleton_univ.isCompact)
      have hcont : Continuous fun x : Total r' 1 0 => (Total.toInf x).1 i := by
        simp only [Total.toInf, extendZero]
        split_ifs <;> fun_prop
      refine (h0.image hcont).isBounded.subset ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' := A'.translate_mem (-(graphTime z)) z hz
      rw [← hG'] at hz'
      obtain ⟨q, hq⟩ := hz'
      have hq' : q.1.1.toInf = (graphTranslate (-(graphTime z)) z).1.1 :=
        congrArg (fun y : LineGraph 0 => y.1.1) hq
      refine ⟨q.1.1, ⟨q.2.1, funext fun j => ?_, trivial⟩, ?_⟩
      · rw [Fin.fin_one_eq_zero j, show q.1.1.2 = _ from congrArg (fun y : TotalInf 1 0 => y.2) hq']
        exact add_neg_cancel _
      · exact congrFun (congrArg (fun y : TotalInf 1 0 => y.1) hq') i
    refine (((hmid.image (show Continuous fun x : Total r 1 0 => x.1 i from
      (continuous_apply i).comp continuous_fst)).isBounded.union
        (hcyl A)).union (hcyl B)).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨z, ⟨hz, hzs⟩, hzx⟩ := (himage x).1 hx
    have hxi : z.1.1.1 i = x.1 i := by
      rw [show z.1.1 = Total.toInf x from hzx]
      simp [Total.toInf, extendZero]
    have hzt : graphTime z = x.2.1 0 :=
      congrArg (fun y : TotalInf 1 0 => y.2.1 0) hzx
    have hs' := hsub (graphParam z)
    rcases le_or_gt (a + δ / 2) (x.2.1 0) with h1 | h1
    · rcases le_or_gt (x.2.1 0) (c - δ / 2) with h2 | h2
      · exact .inl (.inl ⟨x, ⟨hx, ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h1,
          fun j => by rw [Fin.fin_one_eq_zero j]; exact h2⟩, trivial⟩, rfl⟩)
      · exact .inr ⟨z, (hr z (W.graphTime_le_time z hz) (by rw [hs', hzt]; linarith)).1 hz, hxi⟩
    · exact .inl (.inr ⟨z, (hl z (W.time_le_graphTime z hz) (by rw [hs', hzt]; linarith)).1 hz,
        hxi⟩)
  let P : PBordSimplex r 1 1 (fun _ => 1) 0 :=
    { I := fun _ => I
      M := M
      subset_box := fun x hx => hslab ▸ hM.mem_domain x hx
      isBounded := hbdd
      isClosed := fun x hx hbox => by
        rw [← hslab] at hbox
        obtain ⟨N, hN, hxN, hNc⟩ := exists_compact_subset (isOpen_timeSlab A.continuous_time
          B.continuous_time) hbox
        have hcl := (hM.isCompact_inter N hNc hN).isClosed
        have hmem : x ∈ closure (M ∩ Prod.snd ⁻¹' N) := by
          refine closure_mono (inter_subset_inter_right M (preimage_mono interior_subset)) ?_
          exact (isOpen_interior.preimage continuous_snd).closure_inter ⟨hx, hxN⟩
        exact (hcl.closure_subset hmem).1
      proper := fun K hK hKc => hM.isCompact_inter K (hslab ▸ hK) hKc
      submersion := hM.submersion
      cut_submersive := fun i j x hx h1 h2 => by
        obtain rfl := Fin.fin_one_eq_zero i
        have hside : a ≤ x.2.1 0 ∧ x.2.1 0 ≤ a + δ ∨ c - δ ≤ x.2.1 0 ∧ x.2.1 0 ≤ c := by
          fin_cases j
          · exact .inl ⟨h1, h2⟩
          · exact .inr ⟨h1, h2⟩
        obtain ⟨cd, F, hcd, hF, hbij⟩ :=
          exists_bijective_prod_heightChart hM hx (timeVector_mem (hcollar x hx hside))
        refine ⟨⟨x, hx, rfl⟩, cd, F, hcd, hF, fun e he => ⟨trivial, ?_⟩, fun w hw => ?_⟩
        · obtain ⟨-, c', F', -, hF', hin, -⟩ := hM.submersion x hx
          exact hin e (by
            have := tangentSpace_eq_ker hF ⟨x, hx, rfl⟩
            have hmem : e ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient := this ▸ he
            exact tangentSpace_le_ker hF' hmem)
        · obtain ⟨e, he⟩ := hbij.2 (0, w.1 ⟨0, le_rfl⟩, fun k => k.elim0)
          refine ⟨e, congrArg Prod.fst he, Prod.ext (funext fun k => ?_) ?_⟩
          · have h := congrArg (fun y => y.2.1) he
            have hk : k = ⟨0, le_rfl⟩ := Subsingleton.elim _ _
            subst hk
            exact h
          · obtain ⟨-, c', F', -, hF', hin, -⟩ := hM.submersion x hx
            have hmem : e ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient := by
              rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩]
              exact congrArg Prod.fst he
            exact (eq_zero_of_mem_simplexDirection_zero
              (hin e (tangentSpace_le_ker hF' hmem))).trans
                (eq_zero_of_mem_simplexDirection_zero hw.2).symm }
  have htriv : ∀ x : M, ∃ L : verticalSpace M x.1 ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 1)),
      ∀ v : verticalSpace M x.1, f ⟨(x.1, v.1), x.2, v.2⟩ =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) PUnit.unit (L v) :=
    fun x => by obtain ⟨u, L, h⟩ := hL x; exact ⟨L, h⟩
  choose T hT using htriv
  have htotal : ∀ q : verticalBundle M,
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) (E := FramingBundle) PUnit.unit
      (T ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) = f q := fun q => (hT _ _).symm
  let σ : StrSimplex (EuclideanSpace ℝ (Fin 1)) FramingBundle r 1 1 (fun _ => 1) 0 :=
    StrSimplex.ofContinuous P (fun _ => PUnit.unit) continuous_const T
      (by simpa only [htotal] using hfc)
  have hσ : σ.graphInf = W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} := by
    rw [← hG]
    exact congrArg Set.range (funext fun q => Prod.ext rfl (htotal q))
  have hend : ∀ (C : FramedObj 0) (t : ℝ), a < t → t < c →
      (∀ z : LineGraph 0, graphTime z = t → (z ∈ W.graph ↔ z ∈ C.cylinder)) →
      GraphInf.signedCount σ.graphInf t s = GraphInf.signedCount C.cylinder 0 s := by
    intro C t h1 h2 h
    rw [← signedCount_translate C t s]
    suffices ∀ b, GraphInf.signedPoints σ.graphInf t s b =
        GraphInf.signedPoints C.cylinder t s b by
      simp only [GraphInf.signedCount, this]
    intro b
    rw [hσ]
    ext y
    constructor
    · rintro ⟨ht, hs, z, ⟨hz, -⟩, rfl, hsign⟩
      exact ⟨ht, hs, z, (h z ht).1 hz, rfl, hsign⟩
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      refine ⟨ht, hs, z, ⟨(h z ht).2 hz, ?_⟩, rfl, hsign⟩
      show A.time (graphParam z) < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < B.time (graphParam z)
      rw [hsub (graphParam z), ht]
      exact ⟨h1, h2⟩
  rw [← hend A (a + δ / 2) (by linarith) (by linarith) (fun z hz => hl z
      (by rw [hsub (graphParam z), hz]; linarith) (by rw [hsub (graphParam z), hz]; linarith)),
    ← hend B (c - δ / 2) (by linarith) (by linarith) (fun z hz => hr z
      (by rw [hsub (graphParam z), hz]; linarith) (by rw [hsub (graphParam z), hz]; linarith))]
  exact σ.signedCount_eq s (j := 0) (j' := 1)
    (show a < _ ∧ _ < a + δ from ⟨by linarith, by linarith⟩)
    (show c - δ < _ ∧ _ < c from ⟨by linarith, by linarith⟩)

/-- The count of a pulled back object. -/
private theorem signedCount_pullback (A : FramedObj l) (g : Fin 1 → Fin (l + 1))
    (s : ExtSimplex l) :
    GraphInf.signedCount (A.pullback g).cylinder 0 (ExtSimplex.vertex 0) =
      GraphInf.signedCount A.cylinder 0 s := by
  refine Eq.trans ?_ (signedCount_param A (ExtSimplex.map g (ExtSimplex.vertex 0)) s)
  simp only [GraphInf.signedCount, CobObj.pullback, GraphInf.ncard_signedPoints_preimage]

/-- A morphism over the extended interval has the same count at both ends. -/
private theorem signedCount_vertex {A B : FramedObj 1} (g : CobHom A B) :
    GraphInf.signedCount A.cylinder 0 (ExtSimplex.vertex 1) =
      GraphInf.signedCount B.cylinder 0 (ExtSimplex.vertex 1) := by
  cases g with
  | id => rfl
  | bordism W =>
    rw [← signedCount_pullback A (fun _ => 1) (ExtSimplex.vertex 1),
      ← signedCount_pullback B (fun _ => 1) (ExtSimplex.vertex 1)]
    exact signedCount_eq_of_bordism (W.pullback fun _ => 1) _

/-- **The signed count is a function of the component of the classifying space.** -/
theorem exists_signedCount_π₀ :
    ∃ c : SSet.π₀ (framedClassifyingSpace) → ℤ, ∀ A : FramedObj 0,
      c (SSet.π₀.mk (X := framedClassifyingSpace) (ComposableArrows.mk₀ A)) =
        GraphInf.signedCount A.cylinder 0 (ExtSimplex.vertex 0) := by
  let c₀ : framedClassifyingSpace _⦋0⦌ → ℤ :=
    fun x => GraphInf.signedCount (x.obj 0).cylinder 0 (ExtSimplex.vertex 0)
  refine ⟨SSet.π₀.lift c₀ ?_, fun A => rfl⟩
  intro x₀ x₁ e
  refine (congrArg c₀ e.src_eq.symm).trans (Eq.trans ?_ (congrArg c₀ e.tgt_eq))
  let y : ComposableArrows (FramedObj 1) 1 := e.edge
  show GraphInf.signedCount ((y.obj 0).pullback _).cylinder 0 _ =
    GraphInf.signedCount ((y.obj 1).pullback _).cylinder 0 _
  rw [signedCount_pullback (y.obj 0) _ (ExtSimplex.vertex 1),
    signedCount_pullback (y.obj 1) _ (ExtSimplex.vertex 1)]
  exact signedCount_vertex (y.map' 0 1 : CobHom (y.obj 0) (y.obj 1))

/-- **A framed point is not joined to the empty object** in the classifying space of the framed
cobordism category of dimension one. -/
theorem exists_mk_ne_mk_classifyingSpace :
    ∃ P Q : FramedObj 0, P.cylinder.Nonempty ∧ Q.cylinder = ∅ ∧
      SSet.π₀.mk (X := framedClassifyingSpace) (ComposableArrows.mk₀ P) ≠
        SSet.π₀.mk (X := framedClassifyingSpace) (ComposableArrows.mk₀ Q) := by
  let v : Fin 0 → ℝ := fun i => i.elim0
  let σ : (Fin 0 → ℝ) × ((Fin 0 → ℝ) × ℝ) → TotalSpace (EuclideanSpace ℝ (Fin 1)) FramingBundle :=
    fun q => TotalSpace.mk PUnit.unit (WithLp.toLp 2 fun _ => q.2.2)
  have hσ : Continuous σ :=
    (Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuous_snd.comp continuous_snd)))
  have hlin : ∀ p ∈ ({v} : Set (Fin 0 → ℝ)), ∃ (b : PUnit.{1})
      (L : (tangentSpace ({v} : Set (Fin 0 → ℝ)) p × ℝ) ≃ₗ[ℝ] FramingBundle b),
      ∀ w : tangentSpace ({v} : Set (Fin 0 → ℝ)) p × ℝ,
        σ (p, ((w.1 : Fin 0 → ℝ), w.2)) = TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) b (L w) := by
    intro p _
    let L : (tangentSpace ({v} : Set (Fin 0 → ℝ)) p × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 1)) :=
      { toFun := fun w => WithLp.toLp 2 fun _ => w.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => (0, u 0)
        left_inv := fun w => Prod.ext (Subtype.ext (funext fun i => i.elim0)) rfl
        right_inv := fun u => by ext i; rw [Fin.fin_one_eq_zero i] }
    exact ⟨PUnit.unit, L, fun _ => rfl⟩
  obtain ⟨P, -, hP⟩ := exists_cobObj_of_isSubmanifold (isSubmanifold_singleton v)
    isCompact_singleton σ hσ.continuousOn hlin 0
  let Q : FramedObj 0 :=
    { time := fun _ => 0
      isSmooth_time := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      cylinder := ∅
      translate_mem := fun _ _ h => h
      isFamily := IsStructuredFamily.empty _ }
  let z₀ : LineGraph 0 := (((extendZero 0 v, fun _ => 0, ExtSimplex.vertex 0),
    (extendZero 0 (0 : Fin 0 → ℝ), fun _ => 1)), σ (v, ((0 : Fin 0 → ℝ), (1 : ℝ))))
  have hz₀ : z₀ ∈ P.cylinder :=
    (hP z₀).2 ⟨v, rfl, 0, Submodule.zero_mem _, 0, 1, rfl⟩
  have hpos : ∀ z ∈ P.cylinder, 0 ≤ LineGraph.product z := by
    intro z hz
    obtain ⟨p, -, w, -, t, b, hz'⟩ := (hP z).1 hz
    show 0 ≤ z.1.2.2 0 * _
    rw [hz']
    exact mul_self_nonneg b
  have hT : GraphInf.signedPoints P.cylinder 0 (ExtSimplex.vertex 0) true = {z₀.1.1} := by
    ext y
    constructor
    · rintro ⟨ht, hs, z, hz, rfl, -⟩
      obtain ⟨p, hp, w, -, t, b, hz'⟩ := (hP z).1 hz
      rw [mem_singleton_iff] at hp
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) hs)
      · rw [hz', hp]
      · rw [Fin.fin_one_eq_zero i]; exact ht
    · rintro rfl
      exact ⟨rfl, rfl, z₀, hz₀, rfl, show (0 : ℝ) < 1 * 1 by norm_num⟩
  have hF : GraphInf.signedPoints P.cylinder 0 (ExtSimplex.vertex 0) false = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨_, _, z, hz, _, hsign⟩ => (hpos z hz).not_gt hsign
  obtain ⟨c, hc⟩ := exists_signedCount_π₀
  refine ⟨P, Q, ⟨z₀, hz₀⟩, rfl, fun h => ?_⟩
  have h' := congrArg c h
  rw [hc, hc] at h'
  have hQ : ∀ b, GraphInf.signedPoints Q.cylinder 0 (ExtSimplex.vertex 0) b = ∅ := fun b =>
    eq_empty_of_forall_notMem fun y ⟨_, _, z, hz, _⟩ => hz
  simp [GraphInf.signedCount, hT, hF, hQ] at h'

end CobordismProgram
