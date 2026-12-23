/-
World sheets cut along circles exist.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Decoration
import Canon.Lemmas.DefectTQFT.FRS.RoundCap

/-!
# A world sheet cut along a circle

## Main results

* `DefectTQFT.FRS.nonempty_circleCut`: along every collar of a circle a world sheet can be cut,
  with any two fields at the new poles.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- The differential of the coordinates of the sphere goes to vectors orthogonal to the point. -/
theorem orth_mfderiv_coord (x : Sheet) (w : TangentSpace (𝓡∂ 2) x) :
    let c : ℝ × ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x w
    (coord x).1 * c.1 + (coord x).2.1 * c.2.1 + (coord x).2.2 * c.2.2 = 0 := by
  intro c
  set p := coord x
  have h1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.snd
  have hL : HasFDerivAt sqLength _ p := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  have hcomp := mfderiv_comp_apply x hL.differentiableAt.mdifferentiableAt
    (contMDiff_coord.mdifferentiable (by simp) x) w
  rw [show sqLength ∘ coord = fun _ => (1 : ℝ) from funext sqLength_coord, mfderiv_const,
    mfderiv_eq_fderiv] at hcomp
  have hcomp' : (0 : ℝ) = fderiv ℝ sqLength p c := hcomp
  rw [hL.fderiv] at hcomp'
  simp at hcomp'
  linarith

/-- The band of a collar is embedded in the sheet. -/
theorem IsCircleCollar.spec {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} (hf : IsCircleCollar X f r)
    {x : Sheet} (hx : |(coord x).2.2| < r) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ coord) x ∧
      sheetOrientation.PreservesAt X.orientation (f ∘ coord) x := by
  obtain ⟨O, hO, hsub, hfs⟩ := hf.contMDiffOn
  have hs : ∀ z : Sheet, |(coord z).2.2| < r →
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ coord) z := fun z hz =>
    (hfs.contMDiffAt (hO.mem_nhds (hsub ⟨sqLength_coord z, hz⟩))).comp z
      contMDiff_coord.contMDiffAt
  have ho : ∀ z : Sheet, |(coord z).2.2| < r →
      sheetOrientation.PreservesAt X.orientation (f ∘ coord) z := fun z hz => by
    obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair sheetOrientation z
    obtain ⟨u, v, huv⟩ : ∃ u v : TangentSpace (𝓡∂ 2) z, IsPositivePair sheetOrientation z u v :=
      ⟨show TangentSpace (𝓡∂ 2) z from EuclideanSpace.single 0 σ,
        show TangentSpace (𝓡∂ 2) z from EuclideanSpace.single 1 1, (hσ _ _).2 (by
          simpa [area, tangentCoord] using mul_self_pos.2 hσ0)⟩
    refine preservesAt_of_isPositivePair huv ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) f (coord z) :=
      (hfs.contMDiffAt (hO.mem_nhds (hsub ⟨sqLength_coord z, hz⟩))).mdifferentiableAt (by simp)
    have hc := contMDiff_coord.mdifferentiable (n := ∞) (by simp) z
    rw [mfderiv_comp_apply z hd hc, mfderiv_comp_apply z hd hc]
    exact hf.positive (coord z) ⟨sqLength_coord z, hz⟩ _ _ (orth_mfderiv_coord z u)
      (orth_mfderiv_coord z v) (det3_coord huv)
  let B : Opens Sheet := ⟨{z | |(coord z).2.2| < r}, isOpen_lt (continuous_abs.comp
    ((continuous_snd.comp continuous_snd).comp contMDiff_coord.continuous)) continuous_const⟩
  refine ⟨isLocalDiffeomorphAt_of_preservesAt (B := B) hs
    (fun z _ hz => absurd hz (notMem_boundary_sheet z)) hx (ho x hx), ho x hx⟩

theorem image_equator_eq {V : Type} (f : ℝ × ℝ × ℝ → V) :
    (f ∘ coord) '' {x : Sheet | (coord x).2.2 = 0} = f '' equator := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨coord x, ⟨sqLength_coord x, hx⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨spaceMap p, ?_, congrArg f (coord_spaceMap hp.1)⟩
    show (coord (spaceMap p)).2.2 = 0
    rw [coord_spaceMap hp.1]
    exact hp.2

/-- **World sheets cut along circles exist.** -/
theorem nonempty_circleCut {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} (hf : IsCircleCollar X f r)
    {i j i' j' : C} (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') :
    Nonempty (CircleCut X f r i j i' j' φ φ') := by
  classical
  set hgt : Sheet → ℝ := fun x => (coord x).2.2 with hhgt
  have hhc : Continuous hgt :=
    (continuous_snd.comp continuous_snd).comp contMDiff_coord.continuous
  have hcoordp : ∀ {p}, p ∈ roundSphere → hgt (spaceMap p) = p.2.2 := fun hp =>
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (coord_spaceMap hp)
  obtain ⟨Y⟩ := nonempty_cutSurface X.orientation sheetOrientation (F := f ∘ coord) hf.width.1 hhc
    (fun x hx => hf.spec hx)
    (fun x hx y hy e => coord_injective (hf.injOn ⟨sqLength_coord x, hx⟩ ⟨sqLength_coord y, hy⟩ e))
    ⟨spaceMap (Real.sqrt (1 - (r / 2) ^ 2), 0, -(r / 2)), by
      have hr := hf.width
      have hm : (Real.sqrt (1 - (r / 2) ^ 2), (0 : ℝ), -(r / 2)) ∈ roundSphere := by
        show _ = (1 : ℝ)
        rw [Real.sq_sqrt (by nlinarith)]
        ring
      rw [hcoordp hm]
      constructor <;> simp only <;> linarith⟩
  have hZ : (f ∘ coord) '' {x : Sheet | hgt x = 0} = f '' equator := image_equator_eq f
  have hbulk : ∀ b, X.bulkPt b ∉ (f ∘ coord) '' {x : Sheet | hgt x = 0} := fun b => by
    rw [hZ]
    exact hf.bulk_notMem b
  have hbd : ∀ {x : Sheet}, |hgt x| < r → f (coord x) ∉ (𝓡∂ 2).boundary X.carrier := fun hx hb =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
      ⟨hf.interior ⟨_, ⟨sqLength_coord _, hx⟩, rfl⟩, hb⟩
  have hbdry : ∀ b, X.bdryPt b ∉ (f ∘ coord) '' {x : Sheet | hgt x = 0} := by
    rintro b ⟨x, hx, e⟩
    refine hbd (x := x) ?_ (mem_of_eq_of_mem e (X.bdryPt_boundary b))
    rw [show hgt x = 0 from hx, abs_zero]
    exact hf.width.1
  -- the caps
  have hcap_int : ∀ b x, -r < side b * hgt x → Y.cap b x ∈ (𝓡∂ 2).interior Y.carrier :=
    fun b x hx => by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, Y.cap_mem_boundary_iff hx]
      exact notMem_boundary_sheet x
  have hmemp : ∀ b : Bool, pole b ∈ roundSphere := fun b => by
    cases b <;> simp [pole, roundSphere]
  have hpole : ∀ b, side b * hgt (spaceMap (pole b)) = 1 := fun b => by
    rw [hcoordp (hmemp b)]
    cases b <;> simp [pole, side]
  have hpoleA : ∀ b, -r < side b * hgt (spaceMap (pole b)) := fun b => by
    rw [hpole b]
    linarith [hf.width.1]
  have hne : ∀ b x, x ∉ (f ∘ coord) '' {x : Sheet | hgt x = 0} →
      Y.rest x ≠ Y.cap b (spaceMap (pole b)) := fun b x hx e => by
    have := ((Y.overlap x hx b _ (hpoleA b)).1 e).1
    linarith [hpole b]
  have hsq : ∀ {p : ℝ × ℝ × ℝ}, p ∈ roundSphere → 0 < sqLength p := fun hp =>
    lt_of_lt_of_eq one_pos (Eq.symm hp)
  have hcd : ∀ b p, 0 < sqLength p → -r < side b * hgt (spaceMap p) →
      ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q => Y.cap b (spaceMap q)) p v =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b) (spaceMap p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p v) := fun b p hp hq v =>
    mfderiv_comp_apply (g := Y.cap b) p ((Y.cap_spec b _ hq).1.mdifferentiableAt (by simp))
      ((contMDiffAt_spaceMap hp).mdifferentiableAt (by simp)) v
  have hcpos : ∀ b p, p ∈ roundSphere → -r < side b * p.2.2 → ∀ v w, 0 < det3 p v w →
      IsPositivePair Y.orientation (Y.cap b (spaceMap p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q => Y.cap b (spaceMap q)) p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q => Y.cap b (spaceMap q)) p w) :=
    fun b p hp hq v w hvw => by
      rw [← hcoordp hp] at hq
      refine (congrArg₂ (IsPositivePair Y.orientation (Y.cap b (spaceMap p)))
        (hcd b p (hsq hp) hq v) (hcd b p (hsq hp) hq w)).mpr ?_
      exact (isPositivePair_mfderiv_iff (Y.cap_spec b _ hq).2).2
        (isPositivePair_spaceMap (hsq hp) hvw)
  -- the old boundary
  have hfrom : ∀ y ∈ (𝓡∂ 2).boundary Y.carrier, ∃ x ∉ (f ∘ coord) '' {x : Sheet | hgt x = 0},
      x ∈ (𝓡∂ 2).boundary X.carrier ∧ Y.rest x = y := by
    intro y hy
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, x, hx, rfl⟩
    · exact ⟨x, hx, (Y.rest_mem_boundary_iff hx).1 hy, rfl⟩
    · exact absurd hy fun h =>
        (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot ⟨hcap_int b x hx, h⟩
  choose back hback using hfrom
  let pt : X.Bdry → Y.carrier := fun b => Y.rest (X.bdryPt b)
  let label : ↥((𝓡∂ 2).boundary Y.carrier \ range pt) → Mod C A := fun y =>
    X.segmentLabel ⟨back y.1 y.2.1, (hback y.1 y.2.1).2.1, fun ⟨b, hb⟩ =>
      y.2.2 ⟨b, (congrArg Y.rest hb).trans (hback y.1 y.2.1).2.2⟩⟩
  have hlabel : ∀ x y, x.1 ∉ (f ∘ coord) '' {x : Sheet | hgt x = 0} → Y.rest x.1 = y.1 →
      label y = X.segmentLabel x := fun x y hx e =>
    congrArg X.segmentLabel (Subtype.ext
      (Y.rest_injOn (hback y.1 y.2.1).1 hx ((hback y.1 y.2.1).2.2.trans e.symm)))
  have hpt : ∀ b, Y.rest (X.bdryPt b) ∈ range pt := fun b => ⟨b, rfl⟩
  let L : X.Bulk ⊕ Bool → C := Sum.elim X.bulkLeft fun b => if b then i else i'
  let R : X.Bulk ⊕ Bool → C := Sum.elim X.bulkRight fun b => if b then j else j'
  let ψ : ∀ s, (L s ⊗ A) ⊗ R s ⟶ A
    | Sum.inl b => X.bulkField b
    | Sum.inr true => φ.1
    | Sum.inr false => φ'.1
  have hψ : ∀ s, ψ s ∈ bulkFields k A (L s) (R s)
    | Sum.inl b => X.bulkField_mem b
    | Sum.inr true => φ.2
    | Sum.inr false => φ'.2
  let bpt : X.Bulk ⊕ Bool → Y.carrier :=
    Sum.elim (fun b => Y.rest (X.bulkPt b)) fun b => Y.cap b (spaceMap (pole b))
  let bvec : ∀ s, TangentSpace (𝓡∂ 2) (bpt s)
    | Sum.inl b => mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bulkPt b) (X.bulkVec b)
    | Sum.inr b => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q => Y.cap b (spaceMap q)) (pole b)
        (-side b, (0 : ℝ), (0 : ℝ))
  let S : WorldSheet k A :=
    { carrier := Y.carrier
      orientation := Y.orientation
      Bulk := X.Bulk ⊕ Bool
      bulkPt := bpt
      bulkPt_interior := by
        rintro (b | b)
        · show Y.rest (X.bulkPt b) ∈ _
          rw [← ModelWithCorners.compl_boundary, mem_compl_iff,
            Y.rest_mem_boundary_iff (hbulk b)]
          exact fun h => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
            ⟨X.bulkPt_interior b, h⟩
        · exact hcap_int b _ (hpoleA b)
      bulkPt_injective := by
        rintro (b | b) (c | c) e
        · exact congrArg Sum.inl (X.bulkPt_injective (Y.rest_injOn (hbulk b) (hbulk c) e))
        · exact absurd e (hne c _ (hbulk b))
        · exact absurd e.symm (hne b _ (hbulk c))
        · exact congrArg Sum.inr (Y.cap_injective b c _ _ (hpoleA b) (hpoleA c) e).1
      bulkVec := bvec
      bulkVec_ne_zero := by
        rintro (b | b) e
        · exact X.bulkVec_ne_zero b ((IsLocalDiffeomorphAt.bijective_mfderiv
            (Y.rest_spec _ (hbulk b)).1 (by simp)).1 (e.trans (map_zero _).symm))
        · have h := hcpos b (pole b) (hmemp b) (hcoordp (hmemp b) ▸ hpoleA b) (0, 1, 0)
            (-side b, 0, 0) (by cases b <;> simp [det3, pole, side])
          exact h.right_ne_zero e
      bulkLeft := L
      bulkRight := R
      bulkField := ψ
      bulkField_mem := hψ
      Bdry := X.Bdry
      bdryPt := pt
      bdryPt_boundary := fun b => (Y.rest_mem_boundary_iff (hbdry b)).2 (X.bdryPt_boundary b)
      bdryPt_injective := fun b c e => X.bdryPt_injective (Y.rest_injOn (hbdry b) (hbdry c) e)
      bdryVec := fun b => mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bdryPt b) (X.bdryVec b)
      bdryVec_ne_zero := fun b e => X.bdryVec_ne_zero b ((IsLocalDiffeomorphAt.bijective_mfderiv
            (Y.rest_spec _ (hbdry b)).1 (by simp)).1 (e.trans (map_zero _).symm))
      bdryVec_tangent := fun b => by
        obtain ⟨c, -, hc, -⟩ := exists_coord_mfderiv_of_isLocalDiffeomorphAt
          (Y.rest_spec _ (hbdry b)).1 (X.bdryPt_boundary b)
        rw [hc, X.bdryVec_tangent b, mul_zero]
      bdryColour := X.bdryColour
      bdrySource := X.bdrySource
      bdryTarget := X.bdryTarget
      bdryField := X.bdryField
      bdryField_mem := X.bdryField_mem
      segmentLabel := label
      isLocallyConstant_segmentLabel := (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
        Y.eventually_label_rest label hpt hlabel (hback y.1 y.2.1).1 (hback y.1 y.2.1).2.2
      segmentLabel_near := fun b v hv => Y.exists_near_rest label hpt hlabel (hbdry b) v hv }
  refine ⟨{
    collar := hf
    sheet := S
    rest := Y.rest
    cap := fun b p => Y.cap b (spaceMap p)
    rest_smooth := fun x hx => ?_
    rest_injOn := hZ ▸ Y.rest_injOn
    cap_smooth := fun b => ?_
    cap_positive := fun b p hp => ⟨hcap_int b _ (by rw [hcoordp hp.1]; exact hp.2),
      fun v w _ _ h => hcpos b p hp.1 hp.2 v w h⟩
    cap_injective := fun b c p q hp hq e => ?_
    overlap := fun x hx b p hp => ?_
    cover := fun y => ?_
    bulkEquiv := Equiv.refl _
    bdryEquiv := Equiv.refl _
    bulk_old := fun b => ⟨rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, rfl, rfl, rfl⟩
    bulk_new := fun b => ⟨rfl, 1, one_pos, (one_smul ℝ _).symm⟩
    upper_field := ⟨rfl, rfl, rfl⟩
    lower_field := ⟨rfl, rfl, rfl⟩
    bdry_old := fun b => ⟨rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, rfl, rfl, rfl, rfl⟩
    segment_old := fun x y e => hlabel x y ?_ e }⟩
  · rw [← hZ] at hx
    exact ⟨(Y.rest_spec x hx).1.contMDiffAt, (Y.rest_spec x hx).2, Y.rest_mem_boundary_iff hx⟩
  · have hcont : ContinuousOn spaceMap {p | 0 < sqLength p} := fun p hp =>
      (contMDiffAt_spaceMap hp).continuousAt.continuousWithinAt
    refine ⟨{p | 0 < sqLength p} ∩ spaceMap ⁻¹' {x | -r < side b * hgt x},
      hcont.isOpen_inter_preimage isOpen_sqLength_pos
        (isOpen_lt continuous_const (continuous_const.mul hhc)),
      fun p hp => ⟨hsq hp.1, by show -r < _; rw [hcoordp hp.1]; exact hp.2⟩, fun p hp => ?_⟩
    exact ((Y.cap_spec b _ hp.2).1.contMDiffAt.comp p
      (contMDiffAt_spaceMap hp.1)).contMDiffWithinAt
  · obtain ⟨h1, h2⟩ := Y.cap_injective b c _ _ (by rw [hcoordp hp.1]; exact hp.2)
      (by rw [hcoordp hq.1]; exact hq.2) e
    exact ⟨h1, spaceMap_injOn hp.1 hq.1 h2⟩
  · rw [← hZ] at hx
    rw [Y.overlap x hx b _ (by rw [hcoordp hp.1]; exact hp.2), hcoordp hp.1, Function.comp_apply,
      coord_spaceMap hp.1]
  · rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, x, hx, e⟩
    · exact Or.inl ⟨x, hZ ▸ hx, e⟩
    · exact Or.inr ⟨b, coord x, ⟨sqLength_coord x, hx⟩,
        (congrArg (Y.cap b) (spaceMap_coord x)).trans e⟩
  · rintro ⟨z, hz, hzx⟩
    refine hbd (x := z) ?_ (mem_of_eq_of_mem hzx x.2.1)
    rw [show hgt z = 0 from hz, abs_zero]
    exact hf.width.1

end DefectTQFT.FRS

end
