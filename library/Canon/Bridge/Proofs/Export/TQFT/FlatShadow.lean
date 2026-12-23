/-
Flat links over disjoint curves of a surface in the two thickenings.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Flat links over disjoint curves in the two thickenings

A framed link of `F × ℝ` that is the vertical band over disjoint simple closed curves is, up to
the change of height, a flat link of `F × (0, 1)` whose shadow is the union of the curves.

## Main results

* `Export.exists_isFlat_thickeningClass`: from the vertical band to a flat link;
* `Export.exists_simpleClosedCurves_shadow`: the shadow of a flat link consists of curves;
* `Export.exists_prod_Icc_thickeningClass`: from a flat link to the vertical band.
-/

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The change of height from the line to the unit interval has positive derivative. -/
theorem mfderiv_unitHeight_pos (t : ℝ) :
    (0 : ℝ) < (show ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight t (1 : ℝ)) := by
  have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ unitHeight) t =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) Subtype.val (unitHeight t)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight t) :=
    mfderiv_comp t (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (contMDiff_unitHeight.mdifferentiableAt (by simp))
  rw [show (Subtype.val ∘ unitHeight : ℝ → ℝ) = Real.sigmoid from rfl, mfderiv_eq_fderiv,
    Canon.mfderiv_opens_val] at h
  have h1 : (fderiv ℝ Real.sigmoid t) (1 : ℝ) = mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight t (1 : ℝ) :=
    DFunLike.congr_fun h (1 : ℝ)
  rw [← h1, fderiv_apply_one_eq_deriv, Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [T2Space F] [BoundarylessManifold I F]

/-- A vertical band over disjoint curves is the thickening of a flat link with these curves as
its shadow, component by component. -/
theorem exists_isFlat_thickeningClass {n : ℕ} (γ : Fin n → Canon.SimpleClosedCurve I F)
    (hd : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (W : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hW : (W : Set (F × ℝ)) = (⋃ i, (γ i).range) ×ˢ Icc (-1 : ℝ) 1) :
    ∃ L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval),
      L.IsFlat ∧ L.shadow = (⋃ i, (γ i).range) ∧
      thickeningClass L = Quotient.mk _ W ∧
      ∃ e : Fin L.numComponents ≃ Fin n, ∀ i t, (L.curve i t).1 = (γ (e i)).toFun t := by
  set v : Fin n → ℝ × ℝ → F × ℝ := fun i => verticalBand (γ i).toFun (fun _ => 0) 1
  have hv : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) v :=
    isBandFamily_verticalBand_const (γ := fun i => (γ i).toFun) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun i => (γ i).contMDiff_toFun)
      (fun i => (γ i).periodic) (fun i t h0 => (γ i).immersion t (by rw [h0]; rfl))
      (fun i => (γ i).injective_mod)
      (fun i j hij ⟨t, t', h⟩ => absurd h fun h =>
        Set.disjoint_left.1 (hd hij) ⟨t, rfl⟩ ⟨t', h.symm⟩)
      fun i t => BoundarylessManifold.isInteriorPoint
  obtain ⟨hband, hgerm⟩ := exists_isGermOf_of_isBandGerm hv.isBandGerm
  set K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨n, _, hband⟩
  have himm : ∀ p : F × ℝ, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (toThickening : F × ℝ → F × Canon.openUnitInterval) p) :=
    fun p => injective_mfderiv_of_leftInverse (g := fromThickening)
      (contMDiff_toThickening.mdifferentiableAt (x := p) (by simp))
      (contMDiff_fromThickening.mdifferentiableAt (by simp)) fromThickening_toThickening
  set L := K.map contMDiff_toThickening toThickening_injective himm
  have hcur : ∀ (i : Fin L.numComponents) (t : ℝ), L.curve i t = ((γ i).toFun t, unitHeight 0) := fun i t => by
    show toThickening (verticalBand (γ i).toFun (fun _ => 0) 1 (t, 0)) = _
    simp [toThickening, verticalBand]
  have hvert : L.IsVerticallyFramed := fun i t => by
    refine ⟨mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight 0 (1 : ℝ), mfderiv_unitHeight_pos 0, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id unitHeight) (v i (t, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (v i) (t, 0) ((0 : ℝ), (1 : ℝ))) = _
    have hv1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (v i) (t, 0) ((0 : ℝ), (1 : ℝ)) =
        (((0 : E), (1 : ℝ)) : E × ℝ) := by
      rw [show v i = verticalBand (γ i).toFun (fun _ => 0) 1 from rfl,
        mfderiv_verticalBand 1 ((γ i).contMDiff_toFun.mdifferentiableAt (by simp))
          (differentiableAt_const _)]
      refine Prod.ext ?_ ?_
      · show (mfderiv 𝓘(ℝ, ℝ) I (γ i).toFun t) (0 : ℝ) = 0
        exact map_zero _
      · show deriv (fun _ : ℝ => (0 : ℝ)) t * 0 + 1 * 1 = (1 : ℝ)
        ring
    rw [hv1, show v i (t, 0) = ((γ i).toFun t, (0 : ℝ)) by simp [v],
      mfderiv_prodMap mdifferentiableAt_id (contMDiff_unitHeight.mdifferentiableAt (by simp)),
      mfderiv_id]
    rfl
  have hshadow : L.shadow = ⋃ i, (γ i).range := by
    refine Set.ext fun x => Canon.FramedLink.mem_shadow.trans ⟨?_, ?_⟩
    · rintro ⟨i, t, h⟩
      exact mem_iUnion.2 ⟨i, t, (congrArg Prod.fst (hcur i t)).symm.trans h⟩
    · intro h
      obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact ⟨i, t, (congrArg Prod.fst (hcur i t)).trans h⟩
  have hinj : InjOn Prod.fst L.image := by
    intro x hx y hy h
    obtain ⟨i, s, hi⟩ := Canon.FramedLink.mem_image.1 hx
    obtain ⟨j, t, hj⟩ := Canon.FramedLink.mem_image.1 hy
    replace hi : x = L.curve i s := hi.symm
    replace hj : y = L.curve j t := hj.symm
    rw [hcur] at hi hj
    rw [hi, hj] at h ⊢
    exact congrArg (fun z => (z, unitHeight 0)) h
  refine ⟨L, ⟨hvert, hinj⟩, hshadow, ?_, Equiv.refl _, fun i t => by rw [hcur]; rfl⟩
  have hb := (hgerm.map contMDiff_toThickening toThickening_injective himm).map
    contMDiff_fromThickening fromThickening_injective (injective_mfderiv_fromThickening (I := I))
  rw [thickeningClass, linkClass_eq_germClass hb]
  have he : (fun i => fromThickening ∘ toThickening ∘ v i) = v := by
    funext i p
    exact fromThickening_toThickening _
  refine (congrArg germClass he).trans (germClass_eq_of_isBandFamily hv W ?_)
  rw [hW, bandSet_verticalBand_const_const (fun i => (γ i).toFun) 0 one_pos]
  norm_num [Canon.SimpleClosedCurve.range]

omit [FiniteDimensional ℝ E] [T2Space F] [BoundarylessManifold I F] in
/-- The shadows of the components of a flat link are disjoint simple closed curves. -/
theorem exists_simpleClosedCurves_shadow
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (hL : L.IsFlat) :
    ∃ γ : Fin L.numComponents → Canon.SimpleClosedCurve I F,
      (∀ i t, (γ i).toFun t = (L.curve i t).1) ∧
      (Pairwise fun i j => Disjoint (γ i).range (γ j).range) ∧
      L.shadow = ⋃ i, (γ i).range := by
  have hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ k : ℤ, t = s + k :=
    fun i j s t h => L.isFramedLinkBand.injective i j s t
      (hL.injOn_fst (L.proj_band_mem_image i s) (L.proj_band_mem_image j t) h)
  refine ⟨fun i =>
    { toFun := fun t => (L.curve i t).1
      contMDiff_toFun := L.contMDiff_curve_fst i
      periodic := fun t => congrArg Prod.fst (L.periodic_band_proj i t)
      injective_mod := fun s t h => (hinj i i s t h).2
      immersion := hL.isVerticallyFramed.curveVelocity_fst_ne_zero i },
    fun i t => rfl, fun i j hij => Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hinj i j s t ht.symm).1
  · ext x
    rw [Canon.FramedLink.mem_shadow]
    exact ⟨fun ⟨i, t, h⟩ => mem_iUnion.2 ⟨i, t, h⟩, fun h => (mem_iUnion.1 h)⟩

/-- The class of a flat link in the line thickening is that of the vertical band over its
shadow. -/
theorem exists_prod_Icc_thickeningClass
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (hL : L.IsFlat) :
    ∃ W : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (W : Set (F × ℝ)) = L.shadow ×ˢ Icc (-1 : ℝ) 1 ∧ thickeningClass L = Quotient.mk _ W := by
  obtain ⟨γ, -, hd, hsh⟩ := exists_simpleClosedCurves_shadow hL
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I)
    (γ := fun i => (γ i).toFun) (a := fun _ => -1) (b := fun _ => 1) (fun _ => by norm_num)
    (fun i => (γ i).contMDiff_toFun) (fun i => (γ i).periodic)
    (fun i t h0 => (γ i).immersion t (by rw [h0]; rfl)) (fun i => (γ i).injective_mod)
    (fun i j hij ⟨t, t', h⟩ => absurd h fun h =>
      Set.disjoint_left.1 (hd hij) ⟨t, rfl⟩ ⟨t', h.symm⟩)
    fun i t => BoundarylessManifold.isInteriorPoint
  let W : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨bandSet β, k, β, hβ, rfl⟩
  have hW : (W : Set (F × ℝ)) = (⋃ i, (γ i).range) ×ˢ Icc (-1 : ℝ) 1 :=
    hset.symm.trans iUnion_prod_const.symm
  obtain ⟨L', hL', hsh', hcl, -⟩ := exists_isFlat_thickeningClass γ hd W hW
  refine ⟨W, hsh ▸ hW, (linkClass_eq_of_isIsotopic ?_).trans hcl⟩
  exact (hL.isIsotopic_of_shadow_eq hL' (hsh.trans hsh'.symm)).map _ _ _

end Export
