/-
The action of the left-handed twists about the curve and the seam on the classes of loops.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Twists
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Orientation

/-!
# Any left-handed twist about the curve or the seam

A homeomorphism of the surface which fixes the boundary extends by the identity to one of the
torus, which preserves orientation.  So a left-handed twist about the seam takes the class
`(a, b)` to `(a - b, b)` and one about the curve to `(a, a + b)`, whatever twist it is.

## Main definitions

* `BordismPresentation.OneHoledTorus.extend`: the extension.

## Main results

* `BordismPresentation.OneHoledTorus.torusClass_twist_seam`, `torusClass_twist_curve`.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The retraction inverts the inclusion. -/
theorem ofTorus_toTorus (x : Body) : ofTorus (toTorus x) = x :=
  injective_toTorus (toTorus_ofTorus x.2.2)

/-- A homeomorphism of the surface followed by the inclusion, the identity off the surface. -/
def extendFun (h : homeoGroup orientation (∅ : Set Body)) (p : Circle × Circle) : Circle × Circle :=
  if 0 ≤ level (coords p) then toTorus ((h : Body ≃ₜ Body) (ofTorus p)) else p

/-- On the surface the extension is the homeomorphism. -/
theorem extendFun_toTorus (h : homeoGroup orientation (∅ : Set Body)) (x : Body) :
    extendFun h (toTorus x) = toTorus ((h : Body ≃ₜ Body) x) := by
  show ite _ _ _ = _
  exact (if_pos x.2.2).trans (by rw [ofTorus_toTorus])

/-- Off the surface the extension is the identity. -/
theorem extendFun_of_neg (h : homeoGroup orientation (∅ : Set Body)) {p : Circle × Circle}
    (hp : level (coords p) < 0) : extendFun h p = p :=
  if_neg (not_le.2 hp)

/-- The two parts agree on the boundary, so the extension is continuous. -/
theorem continuous_extendFun (h : homeoGroup orientation (∅ : Set Body)) :
    Continuous (extendFun h) := by
  have hof : ContinuousOn ofTorus {p | 0 ≤ level (coords p)} :=
    isEmbedding_toTorus.isInducing.continuousOn_iff.2
      (continuousOn_id.congr fun _ hp => toTorus_ofTorus hp)
  refine continuous_if_le continuous_const (continuous_level.comp continuous_coords)
    (isEmbedding_toTorus.continuous.comp_continuousOn
      ((h : Body ≃ₜ Body).continuous.comp_continuousOn hof)) continuousOn_id fun p hp => ?_
  have hb : ofTorus p ∈ (𝓡∂ 2).boundary Body := by
    rw [boundary_eq]
    show level (coords (toTorus (ofTorus p))) = 0
    rw [toTorus_ofTorus hp.le]
    exact hp.symm
  show toTorus ((h : Body ≃ₜ Body) (ofTorus p)) = p
  rw [h.2.2.1 _ hb, toTorus_ofTorus hp.le]

/-- The extensions compose. -/
theorem extendFun_mul (h k : homeoGroup orientation (∅ : Set Body)) (p : Circle × Circle) :
    extendFun (h * k) p = extendFun h (extendFun k p) := by
  by_cases hp : 0 ≤ level (coords p)
  · rw [← toTorus_ofTorus hp, extendFun_toTorus, extendFun_toTorus, extendFun_toTorus]
    rfl
  · rw [extendFun_of_neg _ (not_le.1 hp), extendFun_of_neg _ (not_le.1 hp),
      extendFun_of_neg _ (not_le.1 hp)]

/-- The identity extends to the identity. -/
theorem extendFun_one (p : Circle × Circle) : extendFun 1 p = p := by
  by_cases hp : 0 ≤ level (coords p)
  · rw [← toTorus_ofTorus hp, extendFun_toTorus]
    rfl
  · exact extendFun_of_neg _ (not_le.1 hp)

/-- The extension by the identity. -/
def extend (h : homeoGroup orientation (∅ : Set Body)) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := extendFun h
  invFun := extendFun h⁻¹
  left_inv p := by rw [← extendFun_mul, inv_mul_cancel, extendFun_one]
  right_inv p := by rw [← extendFun_mul, mul_inv_cancel, extendFun_one]
  continuous_toFun := continuous_extendFun h
  continuous_invFun := continuous_extendFun h⁻¹

/-- A left-handed twist about a circle which a smooth orientation-preserving motion `S` of the
torus carries to `Circle × {1}` takes the class `(a, b)`, read after `S`, to `(a - b, b)`. -/
theorem loopClass_leftTwist {c : Set Body} {S : Circle × Circle ≃ₜ Circle × Circle}
    (hS : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ S)
    (hSo : torusOrientation.Preserves torusOrientation S)
    (hc : S '' (toTorus '' c) = range Torus.loopFst) {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation c (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    Torus.loopClass ((S : C(Circle × Circle, Circle × Circle)).comp
        (inclusion.comp (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ))) =
      ![Torus.loopClass ((S : C(Circle × Circle, Circle × Circle)).comp (inclusion.comp γ)) 0 -
          Torus.loopClass ((S : C(Circle × Circle, Circle × Circle)).comp (inclusion.comp γ)) 1,
        Torus.loopClass ((S : C(Circle × Circle, Circle × Circle)).comp (inclusion.comp γ)) 1] := by
  obtain ⟨h, f, f', c₀, hff, hpos, hhc, hmk⟩ := ht
  obtain ⟨e, fe, hemb, hsm, hor, -, hcore, hfe, hfo, hmkfe⟩ := hpos
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := orientation) (∅ : Set Body))
  have hiso : (QuotientGroup.mk (i fe) : HomeoMod orientation (∅ : Set Body)) =
      (QuotientGroup.mk f)⁻¹ := by
    have hf : i f'⁻¹ = f⁻¹ := by
      rw [map_inv]
      exact congrArg _ (Subtype.ext hff)
    rw [← QuotientGroup.mk_inv, ← hf]
    refine HomeoMod.mk_eq_mk_iff.2 ?_
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hmkfe))
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun u => (hF u).imp fun _ hk =>
      ⟨diffeoGroup_le_homeoGroup (o := orientation) ∅ hk.1, hk.2⟩⟩
  have htm : (QuotientGroup.mk t : HomeoMod orientation (∅ : Set Body)) =
      QuotientGroup.mk (h * (i fe)⁻¹ * h⁻¹) := by
    refine Eq.trans hmk.symm ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv _ (i fe), hiso, inv_inv]
  obtain ⟨F⟩ := HomeoMod.mk_eq_mk_iff.1 htm
  have hhom : (((t : Body ≃ₜ Body) : C(Body, Body))).Homotopic
      (((h * (i fe)⁻¹ * h⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)) := ⟨F.toHomotopy⟩
  set γ' := (S : C(Circle × Circle, Circle × Circle)).comp (inclusion.comp
    ((((h * (i fe)⁻¹ * h⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ)) with hγ'
  have hloop : Torus.loopClass ((S : C(Circle × Circle, Circle × Circle)).comp
      (inclusion.comp (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ))) = Torus.loopClass γ' :=
    Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp
      ((ContinuousMap.Homotopic.refl _).comp (hhom.comp (ContinuousMap.Homotopic.refl _))))
  set m := h * i fe * h⁻¹ with hm
  let k : Circle × Circle ≃ₜ Circle × Circle := (extend h).trans S
  have hk : torusOrientation.HomeomorphPreserves torusOrientation k := by
    refine homeomorphPreserves_of_eventuallyEq hS (hSo 1) ?_
    filter_upwards [(continuous_level.comp continuous_coords).continuousAt.eventually
      (eventually_lt_nhds (show level (coords 1) < 0 by norm_num [level, coords]))] with p hp
    exact congrArg S (extendFun_of_neg h hp)
  let g : C(Circle × Circle, Circle × Circle) :=
    (S.symm.trans ((extend m).trans S) : Circle × Circle ≃ₜ Circle × Circle)
  have hke : ∀ x, k (toTorus x) = S (toTorus ((h : Body ≃ₜ Body) x)) := fun x =>
    congrArg S (extendFun_toTorus h x)
  have hgk : ∀ x, g (S (toTorus x)) = S (toTorus ((m : Body ≃ₜ Body) x)) := fun x => by
    show S (extendFun m (S.symm (S (toTorus x)))) = _
    rw [S.symm_apply_apply, extendFun_toTorus]
  have key := Torus.loopClass_comp_of_homeomorph_twist (h := k) (e := toTorus ∘ e) (g := g)
    (n := 1) hk (contMDiff_toTorus.comp hsm) (injective_toTorus.comp hemb.injective)
    (fun p => (preserves_toTorus (e p)).comp (hor p)
      ((contMDiff_toTorus _).mdifferentiableAt (by simp)) ((hsm p).mdifferentiableAt (by simp)))
    (by rw [← hc, ← hhc, ← hcore, image_image, image_image, image_image, image_image]
        exact image_congr fun p _ => hke (e p))
    (fun p => by
      show g (k (toTorus (e p))) = k (toTorus (e (AnnulusTwist.twist ((1 : ℤ) : ℝ) p)))
      rw [hke, hgk, hke, Int.cast_one, ← hfe]
      simp [m, i, Homeomorph.mul_apply])
    (fun x hx => by
      show S (extendFun m (S.symm x)) = x
      rcases lt_or_ge (level (coords (S.symm x))) 0 with hl | hl
      · rw [extendFun_of_neg _ hl, S.apply_symm_apply]
      · have hq : toTorus (ofTorus (S.symm x)) = S.symm x := toTorus_ofTorus hl
        set q := ofTorus (S.symm x) with hq_def
        have hn : (h : Body ≃ₜ Body).symm q ∉ range e := by
          rintro ⟨p, hp⟩
          refine hx ⟨p, ?_⟩
          show k (toTorus (e p)) = x
          rw [hke, hp, Homeomorph.apply_symm_apply, hq, S.apply_symm_apply]
        rw [← hq, extendFun_toTorus]
        have : (m : Body ≃ₜ Body) q = q := by
          show (h : Body ≃ₜ Body) ((fe : Body ≃ₜ Body) ((h : Body ≃ₜ Body).symm q)) = q
          rw [hfo _ hn, Homeomorph.apply_symm_apply]
        rw [this, hq, S.apply_symm_apply]) γ'
  have hback : g.comp γ' = (S : C(Circle × Circle, Circle × Circle)).comp (inclusion.comp γ) := by
    refine ContinuousMap.ext fun z => ?_
    show g (S (toTorus (((h * (i fe)⁻¹ * h⁻¹ : homeoGroup orientation (∅ : Set Body)) :
      Body ≃ₜ Body) (γ z)))) = _
    rw [hgk, ← Homeomorph.mul_apply, ← Subgroup.coe_mul, hm]
    simp [mul_assoc]
    rfl
  rw [hback] at key
  rw [hloop]
  ext j
  fin_cases j
  · simp [congrFun key 0, congrFun key 1]
  · simp [congrFun key 1]

/-- A map of the torus which is a monomial map followed by a translation acts on classes by the
matrix. -/
theorem loopClass_translate {A : Matrix (Fin 2) (Fin 2) ℤ} {r s : ℝ}
    {F : C(Circle × Circle, Circle × Circle)}
    (hF : ∀ p, F p = Torus.monomialMap A p * (Circle.exp r, Circle.exp s))
    (γ : C(Circle, Circle × Circle)) :
    Torus.loopClass (F.comp γ) = A.mulVec (Torus.loopClass γ) := by
  refine Torus.loopClass_comp_of_homotopic ?_ γ
  refine ⟨⟨⟨fun q => Torus.monomialMap A q.2 *
    (Circle.exp ((1 - (q.1 : ℝ)) * r), Circle.exp ((1 - (q.1 : ℝ)) * s)), ?_⟩,
    fun p => ?_, fun p => ?_⟩⟩
  · fun_prop
  · simp [hF]
  · simp [← Prod.one_eq_mk]

/-- The motion `(z, w) ↦ (z, -i w)`, which carries the seam to `Circle × {1}`. -/
def seamMotion : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft (Circle.exp (-(Real.pi / 2))))

/-- The motion `(z, w) ↦ (w, -z⁻¹)`, which carries the curve to `Circle × {1}`. -/
def curveMotion : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.2, negOne * p.1⁻¹)
  invFun q := (negOne * q.2⁻¹, q.1)
  left_inv p := by simp
  right_inv q := by simp

/-- `-1` is half a turn. -/
theorem negOne_eq_exp : negOne = Circle.exp Real.pi :=
  Subtype.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)

/-- The action of a left-handed twist about the seam. -/
theorem torusClass_twist_seam {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation seam (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0 - torusClass γ 1, torusClass γ 1] := by
  have hcl : ∀ δ, Torus.loopClass ((seamMotion : C(Circle × Circle, Circle × Circle)).comp δ) =
      Torus.loopClass δ := fun δ => by
    rw [loopClass_translate (A := 1) (r := 0) (s := -(Real.pi / 2)) (fun p => ?_) δ,
      Matrix.one_mulVec]
    rw [Torus.monomialMap_one]
    show (p.1, Circle.exp _ * p.2) = p * _
    refine Prod.ext ?_ ?_
    · simp
    · exact mul_comm _ _
  have h := loopClass_leftTwist (S := seamMotion)
    (contMDiff_fst.prodMk ((contMDiff_mul_left (I := 𝓡 1) (n := ∞)
      (a := Circle.exp (-(Real.pi / 2)))).comp contMDiff_snd))
    (Manifold.Orientation.Preserves.prodMap (fun x => Manifold.Orientation.preservesAt_id _ x)
      (preserves_circleOrientation_mul_left _) mdifferentiable_id
      ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero))
    (by
      rw [← range_seamLoop, ← range_comp, ← range_comp]
      refine congrArg range (funext fun z => ?_)
      show seamMotion (toTorus (seamLoop z)) = (z, 1)
      rw [toTorus_seamLoop]
      show (z, Circle.exp _ * Circle.exp _) = _
      rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]) ht γ
  rwa [hcl, hcl] at h

/-- The action of a left-handed twist about the curve. -/
theorem torusClass_twist_curve {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation curve (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0, torusClass γ 0 + torusClass γ 1] := by
  have hcl : ∀ δ, Torus.loopClass ((curveMotion : C(Circle × Circle, Circle × Circle)).comp δ) =
      ![Torus.loopClass δ 1, -Torus.loopClass δ 0] := fun δ => by
    rw [loopClass_translate (A := !![0, 1; -1, 0]) (r := 0) (s := Real.pi) (fun p => ?_) δ]
    · ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · show (p.2, negOne * p.1⁻¹) = _
      simp [Torus.monomialMap_apply, negOne_eq_exp, mul_comm]
  have hlin : ⇑curveMotion =
      Prod.map id (fun w => negOne * w) ∘ Torus.linMap 0 1 (-1) 0 := by
    funext p
    simp [curveMotion, Torus.linMap]
  have hd : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.map id (fun w : Circle => negOne * w)) :=
    (contMDiff_id (I := 𝓡 1) (M := Circle)).prodMap (contMDiff_mul_left (I := 𝓡 1) (a := negOne))
  have h := loopClass_leftTwist (S := curveMotion)
    (hlin ▸ hd.comp (Torus.contMDiff_linMap 0 1 (-1) 0))
    (hlin ▸ fun x => ((Manifold.Orientation.Preserves.prodMap
      (fun y => Manifold.Orientation.preservesAt_id _ y) (preserves_circleOrientation_mul_left _)
      mdifferentiable_id ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero))
        _).comp (preserves_torusOrientation_linMap (by norm_num) x)
      (hd.mdifferentiableAt (by simp))
      ((Torus.contMDiff_linMap 0 1 (-1) 0).mdifferentiableAt (by simp)))
    (by
      rw [← range_curveLoop, ← range_comp, ← range_comp]
      refine congrArg range (funext fun z => ?_)
      show curveMotion (toTorus (curveLoop z)) = (z, 1)
      rw [toTorus_curveLoop]
      refine Prod.ext rfl ?_
      show negOne * negOne⁻¹ = 1
      exact mul_inv_cancel _) ht γ
  rw [hcl, hcl] at h
  ext j
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [torusClass] at h0 h1 ⊢
  fin_cases j <;> simp <;> linarith

end BordismPresentation.OneHoledTorus
