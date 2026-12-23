/-
The action on classes of homeomorphisms of the one-holed torus, and the quarter turn.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Images
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Stabiliser
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.Topology.TorusExponential

/-!
# The quarter turn of the one-holed torus

A homeomorphism of the one-holed torus acts linearly on the classes of loops in the torus, so it
is known by the classes of the images of the seam and the curve.  One which fixes the standard
marking acts as the identity: the seam keeps its class, and as it carries a left-handed twist
about the seam to one, the curve keeps its class too.  So all homeomorphisms which carry the
standard marking to one marking act in the same way.

## Main results

* `BordismPresentation.OneHoledTorus.torusClass_comp`: the action is linear.
* `BordismPresentation.OneHoledTorus.torusClass_eq_of_isImage`: one image, one action.
* `BordismPresentation.OneHoledTorus.torusClass_twist_triple`: `t_c t_b t_c` is the quarter turn.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- A self-map of the torus acts linearly on the classes of loops. -/
theorem loopClass_comp_map (g : C(Circle × Circle, Circle × Circle))
    (γ : C(Circle, Circle × Circle)) :
    Torus.loopClass (g.comp γ) = Torus.loopClass γ 0 • Torus.loopClass (g.comp Torus.loopFst) +
      Torus.loopClass γ 1 • Torus.loopClass (g.comp Torus.loopSnd) := by
  obtain ⟨G₁, hG₁⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.fst.comp g)
  obtain ⟨G₂, hG₂⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.snd.comp g)
  set A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Circle.degree ((ContinuousMap.fst.comp g).comp Torus.loopFst),
      Circle.degree ((ContinuousMap.fst.comp g).comp Torus.loopSnd);
      Circle.degree ((ContinuousMap.snd.comp g).comp Torus.loopFst),
      Circle.degree ((ContinuousMap.snd.comp g).comp Torus.loopSnd)] with hA
  have hg : g.Homotopic (Torus.monomialMap A) := by
    refine ⟨ContinuousMap.Homotopy.symm
      { toFun := fun p => (p.2.1 ^ A 0 0 * p.2.2 ^ A 0 1 * Circle.exp ((p.1 : ℝ) * G₁ p.2),
          p.2.1 ^ A 1 0 * p.2.2 ^ A 1 1 * Circle.exp ((p.1 : ℝ) * G₂ p.2))
        continuous_toFun := by
          have hz : ∀ m n : ℤ, Continuous fun p : unitInterval × (Circle × Circle) =>
              p.2.1 ^ m * p.2.2 ^ n := fun m n =>
            ((continuous_zpow m).comp (continuous_fst.comp continuous_snd)).mul
              ((continuous_zpow n).comp (continuous_snd.comp continuous_snd))
          exact ((hz _ _).mul (Circle.exp.continuous.comp (by fun_prop))).prodMk
            ((hz _ _).mul (Circle.exp.continuous.comp (by fun_prop)))
        map_zero_left := fun x => by simp [Torus.monomialMap_apply]
        map_one_left := fun x => ?_ }⟩
    simp only [Icc.coe_one, one_mul, hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact Prod.ext (hG₁ x).symm (hG₂ x).symm
  rw [Torus.loopClass_comp_of_homotopic hg, Torus.loopClass_comp_of_homotopic hg,
    Torus.loopClass_comp_of_homotopic hg, Torus.loopClass_loopFst, Torus.loopClass_loopSnd]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- A member of the homeomorphism group acts linearly on the classes in the torus. -/
theorem torusClass_comp (h : homeoGroup orientation (∅ : Set Body)) (γ : C(Circle, Body)) :
    torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass γ 0 • torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) +
      torusClass γ 1 • torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) := by
  let H : C(Circle × Circle, Circle × Circle) := (extend h : Circle × Circle ≃ₜ Circle × Circle)
  have e : ∀ δ : C(Circle, Body), torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp δ) =
      torusClass δ 0 • Torus.loopClass (H.comp Torus.loopFst) +
        torusClass δ 1 • Torus.loopClass (H.comp Torus.loopSnd) := fun δ => by
    exact (congrArg Torus.loopClass
      (ContinuousMap.ext fun z => (extendFun_toTorus h (δ z)).symm)).trans
      (loopClass_comp_map H (inclusion.comp δ))
  rw [e γ, e ⟨seamLoop, _⟩, e ⟨curveLoop, _⟩, torusClass_seamLoop, torusClass_curveLoop]
  simp

/-- A homeomorphism which fixes the standard marking keeps every class. -/
theorem torusClass_comp_of_isImage {g : homeoGroup orientation (∅ : Set Body)}
    (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking)
    (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) = torusClass γ := by
  obtain ⟨-, tb, -, htb, -⟩ := exists_leftTwists
  have ht : IsLeftDehnTwist orientation seam (HomeoMod.mk (g * tb * g⁻¹)) := by
    have := BordismPresentation.Markings.isLeftDehnTwist_conj (X := eSurface) g htb
    rwa [image_seam_of_isImage hg] at this
  set c : C(Circle, Body) := ⟨curveLoop, isEmbedding_curveLoop.continuous⟩
  set d := torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp c) 1
  have hc : torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp c) = ![0, d] := by
    ext i
    fin_cases i
    exacts [torusClass_curveLoop_of_isImage hg, rfl]
  have key := torusClass_twist_seam ht (((g : Body ≃ₜ Body) : C(Body, Body)).comp c)
  rw [show (((g * tb * g⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp c) =
      ((g : Body ≃ₜ Body) : C(Body, Body)).comp (((tb : Body ≃ₜ Body) : C(Body, Body)).comp c) from
    ContinuousMap.ext fun z => by
      show (g : Body ≃ₜ Body) ((tb : Body ≃ₜ Body) ((g : Body ≃ₜ Body).symm
        ((g : Body ≃ₜ Body) (c z)))) = _
      rw [Homeomorph.symm_apply_apply]
      rfl, torusClass_comp, torusClass_twist_seam htb, torusClass_seamLoop_of_isImage hg, hc,
    torusClass_curveLoop] at key
  have hd : d = 1 := by
    have := congrFun key 0
    simp at this
    omega
  rw [torusClass_comp, torusClass_seamLoop_of_isImage hg, hc, hd]
  ext i
  fin_cases i <;> simp

/-- Homeomorphisms which carry the standard marking to one marking act in the same way. -/
theorem torusClass_eq_of_isImage {g h : homeoGroup orientation (∅ : Set Body)}
    {M : Marking eSurface} (hg : Marking.IsImage (g : Body ≃ₜ Body) marking M)
    (hh : Marking.IsImage (h : Body ≃ₜ Body) marking M) (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) := by
  have hk : Marking.IsImage (X := eSurface)
      ((h⁻¹ * g : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) marking marking := by
    simpa using hg.trans hh.symm
  rw [show ((g : Body ≃ₜ Body) : C(Body, Body)).comp γ = ((h : Body ≃ₜ Body) : C(Body, Body)).comp
      ((((h⁻¹ * g : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) : C(Body, Body)).comp γ)
    from ContinuousMap.ext fun z =>
      ((h : Body ≃ₜ Body).apply_symm_apply ((g : Body ≃ₜ Body) (γ z))).symm,
    torusClass_comp, torusClass_comp_of_isImage hk, ← torusClass_comp]

/-- For left-handed twists about the curve and the seam, `t_c t_b t_c` takes the class `(a, b)` to
`(-b, a)`. -/
theorem torusClass_twist_triple {tc tb : homeoGroup orientation (∅ : Set Body)}
    (hc : IsLeftDehnTwist orientation curve (HomeoMod.mk tc))
    (hb : IsLeftDehnTwist orientation seam (HomeoMod.mk tb)) (γ : C(Circle, Body)) :
    torusClass ((((tc * tb * tc : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = ![-torusClass γ 1, torusClass γ 0] := by
  show torusClass (((tc : Body ≃ₜ Body) : C(Body, Body)).comp
    (((tb : Body ≃ₜ Body) : C(Body, Body)).comp (((tc : Body ≃ₜ Body) : C(Body, Body)).comp γ))) = _
  rw [torusClass_twist_curve hc, torusClass_twist_seam hb, torusClass_twist_curve hc]
  ext i
  fin_cases i <;> simp

/-- Homeomorphisms in one mapping class act in the same way. -/
theorem torusClass_eq_of_mk_eq {g h : homeoGroup orientation (∅ : Set Body)}
    (e : HomeoMod.mk g = HomeoMod.mk h) (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) := by
  obtain ⟨F⟩ := HomeoMod.mk_eq_mk_iff.1 e
  exact Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl inclusion).comp
    ((show ((g : Body ≃ₜ Body) : C(Body, Body)).Homotopic ((h : Body ≃ₜ Body) : C(Body, Body)) from
      ⟨F.toHomotopy⟩).comp (ContinuousMap.Homotopic.refl γ)))

end BordismPresentation.OneHoledTorus
