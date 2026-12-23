/-
The turned disc in the plane without the puncture can be contracted.
-/
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PuncturePush
import Canon.Lemmas.FactorizationHomology.PunctureTurn
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Filling in the puncture contracts the turn

* `Surface.exists_path_punctureDisc`: the disc attached beside the puncture is isotopic to the
  identity of the plane.
* `Mfld2Op.homotopic_refl_filledTurn`: in the plane with the puncture filled in, the turn of an
  attached disc, which is not turned in the plane, is a contractible loop.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

namespace PlaneMap

/-- The shear `(x, y) ↦ (x + s y², y)`. -/
def shearAt (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 + s * p 1 ^ 2, p 1]

/-- The map `(x, y) ↦ (a x, (1 - s + s exp (-x)) y)`. -/
def sectorAt (a : IncreasingMap) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[a (p 0), (1 - s + s * Real.exp (-p 0)) * p 1]

theorem weight_pos {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (x : ℝ) :
    0 < 1 - s + s * Real.exp (-x) := by
  nlinarith [Real.exp_pos (-x), mul_nonneg h₀ (Real.exp_pos (-x)).le]

theorem contDiff_shearAt (s : ℝ) : ContDiff ℝ ∞ (shearAt s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).add
      (contDiff_const.mul
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2))
  · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem contDiff_sectorAt (a : IncreasingMap) (s : ℝ) : ContDiff ℝ ∞ (sectorAt a s) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact a.contDiff.comp h0
  · exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp h0.neg))).mul
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem injective_shearAt (s : ℝ) : Function.Injective (shearAt s) := fun p q h => by
  have h0 : p 0 + s * p 1 ^ 2 = q 0 + s * q 1 ^ 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : p 1 = q 1 := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h :)
  refine PiLp.ext fun i => ?_
  fin_cases i
  · rw [h1] at h0
    exact add_right_cancel h0
  · exact h1

theorem injective_sectorAt (a : IncreasingMap) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    Function.Injective (sectorAt a s) := fun p q h => by
  have e : p 0 = q 0 :=
    a.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h :)
  have h1 : (1 - s + s * Real.exp (-p 0)) * p 1 = (1 - s + s * Real.exp (-q 0)) * q 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact e
  · rw [e] at h1
    exact mul_left_cancel₀ (weight_pos h₀ h₁ _).ne' h1

theorem det_fderiv_shearAt_pos (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (shearAt s) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h : HasFDerivAt (shearAt s) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![1, s * (2 * p 1); 0, 1]) p := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := p)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := p)
    fin_cases i
    · refine (h0.add ((h1.pow 2).const_mul s)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
      simp
      ring
    · refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
      simp
  rw [h.fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp

theorem det_fderiv_sectorAt_pos (a : IncreasingMap) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (sectorAt a s) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h : HasFDerivAt (sectorAt a s) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![deriv a (p 0), 0; -(s * Real.exp (-p 0)) * p 1, 1 - s + s * Real.exp (-p 0)]) p := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := p)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := p)
    fin_cases i
    · refine ((a.differentiable (p 0)).hasDerivAt.comp_hasFDerivAt p h0).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
      simp
    · refine (((h0.neg.exp.const_mul s).const_add (1 - s)).mul h1).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
      simp
      ring
  rw [h.fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, sub_zero]
  exact mul_pos (a.deriv_pos _) (weight_pos h₀ h₁ _)

end PlaneMap

namespace Surface

open IncreasingMap

/-- The stages between the identity of the plane and a disc attached beside the puncture. -/
def punctureDiscStage (s : I) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeProd (mix s IncreasingMap.id beyond) IncreasingMap.id ≫
    planeHom (PlaneMap.shearAt s) (PlaneMap.contDiff_shearAt _) (PlaneMap.injective_shearAt _)
      (PlaneMap.det_fderiv_shearAt_pos _) ≫
    planeProd IncreasingMap.id (mix s IncreasingMap.id IncreasingMap.arctan) ≫
      planeHom (PlaneMap.sectorAt (mix s IncreasingMap.id negExp) s) (PlaneMap.contDiff_sectorAt _ _)
        (PlaneMap.injective_sectorAt _ s.2.1 s.2.2) (PlaneMap.det_fderiv_sectorAt_pos _ s.2.1 s.2.2)

/-- The disc attached beside the puncture is isotopic to the identity of the plane. -/
theorem exists_path_punctureDisc :
    Nonempty (Path (planeProd.{u} beyond IncreasingMap.id ≫ punctureMap)
      (𝟙 (Surface.plane.{u} false))) := by
  have hid : ∀ F hF hinj hdet, F = id →
      planeHom.{u} F hF hinj hdet = 𝟙 (Surface.plane.{u} false) := fun F hF hinj hdet e =>
    (planeHom_congr e hF hinj hdet contDiff_id Function.injective_id
      PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)
  have h0 : punctureDiscStage.{u} 0 = 𝟙 _ := by
    rw [punctureDiscStage, mix_zero, mix_zero, planeProd_id, Category.id_comp, hid, hid]
    · simp
    · funext p
      ext i
      fin_cases i <;> simp [PlaneMap.sectorAt, mix_zero]
    · funext p
      ext i
      fin_cases i <;> simp [PlaneMap.shearAt]
  have h1 : punctureDiscStage.{u} 1 = planeProd beyond IncreasingMap.id ≫ punctureMap := by
    rw [punctureDiscStage, mix_one, mix_one, punctureMap]
    congr 1
    refine congrArg₂ (· ≫ ·) (planeHom_congr ?_ _ _ _ _ _ _)
      (congrArg (planeProd IncreasingMap.id IncreasingMap.arctan ≫ ·)
        (planeHom_congr ?_ _ _ _ _ _ _))
    · funext p
      ext i
      fin_cases i <;> simp [PlaneMap.shearAt, PlaneMap.shear]
    · funext p
      ext i
      fin_cases i <;> simp [PlaneMap.sectorAt, PlaneMap.sector, mix_one]
  have hp0 : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => q.2 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd
  have hp1 : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => q.2 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd
  have hs : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous punctureDiscStage.{u} := by
    refine (Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk ?_)
    refine (Surface.continuous_comp false _ _ _).comp (Continuous.prodMk ?_ ?_)
    · refine continuous_planeHom (fun s : I => PlaneMap.shearAt s)
        (fun s => PlaneMap.contDiff_shearAt _) (fun s => PlaneMap.injective_shearAt _)
        (fun s => PlaneMap.det_fderiv_shearAt_pos _) ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hp0.add (hs.mul (hp1.pow 2))
      · exact hp1
    refine (Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ continuous_snd (continuous_mix _ _)).prodMk ?_)
    refine continuous_planeHom
      (fun s : I => PlaneMap.sectorAt (mix s IncreasingMap.id negExp) s)
      (fun s => PlaneMap.contDiff_sectorAt _ _) (fun s => PlaneMap.injective_sectorAt _ s.2.1 s.2.2)
      (fun s => PlaneMap.det_fderiv_sectorAt_pos _ s.2.1 s.2.2) ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_mix _ _).comp (continuous_fst.prodMk hp0)
    · exact ((continuous_const.sub hs).add
        (hs.mul (Real.continuous_exp.comp hp0.neg))).mul hp1
  exact ⟨Path.symm ⟨⟨punctureDiscStage, hc⟩, h0, h1⟩⟩

/-- Conjugating by the rotations of one full turn, a disc isotopic to the identity gives a
contractible loop. -/
theorem homotopic_refl_conj {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (q : Path f (𝟙 _)) (p : Path f f)
    (hp : ∀ t : I, p t = planeRot (-(2 * Real.pi * t)) ≫ f ≫ planeRot (2 * Real.pi * t)) :
    p.Homotopic (Path.refl f) := by
  let G : I × I → (Surface.plane.{u} false ⟶ Surface.plane.{u} false) := fun z =>
    planeRot (-(2 * Real.pi * z.1)) ≫ q z.2 ≫ planeRot (2 * Real.pi * z.1)
  have hθ : Continuous fun z : I × I => 2 * Real.pi * (z.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hG : Continuous G := (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeRot.comp hθ.neg).prodMk ((Surface.continuous_comp false _ _ _).comp
      ((q.continuous.comp continuous_snd).prodMk (continuous_planeRot.comp hθ))))
  have hG₀ : ∀ v, G (0, v) = q v := fun v => by
    simp [G, planeRot_zero]
  have hG₁ : ∀ v, G (1, v) = q v := fun v => by
    simp [G, planeRot_two_pi, planeRot_eq_id (θ := -(2 * Real.pi)) (by simp) (by simp)]
  have htop : ∀ a, G (a, 1) = 𝟙 _ := fun a => by
    change planeRot (-(2 * Real.pi * a)) ≫ q 1 ≫ planeRot (2 * Real.pi * a) = _
    rw [q.target, Category.id_comp, planeRot_comp, neg_add_cancel, planeRot_zero]
  have h₀ : G (0, 0) = f := (hG₀ 0).trans q.source
  have h₁ : G (1, 0) = f := (hG₁ 0).trans q.source
  let straight : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (1 : I)) (1, 0) :=
    Path.symm ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace (I × I) :=
    have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace
      ⟨(0, 0), by simp⟩
    (Homeomorph.Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)).symm.contractibleSpace
  have hsq : straight.Homotopic ((left.trans top).trans right) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have h := (hsq.map ⟨G, hG⟩).pathCast h₀.symm h₁.symm
  have e₀ : (straight.map hG).cast h₀.symm h₁.symm = p := Path.ext (funext fun t => by
    change G (t, 0) = p t
    rw [hp]
    simp only [G, q.source])
  have e₁ : (((left.trans top).trans right).map hG).cast h₀.symm h₁.symm =
      (q.trans (Path.refl _)).trans q.symm := by
    refine Path.ext (funext fun t => ?_)
    change G (((left.trans top).trans right) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · exact hG₀ _
    · exact htop _
    · exact hG₁ _
  rw [e₀, e₁] at h
  exact h.trans (((Path.Homotopic.trans_refl q).hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_symm q))

end Surface

namespace Mfld2Op

open Surface

variable {S' : Surface.{u} false} {j : S' ⟶ Surface.plane.{u} false}
  {c : Surface.plane.{u} false ⟶ S'}

/-- A disc alone, attached and turned round the puncture of the plane, moves along a contractible
loop once the puncture is filled in. -/
theorem homotopic_refl_filledTurn (hc : IsProperAtEnd c)
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (P : Path ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j)
      ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j))
    (hP : ∀ t, P t = (Fam.memberIncl (withDisk S') 1 ≫ γ t) ≫ singleHom j) :
    P.Homotopic (Path.refl _) := by
  obtain ⟨q⟩ := exists_path_punctureDisc.{u}
  set f : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
    planeProd IncreasingMap.beyond IncreasingMap.id ≫ punctureMap
  have hθ : Continuous fun t : I => 2 * Real.pi * (t : ℝ) :=
    continuous_const.mul continuous_subtype_val
  have hcont : Continuous fun t : I =>
      planeRot.{u} (-(2 * Real.pi * t)) ≫ f ≫ planeRot (2 * Real.pi * t) :=
    (Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp hθ.neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        (continuous_const.prodMk (continuous_planeRot.comp hθ))))
  let p : Path f f := ⟨⟨_, hcont⟩, by simp [planeRot_zero],
    by simp [planeRot_two_pi, planeRot_eq_id (θ := -(2 * Real.pi)) (by simp) (by simp)]⟩
  have hs : Continuous fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      singleHom g :=
    Fam.Hom.continuous_ofCopies (fun _ : Fin 1 => 0) (fun g _ => g) _ _ fun _ => continuous_id
  have key : ∀ t, P t = singleHom (p t) := fun t => by
    obtain ⟨c', hc', h', e'⟩ := hγ t
    rw [hP, e']
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    refine congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      (Sum.inr ⟨0, z⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, _))) (show (𝟙 _ ≫
        planeRot (-(2 * Real.pi * t)) ≫ planeProd IncreasingMap.beyond IncreasingMap.id ≫ c') ≫
          j = p t from ?_)
    rw [Category.id_comp, Category.assoc, Category.assoc, h'.2, Category.comp_id]
    simp [p, f]
  have e : (Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j = singleHom f := by
    have h₀ := key 0
    rwa [P.source, p.source] at h₀
  have h₁ := ((homotopic_refl_conj q p fun _ => rfl).map ⟨_, hs⟩).pathCast e e
  have e₁ : (p.map hs).cast e e = P := Path.ext (funext fun t => (key t).symm)
  have e₂ : ((Path.refl f).map hs).cast e e = Path.refl _ :=
    Path.ext (funext fun _ => e.symm)
  exact e₁ ▸ e₂ ▸ h₁

end Mfld2Op

end FactorizationHomology

end
