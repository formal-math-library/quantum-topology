import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.LiftUnique
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelOrientation
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelTransport
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.Realisation
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.SheetDegree
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lyubashenko.Proofs.MappingClass.ReversedOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.Wajnryb.Proofs.Relations.FreeHomotopy
import Canon.Surface.Wajnryb.Proofs.TwistTransport
import Canon.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# The twists of the standard surface on a surface with a fat graph

A diffeomorphism that carries the marking of the standard surface to that of a fat graph
preserves the orientations, as the twist round a first loop has the handedness of the twist on
the standard surface. So the twists about the images of the rims, of the curves across the holes
and of the ovals over the gaps are lifted by the inverse twists about the first loops, about the
second loops and about the conjugated joining loops.

## Main results

* `DefectTQFT.AGS.exists_modelDiffeo`
-/

open Set Function
open FactorizationHomology hiding Surface
open scoped Manifold ContDiff
open Canon Canon.HandlebodyProfile Canon.StandardSurface Canon.CharacterVariety.HandlebodyDensity
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- The core of the band round a loop as a simple closed curve. -/
theorem exists_curve_sheetAnnulus (e : FatGraph (standardPattern g) o) (i : Fin (2 * g)) :
    ∃ a : SimpleClosedCurve (𝓡 2) S, a.range = range (Surface.core (sheetAnnulus e i)) ∧
      LoopRepresents a.toFun (loopClass e.toMap i) := by
  set c : ℝ → Circle × Icc (0 : ℝ) 1 := fun t =>
    (Circle.exp (2 * Real.pi * t), ⟨1 / 2, by norm_num⟩)
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const
  have he := isEmbedding_sheetAnnulus e i
  refine ⟨{
    toFun := sheetAnnulus e i ∘ c
    contMDiff_toFun := (contMDiff_sheetAnnulus e i).comp hc
    periodic := fun t => congrArg (fun z => sheetAnnulus e i (z, ⟨1 / 2, by norm_num⟩))
      (by rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
    injective_mod := fun s t h => ?_
    immersion := fun t ht => ?_ }, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (he.injective h))
    exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
  · have h1 := (Surface.AnnulusExtension.bijective_mfderiv_of_preserves
      (preserves_sheetAnnulus e i) (c t)).injective
    have hzero : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) c t (1 : ℝ) = 0 := by
      refine h1 ?_
      rw [map_zero]
      rw [mfderiv_comp t ((contMDiff_sheetAnnulus e i).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))] at ht
      exact ht
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => ((c s).1 : ℂ)) t (1 : ℝ) = 0 := by
      refine (congrArg (fun L => L (1 : ℝ))
        (mfderiv_comp t (g := (fun z : Circle => (z : ℂ)) ∘ Prod.fst)
        (((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_fst).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp)))).trans ?_
      exact (congrArg (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ)
        ((fun z : Circle => (z : ℂ)) ∘ Prod.fst) (c t)) hzero).trans
          (ContinuousLinearMap.map_zero _)
    have h3 : HasDerivAt (fun s : ℝ => ((c s).1 : ℂ))
        (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * ((2 * Real.pi : ℝ) * Complex.I)) t := by
      simp only [c, Circle.coe_exp]
      exact ((((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const
        Complex.I).cexp).congr_deriv (by simp)
    rw [mfderiv_eq_fderiv, h3.hasFDerivAt.fderiv] at h2
    have h4 : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) *
        ((2 * Real.pi : ℝ) * Complex.I) = (0 : ℂ) := (one_smul ℝ _).symm.trans h2
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne') Complex.I_ne_zero) h4
  · refine (range_comp_subset_range (fun t => Circle.exp (2 * Real.pi * t))
      (Surface.core (sheetAnnulus e i))).antisymm ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    exact ⟨u / (2 * Real.pi), congrArg (fun w => Surface.core (sheetAnnulus e i) (Circle.exp w))
      (mul_div_cancel₀ u Real.two_pi_pos.ne')⟩
  · show LoopRepresents (fun t => Surface.core (sheetAnnulus e i)
      (Circle.exp (2 * Real.pi * t))) _
    simp only [sheetAnnulus_core i e]
    exact loopRepresents_sheetAnnulus e.toMap i

/-- The first loops are not trivial on the surface. -/
theorem graphMarking_handleA_ne_one (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) (k : Fin g) :
    graphMarking e.toMap (handleA k) ≠ 1 := fun h => by
  have hmem : handleA k ∈ commutator (FreeGroup (Fin (2 * g))) :=
    (ker_graphMarking hg hS e).le.trans (Subgroup.normalClosure_le_normal
      (singleton_subset_iff.2 (boundaryWord_mem_commutator g))) (MonoidHom.mem_ker.2 h)
  have h' := Abelianization.commutator_subset_ker
    (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)) hmem
  rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of] at h'
  exact absurd h' (by decide)

/-- **The diffeomorphism preserves the orientations.** -/
theorem preserves_of_marking (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {D : Surface g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S}
    {p : Path (D (base g)) (e.toMap (basePoint (standardPattern g)))}
    (hD : graphMarking e.toMap = (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      ((FundamentalGroup.map ⟨D, D.continuous⟩ (base g)).comp (modelMarking g))) :
    (leftOrientation g).Preserves o D := by
  have := (closedOriented g).isOfType.connectedSpace
  refine (Manifold.Orientation.preserves_or_neg_of_diffeomorph (leftOrientation g) o
    D).resolve_right fun hn => ?_
  let k : Fin g := ⟨0, hg⟩
  have hh : (leftOrientation g).HomeomorphPreserves (-o) D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => hn x
  obtain ⟨F, h₁, hind⟩ := exists_leftTwist_rimCircle k
  have hT := (h₁.of_isotopic (isotopic_roundCircle_rimCircle k.2).symm).transport
    (Sg := closedOriented g) (Sg' := ⟨-o, hS⟩) hh
  obtain ⟨f, hf, hne⟩ := exists_rightTwist_not_induces_twistA e k
  have h₂ := (Lyubashenko.MappingClass.isDehnTwist_negModEquiv o hf).isLeftDehnTwist
  rw [inv_inv] at h₂
  -- the two curves are isotopic
  obtain ⟨a, ha, hla⟩ := exists_curve_sheetAnnulus e (indexA k)
  have hj : (k : ℕ) + 1 ≤ g := k.2
  let b : SimpleClosedCurve (𝓡 2) S :=
    (rangeCurve g (Nat.lt_succ_self (k : ℕ)) hj).mapDiffeomorph D
  have hb : b.range = D '' roundCircle g k (k + 1) := by
    rw [SimpleClosedCurve.range_mapDiffeomorph, range_rangeCurve]
  have hlb : LoopRepresents b.toFun (graphMarking e.toMap (handleA k)) := by
    have h := ((loopRepresents_rangeCurve (Nat.lt_succ_self (k : ℕ)) hj).of_isConj
      (g' := modelMarking g (handleA k)) (isConj_iff.2 ⟨prefixProd (loops g).x k, ?_⟩)).mapOfEq
      (⟨D, D.continuous⟩ : C(Surface g, S)) (rfl : D (base g) = D (base g))
    · have h' := h.mulEquivOfPath p
      rw [FundamentalGroup.mapOfEq_rfl_apply] at h'
      rw [hD]
      exact h'
    · rw [modelMarking, (tupleMarking_handle (loops g) k).1, prefixProd_succ, inv_mul_cancel_left]
  have hgm : graphMarking e.toMap (handleA k) = (loopClass e.toMap (indexA k))⁻¹ :=
    graphMarking_of _ _
  have hiso : Surface.IsotopicWithCompactSupport (D '' roundCircle g k (k + 1))
      (range (Surface.core (sheetAnnulus e (indexA k)))) := by
    rw [← hb, ← ha]
    refine Surface.isotopicWithCompactSupport_of_loopRepresents o b a hlb hla (.inr ?_)
      (graphMarking_handleA_ne_one hg hS e k)
    rw [hgm]
  -- so the twists are the same class, and act alike
  have hcls := Surface.IsLeftDehnTwist.eq_of_isotopic (Sg := ⟨-o, hS⟩) hT h₂ hiso
  have hhom := (Surface.HomeoMod.mk_eq_mk_iff.1 hcls).homotopic
  refine hne _ ((Induces.marking hD (F' := (Surface.homeoGroupEquiv hh F : S ≃ₜ S))
    (fun y => ?_) hind).of_homotopic hhom.symm) rfl
  show D ((F : Surface g ≃ₜ Surface g) (D.toHomeomorph.symm (D y))) = _
  exact congrArg (fun z => D ((F : Surface g ≃ₜ Surface g) z)) (D.toHomeomorph.symm_apply_apply y)

/-- **A twist of the standard surface on the surface.**  The twist about the image of a curve is
lifted by the inverse of what the left-handed twist about the curve induces. -/
theorem exists_isLift_of_isDehnTwist (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {D : Surface g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S}
    (hDo : (leftOrientation g).Preserves o D)
    {p : Path (D (base g)) (e.toMap (basePoint (standardPattern g)))}
    (hD : graphMarking e.toMap = (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      ((FundamentalGroup.map ⟨D, D.continuous⟩ (base g)).comp (modelMarking g)))
    {c : Set (Surface g)} {τ : MulAut (FreeGroup (Fin (2 * g)))}
    (hτ : τ (boundaryWord g) = boundaryWord g)
    (hc : ∃ F : Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
      Surface.IsLeftDehnTwist (leftOrientation g) c (QuotientGroup.mk F) ∧
        (F : Surface g ≃ₜ Surface g).Induces (modelMarking g) τ)
    {t : Surface.Mod o (∅ : Set S)} (ht : Surface.IsDehnTwist o ∅ (D '' c) t) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S),
      QuotientGroup.mk f = t ∧ IsLiftAlong g e.toMap (f : S ≃ₜ S) τ⁻¹ := by
  obtain ⟨F, h₁, hind⟩ := hc
  have hh : (leftOrientation g).HomeomorphPreserves o D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => hDo x
  have hT := h₁.transport (Sg := closedOriented g) (Sg' := ⟨o, hS⟩) hh
  obtain ⟨f₀, rfl⟩ := QuotientGroup.mk_surjective t
  have hcls := Surface.IsLeftDehnTwist.eq (Sg := ⟨o, hS⟩) hT ht.isLeftDehnTwist
  have hhom := (Surface.HomeoMod.mk_eq_mk_iff.1 hcls).homotopic
  have hlift : IsLiftAlong g e.toMap ((f₀⁻¹ : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) τ :=
    (isLift_iff_induces e.toMap).2 ⟨hτ, (Induces.marking hD
      (F' := (Surface.homeoGroupEquiv hh F : S ≃ₜ S))
      (fun y => congrArg (fun z => D ((F : Surface g ≃ₜ Surface g) z))
        (D.toHomeomorph.symm_apply_apply y)) hind).of_homotopic hhom.symm⟩
  obtain ⟨f₁, hf₁⟩ := exists_diffeoGroup_isLift hg hS e (ρ := τ⁻¹)
    ((MulEquiv.symm_apply_eq τ).2 hτ.symm)
  refine ⟨f₁, ?_, hf₁⟩
  have h := hf₁.diffeoGroup_mul hlift
  rw [inv_mul_cancel] at h
  have h' := mk_eq_of_isLift hg hS e h
    (f' := (1 : Surface.diffeoGroup o (∅ : Set S)))
    ((isLift_iff_induces e.toMap).2 ⟨rfl, Homeomorph.induces_one⟩)
  rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_one, mul_inv_eq_one] at h'

/-- The twist over a gap fixes the word around the cilium. -/
theorem twistGap_boundaryWord (j : Fin g) (hj : j.castSucc ≠ j.succ) :
    (gapConjugator j.succ * twistChain hj * (gapConjugator j.succ)⁻¹) (boundaryWord (g + 1)) =
      boundaryWord (g + 1) := by
  have hσ : gapConjugator j.succ (boundaryWord (g + 1)) = boundaryWord (g + 1) := by
    simp only [gapConjugator, MulAut.mul_apply, twistA_boundaryWord, twistB_boundaryWord]
  rw [MulAut.mul_apply, MulAut.mul_apply,
    show (gapConjugator j.succ)⁻¹ (boundaryWord (g + 1)) = boundaryWord (g + 1) from
      (MulEquiv.symm_apply_eq (gapConjugator j.succ)).2 hσ.symm,
    twistChain_boundaryWord, hσ]

/-- **The standard surface of the state spaces on a surface with a fat graph.**  A diffeomorphism
preserving orientation carries the rims, the curves across the holes and the ovals over the gaps
to curves whose twists are lifted by the inverse twists about the first loops, about the second
loops and about the conjugated joining loops. -/
theorem exists_modelDiffeo (hS : Surface.IsOfType S (g + 1) 0 0)
    (e : FatGraph (standardPattern (g + 1)) o) :
    ∃ D : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S,
      (DGGPR.StateSpace.Handlebody.surface g).orientation.Preserves o D ∧
      (∀ (j : Fin (g + 1)) (t : Surface.Mod o (∅ : Set S)),
        Surface.IsDehnTwist o ∅ (D '' rimCircle (g + 1) j) t →
          ∃ f : Surface.diffeoGroup o (∅ : Set S), QuotientGroup.mk f = t ∧
            IsLiftAlong (g + 1) e.toMap (f : S ≃ₜ S) (twistA j)⁻¹) ∧
      (∀ (j : Fin (g + 1)) (t : Surface.Mod o (∅ : Set S)),
        Surface.IsDehnTwist o ∅ (D '' (arcCurve (g + 1) true j.2).range) t →
          ∃ f : Surface.diffeoGroup o (∅ : Set S), QuotientGroup.mk f = t ∧
            IsLiftAlong (g + 1) e.toMap (f : S ≃ₜ S) (twistB j)⁻¹) ∧
      ∀ (j : Fin g) (hj : j.castSucc ≠ j.succ) (t : Surface.Mod o (∅ : Set S)),
        Surface.IsDehnTwist o ∅ (D '' gapOval (g + 1) (j + 1)) t →
          ∃ f : Surface.diffeoGroup o (∅ : Set S), QuotientGroup.mk f = t ∧
            IsLiftAlong (g + 1) e.toMap (f : S ≃ₜ S)
              (gapConjugator j.succ * twistChain hj * (gapConjugator j.succ)⁻¹)⁻¹ := by
  obtain ⟨D, p, hD⟩ := exists_diffeomorph_marking g.succ_pos hS e
  have hDo := preserves_of_marking g.succ_pos hS e hD
  refine ⟨D, ?_, fun j t ht => ?_, fun j t ht => ?_, fun j hj t ht => ?_⟩
  · intro x
    rw [handlebodySurface_orientation]
    exact hDo x
  · exact exists_isLift_of_isDehnTwist g.succ_pos hS e hDo hD (twistA_boundaryWord j)
      (exists_leftTwist_rimCircle j) ht
  · exact exists_isLift_of_isDehnTwist g.succ_pos hS e hDo hD (twistB_boundaryWord j)
      (exists_leftTwist_arcCurve j) ht
  · exact exists_isLift_of_isDehnTwist g.succ_pos hS e hDo hD (twistGap_boundaryWord j hj)
      (exists_leftTwist_gapOval j hj) ht

end DefectTQFT.AGS
