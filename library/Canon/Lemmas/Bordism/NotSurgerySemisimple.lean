/-
A finite homotopy theory which is not semisimple for surgery on circles.
-/
import Canon.Bordism.SurgerySemisimple
import Canon.Lemmas.Bordism.PuncturedSphereDisc
import Canon.Lemmas.Bordism.Unoriented.ForgetMonoidal
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.HomotopyFinite.RetractFinite
import Canon.Lemmas.HomotopyFinite.Theory
import Canon.Lemmas.MilnorJoin.HomotopyGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A theory which is not surgery semisimple

Let `T` be a π-finite space with a loop which extends over no disc, read in Quinn's theory.  The
vector of `D³ × S¹` is not zero at the map `(v, θ) ↦ γ θ` of `S² × S¹`, while every value of
`S² × D²` less a ball vanishes there: the disc over a point of `S²` other than that of the centre
of the ball can be pushed off the ball.

## Main results

* `BordismB.exists_loop_not_extending`: a non-trivial fundamental group has such a loop.
* `BordismB.exists_not_isSurgerySemisimple`: the theory of such a space is not surgery
  semisimple.
* `BordismB.exists_tqft_not_isSurgerySemisimple`: `B(ℤ/2)` gives a theory over `ℂ` which is not.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff Topology
open Set Metric Function Topology HomotopyFinite

noncomputable section

namespace BordismB

/-- A loop whose class is not trivial gives a map of the circle which extends over no disc. -/
theorem exists_loop_not_extending {T : Type} [TopologicalSpace T] {x : T} (p : Path x x)
    (hp : ¬ p.Homotopic (Path.refl x)) :
    ∃ γ : C(Circle, T), ∀ D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, T),
      ∃ θ : Circle, D ⟨Complex.orthonormalBasisOneI.repr (θ : ℂ),
        mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe])⟩ ≠ γ θ := by
  let H : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let c : AddCircle (1 : ℝ) → T := AddCircle.liftIco 1 0 p.extend
  have hc : Continuous c := AddCircle.liftIco_continuous
    (by rw [zero_add, Path.extend_zero, Path.extend_one]) p.continuous_extend.continuousOn
  let γ : C(Circle, T) := ⟨c ∘ H.symm, hc.comp H.symm.continuous⟩
  have hγ : ∀ t : unitInterval, γ (H (((t : ℝ) : AddCircle (1 : ℝ)))) = p t := fun t => by
    show c (H.symm (H _)) = p t
    rw [H.symm_apply_apply]
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [show ((t : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by
        rw [h, AddCircle.coe_period, QuotientAddGroup.mk_zero]]
      show AddCircle.liftIco 1 0 p.extend _ = p t
      rw [AddCircle.liftIco_coe_apply (by simp), Path.extend_zero, show t = 1 from Subtype.ext h,
        p.target]
    · show AddCircle.liftIco 1 0 p.extend _ = p t
      rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by linarith⟩, Path.extend_apply p t.2]
  refine ⟨γ, fun D => by_contra fun hD => ?_⟩
  push Not at hD
  let j : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun θ => ⟨Complex.orthonormalBasisOneI.repr (θ : ℂ), mem_closedBall_zero_iff.2
      (by simp [Circle.norm_coe])⟩,
      (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hH : ∀ t : unitInterval, D (j (H ((t : ℝ) : AddCircle (1 : ℝ)))) = p t := fun t =>
    (hD _).trans (hγ t)
  let q : Path (j (H ((0 : ℝ) : AddCircle (1 : ℝ)))) (j (H ((0 : ℝ) : AddCircle (1 : ℝ)))) :=
    { toFun := fun t => j (H ((t : ℝ) : AddCircle (1 : ℝ)))
      continuous_toFun := j.continuous.comp (H.continuous.comp
        ((AddCircle.continuous_mk' 1).comp continuous_subtype_val))
      source' := rfl
      target' := by
        show j (H (((1 : ℝ)) : AddCircle (1 : ℝ))) = _
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero] }
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h0 : x = D (j (H ((0 : ℝ) : AddCircle (1 : ℝ)))) := p.source.symm.trans (hH 0).symm
  have hq : (q.map D.continuous).cast h0 h0 = p := Path.ext (funext hH)
  apply hp
  rw [← hq]
  have e := (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map D
  have key : ∀ (a b : T) (h : a = b) (r : Path b b), r.Homotopic (Path.refl b) →
      (r.cast h h).Homotopic (Path.refl a) := by
    rintro a b rfl r hr
    exact hr
  exact key _ _ h0 _ (by convert e using 1; exact Path.ext rfl)

variable {T : Type} [TopologicalSpace T]

/-- A map on a punctured `S² × D²` does not restrict to a loop extending over no disc on the
circles of the boundary. -/
theorem outEnd_ne_of_not_extending {γ : C(Circle, T)}
    (hγ : ∀ D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, T),
      ∃ θ : Circle, D ⟨Complex.orthonormalBasisOneI.repr (θ : ℂ),
        mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe])⟩ ≠ γ θ)
    {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    {P : BordismB (ClosedOrientedManifold.sphere 3) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞}
    (h : IsPuncturedSphereDisc P e ι Φ) (F : C(P.carrier, T)) :
    ∃ y, F (P.outEnd y) ≠ γ (e y).2 := by
  obtain ⟨⟨hinj, hsm, -, -⟩, hsrc, hin, hran, -, hout⟩ := h
  by_contra hF
  push Not at hF
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_self zero_le_one
  obtain ⟨p, hp⟩ : ∃ p, p ≠ (Φ 0).1 :=
    ⟨-(Φ 0).1, fun e => by
      refine ne_zero_of_mem_unit_sphere (Φ 0).1 ((smul_eq_zero.1 ?_).resolve_left
        (two_ne_zero (α := ℝ)))
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val e).symm⟩
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    (univ ×ˢ closedBall 0 1) \ {Φ 0}
  have hK : IsCompact (Φ '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono hsrc)
  have hopen : IsOpen (Φ '' ball 0 1) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hsrc)
  have hinv : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ.symm (Φ v) = v := fun v hv =>
    Φ.toPartialEquiv.left_inv (hsrc hv)
  -- push the disc off the ball
  classical
  let R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) := fun z =>
    if z ∈ Φ '' closedBall 0 1 then Φ (‖Φ.symm z‖⁻¹ • Φ.symm z) else z
  have hRin : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      R (Φ v) = Φ (‖v‖⁻¹ • v) := fun v hv => by
    simp only [R, if_pos (mem_image_of_mem Φ hv), hinv v hv]
  have hunit : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv =>
    norm_smul_inv_norm hv
  have hRout : ∀ z, z ∉ Φ '' ball 0 1 → R z = z := fun z hz => by
    by_cases hzK : z ∈ Φ '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hzK
      have h1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (le_of_not_gt fun hlt => hz ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)
      rw [hRin v hv, h1, inv_one, one_smul]
    · simp only [R, if_neg hzK]
  have hR : ∀ z ∈ S, R z ∈ range ι := fun z hz => by
    rw [hran]
    by_cases hzb : z ∈ Φ '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hzb
      have hv0 : v ≠ 0 := fun e => hz.2 (by rw [e]; rfl)
      have hw : ‖v‖⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        mem_closedBall_zero_iff.2 (hunit v hv0).le
      rw [hRin v (ball_subset_closedBall hv)]
      refine ⟨⟨mem_univ _, ball_subset_closedBall (hin (mem_image_of_mem Φ hw)).2⟩, ?_⟩
      rintro ⟨u, hu, hue⟩
      have := mem_ball_zero_iff.1 hu
      rw [Φ.toPartialEquiv.injOn (hsrc (ball_subset_closedBall hu)) (hsrc hw) hue,
        hunit v hv0] at this
      exact lt_irrefl _ this
    · rw [hRout z hzb]
      exact ⟨hz.1, hzb⟩
  have hRc : ContinuousOn R S := by
    have h1 : ContinuousOn R (S ∩ Φ '' closedBall 0 1) := by
      have hs : ContinuousOn Φ.symm (S ∩ Φ '' closedBall 0 1) :=
        Φ.contMDiffOn_invFun.continuousOn.mono (by
          rintro _ ⟨-, v, hv, rfl⟩
          exact Φ.map_source' (hsrc hv))
      have hne : ∀ z ∈ S ∩ Φ '' closedBall 0 1, Φ.symm z ≠ 0 := by
        rintro _ ⟨hz, v, hv, rfl⟩ e
        rw [hinv v hv] at e
        exact hz.2 (by rw [e]; rfl)
      refine ContinuousOn.congr (Φ.contMDiffOn_toFun.continuousOn.comp
        ((hs.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz)).smul hs)
        fun z hz => hsrc (mem_closedBall_zero_iff.2 (hunit _ (hne z hz)).le)) ?_
      rintro _ ⟨-, v, hv, rfl⟩
      rw [hRin v hv]
      simp only [Function.comp_apply, Pi.smul_apply', Pi.inv_apply, hinv v hv]
    have h2 : ContinuousOn R (S ∩ (Φ '' ball 0 1)ᶜ) :=
      continuousOn_id.congr fun z hz => hRout z hz.2
    intro z hz
    have hS : S ⊆ (S ∩ Φ '' closedBall 0 1) ∪ (S ∩ (Φ '' ball 0 1)ᶜ) := fun w hw => by
      by_cases hwb : w ∈ Φ '' ball 0 1
      · exact Or.inl ⟨hw, image_mono ball_subset_closedBall hwb⟩
      · exact Or.inr ⟨hw, hwb⟩
    refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hS
    · by_cases hzK : z ∈ Φ '' closedBall 0 1
      · exact h1 z ⟨hz, hzK⟩
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          hzK (hK.isClosed.closure_subset (closure_mono inter_subset_right hc))
    · by_cases hzb : z ∈ Φ '' ball 0 1
      · exact continuousWithinAt_of_notMem_closure fun hc => hopen.isClosed_compl.closure_subset
          (closure_mono inter_subset_right hc) hzb
      · exact h2 z ⟨hz, hzb⟩
  have hιc : IsClosedEmbedding ι := hsm.continuous.isClosedEmbedding hinj
  let d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    fun w => (p, (w : EuclideanSpace ℝ (Fin 2)))
  have hd : ∀ w, d w ∈ S := fun w => ⟨⟨mem_univ _, w.2⟩, fun e => hp (congrArg Prod.fst e)⟩
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → range ι := fun w =>
    ⟨R (d w), hR _ (hd w)⟩
  have hg : Continuous g := Continuous.subtype_mk
    (hRc.comp_continuous (continuous_const.prodMk continuous_subtype_val) hd) _
  let E := hιc.isEmbedding.toHomeomorph
  obtain ⟨θ, hθ⟩ := hγ ⟨fun w => F (E.symm (g w)), F.continuous.comp (E.symm.continuous.comp hg)⟩
  apply hθ
  show F (E.symm (g _)) = γ θ
  have hy := hout (e.symm (p, θ))
  rw [e.apply_symm_apply] at hy
  have hz : ((p, Complex.orthonormalBasisOneI.repr (θ : ℂ)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∉
      Φ '' ball 0 1 := fun hmem => by
    have := mem_ball_zero_iff.1 (hin (image_mono ball_subset_closedBall hmem)).2
    simp [Circle.norm_coe] at this
  have : E.symm (g ⟨Complex.orthonormalBasisOneI.repr (θ : ℂ),
      mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe])⟩) = P.outEnd (e.symm (p, θ)) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext ((hRout _ hz).trans hy.symm)
  rw [this, hF, e.apply_symm_apply]

/-- Quinn's theory of a π-finite space with a loop extending over no disc is not surgery
semisimple. -/
theorem exists_not_isSurgerySemisimple (hT : HasFiniteTotalHomotopy T) (γ : C(Circle, T))
    (hγ : ∀ D : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, T),
      ∃ θ : Circle, D ⟨Complex.orthonormalBasisOneI.repr (θ : ℂ),
        mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe])⟩ ≠ γ θ) :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ¬ Z.IsSurgerySemisimple := by
  have hM : MappingFinite T 3 :=
    ⟨fun M => by
      obtain ⟨N, K, hK, i, r, hr⟩ := exists_retract_gridComplex_euclidean M.carrier 3
      exact hasFiniteTotalHomotopy_of_retract hK i r hr hT,
    fun M N W => by
      obtain ⟨l, K, hK, i, r, hr⟩ := exists_retract_gridComplex_halfSpace W.carrier (3 + 1)
      exact hasFiniteTotalHomotopy_of_retract hK i r hr hT⟩
  let _ := theoryBraided (m := 3) ℂ hM
  let Z : TQFT 3 (ModuleCat.{0} ℂ) :=
    TQFT.ofBraided (forgetFunctor 3 ⋙ theoryFunctor ℂ hM) inferInstance
  have hε : (ε Z.toFunctor).hom (1 : ℂ) = unitMap T ℂ 3 1 := by
    show ((ε (theoryFunctor (m := 3) ℂ hM)) ≫ (theoryFunctor ℂ hM).map
      (𝟙 (𝟙_ (Unoriented.BordismB.ClosedManifold 3)))).hom (1 : ℂ) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  refine ⟨Z, fun h => ?_⟩
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨B, P, ι', Φ, hP⟩ := exists_puncturedSphereDisc
  obtain ⟨f, hf⟩ := LinearMap.mem_range.1 (h SphereCircle.manifold SphereCircle.prod W ι P ι' Φ
    SphereCircle.preserves_prod ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ hP)
  let y : C(SphereCircle.manifold.forget.carrier, T) :=
    γ.comp ⟨fun q => (SphereCircle.prod q).2, continuous_snd.comp SphereCircle.prod.continuous⟩
  have hval := congrFun hf (ZerothHomotopy.mk y)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hε] at hval
  change theoryMap hM P.forget f (ZerothHomotopy.mk y) =
    theoryMap hM W.forget (unitMap T ℂ 3 1) (ZerothHomotopy.mk y) at hval
  replace hval := ((theoryMap_apply_mk hM P.forget f y).symm.trans hval).trans
    (theoryMap_apply_mk hM W.forget _ y)
  have hP0 : IsEmpty (Fibre (ContinuousMap.compRightContinuousMap T
      (Unoriented.BordismB.outEnd P.forget)) y) := ⟨fun ⟨F, hF⟩ => by
    obtain ⟨z, hz⟩ := outEnd_ne_of_not_extending hγ hP F
    exact hz (DFunLike.congr_fun hF z)⟩
  have : IsEmpty (ZerothHomotopy (Fibre (ContinuousMap.compRightContinuousMap T
      (Unoriented.BordismB.outEnd P.forget)) y)) := ⟨fun C => hP0.false C.out⟩
  rw [weightSum, finsum_of_isEmpty] at hval
  let F₀ : Fibre (ContinuousMap.compRightContinuousMap T
      (Unoriented.BordismB.outEnd W.forget)) y :=
    ⟨γ.comp ⟨fun w => (ι w).2, continuous_snd.comp h₂.continuous⟩,
      ContinuousMap.ext fun q => congrArg γ (congrArg Prod.snd (h₆ q))⟩
  have hfin := hasFiniteTotalHomotopy_fibre (isSerreFibration_restrict_outEnd
    T W.forget) (hM.bordism _ _ W.forget) (hM.closed _) y
  obtain ⟨n, hn⟩ := hfin
  have := hn.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy (Fibre (ContinuousMap.compRightContinuousMap T
    (Unoriented.BordismB.outEnd W.forget)) y))
  rw [weightSum_eq_sum] at hval
  have hpos : (0 : ℚ) < ∑ C : ZerothHomotopy (Fibre (ContinuousMap.compRightContinuousMap T
      (Unoriented.BordismB.outEnd W.forget)) y), homotopyWeight _ C.out :=
    Finset.sum_pos (fun C _ => homotopyWeight_pos ⟨n, hn⟩ _)
      ⟨ZerothHomotopy.mk F₀, Finset.mem_univ _⟩
  replace hval : (0 : ℂ) = ∑ C : ZerothHomotopy (Fibre (ContinuousMap.compRightContinuousMap T
      (Unoriented.BordismB.outEnd W.forget)) y), (homotopyWeight _ C.out : ℂ) * 1 := hval
  simp only [mul_one, ← Rat.cast_sum] at hval
  exact hpos.ne' (Rat.cast_eq_zero.1 hval.symm)

/-- The finite homotopy theory of `B(ℤ/2)` is not surgery semisimple: a theory failing the
property exists. -/
theorem exists_tqft_not_isSurgerySemisimple :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ¬ Z.IsSurgerySemisimple := by
  let G := Multiplicative (ZMod 2)
  obtain ⟨b⟩ : Nonempty (MilnorJoin.Base G) := PathConnectedSpace.nonempty
  obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_fundamentalGroup_base G b
  obtain ⟨c, hc⟩ : ∃ c : FundamentalGroup (MilnorJoin.Base G) b, c ≠ 1 :=
    ⟨φ.symm (Multiplicative.ofAdd 1), fun h => by
      have := congrArg φ h
      rw [φ.apply_symm_apply, φ.map_one] at this
      exact absurd this (by decide)⟩
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath c)
  obtain ⟨γ, hγ⟩ := exists_loop_not_extending p fun h => hc (by
    show c = FundamentalGroup.fromPath ⟦Path.refl b⟧
    rw [← (Quotient.sound h : (⟦p⟧ : Path.Homotopic.Quotient b b) = ⟦Path.refl b⟧), hp])
  have hone : IsFiniteGroupoid 1 (MilnorJoin.Base G) := by
    refine ⟨fun k x hk => ?_, inferInstance, fun k x hk => ?_⟩
    · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
      exact MilnorJoin.subsingleton_homotopyGroup_base G (Fin k) x
    · rcases Nat.lt_or_ge 1 k with h1 | h1
      · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h1
        have := MilnorJoin.subsingleton_homotopyGroup_base G (Fin k) x
        exact Finite.of_subsingleton
      · obtain rfl : k = 1 := le_antisymm h1 hk
        obtain ⟨ψ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G x
        exact Finite.of_equiv _ ψ.symm.toEquiv
  exact exists_not_isSurgerySemisimple ⟨1, hone⟩ γ hγ

end BordismB
