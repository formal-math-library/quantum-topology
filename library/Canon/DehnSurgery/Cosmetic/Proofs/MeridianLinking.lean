/-
The meridian class of a surgery on a knot of the 3-sphere and its linking values.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.LinkingFormHomeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Manifold.LinkingForm
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold3.SurgeryMap
import Canon.Other.Proofs.Lemmas.Knot.TorusClass

/-!
# The meridian class of a surgery and the linking form

Let `g` be the map of a surgery `p / q`, `p ≠ 0`, along a zero-framed tube of a knot of the
3-sphere, and `μ` the class of the image of the meridian.  Then `μ` generates the first homology,
has order `|p|`, and with `s p - q r = 1` the linking value of `r μ` and `b μ` is `b / p`: the
linking form is `-q / p` on the meridian.  So an orientation-preserving homeomorphism of two such
surgeries `p / q` and `p / q'` carries `μ` to `k μ'` with `k² q' ≡ q` modulo `p`.

## Main results

* `FarFloer.Cosmetic.exists_isLinkingValue_meridian`: generation, order and linking values.
* `FarFloer.Cosmetic.dvd_sq_mul_sub_of_map_meridian`: the multiplier of a homeomorphism.
* `FarFloer.Cosmetic.dvd_two_of_character_meridian`: for opposite slopes no character of order
  `|p|` is carried to itself or its negative, unless `p` divides two.
-/

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology Canon
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.Canon

namespace FarFloer.Cosmetic

section Torus

/-- A loop class does not change when the base point is rewritten. -/
theorem loopClass_mapOfEq_id {X : Type} [TopologicalSpace X] {x y : X}
    (h : (ContinuousMap.id X) x = y) (a : FundamentalGroup X x) :
    (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) y
        (Additive.ofMul (FundamentalGroup.mapOfEq (ContinuousMap.id X) h a)) :
      AlgebraicTopology.singularHomology ℤ 1 X) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x (Additive.ofMul a) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply]
  induction a using Quotient.inductionOn with | _ q => rfl

/-- The class of a straight curve on the torus is linear in its two degrees. -/
theorem curveLoopClass_torusCurve_eq (a b : ℤ) :
    curveLoopClass (torusCurve a b) =
      a • curveLoopClass (torusCurve 1 0) + b • curveLoopClass (torusCurve 0 1) := by
  have key : ∀ a b : ℤ, curveLoopClass (torusCurve a b) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (1 : Torus)
        (Additive.ofMul (torusBaseClass a b)) := fun a b => by
    have h : (ContinuousMap.id Torus) (1 : Torus) = torusCurve a b 1 := by
      simp [torusCurve, Prod.ext_iff]
    rw [curveLoopClass,
      ← mapOfEq_torusBaseClass (ContinuousMap.id Torus) (torusCurve a b) a b (fun z => rfl) h]
    exact loopClass_mapOfEq_id h _
  let f : ℤ × ℤ →+ AlgebraicTopology.singularHomology ℤ 1 Torus :=
    AddMonoidHom.mk' (fun v => curveLoopClass (torusCurve v.1 v.2)) fun v w => by
      show curveLoopClass (torusCurve (v.1 + w.1) (v.2 + w.2)) = _
      rw [key, key, key, ← torusBaseClass_mul]
      exact map_add _ _ _
  have h : ((a, b) : ℤ × ℤ) = a • (1, 0) + b • (0, 1) := by simp
  show f (a, b) = a • f (1, 0) + b • f (0, 1)
  rw [h, map_add, map_zsmul, map_zsmul]

/-- An integral power of a point of the circle at an angle. -/
theorem circleExp_zpow (m : ℤ) (x : ℝ) : Circle.exp x ^ m = Circle.exp (m * x) :=
  Circle.ext (by
    rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
    push_cast
    ring_nf)

end Torus

section Map

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of a continuous map on first homology, as a homomorphism of groups. -/
def homologyMap (f : C(X, Y)) :
    AlgebraicTopology.singularHomology ℤ 1 X →+ AlgebraicTopology.singularHomology ℤ 1 Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom.toAddMonoidHom

/-- It carries the class of a closed curve to that of its image. -/
theorem homologyMap_curveLoopClass (f : C(X, Y)) (c : C(Circle, X)) :
    homologyMap f (curveLoopClass c) = curveLoopClass (f.comp c) :=
  map_curveLoopClass f c

/-- Closed curves in homotopic maps of one curve have one class. -/
theorem curveLoopClass_comp_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (c : C(Circle, X)) :
    curveLoopClass (f.comp c) = curveLoopClass (g.comp c) := by
  rw [← homologyMap_curveLoopClass, ← homologyMap_curveLoopClass, homologyMap, homologyMap,
    singularHomologyFunctor_map_eq_of_homotopic _ 1 (f := TopCat.ofHom f)
      (g := TopCat.ofHom g) h]

end Map

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The meridian class of a surgery.**  The image `c` of the meridian under the map of a
surgery `p / q`, `p ≠ 0`, along a zero-framed tube has a class of order `|p|` which generates the
first homology, and there is `r` with `-q r ≡ 1` modulo `p` such that `b / p` is a linking value
of `r` times and `b` times this class, for every integer `b`. -/
theorem exists_isLinkingValue_meridian (hT : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    {N : BordismB.ClosedOrientedManifold 3}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation g)
    (c : C(Circle, N.carrier)) (hc : ∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ)))) :
    (∀ z : AlgebraicTopology.singularHomology ℤ 1 N.carrier, ∃ n : ℤ, n • curveLoopClass c = z) ∧
      (∀ n : ℤ, n • curveLoopClass c = 0 ↔ p ∣ n) ∧
      ∃ r : ℤ, p ∣ 1 + q * r ∧ ∀ b : ℤ,
        Manifold.IsLinkingValue N.orientation (r • curveLoopClass c) (b • curveLoopClass c)
          ((b / p : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨_, hTo, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, hnot⟩ := id hg
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) N.orientation :=
    ⟨inferInstance, hTo, _, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩
  have : PathConnectedSpace N.carrier := hs.pathConnectedSpace
  have : ConnectedSpace N.carrier := inferInstance
  -- the tube of the new core
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hT'o : T'.PreservesOrientation N.orientation := fun i => by
    rw [show T' i = h i from funext (hT' i)]
    exact hho i
  have hτ := T'.isOrientedTube_circleTube hT'o 0
  have hσ := T.isOrientedTube_circleTube hTo 0
  have hcompl : (range (K 0))ᶜ = (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Set.ext fun x => by simp [Knot.Link.mem_complement, Fin.forall_fin_one]
  have : PathConnectedSpace ↥(range (K 0))ᶜ := by
    rw [hcompl]
    exact K.pathConnectedSpace_complement_knot
  -- the map of the complements
  let ι : C(↥(range (K 0))ᶜ, ↥(range (K' 0))ᶜ) :=
    ⟨fun y => ⟨g y.1, fun ⟨t, ht⟩ => hnot 0 t ⟨⟨y.1, (Set.ext_iff.1 hcompl y.1).1 y.2⟩, by
        rw [← hT', T'.core]; exact ht.symm⟩⟩,
      ((he.continuous.comp (continuous_subtype_val.subtype_mk fun y =>
        (Set.ext_iff.1 hcompl y.1).1 y.2))).subtype_mk _⟩
  let F : C(Torus, ↥(range (K 0))ᶜ) :=
    ⟨fun v => ⟨T.circleTube 0 (v.1, (v.2 : ℂ)), hσ.notMem (Circle.coe_ne_zero v.2)⟩,
      (hσ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let i : C(↥(range (K' 0))ᶜ, N.carrier) :=
    (ContinuousMap.id N.carrier).restrict (range (K' 0))ᶜ
  let I := homologyMap i
  -- the parallel is null-homologous
  obtain ⟨hσ', hnull⟩ := T.isSeifertFramedTube_circleTube hTo hT 0
  have hF : curveLoopClass (F.comp (torusCurve 0 1)) = 0 := by
    have e : F.comp (torusCurve 0 1) = hσ'.longitude := ContinuousMap.ext fun z => Subtype.ext (by
      simp [F, torusCurve, IsOrientedTube.longitude])
    rw [e, curveLoopClass, ← abelianizedHomologyEquiv_abelianizedClass]
    rw [show abelianizedClass (curveClass hσ'.longitude) = 0 from hnull]
    exact map_zero _
  set μ := curveLoopClass ((ι.comp F).comp (torusCurve 1 0)) with hμ
  have hlin : ∀ a b : ℤ, curveLoopClass ((ι.comp F).comp (torusCurve a b)) = a • μ := fun a b => by
    have h0 : curveLoopClass ((ι.comp F).comp (torusCurve 0 1)) = 0 := by
      rw [ContinuousMap.comp_assoc, ← homologyMap_curveLoopClass, hF, map_zero]
    rw [hμ, ← homologyMap_curveLoopClass (ι.comp F) (torusCurve a b), curveLoopClass_torusCurve_eq,
      map_add, map_zsmul, map_zsmul, homologyMap_curveLoopClass, homologyMap_curveLoopClass, h0,
      zsmul_zero, add_zero]
  have hIμ : I μ = curveLoopClass c := by
    rw [hμ]
    refine (homologyMap_curveLoopClass i _).trans
      (congrArg curveLoopClass (ContinuousMap.ext fun w => ?_))
    simp [i, ι, F, torusCurve, hc]
  -- the curves of the new tube
  have hpoint : ∀ t θ : ℝ, g (T.circleTube 0 (Circle.exp (q * θ + s 0 * t),
      (Circle.exp (p * θ + r 0 * t) : ℂ))) = T'.circleTube 0 (Circle.exp t, (Circle.exp θ : ℂ)) :=
    fun t θ => by
      rw [T.circleTube_exp, T'.circleTube_exp, hT', Circle.coe_exp, Circle.coe_exp]
      have := hglue 0 ⟨_, T.mem_complement 0 (q * θ + s 0 * t)
        (Complex.exp_ne_zero (((p * θ + r 0 * t : ℝ) : ℂ) * Complex.I))⟩ t 0 θ (by simp)
      simpa using this
  have hmer : curveLoopClass hτ.meridian = p • μ := by
    refine Eq.trans (congrArg curveLoopClass (ContinuousMap.ext fun w => Subtype.ext ?_)) (hlin p q)
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
    simp only [IsOrientedTube.meridian, ContinuousMap.comp_apply, ι, F, torusCurve,
      ContinuousMap.coe_mk, circleExp_zpow]
    rw [← Circle.exp_zero, ← hpoint 0 θ]
    simp
  -- the core
  have hcore : curveLoopClass hτ.core = r 0 • curveLoopClass c := by
    have hlong : curveLoopClass hτ.longitude = r 0 • μ := by
      refine Eq.trans (congrArg curveLoopClass (ContinuousMap.ext fun w => Subtype.ext ?_))
        (hlin (r 0) (s 0))
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
      simp only [IsOrientedTube.longitude, ContinuousMap.comp_apply, ι, F, torusCurve,
        ContinuousMap.coe_mk, circleExp_zpow]
      rw [← Circle.coe_one, ← Circle.exp_zero, ← hpoint t 0]
      simp
    let τc : C(Circle × ℂ, N.carrier) := ⟨T'.circleTube 0, hτ.isOpenEmbedding.continuous⟩
    have hfg : (ContinuousMap.mk (fun z : Circle => (z, (0 : ℂ))) (by fun_prop)).Homotopic
        (ContinuousMap.mk (fun z : Circle => (z, (1 : ℂ))) (by fun_prop)) :=
      ⟨{ toFun := fun v => (v.2, ((v.1 : ℝ) : ℂ))
         continuous_toFun := by fun_prop
         map_zero_left := fun z => by simp
         map_one_left := fun z => by simp }⟩
    have e0 : hτ.core = (τc.comp ⟨fun z : Circle => (z, (0 : ℂ)), by fun_prop⟩).comp
        (ContinuousMap.id Circle) := rfl
    have e1 : i.comp hτ.longitude = (τc.comp ⟨fun z : Circle => (z, (1 : ℂ)), by fun_prop⟩).comp
        (ContinuousMap.id Circle) := rfl
    rw [e0, curveLoopClass_comp_of_homotopic ((ContinuousMap.Homotopic.refl τc).comp hfg), ← e1,
      ← homologyMap_curveLoopClass, hlong, map_zsmul]
    exact congrArg (r 0 • ·) hIμ
  have horder : Manifold3.firstHomologyOrder N.carrier = p.natAbs := by
    rw [hs.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one,
      Manifold3.surgeryRelationMatrix_apply, if_pos rfl, Knot.Link.linkingMatrix_apply_self,
      T.isZeroFramed_iff_corePair.1 hT 0, mul_zero, add_zero]
  have : Finite (AlgebraicTopology.singularHomology ℤ 1 N.carrier) :=
    Nat.finite_of_card_ne_zero (by
      have := Int.natAbs_ne_zero.2 hp
      exact horder.trans_ne this)
  -- the linking values
  have hval : ∀ b : ℤ, Manifold.IsLinkingValue N.orientation (r 0 • curveLoopClass c)
      (b • curveLoopClass c) ((b / p : ℚ) : AddCircle (1 : ℚ)) := fun b => by
    have e : curveLoopClass (i.comp ((ι.comp F).comp (torusCurve b 0))) = b • curveLoopClass c := by
      rw [← homologyMap_curveLoopClass, hlin, map_zsmul]
      exact congrArg (b • ·) hIμ
    rw [← hcore, ← e]
    refine isLinkingValue_of_linked N hτ (isOfFinAddOrder_of_finite _) _
      (isOfFinAddOrder_of_finite _) hp ?_
    rw [hlin, hmer, smul_smul, smul_smul, mul_comm]
  have hdvd : ∀ n : ℤ, n • curveLoopClass c = 0 → p ∣ n := fun n hn => by
    have h1 := hval n
    rw [hn] at h1
    have h2 := hval 0
    rw [zero_smul] at h2
    have := h1.unique h2
    simp only [Int.cast_zero, zero_div, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at this
    obtain ⟨m, hm⟩ := this
    rw [zsmul_eq_mul, mul_one, eq_div_iff (Int.cast_ne_zero.2 hp)] at hm
    exact ⟨m, by exact_mod_cast (by rw [← hm]; ring : (n : ℚ) = p * m)⟩
  have hkill : p • curveLoopClass c = 0 := by
    have : I (p • μ) = 0 := by
      rw [← hmer, homologyMap_curveLoopClass]
      let τc : C(ℂ, N.carrier) := ⟨fun w => T'.circleTube 0 (1, w),
        hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩
      let u : C(Circle, ℂ) := ⟨fun w => (w : ℂ), by fun_prop⟩
      have e : i.comp hτ.meridian = (τc.comp u).comp (ContinuousMap.id Circle) := rfl
      have hh : u.Homotopic (ContinuousMap.const Circle (0 : ℂ)) :=
        ⟨{ toFun := fun v => (1 - ((v.1 : ℝ) : ℂ)) * (v.2 : ℂ)
           continuous_toFun := by fun_prop
           map_zero_left := fun z => by simp; rfl
           map_one_left := fun z => by simp }⟩
      rw [e, curveLoopClass_comp_of_homotopic ((ContinuousMap.Homotopic.refl τc).comp hh),
        show (τc.comp (ContinuousMap.const Circle 0)).comp (ContinuousMap.id Circle) =
          ContinuousMap.const Circle (τc 0) from rfl, curveLoopClass,
        show curveClass (ContinuousMap.const Circle (τc 0)) = 1 from
          congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)]
      exact map_zero _
    rw [map_zsmul, hIμ] at this
    exact this
  refine ⟨fun z => ?_, fun n => ⟨hdvd n, fun ⟨m, hm⟩ => by
    rw [hm, mul_comm, mul_smul, hkill, zsmul_zero]⟩, r 0, ⟨s 0, by linear_combination -(hdet 0)⟩,
    hval⟩
  have hcard : Nat.card (AddSubgroup.zmultiples (curveLoopClass c)) = p.natAbs := by
    rw [Nat.card_zmultiples]
    refine Nat.dvd_antisymm (Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 hkill)) ?_
    exact Int.natAbs_dvd_natAbs.2 (hdvd _ (addOrderOf_dvd_iff_zsmul_eq_zero.1 dvd_rfl))
  have htop := AddSubgroup.eq_top_of_card_eq _ (hcard.trans horder.symm)
  exact AddSubgroup.mem_zmultiples_iff.1 (htop ▸ AddSubgroup.mem_top z)

/-- **The multiplier of a homeomorphism of two surgeries.**  An orientation-preserving
homeomorphism between the surgeries `p / q` and `p / q'` along a zero-framed tube which carries
the class of the meridian to `k` times that of the other has `k² q' ≡ q` modulo `p`. -/
theorem dvd_sq_mul_sub_of_map_meridian (hT : T.IsZeroFramed) {p q q' : ℤ} (hp : p ≠ 0)
    {N N' : BordismB.ClosedOrientedManifold 3}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation g)
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N'.carrier}
    (hg' : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q')
      N'.orientation g')
    (c : C(Circle, N.carrier)) (hc : ∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ))))
    (c' : C(Circle, N'.carrier)) (hc' : ∀ w : Circle, c' w = g' (T.circleTube 0 (1, (w : ℂ))))
    (e : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.carrier) (he : N.orientation.Preserves N'.orientation e)
    {k : ℤ}
    (hk : homologyMap ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ (curveLoopClass c) =
        k • curveLoopClass c') :
    p ∣ k ^ 2 * q' - q := by
  obtain ⟨hgen, hord, r, ⟨m, hm⟩, hval⟩ := exists_isLinkingValue_meridian hT hp hg c hc
  obtain ⟨-, hord', r', ⟨m', hm'⟩, hval'⟩ := exists_isLinkingValue_meridian hT hp hg' c' hc'
  have : ConnectedSpace N'.carrier := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨_, hTo, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := id hg'
    have : PathConnectedSpace N'.carrier := (show Manifold3.IsOrientedDehnSurgery
      (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q') N'.orientation from
      ⟨inferInstance, hTo, _, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩).pathConnectedSpace
    infer_instance
  let e' : C(N'.carrier, N.carrier) := ⟨e.symm.toHomeomorph, e.symm.toHomeomorph.continuous⟩
  set f := homologyMap (⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ : C(N.carrier, N'.carrier))
  obtain ⟨n, hn⟩ := hgen (homologyMap e' (curveLoopClass c'))
  have hinv : f (homologyMap e' (curveLoopClass c')) = curveLoopClass c' := by
    rw [homologyMap_curveLoopClass, homologyMap_curveLoopClass]
    exact congrArg curveLoopClass (ContinuousMap.ext fun w => e.apply_symm_apply _)
  rw [← hn, map_zsmul, hk, smul_smul] at hinv
  -- `n k ≡ 1` modulo `p`
  obtain ⟨a, ha⟩ := (hord' (n * k - 1)).1 (by rw [sub_zsmul, hinv, one_zsmul, add_neg_cancel])
  have h1 := (hval (n * r')).map_homeomorph e.toHomeomorph
    (x0 := c 1)
    ((e.mdifferentiable (by simp)) _) (he _)
  change Manifold.IsLinkingValue _ (f _) (f _) _ at h1
  rw [map_zsmul, map_zsmul, hk, smul_smul, smul_smul] at h1
  have e2 : (n * r' * k) • curveLoopClass c' = r' • curveLoopClass c' := by
    have h0 := (hord' (n * r' * k - r')).2 ⟨a * r', by linear_combination r' * ha⟩
    rwa [sub_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rw [e2] at h1
  have h2 := ((Manifold.isLinkingValue_iff_swap _ _ _ _).1 (hval' (r * k))).unique h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨l, hl⟩ := h2
  rw [zsmul_eq_mul, mul_one, ← sub_div, eq_div_iff (Int.cast_ne_zero.2 hp)] at hl
  have hl' : l * p = r * k - n * r' := by exact_mod_cast hl
  -- `r k ≡ n r'` and `q r ≡ q' r' ≡ -1`
  have hz : ((k : ZMod p.natAbs)) ^ 2 * q' - q = 0 := by
    have hp0 : (p : ZMod p.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
    have ha' := congrArg (Int.cast : ℤ → ZMod p.natAbs) ha
    have hl'' := congrArg (Int.cast : ℤ → ZMod p.natAbs) hl'
    have hm₁ := congrArg (Int.cast : ℤ → ZMod p.natAbs) hm
    have hm₂ := congrArg (Int.cast : ℤ → ZMod p.natAbs) hm'
    push_cast [hp0, zero_mul, mul_zero] at ha' hl'' hm₁ hm₂
    linear_combination ((k : ZMod p.natAbs) ^ 2 * q') * hm₁ - (q : ZMod p.natAbs) * hm₂ +
      ((q : ZMod p.natAbs) * k * q') * hl'' - ((q : ZMod p.natAbs) * q' * r') * ha'
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hz

/-- **Opposite slopes move every faithful character of the meridian.**  If an
orientation-preserving homeomorphism of the surgeries `p / q` and `-p / q` has a character of
the second take, on the image of the first meridian, plus or minus its value on the second, and
that value has order `|p|`, then `p` divides two. -/
theorem dvd_two_of_character_meridian (hT : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    {N N' : BordismB.ClosedOrientedManifold 3}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation g)
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N'.carrier}
    (hg' : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => -q)
      N'.orientation g')
    (c : C(Circle, N.carrier)) (hc : ∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ))))
    (c' : C(Circle, N'.carrier)) (hc' : ∀ w : Circle, c' w = g' (T.circleTube 0 (1, (w : ℂ))))
    (e : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.carrier) (he : N.orientation.Preserves N'.orientation e)
    {A : Type*} [AddCommGroup A] (φ : AlgebraicTopology.singularHomology ℤ 1 N'.carrier →+ A)
    (hord : ∀ n : ℤ, n • φ (curveLoopClass c') = 0 → p ∣ n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hφ : φ (homologyMap ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ (curveLoopClass c)) =
      ε • φ (curveLoopClass c')) : p ∣ 2 := by
  obtain ⟨hgen', -, -⟩ := exists_isLinkingValue_meridian hT hp hg' c' hc'
  obtain ⟨k, hk⟩ := hgen' (homologyMap ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩
    (curveLoopClass c))
  obtain ⟨a, ha⟩ := dvd_sq_mul_sub_of_map_meridian hT hp hg hg' c hc c' hc' e he hk.symm
  obtain ⟨b, hb⟩ := hord (k - ε) (by
    rw [sub_zsmul, ← map_zsmul, hk, hφ, add_neg_cancel])
  have hcop : IsCoprime p q := by
    obtain ⟨-, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hg
    exact ⟨s 0, -r 0, by linear_combination hdet 0⟩
  refine hcop.dvd_of_dvd_mul_right ⟨-a - b * q * (k + ε), ?_⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> rfl
  linear_combination -ha - q * (k + ε) * hb - q * hε2

end FarFloer.Cosmetic

end
