/-
First cohomology classes of the manifold obtained by surgery on a framed link of the 3-sphere.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# First cohomology classes of a surgery

Let `M` be obtained from the 3-sphere by surgery on a link framed by the parallels of a tube
`T`, through a surgery map `φ`, and let `B` be the linking matrix.  A class of `H¹(M; G)` is given
by its values `β i` on the meridians, and these satisfy exactly the relations
`∑ i, B j i • β i = 0`:

* `Manifold3.IsSurgeryMap.sum_linkingMatrix_zsmul_eq_zero`: the values satisfy the relations;
* `Manifold3.IsSurgeryMap.exists_class_of_sum_linkingMatrix_eq_zero`: values that satisfy them
  are those of a class.
-/

universe u v

open scoped Manifold ContDiff
open Metric AlgebraicTopology FundamentalGroup

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The meridian `z ↦ T i (0, z)` of the `i`-th component, as a curve in the complement of the
link. -/
theorem exists_meridianCurve (T : Knot.Tube L) (i : Fin n) :
    ∃ ℓ : C(Circle, L.complement),
      (∀ z : Circle, (ℓ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, (z : ℂ))) ∧
      ∀ t : unitInterval, ℓ (Circle.exp (2 * Real.pi * t)) = T.torusLoop i 1 0 t := by
  refine ⟨⟨fun z => ⟨T i (0, (z : ℂ)), T.mem_complement i 0 z.coe_ne_zero⟩,
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)) _⟩, fun _ => rfl, fun t => ?_⟩
  apply Subtype.ext
  rw [T.coe_torusLoop]
  show T i (0, _) = _
  simp [Circle.coe_exp]

/-- **The group of a link through windings.**  For a tube that preserves orientation, base
paths `P` and values `β` in a commutative group, there is a homomorphism of the group of the link
which sends the meridian of `i` to `β i` and the parallel of `j` to `∑ i, B j i • β i`, for the
linking matrix `B` of the link framed by the tube. -/
theorem exists_monoidHom_linkingMatrix (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {G : Type v} [AddCommGroup G]
    {y₀ : L.complement} (P : ∀ i, Path (T.basePoint i) y₀) (β : Fin n → G) :
    ∃ ξ : FundamentalGroup L.complement y₀ →* Multiplicative G,
      (∀ i, ξ (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))) =
          Multiplicative.ofAdd (β i)) ∧
      ∀ j, ξ (fundamentalGroupMulEquivOfPath (P j)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop j 0 1)))) =
          Multiplicative.ofAdd (∑ i, L.linkingMatrix
            (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • β i) := by
  classical
  choose χ hχb hχne hχk hχnull hχl using fun b => T.exists_monoidHom_torusLoop_sphere P b
  let ξ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    ∏ b, (AddMonoidHom.toMultiplicative (zmultiplesHom G (β b))).comp (χ b)
  have happ : ∀ g, ξ g = Multiplicative.ofAdd (∑ b, Multiplicative.toAdd (χ b g) • β b) := by
    intro g
    rw [MonoidHom.finsetProd_apply, ofAdd_sum]
    rfl
  refine ⟨ξ, fun i => ?_, fun j => ?_⟩
  · rw [happ, Finset.sum_eq_single i]
    · rw [hχb]
      simp
    · intro b _ hb
      rw [hχne b i hb.symm]
      simp
    · simp
  · rw [happ]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    by_cases hbj : b = j
    · subst hbj
      rw [hχk b _ ((T.hasFraming_iff_corePair hT b _).2 rfl)]
      simp [Knot.Link.linkingMatrix]
    · rw [hχl b hT j hbj]
      exact ((L.linkingMatrix_isSymm fun i => (T.corePair i).sphereLinkingNumber 0 1).apply j b
        |>.symm.trans (by simp [Knot.Link.linkingMatrix, hbj])).symm

end Knot.Tube

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The value of a first cohomology class on a free loop is the value of its homomorphism on any
element of the fundamental group that represents the loop. -/
theorem evalLoop_circleLoop_eq_of_representsLoop {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] {G : Type v} [AddCommGroup G] {x₀ : X}
    (c : singularCohomologyB ℤ X G 1) {γ : C(Circle, X)} {g : FundamentalGroup X x₀}
    (h : RepresentsLoop g γ) :
    singularCohomologyB.evalLoop ℤ G (circleLoop γ) c =
      singularCohomologyOneEquivHom ℤ X G x₀ c (Additive.ofMul g) := by
  let p : Path (γ 1) x₀ := PathConnectedSpace.somePath _ _
  rw [singularCohomologyB.evalLoop_eq_equivHom x₀ c _ p]
  exact congrArg Multiplicative.toAdd (RepresentsLoop.map_eq
    (AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ X G x₀ c))
    ((representsLoop_mulEquivOfPath_iff p).2 (representsLoop_fromPath _ _ fun _ => rfl)) h)

/-- **The relations between the values on the meridians.**  If the class `c` takes the value
`β i` on the meridian of the `i`-th component, then `∑ i, B j i • β i = 0` for every component
`j`: the parallels bound discs in the new solid tori. -/
theorem IsSurgeryMap.sum_linkingMatrix_zsmul_eq_zero
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) {G : Type v} [AddCommGroup G]
    (c : singularCohomologyB ℤ M G 1) (β : Fin n → G)
    (hβ : ∀ (i : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (T i (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ G (circleLoop μ) c = β i) (j : Fin n) :
    ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • β i = 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := hφ.1
  have hM : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, hT, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hφ
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  let P : ∀ i, Path (T.basePoint i) (T.basePoint j) := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P β
  let ζ : FundamentalGroup L.complement (T.basePoint j) →* Multiplicative G :=
    (AddMonoidHom.toMultiplicativeRight
      (singularCohomologyOneEquivHom ℤ M G (f (T.basePoint j)) c)).comp
        (FundamentalGroup.map f _)
  have heq : ζ = ξ := by
    have hmer : ∀ i, (ζ / ξ) (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))) = 1 := by
      intro i
      obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve i
      have hr := ((representsLoop_mulEquivOfPath_iff (P i)).2
        (representsLoop_fromPath _ ℓ hℓ')).map f
      have h1 := evalLoop_circleLoop_eq_of_representsLoop c hr
      rw [hβ i (f.comp ℓ) fun z => congrArg φ (hℓ z)] at h1
      rw [MonoidHom.div_apply, div_eq_one, hξm]
      exact congrArg Multiplicative.ofAdd h1.symm
    refine MonoidHom.ext fun g => ?_
    have h1 := T.eq_one_of_forall_torusLoop (ζ / ξ) P hmer g
    rwa [MonoidHom.div_apply, div_eq_one] at h1
  obtain ⟨γ, hγ⟩ := exists_circleMap (T.torusLoop j 0 1)
  have hk := SurgeryData.killsLoop_map_of_parallel (e := fun y : L.complement => φ y)
    he.continuous (fun i => (hhs i).continuous) hglue j (w := 1) rfl rfl (hdet j) one_ne_zero γ
    (fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * (t : ℝ))))
      rw [hγ t, hm, T.periodic_int, T.coe_torusLoop]
      simp)
    (T.basePoint j)
  have hg := (representsLoop_mulEquivOfPath_iff (P j)).2 (representsLoop_fromPath _ γ hγ)
  have h1 := congrArg (fun a => a) (hk _ hg)
  have h2 : ζ (fundamentalGroupMulEquivOfPath (P j)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop j 0 1)))) = 1 := by
    show AddMonoidHom.toMultiplicativeRight _ (FundamentalGroup.map f _ _) = 1
    rw [h1, map_one]
  rw [heq, hξp] at h2
  exact ofAdd_eq_one.1 h2

/-- **Classes with given values on the meridians.**  Values `β i` in an abelian group with
`∑ i, B j i • β i = 0` for all `j` are the values on the meridians of a class of `H¹(M; G)`. -/
theorem IsSurgeryMap.exists_class_of_sum_linkingMatrix_eq_zero
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) {G : Type v} [AddCommGroup G]
    (β : Fin n → G) (hβ : ∀ j, ∑ i, L.linkingMatrix
      (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • β i = 0) :
    ∃ c : singularCohomologyB ℤ M G 1, ∀ (i : Fin n) (μ : C(Circle, M)),
      (∀ z : Circle, μ z = φ (T i (0, (z : ℂ)))) →
        singularCohomologyB.evalLoop ℤ G (circleLoop μ) c = β i := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := hφ.1
  have hM : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, hT, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hφ
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P β
  obtain ⟨ψ, hψ⟩ := SurgeryData.exists_monoidHom_comp_map_of_killsLoop_slope he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue y₀ ξ
    (fun i γ hγ => by
      refine KillsLoop.of_representsLoop
        ((representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ γ hγ)) ?_
      change ξ (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 0 1)))) = 1
      rw [hξp, hβ, ofAdd_zero])
  refine ⟨(singularCohomologyOneEquivHom ℤ M G (φ y₀)).symm (MonoidHom.toAdditiveLeft ψ),
    fun i μ hμ => ?_⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve i
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  obtain rfl : μ = f.comp ℓ := ContinuousMap.ext fun z =>
    (hμ z).trans (congrArg φ (hℓ z)).symm
  have hr := ((representsLoop_mulEquivOfPath_iff (P i)).2
    (representsLoop_fromPath _ ℓ hℓ')).map f
  rw [evalLoop_circleLoop_eq_of_representsLoop _ hr]
  erw [LinearEquiv.apply_symm_apply]
  have h1 := DFunLike.congr_fun hψ (fundamentalGroupMulEquivOfPath (P i)
    (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))
  rw [MonoidHom.comp_apply, hξm] at h1
  exact congrArg Multiplicative.toAdd h1

end Manifold3
