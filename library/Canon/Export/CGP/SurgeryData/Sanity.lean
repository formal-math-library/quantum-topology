import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Export.CGP.SphereGluing.Twist
import Canon.Lemmas.Export.CGP.SurgeryDataWitness
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.TrivialSurgery
import Canon.Lemmas.RibbonGraph.VoidComplement
import Canon.Lemmas.SingularCohomology.Coefficients
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.SingularCohomology.LoopKronecker

/-!
# Tests for surgery maps of framed links and values of classes on loops

* Surgery maps of framed links: the empty link gives the 3-sphere through the identity and
  through no reflection-like map that reverses the orientation; the great circle framed `1` or
  `-1` gives the 3-sphere through the full twists of the opposite sign, and carries no other
  framing through the same tube; the framings are determined by the tube; the identity is never
  surgery along a link with a component; and a manifold so exhibited is the result of the
  oriented Dehn surgery with coefficients `0 / 1`.
* Values on loops: every element is the value of a class of the circle on the identity loop, the
  curve `z ↦ z ^ n` has `n` times that value, the reversed loop has the opposite value, constant
  loops have value zero, and values are natural and additive.  Freely homotopic curves have the
  same value, and over a path-connected space the classes are the homomorphisms of the
  fundamental group through their values.
* Integrality: the class `1/2` of the circle is not integral; the zero class, the class `1` and
  every class that comes from integral coefficients are integral; non-integrality descends along
  maps.
-/

noncomputable section

namespace Export.SurgeryDataTest

universe v u

open AlgebraicTopology Metric
open scoped Manifold ContDiff

/-- The empty framed link, with the identity, gives the 3-sphere. -/
theorem isSurgeryAlong_empty :
    IsSurgeryAlong ⟨CGP.emptyLink, fun i => i.elim0⟩ CGP.emptyTube (Manifold.sphereOrientation 3)
      id :=
  ⟨fun i => i.elim0, CGP.isSurgeryMap_id_emptyTube⟩

/-- Surgery along the empty link is exhibited exactly by the orientation-preserving smooth
homeomorphisms of the 3-sphere onto the manifold. -/
theorem isSurgeryAlong_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    IsSurgeryAlong ⟨CGP.emptyLink, fun i => i.elim0⟩ CGP.emptyTube o g ↔
      ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M, (∀ y, φ y = g y) ∧
        ContMDiff (𝓡 3) I ∞ g ∧ (Manifold.sphereOrientation 3).Preserves o g :=
  ⟨fun h => (Manifold3.isSurgeryMap_fin_zero_iff _ _ _ _ _ _).1 h.2,
    fun h => ⟨fun i => i.elim0, (Manifold3.isSurgeryMap_fin_zero_iff _ _ _ _ _ _).2 h⟩⟩

/-- The great circle framed `ε = ±1` gives the 3-sphere, through `-ε` full twists. -/
theorem isSurgeryAlong_circle : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ (Knot.SphereTube.tube ε)
      (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-ε)) :=
  fun ε hε => ⟨fun i => by
      rw [Subsingleton.elim i 0]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube ε,
    Export.SphereGluing.isSurgeryMap_circleTwist hε⟩

/-- Through the tube twisted `ε` times the great circle has the framing `ε` and no other. -/
theorem framing_eq_of_isSurgeryAlong_circle (ε k : ℤ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => k⟩ (Knot.SphereTube.tube ε)
      (Manifold.sphereOrientation 3) g) : k = ε :=
  ((h.1 0).symm.trans (Knot.SphereTube.sphereLinkingNumber_corePair_tube ε))

/-- The identity is not surgery along a link with a component, whatever the framings. -/
theorem not_isSurgeryAlong_id : ∀ {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (Tb : Knot.Tube L.toLink)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    ¬ IsSurgeryAlong L Tb o id :=
  fun _ Tb o h => Manifold3.not_isSurgeryMap_id_zero_one _ o Tb 0 h.2

/-- The great circle framed `1` is not surgery through the identity, although its twisted tube
preserves the orientation. -/
theorem not_isSurgeryAlong_circle_id :
    ¬ IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ (Knot.SphereTube.tube 1)
      (Manifold.sphereOrientation 3) id :=
  fun h => Manifold3.not_isSurgeryMap_id_zero_one _ _ _ 0 h.2

/-- The identity exhibits the sphere with the opposite orientation as no surgery on the empty
link. -/
theorem not_isSurgeryAlong_empty_neg :
    ¬ IsSurgeryAlong ⟨CGP.emptyLink, fun i => i.elim0⟩ CGP.emptyTube
      (-Manifold.sphereOrientation 3) id :=
  not_isSurgeryAlong_neg isSurgeryAlong_empty
    ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, by
      rw [Knot.Link.mem_complement]
      exact fun i => i.elim0⟩⟩

/-- A manifold exhibited as surgery along a framed link is the result of the oriented Dehn
surgery along the tube with coefficients `0 / 1`. -/
theorem isOrientedDehnSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb : Knot.Tube L.toLink} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryAlong L Tb o g) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) Tb 0 1 o :=
  h.2.isOrientedDehnSurgery

/-- The value on the identity loop of the circle is the value on the loop that runs once
counterclockwise from `1`. -/
theorem loopValue_id {G : Type v} [AddCommGroup G] (w : singularCohomologyB ℤ Circle G 1) :
    loopValue w (ContinuousMap.id Circle) =
      singularCohomologyB.evalLoop ℤ G (Circle.loop 0 1) w :=
  singularCohomologyB.evalLoop_congr _ _ (fun s => by
    change Circle.exp (2 * Real.pi * s) = Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))
    congr 1
    push_cast
    ring) w

/-- Every element is the value of some class of the circle on the loop that runs once around it
counterclockwise. -/
theorem exists_loopValue_id : ∀ c : ℤ,
    ∃ w : singularCohomologyB ℤ Circle ℤ 1,
      loopValue w (ContinuousMap.id Circle) = c ∧
        singularCohomologyB.evalLoop ℤ ℤ (Circle.loop 0 1) w = c := by
  intro c
  obtain ⟨w, -, hw, -⟩ := exists_kronecker_circle_eq ℤ c
  exact ⟨w, (loopValue_id w).trans hw, hw⟩

/-- The value on the conjugate loop is the opposite value. -/
theorem loopValue_inv {G : Type v} [AddCommGroup G] (w : singularCohomologyB ℤ Circle G 1) :
    loopValue w ⟨fun z => z⁻¹, continuous_inv⟩ = -loopValue w (ContinuousMap.id Circle) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  refine (singularCohomologyB.evalLoop_congr _
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle)).symm (fun s => ?_) _).trans ?_
  · change (Circle.exp (2 * Real.pi * s))⁻¹ = Circle.exp (2 * Real.pi * (1 - (s : ℝ)))
    rw [mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul,
      Circle.exp_neg]
  · exact SingularCochain.map_ofPath_symm (singularCocyclesB_mem_oneCocycles φ) _

/-- A constant loop has value zero. -/
theorem loopValue_const {X : Type u} [TopologicalSpace X] {G : Type v} [AddCommGroup G]
    (w : singularCohomologyB ℤ X G 1) (x : X) : loopValue w (ContinuousMap.const Circle x) = 0 :=
  singularCohomologyB.evalLoop_eq_zero_of_forall_eq _ (fun _ => rfl) w

/-- Values are natural: the value of a pulled-back class is the value on the image loop. -/
theorem loopValue_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v}
    [AddCommGroup G] (f : C(X, Y)) (w : singularCohomologyB ℤ Y G 1) (μ : C(Circle, X)) :
    loopValue (singularCohomologyB.map ℤ G 1 f w) μ = loopValue w (f.comp μ) :=
  (singularCohomologyB.evalLoop_map f _ w).trans
    (singularCohomologyB.evalLoop_congr _ _ (fun _ => rfl) w)

/-- Values are additive in the class. -/
theorem loopValue_add {X : Type u} [TopologicalSpace X] {G : Type v} [AddCommGroup G]
    (w w' : singularCohomologyB ℤ X G 1) (μ : C(Circle, X)) :
    loopValue (w + w') μ = loopValue w μ + loopValue w' μ :=
  map_add _ w w'

/-- The value on the closed curve `z ↦ z ^ n` is `n` times the value on the identity loop. -/
theorem loopValue_zpow {G : Type v} [AddCommGroup G] (w : singularCohomologyB ℤ Circle G 1)
    (n : ℤ) : loopValue w ⟨fun z => z ^ n, continuous_zpow n⟩ =
      n • loopValue w (ContinuousMap.id Circle) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have h (k : ℤ) : loopValue w ⟨fun z => z ^ k, continuous_zpow k⟩ =
      singularCohomologyOneEquivHom ℤ Circle G (Circle.exp 0) w (Additive.ofMul
        ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd k))) := by
    rw [← Circle.fundamentalGroupEquiv_loop 0 k, MulEquiv.symm_apply_apply,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_refl
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 k))),
      ← singularCohomologyB.evalLoop_eq_equivHom]
    refine singularCohomologyB.evalLoop_congr _ _ (fun s => ?_) w
    change Circle.exp (2 * Real.pi * s) ^ k = Circle.exp (0 + (k : ℝ) * s * (2 * Real.pi))
    rw [← Circle.exp_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  have h1 : loopValue w (ContinuousMap.id Circle) =
      loopValue w ⟨fun z => z ^ (1 : ℤ), continuous_zpow 1⟩ :=
    singularCohomologyB.evalLoop_congr _ _ (fun s => (zpow_one _).symm) w
  have hn : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
  rw [h1, h, h, hn, map_zpow, ofMul_zpow, map_zsmul]

/-- Every loop runs once around a closed curve. -/
theorem exists_circleLoop_apply_eq {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    ∃ μ : C(Circle, X), ∀ t, FundamentalGroup.circleLoop μ t = γ t := by
  let q : C(unitInterval, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩
  have hs : Function.Surjective q := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine ⟨⟨Int.fract (a / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊a / (2 * Real.pi)⌋, ?_⟩
    have h := Int.self_sub_floor (a / (2 * Real.pi))
    change 2 * Real.pi * Int.fract (a / (2 * Real.pi)) = _
    rw [← h]
    field_simp
    push_cast
    ring
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  have hγ : Function.FactorsThrough γ.toContinuousMap q := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : (s : ℝ) = t + m := by
      have := Real.pi_pos.ne'
      field_simp at hm
      linarith
    have h2 : -1 ≤ m := by exact_mod_cast (by linarith [s.2.1, t.2.2] : (-1 : ℝ) ≤ m)
    have h3 : m ≤ 1 := by exact_mod_cast (by linarith [s.2.2, t.2.1] : (m : ℝ) ≤ 1)
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at h1
      rw [show s = 0 from Subtype.ext (by linarith [s.2.1, t.2.2, Set.Icc.coe_zero (R := ℝ)]),
        show t = 1 from Subtype.ext (by linarith [s.2.1, t.2.2, Set.Icc.coe_one (R := ℝ)])]
      exact γ.source.trans γ.target.symm
    · rw [show s = t from Subtype.ext (by simpa using h1)]
    · push_cast at h1
      rw [show s = 1 from Subtype.ext (by linarith [s.2.2, t.2.1, Set.Icc.coe_one (R := ℝ)]),
        show t = 0 from Subtype.ext (by linarith [s.2.2, t.2.1, Set.Icc.coe_zero (R := ℝ)])]
      exact γ.target.trans γ.source.symm
  exact ⟨hq.lift _ hγ, fun t => DFunLike.congr_fun (hq.lift_comp _ hγ) t⟩

/-- The first cohomology of a path-connected space is the group of homomorphisms of its
fundamental group: exactly one class takes on every closed curve the value of a given
homomorphism on the elements that represent the curve. -/
theorem existsUnique_loopValue_eq {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) {G : Type v} [AddCommGroup G] (f : Additive (FundamentalGroup X x₀) →+ G) :
    ∃! w : singularCohomologyB ℤ X G 1, ∀ (g : FundamentalGroup X x₀) (μ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g μ → loopValue w μ = f (Additive.ofMul g) := by
  refine ⟨(singularCohomologyOneEquivHom ℤ X G x₀).symm f, fun g μ ⟨q, hq⟩ => ?_, fun w hw => ?_⟩
  · rw [loopValue, singularCohomologyB.evalLoop_equivHom_symm x₀ f _ q.symm, ← hq,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  · refine (LinearEquiv.eq_symm_apply _).2 (AddMonoidHom.ext fun g => ?_)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.toMul)
    obtain ⟨μ, hμ⟩ := exists_circleLoop_apply_eq γ
    obtain rfl : μ 1 = x₀ := by simpa using hμ 0
    have hg : g = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (FundamentalGroup.circleLoop μ))) := by
      rw [Path.ext (funext hμ), hγ]
      rfl
    rw [hg, ← hw _ μ ⟨Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩,
      loopValue, singularCohomologyB.evalLoop_eq_equivHom _ w _ (Path.refl _),
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]

/-- Freely homotopic closed curves have the same value. -/
theorem loopValue_eq_of_homotopic {X : Type u} [TopologicalSpace X] {G : Type v} [AddCommGroup G]
    (w : singularCohomologyB ℤ X G 1) {μ ν : C(Circle, X)} (h : μ.Homotopic ν) :
    loopValue w μ = loopValue w ν := by
  obtain ⟨F⟩ := h
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  have hφ := singularCocyclesB_mem_oneCocycles φ
  let e : C(unitInterval, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩
  let F' : (μ.comp e).Homotopy (ν.comp e) :=
    { toContinuousMap := F.toContinuousMap.comp ((ContinuousMap.id _).prodMap e)
      map_zero_left := fun t => F.apply_zero _
      map_one_left := fun t => F.apply_one _ }
  have h := SingularCochain.map_ofPath_eq_of_homotopic hφ
    (Path.Homotopic.map_trans_evalAt F'
      (⟨ContinuousMap.id _, rfl, rfl⟩ : Path (0 : unitInterval) 1))
  rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_trans hφ] at h
  have hc : ∀ {a b a' b' : X} (γ : Path a b) (γ' : Path a' b'), (∀ t, γ t = γ' t) →
      SingularSimplex.ofPath γ = SingularSimplex.ofPath γ' := fun γ γ' hγ =>
    SingularSimplex.ext_toMap fun s => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, hγ]
  rw [hc (F'.evalAt 1) (F'.evalAt 0) fun t => show F (t, e 1) = F (t, e 0) by simp [e],
    add_comm] at h
  exact (congrArg φ.1 (hc _ _ fun _ => rfl)).trans
    ((add_left_cancel h).trans (congrArg φ.1 (hc _ _ fun _ => rfl)))

/-- The residue of one half is no residue of an integer. -/
theorem half_ne_intCast (k : ℤ) :
    ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  intro h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 h)
  have h2 : (2 * k - 1 : ℂ) = ((4 * m : ℤ) : ℂ) := by
    push_cast
    rw [zsmul_eq_mul] at hm
    linear_combination (-2 : ℂ) * hm
  have h3 : (2 * k - 1 : ℤ) = 4 * m := by exact_mod_cast h2
  omega

/-- A class of the circle with value one half is not integral. -/
theorem exists_isNotIntegral :
    ∃ w : singularCohomologyB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      loopValue w (ContinuousMap.id Circle) = ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
        IsNotIntegral w := by
  obtain ⟨w, -, hw, -⟩ := exists_kronecker_circle_eq ℤ
    ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨w, (loopValue_id w).trans hw,
    ⟨_, Circle.loop 0 1, fun k => by rw [hw]; exact half_ne_intCast k⟩⟩

/-- The zero class is integral. -/
theorem not_isNotIntegral_zero {X : Type u} [TopologicalSpace X] :
    ¬ IsNotIntegral (0 : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) := by
  rintro ⟨y, γ, h⟩
  exact h 0 (by simp)

/-- The classes of the circle that come from classes with integral coefficients are integral,
among them a class with value one on the identity loop. -/
theorem not_isNotIntegral_of_int : ∀ c : ℤ,
    ∃ w : singularCohomologyB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      loopValue w (ContinuousMap.id Circle) = ((c : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
        ¬ IsNotIntegral w := by
  intro c
  obtain ⟨w, hw, -⟩ := exists_loopValue_id c
  obtain ⟨w', hw'⟩ := singularCohomologyB.exists_evalLoop_eq_apply ℤ
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))).comp (Int.castAddHom ℂ)) w
  refine ⟨w', (hw' _ _).trans ?_, ?_⟩
  · change ((((loopValue w (ContinuousMap.id Circle)) : ℤ) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
    rw [hw]
  · rintro ⟨y, γ, h⟩
    exact h _ (hw' y γ)

/-- A class whose pullback is not integral is not integral. -/
theorem isNotIntegral_of_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (w : singularCohomologyB ℤ Y (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsNotIntegral (singularCohomologyB.map ℤ _ 1 f w)) : IsNotIntegral w := by
  obtain ⟨y, γ, h⟩ := h
  exact ⟨f y, γ.map f.continuous, fun k => by rw [← singularCohomologyB.evalLoop_map]; exact h k⟩

end Export.SurgeryDataTest

end
