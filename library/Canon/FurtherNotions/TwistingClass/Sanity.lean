/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.CircleMonodromy
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Canon.Lemmas.KTheory.Transgression.ClassExists
import Canon.Lemmas.KTheory.Transgression.ClassUnique
import Canon.Lemmas.KTheory.Transgression.LiftingClass
import Canon.Lemmas.KTheory.Transgression.LoopWinding
import Canon.Lemmas.Topology.GSpace.ExistsUniversalFree
import Canon.FurtherNotions.TwistingClass
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Tests for the class of a twisting

* Each twisting has exactly one class.  The class of a pull-back is the pull-back of the class, also
  from one model of `EG` to another.  Over a `G`-space without points, which is no model, there is
  none.
* The class is zero when the bundle of frames lifts to the unitary group, as for the compact
  operators of an equivariant bundle of Hilbert spaces, the trivial twisting among them.
* The class of a bundle of algebras of `n × n` matrices is killed by `n`.
* For the circle acting on itself, the integral of the class over the circle is `N` times the first
  Chern class when the monodromy of the twisting is `N`, and every integer occurs.
-/

noncomputable section

open AlgebraicTopology CategoryTheory KTheory MulOpposite SingularCochain SingularSimplex TopGSpace

namespace Supplements.TwistingClassSanity

section General

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The obstruction to a lift is natural for maps of bundles of frames. -/
theorem isLiftingClass_map {Q Y Q' Y' : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    [TopologicalSpace Q'] [TopologicalSpace Y'] {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)}
    {q' : C(Q', Y')} {a' : C(Q' × StrongUnitary H, Q')} (F : C(Q', Q)) (f : C(Y', Y))
    (hq : q.comp F = f.comp q') (ha : ∀ x u, F (a' (x, u)) = a (F x, u))
    {c : singularCohomologyB ℤ Y ℤ 3} (h : IsLiftingClass q a c) :
    IsLiftingClass q' a' (singularCohomologyB.map ℤ ℤ 3 f c) := by
  obtain ⟨ω, β, α, rfl, hβ, hα, h₁⟩ := h
  let K : C(Q' × StrongUnitary H, Q × StrongUnitary H) := F.prodMap (.id _)
  have hc : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (n : ℕ)
      (g : C(B, C)) (k : C(A, B)) (φ : singularCochain C ℤ n), singularCochainMap ℤ ℤ n k
        (singularCochainMap ℤ ℤ n g φ) = singularCochainMap ℤ ℤ n (g.comp k) φ :=
    fun n g k φ => (LinearMap.congr_fun (singularCochainMap_comp ℤ ℤ n g k) φ).symm
  have e : a.comp K = F.comp a' := ContinuousMap.ext fun z => (ha z.1 z.2).symm
  refine ⟨singularCocycleMap ℤ ℤ 3 f ω, singularCochainMap ℤ ℤ 2 F β,
    singularCochainMap ℤ ℤ 1 K α, (singularCohomologyB.map_mk ℤ ℤ 3 f ω).symm, ?_, ?_, fun x => ?_⟩
  · rw [← singularCochainMap_singularCoboundary, hβ, coe_singularCocycleMap, hc, hc, hq]
  · rw [← singularCochainMap_singularCoboundary, hα, map_sub, hc, hc, hc, hc, e]
    rfl
  · exact (congrArg α (SingularSimplex.toSSet_map_ofPath K _)).trans (h₁ (F x))

end General

variable {G X Y H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {EG : TopGSpace G}

/-- **Each twisting has exactly one class.** -/
theorem existsUnique_hasTwistingClass (τ : CompactOperatorBundle G X H P)
    (hEG : IsUniversalFree G EG) : ∃! c, HasTwistingClass τ EG c :=
  let ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  ⟨c, hc, fun _ h => h.unique hEG hc⟩

/-- **`EG` must be a universal free `G`-space**: over a `G`-space without points, where there is nothing
to obstruct, no twisting has a class. -/
theorem not_hasTwistingClass_of_isEmpty [IsEmpty EG.obj.V] (τ : CompactOperatorBundle G X H P)
    (c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3) :
    ¬ HasTwistingClass τ EG c := fun h =>
  have := h.isUniversalFree.2
  not_isEmpty_of_nonempty EG.obj.V inferInstance

/-- The map `EG ×_G Y → EG ×_G X` of an equivariant map. -/
def borelMap (EG : TopGSpace G) (f : EquivariantMap G Y X) :
    C((borelConstruction EG).obj (gSpace G Y continuous_smul),
      (borelConstruction EG).obj (gSpace G X continuous_smul)) :=
  ((borelConstruction EG).map (X := gSpace G Y continuous_smul) (Y := gSpace G X continuous_smul)
    (ObjectProperty.homMk ⟨TopCat.ofHom f.1, fun g => TopCat.ext fun y => f.2 g y⟩)).hom

/-- The class of the pull-back of a twisting is the pull-back of the class. -/
theorem hasTwistingClass_pullback (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)
    {c : singularCohomologyB ℤ _ ℤ 3} (h : HasTwistingClass τ EG c) :
    HasTwistingClass (τ.pullback f) EG (singularCohomologyB.map ℤ ℤ 3 (borelMap EG f) c) := by
  let F : C((borelConstruction EG).obj (gSpace G _ (τ.pullback f).continuous_smul),
      (borelConstruction EG).obj (gSpace G P τ.continuous_smul)) :=
    ((borelConstruction EG).map (X := gSpace G (τ.PullbackFrames f) (τ.pullback f).continuous_smul)
      (Y := gSpace G P τ.continuous_smul) (ObjectProperty.homMk
        ⟨TopCat.ofHom ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩,
          fun g => rfl⟩)).hom
  refine ⟨h.isUniversalFree, isLiftingClass_map F (borelMap EG f) (ContinuousMap.ext fun x => ?_)
    (fun x u => ?_) h.isLiftingClass⟩
  · induction x using Quot.ind with
    | mk q => exact congrArg (Quot.mk _) (Prod.ext rfl q.2.2.symm)
  · induction x using Quot.ind with
    | mk q => rfl

/-- The map `EG' ×_G A → EG ×_G A` of a map of universal spaces. -/
def modelMap {EG EG' : TopGSpace G} (h : EG' ⟶ EG) (A : TopGSpace G) :
    C((borelConstruction EG').obj A, (borelConstruction EG).obj A) where
  toFun := Quot.map (fun p : EG'.obj.V × A.obj.V => (h.hom.hom p.1, p.2)) fun p q ⟨g, hg⟩ =>
    ⟨g, by rw [← hg]; exact Prod.ext (Action.hom_apply_smul h g p.1).symm rfl⟩
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp
    ((h.hom.hom.hom.continuous.comp continuous_fst).prodMk continuous_snd))

/-- **The model of the universal space does not matter**: from any other model there are equivariant
maps, and along each of them the class pulls back to the class. -/
theorem hasTwistingClass_model (τ : CompactOperatorBundle G X H P) {c : singularCohomologyB ℤ _ ℤ 3}
    (hc : HasTwistingClass τ EG c) {EG' : TopGSpace G} (hEG' : IsUniversalFree G EG') :
    Nonempty (EG' ⟶ EG) ∧ ∀ h : EG' ⟶ EG, HasTwistingClass τ EG'
      (singularCohomologyB.map ℤ ℤ 3 (modelMap h (gSpace G X continuous_smul)) c) := by
  have := hc.isUniversalFree.2
  exact ⟨hEG'.1.nonempty_hom EG, fun h => ⟨hEG', isLiftingClass_map (modelMap h _) (modelMap h _)
    (ContinuousMap.ext (Quot.ind fun _ => rfl)) (fun x _ => by
      induction x using Quot.ind with
      | mk q => rfl) hc.isLiftingClass⟩⟩

section Lift

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The cochain of a lifting class is additive in the operator up to the differences of a function
`F` at the ends of edges, and `F` is a cocycle. -/
theorem exists_cocycle [Nontrivial H] {Q : Type} [TopologicalSpace Q]
    {a : C(Q × StrongUnitary H, Q)} {β : singularCochain Q ℤ 2}
    {α : singularCochain (Q × StrongUnitary H) ℤ 1} (h : IsLiftingCochain a β α)
    (ha : IsFrameAction a) :
    ∃ F : Q → StrongUnitary H → StrongUnitary H → ℤ,
      (∀ (x : C(stdSimplex ℝ (Fin 2), Q)) (u v : C(stdSimplex ℝ (Fin 2), StrongUnitary H)),
        α (ofMap (x.prodMk u)) + α (ofMap ((a.comp (x.prodMk u)).prodMk v)) -
            α (ofMap (x.prodMk (u * v))) =
          F (x (stdSimplex.vertex 1)) (u (stdSimplex.vertex 1)) (v (stdSimplex.vertex 1)) -
            F (x (stdSimplex.vertex 0)) (u (stdSimplex.vertex 0)) (v (stdSimplex.vertex 0))) ∧
      ∀ x u v w, F (a (x, u)) v w - F x (u * v) w + F x u (v * w) - F x u v = 0 := by
  have := StrongUnitary.pathConnectedSpace (H := H)
  let U := StrongUnitary H
  let m₁ : C(Q × U × U, Q × U) := ⟨fun z => (z.1, z.2.1), by fun_prop⟩
  let m₂ : C(Q × U × U, Q × U) := ⟨fun z => (a (z.1, z.2.1), z.2.2), by fun_prop⟩
  let m₃ : C(Q × U × U, Q × U) := ⟨fun z => (z.1, z.2.1 * z.2.2), by fun_prop⟩
  let D : singularCochain (Q × U × U) ℤ 1 :=
    singularCochainMap ℤ ℤ 1 m₁ α + singularCochainMap ℤ ℤ 1 m₂ α - singularCochainMap ℤ ℤ 1 m₃ α
  have hD : D ∈ oneCocycles (Q × U × U) ℤ := by
    refine (singularCocycles_one_eq ℤ (Q × U × U) ℤ).le (mem_singularCocycles_iff.2 ?_)
    let b := fun g : C(Q × U × U, Q) => singularCochainMap ℤ ℤ 2 g β
    have e₀ : ∀ f : C(Q × U × U, Q × U), singularCoboundary ℤ _ ℤ 1
        (singularCochainMap ℤ ℤ 1 f α) = b (a.comp f) - b (ContinuousMap.fst.comp f) := fun f => by
      rw [← singularCochainMap_singularCoboundary, h.coboundary]
      rfl
    have e₁ : a.comp m₁ = ContinuousMap.fst.comp m₂ := rfl
    have e₂ : a.comp m₂ = a.comp m₃ := ContinuousMap.ext fun z => ha.act_mul _ _ _
    have e₃ : ContinuousMap.fst.comp m₁ = ContinuousMap.fst.comp m₃ := rfl
    rw [map_sub, map_add, e₀, e₀, e₀, e₁, e₂, e₃]
    abel
  let V (x : C(unitInterval, Q)) (u v : C(unitInterval, U)) : ℤ :=
    α (arc (x.prodMk u)) + α (arc ((a.comp (x.prodMk u)).prodMk v)) - α (arc (x.prodMk (u * v)))
  obtain ⟨F, hF₀, hF⟩ := exists_potential hD (1, 1) (fun x => by
    have e₁ : a.comp (x.prodMk 1) = x := ContinuousMap.ext fun t => ha.act_one (x t)
    have e₂ : α (arc (x.prodMk 1)) = 0 := h.map_one x
    change V x 1 1 = 0
    simp only [V, e₁, e₂, mul_one, add_zero, sub_self]) fun x w => by
    let u : C(unitInterval, U) := ⟨fun t => (w t).1, by fun_prop⟩
    let v : C(unitInterval, U) := ⟨fun t => (w t).2, by fun_prop⟩
    exact sub_eq_zero.2 (h.map_mul ha x u v
      ((congrArg Prod.fst w.source).trans (congrArg Prod.fst w.target).symm)
      ((congrArg Prod.snd w.source).trans (congrArg Prod.snd w.target).symm))
  have hV : ∀ x u v, V x u v = F (x 1, u 1, v 1) - F (x 0, u 0, v 0) := fun x u v =>
    hF (x.prodMk (u.prodMk v))
  refine ⟨fun x u v => F (x, u, v), fun x u v => ?_, fun x u v w => ?_⟩
  · have e := hV (x.comp intervalSimplex) (u.comp intervalSimplex) (v.comp intervalSimplex)
    simp only [ContinuousMap.comp_apply, intervalSimplex_zero, intervalSimplex_one] at e
    rw [← e, ofMap_eq_arc, ofMap_eq_arc, ofMap_eq_arc]
    rfl
  · let p := fun g : U => (PathConnectedSpace.somePath 1 g).toContinuousMap
    have hp₀ : ∀ g, p g 0 = 1 := fun g => (PathConnectedSpace.somePath 1 g).source
    have hp₁ : ∀ g, p g 1 = g := fun g => (PathConnectedSpace.somePath 1 g).target
    let y : C(unitInterval, Q) := a.comp ((ContinuousMap.const _ x).prodMk (p u))
    have e₁ := hV y (p v) (p w)
    have e₂ := hV (.const _ x) (p u * p v) (p w)
    have e₃ := hV (.const _ x) (p u) (p v * p w)
    have e₄ := hV (.const _ x) (p u) (p v)
    have e₅ : a.comp (y.prodMk (p v)) = a.comp ((ContinuousMap.const _ x).prodMk (p u * p v)) :=
      ContinuousMap.ext fun t => ha.act_mul _ _ _
    have e₆ : y 0 = x := (congrArg (fun g => a (x, g)) (hp₀ u)).trans (ha.act_one x)
    have e₇ : y 1 = a (x, u) := congrArg (fun g => a (x, g)) (hp₁ u)
    simp only [V, e₅, ContinuousMap.mul_apply, ContinuousMap.const_apply, hp₀, hp₁, e₆, e₇, mul_one,
      hF₀, sub_zero, mul_assoc] at e₁ e₂ e₃ e₄
    change F (a (x, u), v, w) - F (x, u * v, w) + F (x, u, v * w) - F (x, u, v) = 0
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    ring

variable {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {EG : TopGSpace G} {W : Type} [TopologicalSpace W] [MulAction G W]
  [MulAction (StrongUnitary H)ᵐᵒᵖ W]

/-- The map `f` from `W` to the frames of a twisting is a **lift** of the bundle of frames from the
projective unitary group to the unitary group: `W` is an equivariant principal bundle over `X` for
the unitary operators, as are the frames of an equivariant bundle of Hilbert spaces. -/
structure IsUnitaryLift (τ : CompactOperatorBundle G X H P) (f : C(W, P)) : Prop where
  /-- The map is equivariant. -/
  map_smul : ∀ (g : G) (w : W), f (g • w) = g • f w
  /-- The unitary operators act on `W` as on the frames. -/
  map_act : ∀ (w : W) (u : StrongUnitary H), f (op u • w) = τ.act (f w) u.out
  /-- They act freely. -/
  free : ∀ (u : (StrongUnitary H)ᵐᵒᵖ) (w : W), u • w = w → u = 1
  /-- Points over one point of `X` differ by an operator, continuously. -/
  exists_difference : ∃ d : C({z : W × W // τ.proj (f z.1) = τ.proj (f z.2)}, (StrongUnitary H)ᵐᵒᵖ),
    ∀ z, d z • z.1.1 = z.1.2
  /-- There are local sections. -/
  exists_section : ∀ x : X, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ s : X → W, ContinuousOn s U ∧
    ∀ y ∈ U, τ.proj (f (s y)) = y

attribute [local instance] pointAction continuousSMul_point

/-- **The class of a twisting whose bundle of frames lifts is zero.** -/
theorem eq_zero_of_isUnitaryLift [ContinuousSMul G W] [ContinuousSMul (StrongUnitary H)ᵐᵒᵖ W]
    [SMulCommClass G (StrongUnitary H)ᵐᵒᵖ W] {τ : CompactOperatorBundle G X H P} {f : C(W, P)}
    (hf : IsUnitaryLift τ f)
    {c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3}
    (hc : HasTwistingClass τ EG c) : c = 0 := by
  obtain ⟨ω, β, α, rfl, hβ, hα⟩ := hc.isLiftingClass.exists_isLiftingCochain
    (isFrameAction_borelAct τ EG)
  obtain ⟨F, hF, hF'⟩ := exists_cocycle hα (isFrameAction_borelAct τ EG)
  let A := gSpace G P τ.continuous_smul
  let B := gSpace G X continuous_smul
  have hB := isSimplexTorsor_borelBase hc.isUniversalFree B
  let π : C(W, X) := ⟨fun w => τ.proj (f w), τ.continuous_proj.comp f.continuous⟩
  have hπ : ∀ (g : G) w, π (g • w) = g • π w := fun g w =>
    (congrArg τ.proj (hf.map_smul g w)).trans (τ.proj_smul g _)
  have hW : IsSimplexTorsor (StrongUnitary H)ᵐᵒᵖ π := isSimplexTorsor_of_localSections
    (fun u w => (congrArg τ.proj (hf.map_act w u.unop)).trans (τ.proj_act _ _)) hf.free
    hf.exists_difference hf.exists_section
  let p : C(EG.obj.V × W, (borelConstruction EG).obj B) :=
    (borelBase EG B).comp (.prodMap (.id _) π)
  let σ : C(EG.obj.V × W, (borelConstruction EG).obj A) :=
    (borelBase EG A).comp (.prodMap (.id _) f)
  have huG : ∀ {a b : G} {e : EG.obj.V}, a • e = b • e → a = b := fun {a b e} h =>
    (inv_mul_eq_one.1 ((isSimplexTorsor_orbitProjection hc.isUniversalFree).free (b⁻¹ * a) e
      (by rw [mul_smul, h, inv_smul_smul]))).symm
  have huW : ∀ {a b : (StrongUnitary H)ᵐᵒᵖ} {w : W}, a • w = b • w → a = b := fun {a b w} h =>
    (inv_mul_eq_one.1 (hf.free (b⁻¹ * a) w (by rw [mul_smul, h, inv_smul_smul]))).symm
  -- the operator by which two points over one point of the base differ
  obtain ⟨D, g, hD, hg, hL⟩ : ∃ (D : EG.obj.V × W → EG.obj.V × W → StrongUnitary H)
      (g : EG.obj.V × W → EG.obj.V × W → G),
      (∀ x y, p x = p y → op (D x y) • g x y • x.2 = y.2) ∧
      (∀ x y, p x = p y → g x y • x.1 = y.1) ∧
      ∀ (n : ℕ) (x y : C(stdSimplex ℝ (Fin (n + 1)), EG.obj.V × W)), p.comp x = p.comp y →
        ∃ u : C(stdSimplex ℝ (Fin (n + 1)), StrongUnitary H), ∀ t, u t = D (x t) (y t) := by
    classical
    obtain ⟨dG, hG⟩ := hB.exists_difference
    obtain ⟨dW, hdW⟩ := hW.exists_difference
    let S := {z : (EG.obj.V × W) × (EG.obj.V × W) // p z.1 = p z.2}
    let g : C(S, G) := dG.comp
      ⟨fun z => ⟨((z.1.1.1, π z.1.1.2), (z.1.2.1, π z.1.2.2)), z.2⟩, by fun_prop⟩
    have hg : ∀ z : S, (g z • z.1.1.1, g z • π z.1.1.2) = (z.1.2.1, π z.1.2.2) := fun z => hG _
    let D : C(S, StrongUnitary H) := ⟨fun z => (dW ⟨(g z • z.1.1.2, z.1.2.2),
      (hπ _ _).trans (congrArg Prod.snd (hg z))⟩).unop, by fun_prop⟩
    let D' := fun x y => if h : p x = p y then D ⟨(x, y), h⟩ else 1
    let g' := fun x y => if h : p x = p y then g ⟨(x, y), h⟩ else 1
    have hD' : ∀ x y (h : p x = p y), D' x y = D ⟨(x, y), h⟩ := fun x y h => dif_pos h
    have hg' : ∀ x y (h : p x = p y), g' x y = g ⟨(x, y), h⟩ := fun x y h => dif_pos h
    refine ⟨D', g', fun x y h => ?_, fun x y h => ?_, fun n x y h => ?_⟩
    · rw [hD' x y h, hg' x y h]
      exact hdW _
    · rw [hg' x y h]
      exact congrArg Prod.fst (hg ⟨(x, y), h⟩)
    · have h' : ∀ t, p (x t) = p (y t) := fun t => congrArg (fun k => k t) h
      exact ⟨D.comp ⟨fun t => ⟨(x t, y t), h' t⟩, by fun_prop⟩, fun t => (hD' _ _ (h' t)).symm⟩
  choose! L hL using hL
  have hmul : ∀ x y z, p x = p y → p y = p z → D x y * D y z = D x z := fun x y z hxy hyz => by
    have hxz := hxy.trans hyz
    have e₁ : g y z * g x y = g x z := huG (e := x.1) (by
      rw [mul_smul, hg x y hxy, hg y z hyz, hg x z hxz])
    refine op_injective (huW (w := g x z • x.2) ?_)
    rw [hD x z hxz, op_mul, mul_smul, ← e₁, mul_smul, ← smul_comm (g y z) (op (D x y)), hD x y hxy,
      hD y z hyz]
  have hact : ∀ x y, p x = p y → borelAct τ EG (σ x, D x y) = σ y := fun x y hxy => by
    refine Quot.sound ⟨g x y, Prod.ext (hg x y hxy) ?_⟩
    change g x y • τ.act (f x.2) (D x y).out = f y.2
    rw [← hf.map_act, ← hf.map_smul, smul_comm, hD x y hxy]
  have hLa : ∀ (n : ℕ) (x y : C(stdSimplex ℝ (Fin (n + 1)), EG.obj.V × W)), p.comp x = p.comp y →
      (borelAct τ EG).comp ((σ.comp x).prodMk (L n x y)) = σ.comp y := fun n x y hxy =>
    ContinuousMap.ext fun t =>
      (congrArg (fun u => borelAct τ EG (σ (x t), u)) (hL n x y hxy t)).trans
        (hact _ _ (congrArg (fun k => k t) hxy))
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have key : ω.1 ∈ singularCoboundariesB ℤ _ ℤ 3 := mem_singularCoboundaries_of_descent (q := p)
    (fun n y => ?_) (β := singularCochainMap ℤ ℤ 2 σ β) ?_
    (fun x y => α (ofMap ((σ.comp x).prodMk (L 1 x y)))) (fun x y z => F (σ x) (D x y) (D y z))
    (fun x y hxy => ?_) (fun x y z hxy hyz => ?_) fun x y z w hxy hyz hzw => ?_
  · exact key
  · obtain ⟨z, hz⟩ := hB.exists_lift n y
    obtain ⟨w, hw⟩ := hW.exists_lift n (ContinuousMap.snd.comp z)
    refine ⟨(ContinuousMap.fst.comp z).prodMk w, ?_⟩
    rw [← hz]
    exact ContinuousMap.ext fun t =>
      congrArg (Quot.mk _) (Prod.ext rfl (congrArg (fun k => k t) hw))
  · rw [← singularCochainMap_singularCoboundary, hβ]
    rfl
  · have e₁ := congrFun hα.coboundary (ofMap ((σ.comp x).prodMk (L 2 x y)))
    change _ = β (ofMap ((borelAct τ EG).comp ((σ.comp x).prodMk (L 2 x y)))) -
      β (ofMap (σ.comp x)) at e₁
    rw [hLa 2 x y hxy] at e₁
    have e₀ : singularCoboundary ℤ _ ℤ 1 α (ofMap ((σ.comp x).prodMk (L 2 x y))) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        α (ofMap (((σ.comp x).prodMk (L 2 x y)).comp (simplexFace i))) := rfl
    refine e₁.symm.trans (e₀.trans (Finset.sum_congr rfl fun i _ => ?_))
    have e₂ : L 1 (x.comp (simplexFace i)) (y.comp (simplexFace i)) =
        (L 2 x y).comp (simplexFace i) := ContinuousMap.ext fun t =>
      (hL 1 _ _ (congrArg (fun k => k.comp (simplexFace i)) hxy) t).trans (hL 2 x y hxy _).symm
    rw [e₂]
    rfl
  · have e₁ := hF (σ.comp x) (L 1 x y) (L 1 y z)
    have e₂ : L 1 x y * L 1 y z = L 1 x z := ContinuousMap.ext fun t => by
      rw [ContinuousMap.mul_apply, hL 1 x y hxy, hL 1 y z hyz, hL 1 x z (hxy.trans hyz)]
      exact hmul _ _ _ (congrArg (fun k => k t) hxy) (congrArg (fun k => k t) hyz)
    rw [hLa 1 x y hxy, e₂] at e₁
    simp only [hL 1 x y hxy, hL 1 y z hyz] at e₁
    exact e₁
  · have e₁ := hF' (σ x) (D x y) (D y z) (D z w)
    rwa [hact x y hxy, hmul x y z hxy hyz, hmul y z w hyz hzw] at e₁

end Lift

section Representation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {G X : Type}
  [Group G]

/-- A unitary representation, as a projective one. -/
def projective (s : G →* StrongUnitary H) : ProjectiveRep G H :=
  ⟨fun g => (s g).out, ⟨1, by simp [StrongUnitary.out_one]⟩,
    fun g h => ⟨1, norm_one, by simp [StrongUnitary.out_mul]⟩⟩

/-- The frames of the bundle `X × H` of Hilbert spaces, on which `G` acts through `s`. -/
def HilbertFrames (_ : G →* StrongUnitary H) (X : Type) : Type :=
  X × StrongUnitary H

instance (s : G →* StrongUnitary H) [TopologicalSpace X] : TopologicalSpace (HilbertFrames s X) :=
  instTopologicalSpaceProd

instance (s : G →* StrongUnitary H) [MulAction G X] : MulAction G (HilbertFrames s X) where
  smul g w := (g • w.1, s g * w.2)
  one_smul w := Prod.ext (one_smul G w.1) (by change s 1 * w.2 = w.2; rw [map_one, one_mul])
  mul_smul g h w := Prod.ext (mul_smul g h w.1) (by
    change s (g * h) * w.2 = s g * (s h * w.2)
    rw [map_mul, mul_assoc])

instance (s : G →* StrongUnitary H) : MulAction (StrongUnitary H)ᵐᵒᵖ (HilbertFrames s X) where
  smul u w := (w.1, w.2 * u.unop)
  one_smul w := Prod.ext rfl (mul_one w.2)
  mul_smul u v w := Prod.ext rfl (mul_assoc w.2 v.unop u.unop).symm

variable [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [Nontrivial H]

/-- The twisting of the bundle `X × H` of Hilbert spaces, on which `G` acts through `s`: the bundle
of the compact operators of the fibres. -/
def hilbertTwisting (s : G →* StrongUnitary H) (hs : Continuous s) :
    CompactOperatorBundle G X H ((projective s).Frames X) :=
  (projective s).twisting (Frame.continuous_conj_of_strong (StrongUnitary.continuous_iff.1 hs.inv))

/-- **The class of the compact operators of an equivariant bundle of Hilbert spaces is zero**, for
the bundle `X × H` on which `G` acts through a unitary representation. -/
theorem hasTwistingClass_hilbertTwisting_iff [IsTopologicalGroup G] {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG) (s : G →* StrongUnitary H) (hs : Continuous s)
    (c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3) :
    HasTwistingClass (hilbertTwisting s hs) EG c ↔ c = 0 := by
  have h₁ : Continuous fun u : StrongUnitary H => (Frame.one : Frame H).act u.out := by
    simp only [← Frame.one_conj]
    exact (Frame.continuous_conj_of_strong (U := fun u : StrongUnitary H => u.out)
      (StrongUnitary.continuous_iff.1 continuous_inv)).comp (continuous_id.prodMk continuous_const)
  let f : C(HilbertFrames s X, (projective s).Frames X) :=
    ⟨fun w => (w.1, Frame.one.act w.2.out), continuous_fst.prodMk (h₁.comp continuous_snd)⟩
  have : ContinuousSMul G (HilbertFrames s X) := ⟨(continuous_fst.smul (continuous_fst.comp
    continuous_snd)).prodMk ((hs.comp continuous_fst).mul (continuous_snd.comp continuous_snd))⟩
  have : ContinuousSMul (StrongUnitary H)ᵐᵒᵖ (HilbertFrames s X) := ⟨(continuous_fst.comp
    continuous_snd).prodMk ((continuous_snd.comp continuous_snd).mul
      (continuous_unop.comp continuous_fst))⟩
  have : SMulCommClass G (StrongUnitary H)ᵐᵒᵖ (HilbertFrames s X) :=
    ⟨fun g u w => congrArg (Prod.mk (g • w.1)) (mul_assoc (s g) w.2 u.unop).symm⟩
  have hd : Continuous fun z : (X × StrongUnitary H) × X × StrongUnitary H =>
      op (z.1.2⁻¹ * z.2.2) := by fun_prop
  have hf : IsUnitaryLift (hilbertTwisting s hs) f := by
    refine ⟨fun g w => congrArg (Prod.mk (g • w.1)) ?_, fun w u => congrArg (Prod.mk w.1) ?_,
      fun u w h => unop_injective (mul_eq_left.1 (congrArg Prod.snd h : w.2 * u.unop = w.2)),
      ⟨⟨_, hd.comp continuous_subtype_val⟩, fun z => Prod.ext z.2 (mul_inv_cancel_left _ _)⟩,
      fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y => (y, 1),
        (continuous_id.prodMk continuous_const).continuousOn, fun _ _ => rfl⟩⟩
    · change Frame.one.act (s g * w.2).out = (Frame.one.act w.2.out).conj (s g).out
      rw [StrongUnitary.out_mul, ← Frame.act_mul, ← Frame.one_conj]
      rfl
    · change Frame.one.act (w.2 * u).out = (Frame.one.act w.2.out).act u.out
      rw [StrongUnitary.out_mul, Frame.act_mul]
  obtain ⟨c₀, h₀⟩ := exists_hasTwistingClass (hilbertTwisting (X := X) s hs) hEG
  exact ⟨eq_zero_of_isUnitaryLift hf, fun h => by rwa [h, ← eq_zero_of_isUnitaryLift hf h₀]⟩

/-- The trivial twisting has the class zero and no other. -/
theorem hasTwistingClass_trivialTwisting_iff [IsTopologicalGroup G] {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG)
    (c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3) :
    HasTwistingClass (trivialTwisting G X H) EG c ↔ c = 0 :=
  hasTwistingClass_hilbertTwisting_iff hEG 1 continuous_const c

end Representation

section Finite

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- The determinant of the unitary operators. -/
def determinant : C(StrongUnitary H, Circle) where
  toFun u := ⟨LinearMap.det ((u.out : H →L[ℂ] H) : H →ₗ[ℂ] H), mem_sphere_zero_iff_norm.2 <| by
    rw [← LinearMap.normDet_eq_norm_det]
    exact (Unitary.linearIsometryEquiv u.out).toLinearIsometry.normDet_eq_one⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    let b := stdOrthonormalBasis ℂ H
    have h : ∀ u : StrongUnitary H, LinearMap.det ((u.out : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        (Matrix.of fun i j => inner ℂ (b i) ((u.out : H →L[ℂ] H) (b j))).det := fun u => by
      rw [← LinearMap.det_toMatrix b.toBasis]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp [b.repr_apply_apply]
    exact (Continuous.matrix_det (continuous_matrix fun i j => continuous_const.inner
      (StrongUnitary.continuous_iff.1 continuous_id (b j)))).congr fun u => (h u).symm

/-- The determinant of the scalars. -/
theorem determinant_scalarLoop (t : unitInterval) :
    determinant (StrongUnitary.scalarLoop H t) =
      Circle.zpowMap (Module.finrank ℂ H) (Circle.loop 0 1 t) := by
  refine Subtype.ext ?_
  change LinearMap.det (((AddCircle.toCircle ((t : ℝ) : UnitAddCircle) : ℂ) •
    ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H) = _
  have h : ((AddCircle.toCircle ((t : ℝ) : UnitAddCircle) : ℂ) •
      ContinuousLinearMap.id ℂ H : H →L[ℂ] H).toLinearMap =
      (AddCircle.toCircle ((t : ℝ) : UnitAddCircle) : ℂ) • LinearMap.id := rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  change _ = ((Circle.exp (0 + (1 : ℤ) * t * (2 * Real.pi)) ^ (Module.finrank ℂ H : ℤ) :) : ℂ)
  rw [zpow_natCast, Circle.coe_pow, AddCircle.toCircle_apply_mk]
  congr 4
  push_cast
  ring

variable {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {EG : TopGSpace G}

/-- **Bundles of matrix algebras**: the class of a bundle of algebras of `n × n` matrices is killed
by `n`. -/
theorem finrank_zsmul_eq_zero (τ : CompactOperatorBundle G X H P)
    {c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3}
    (hc : HasTwistingClass τ EG c) : (Module.finrank ℂ H : ℤ) • c = 0 := by
  obtain ⟨ω, β, α, rfl, hβ, hα, h₁⟩ := hc.isLiftingClass
  obtain ⟨η, hη⟩ : ∃ η : singularCocyclesB ℤ Circle ℤ 1,
      η.1 (SingularSimplex.ofPath (Circle.loop 0 1)) = 1 := by
    obtain ⟨c, hc⟩ := (singularCohomologyOneCircle ℤ ℤ).surjective 1
    obtain ⟨η, rfl⟩ := singularCohomologyB.exists_mk_eq c
    exact ⟨η, (singularCohomologyOneCircle_mk η).symm.trans hc⟩
  let n : ℤ := (Module.finrank ℂ H : ℤ)
  have hn : singularCochainMap ℤ ℤ 1 (Circle.zpowMap n) η.1
      (SingularSimplex.ofPath (Circle.loop 0 1)) = n := by
    have h := singularCohomologyOneCircle_map_zpow ℤ ℤ n (Submodule.Quotient.mk η)
    rwa [singularCohomologyB.map_mk, singularCohomologyOneCircle_mk,
      singularCohomologyOneCircle_mk, hη, smul_eq_mul, mul_one] at h
  let δ := singularCochainMap ℤ ℤ 1 ((determinant (H := H)).comp .snd :
    C((borelConstruction EG).obj (gSpace G P τ.continuous_smul) × StrongUnitary H, Circle)) η.1
  have hδ : singularCoboundary ℤ _ ℤ 1 δ = 0 := by
    change singularCoboundary ℤ _ ℤ 1 (singularCochainMap ℤ ℤ 1 _ η.1) = 0
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 η.2, map_zero]
  have h : HasTwistingClass τ EG (Submodule.Quotient.mk (ω + n • ω)) :=
    ⟨hc.isUniversalFree, ω + n • ω, β + n • β, α + (n • α - δ), rfl, by
      rw [map_add, map_zsmul, hβ]
      exact ((map_add _ _ _).trans (congrArg _ (map_zsmul _ _ _))).symm, by
      rw [map_add, map_sub, map_zsmul, hδ, hα, map_add, map_add, map_zsmul, map_zsmul, smul_sub]
      abel, fun x => by
      have h₂ : δ (SingularSimplex.ofPath
          ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = n := by
        refine Eq.trans (congrArg η.1 ?_) hn
        refine (SingularSimplex.toSSet_map_ofPath _ _).trans
          (Eq.trans ?_ (SingularSimplex.toSSet_map_ofPath _ _).symm)
        refine SingularSimplex.ext_toMap fun z => ?_
        rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
        exact determinant_scalarLoop _
      simp [Pi.add_apply, Pi.sub_apply, h₁, h₂]⟩
  have h₃ : (Submodule.Quotient.mk ω : singularCohomologyB ℤ _ ℤ 3) + n • Submodule.Quotient.mk ω =
    Submodule.Quotient.mk ω := h.unique hc.isUniversalFree hc
  exact add_eq_left.1 h₃

end Finite

section Circle

open CircleUniversalSphere

/-- The loop once round the circle, on which the circle acts by conjugation. -/
def circleLoop (s : ℝ) : Conjugation Circle :=
  Conjugation.mk (Circle.exp (2 * Real.pi * s))

/-- The twisting has the monodromy `N` along the loop once round the circle. -/
def HasCircleMonodromy {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction Circle P]
    (τ : CompactOperatorBundle Circle (Conjugation Circle) H P) (N : ℤ) : Prop :=
  τ.HasLoopMonodromy (fun y : Unit → ℝ => Circle.exp (2 * Real.pi * y ())) circleLoop fun _ => N

/-- The map `(z, [x]) ↦ [x, z]` from the product of the circle and its classifying space. -/
noncomputable def circleProduct : C(Circle × Action.orbitSpace.obj space.obj,
    (borelConstruction space).obj (gSpace Circle (Conjugation Circle) continuous_smul)) where
  toFun p := Quot.map (fun x => (x, Conjugation.mk p.1))
    (fun _ _ ⟨g, hg⟩ => ⟨g, Prod.ext hg (mul_inv_cancel_comm g p.1)⟩) p.2
  continuous_toFun := productMap.continuous

/-- The integral over the circle: the pull-back to the product, and then the slant product with the
fundamental class of the circle. -/
def circleIntegral : singularCohomologyB ℤ ((borelConstruction space).obj
      (gSpace Circle (Conjugation Circle) continuous_smul)) ℤ 3 →ₗ[ℤ]
    singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ 2 :=
  (slantCircle _ 2).comp (singularCohomologyB.map ℤ ℤ 3 circleProduct)

/-- **The class on the circle.**  The integral over the circle of the class of a twisting with the
monodromy `N` is `N` times the first Chern class. -/
theorem circleIntegral_of_hasCircleMonodromy {H P : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P]
    [MulAction Circle P] (τ : CompactOperatorBundle Circle (Conjugation Circle) H P) (N : ℤ)
    (hN : HasCircleMonodromy τ N) (c : singularCohomologyB ℤ ((borelConstruction space).obj
      (gSpace Circle (Conjugation Circle) continuous_smul)) ℤ 3) (hc : HasTwistingClass τ space c) :
    circleIntegral c = N • chern := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := hN
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    ((S.proj_frame 0 ⟨le_rfl, zero_le_one⟩).trans
      (hγ.symm.trans (S.proj_frame 1 ⟨zero_le_one, le_rfl⟩).symm))
  obtain ⟨ω, β, α, rfl, hβ, hα⟩ := hc.isLiftingClass.exists_isLiftingCochain
    (isFrameAction_borelAct τ space)
  let D := productMap.comp (circleSweep (Action.orbitSpace.obj space.obj))
  have hD : homotopySlice D 1 = homotopySlice D 0 :=
    congrArg productMap.comp (homotopySlice_circleSweep _)
  change slantCircle (Action.orbitSpace.obj space.obj) 2
    (singularCohomologyB.map ℤ ℤ 3 productMap (Submodule.Quotient.mk ω)) = _
  refine (prismCohomology_comp productMap (homotopySlice_circleSweep _) hD 2 _).symm.trans ?_
  exact slant_eq_zsmul_chern (EG := space) (σ := .id Circle) (f := .id _) (fun _ _ => rfl) S
    hw.symm (fun _ _ => rfl) hD hβ hα fun y => by
      have h := hS S w hw.symm y
      rwa [Fintype.sum_unique] at h

/-- **Every integer occurs on the circle**: for each `N` some twisting of the circle has a class
whose integral over the circle is `N` times the first Chern class, which has infinite order. -/
theorem exists_hasTwistingClass_circle (N : ℤ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Type) (_ : TopologicalSpace P) (_ : MulAction Circle P)
      (τ : CompactOperatorBundle Circle (Conjugation Circle) H P) (c : _),
      HasTwistingClass τ space c ∧ circleIntegral c = N • chern := by
  have hfix (g : Circle) (x : Conjugation Circle) : g • x = x := mul_inv_cancel_comm g x
  let f := Winding.familyRep (-N) (.id Circle) continuous_id (X := Conjugation Circle)
    Conjugation.out continuous_id hfix
  let : TopologicalSpace f.Frames := FamilyRep.instTopologicalSpaceFrames f
  let : MulAction Circle f.Frames := FamilyRep.instMulActionFrames f
  have hγ : Continuous circleLoop :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hτ : HasCircleMonodromy f.twisting N := by
    have h := Winding.hasLoopMonodromy (-N) (.id Circle) continuous_id (X := Conjugation Circle)
      Conjugation.out continuous_id hfix (fun y : Unit → ℝ => Circle.exp (2 * Real.pi * y ()))
      (fun _ => 1) (fun y => by simp) circleLoop hγ (by simp [circleLoop]) fun t => rfl
    simpa [HasCircleMonodromy] using h
  obtain ⟨c, hc⟩ := exists_hasTwistingClass f.twisting isUniversalFree
  exact ⟨_, _, _, _, _, _, _, _, f.twisting, c, hc,
    circleIntegral_of_hasCircleMonodromy f.twisting N hτ c hc⟩

end Circle

end Supplements.TwistingClassSanity

end
