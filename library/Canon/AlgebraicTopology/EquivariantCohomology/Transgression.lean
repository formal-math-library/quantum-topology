/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Canon.AlgebraicTopology.EquivariantCohomology.BorelCohomology
import Canon.Lemmas.AlgebraicTopology.PrismCochain
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.Topology.GSpace.MapsToContractible
import Canon.Lemmas.Topology.GSpace.TwistedPath
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The transgression to the conjugation action

Let `G` be a topological group acting on itself by conjugation and let `EG` be a model of its
universal free space, `BG = EG / G`.  The homotopy orbit space `EG ×_G G` of the conjugation
action maps to the free loop space of `BG`: the class `[e, g]` goes to the loop made by a path in
`EG` from `e` to `g e`, chosen equivariantly in `(e, g)`.  A class of `BG` pulled back along the
evaluation of loops and integrated over the circle gives the transgression
`H^(n+1)(BG; ℤ) → H^n_G(G; ℤ)`; for `n = 3` it sends a level to the twisting of `G` that it
determines.

## Main definitions

* `AlgebraicTopology.slantCircle X n`: the slant product with the fundamental class of the circle.
* `AlgebraicTopology.freeLoopTransgression B n`: evaluation, then integration over the circle.
* `TopGSpace.conjugation G`: the group with its action on itself by conjugation.
* `TopGSpace.PathToTranslate EG`: an equivariant choice of paths from `e` to `g e`.
* `TopGSpace.transgression EG hEG n`: the transgression.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace AlgebraicTopology

/-- The once around loop of the circle, times the identity: `(t, x) ↦ (exp (2 π i t), x)`. -/
def circleSweep (X : Type u) [TopologicalSpace X] : C(unitInterval × X, Circle × X) :=
  ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩

/-- The sweep of the circle ends where it starts. -/
theorem homotopySlice_circleSweep (X : Type u) [TopologicalSpace X] :
    homotopySlice (circleSweep X) 1 = homotopySlice (circleSweep X) 0 :=
  ContinuousMap.ext fun _ => Prod.ext (by simp [homotopySlice, circleSweep]) rfl

/-- The sweep of the circle is a quotient map. -/
theorem isQuotientMap_circleSweep (X : Type u) [TopologicalSpace X] :
    Topology.IsQuotientMap (circleSweep X) := by
  let e : unitInterval → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have he : Continuous e := by fun_prop
  refine IsClosedMap.isQuotientMap (he.isProperMap.prodMap isProperMap_id).isClosedMap
    (circleSweep X).continuous fun p => ?_
  let s : ℝ := toIcoMod (one_pos (α := ℝ)) 0 (Complex.arg p.1 / (2 * Real.pi))
  have hs : s ∈ Set.Ico (0 : ℝ) 1 := by simpa [s] using toIcoMod_mem_Ico (one_pos (α := ℝ)) 0 (Complex.arg p.1 / (2 * Real.pi))
  refine ⟨(⟨s, hs.1, hs.2.le⟩, p.2), Prod.ext ?_ rfl⟩
  change Circle.exp (2 * Real.pi * s) = p.1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s = Complex.arg p.1 / (2 * Real.pi) - m :=
    ⟨toIcoDiv (one_pos (α := ℝ)) 0 (Complex.arg p.1 / (2 * Real.pi)), by simp [s, toIcoMod]⟩
  rw [hm, show 2 * Real.pi * (Complex.arg p.1 / (2 * Real.pi) - m) =
      Complex.arg p.1 - m * (2 * Real.pi) by field_simp, sub_eq_add_neg, Circle.exp_add,
    Circle.exp_neg, Circle.exp_int_mul_two_pi, inv_one, mul_one, Circle.exp_arg]

/-- A family of paths with equal ends factors through the sweep of the circle. -/
theorem factorsThrough_circleSweep {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(unitInterval × X, Y)) (hh : ∀ x, h (1, x) = h (0, x)) {a b : unitInterval × X}
    (e : circleSweep X a = circleSweep X b) : h a = h b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  obtain ⟨e₁, rfl⟩ : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ∧ x = y :=
    Prod.ext_iff.1 e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e₁
  have hm' : (s : ℝ) = t + m := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ hpi ?_
    rw [hm]; ring
  have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
  have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ m)
  have h2 : m ≤ 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
  interval_cases m <;> push_cast at hm'
  · rw [show s = 0 from Subtype.ext (by change (s : ℝ) = 0; linarith),
      show t = 1 from Subtype.ext (by change (t : ℝ) = 1; linarith), hh]
  · rw [show s = t from Subtype.ext (by linarith)]
  · rw [show s = 1 from Subtype.ext (by change (s : ℝ) = 1; linarith),
      show t = 0 from Subtype.ext (by change (t : ℝ) = 0; linarith), hh]

/-- The loops made by a family of paths with equal ends: the map `X → C(S¹, Y)` whose value at
`x` takes `exp (2 π i t)` to `h (t, x)`. -/
def loopsOfPaths {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(unitInterval × X, Y)) (hh : ∀ x, h (1, x) = h (0, x)) : C(X, C(Circle, Y)) :=
  ((isQuotientMap_circleSweep X).lift h fun _ _ e => factorsThrough_circleSweep h hh e).comp
    ⟨Prod.swap, continuous_swap⟩ |>.curry

/-- The loop of `x` at `exp (2 π i t)` is the path of `x` at `t`. -/
theorem loopsOfPaths_circleExp {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(unitInterval × X, Y)) (hh : ∀ x, h (1, x) = h (0, x)) (x : X) (t : unitInterval) :
    loopsOfPaths h hh x (Circle.exp (2 * Real.pi * t)) = h (t, x) :=
  congrArg (fun k : C(unitInterval × X, Y) => k (t, x))
    ((isQuotientMap_circleSweep X).lift_comp h fun _ _ e => factorsThrough_circleSweep h hh e)

/-- The slant product with the fundamental class of the circle,
`H^(n+1)(S¹ × X; ℤ) → H^n(X; ℤ)`, the integration over the circle: the class of a cocycle `φ`
goes to that of `σ ↦ φ (z × σ)`, `z` the loop once around counterclockwise and `×` the prism. -/
def slantCircle (X : Type u) [TopologicalSpace X] (n : ℕ) :
    singularCohomologyB ℤ (Circle × X) ℤ (n + 1) →ₗ[ℤ] singularCohomologyB ℤ X ℤ n :=
  prismCohomology (circleSweep X) (homotopySlice_circleSweep X) n

/-- The transgression to the free loop space, `H^(n+1)(B; ℤ) → H^n(LB; ℤ)`: the pull-back along
the evaluation `S¹ × LB → B`, `(z, γ) ↦ γ z`, followed by the integration over the circle. -/
def freeLoopTransgression (B : Type u) [TopologicalSpace B] (n : ℕ) :
    singularCohomologyB ℤ B ℤ (n + 1) →ₗ[ℤ] singularCohomologyB ℤ C(Circle, B) ℤ n :=
  (slantCircle C(Circle, B) n).comp
    (singularCohomologyB.map ℤ ℤ (n + 1)
      ⟨fun p : Circle × C(Circle, B) => p.2 p.1, continuous_snd.eval continuous_fst⟩)

end AlgebraicTopology

namespace TopGSpace

open AlgebraicTopology ContinuousMap unitInterval

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The group `G` with its action on itself by conjugation, `g · x = g x g⁻¹`. -/
def conjugation : TopGSpace G :=
  ⟨{  V := TopCat.of G
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun x => g * x * g⁻¹, by fun_prop⟩
          map_one' := TopCat.ext fun x : G => show 1 * x * 1⁻¹ = x by simp
          map_mul' g h := TopCat.ext fun x : G =>
            show g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ by simp [mul_assoc] } },
    show Continuous fun p : G × G => p.1 * p.2 * p.1⁻¹ by fun_prop⟩

variable {G} (EG : TopGSpace G)

omit [IsTopologicalGroup G] in
/-- The action of a product in `G` is the composite of the actions. -/
theorem smul_smul_apply (g h : G) (x : EG.obj.V) :
    (EG.obj.ρ g).hom ((EG.obj.ρ h).hom x) = (EG.obj.ρ (g * h)).hom x := by
  rw [map_mul, End.mul_def, ConcreteCategory.comp_apply]

omit [IsTopologicalGroup G] in
/-- The projection to the space of orbits of a diagonal action is an open quotient map. -/
theorem isOpenQuotientMap_diagonalOrbit (A : TopGSpace G) :
    IsOpenQuotientMap (fun p : EG.obj.V × A.obj.V =>
      (Quot.mk _ p : (borelConstruction EG).obj A)) := by
  refine ⟨Quot.exists_rep, continuous_quot_mk, fun U hU =>
    isQuotientMap_quot_mk.isOpen_preimage.1 ?_⟩
  let r := fun p q : EG.obj.V × A.obj.V =>
    ∃ g : G, ((EG.obj.ρ g).hom p.1, (A.obj.ρ g).hom p.2) = q
  have hr : Equivalence r := by
    refine ⟨fun p => ⟨1, ?_⟩, fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, ?_⟩,
      fun {p q s} ⟨g, hg⟩ ⟨k, hk⟩ => ⟨k * g, ?_⟩⟩
    · simp only [map_one, End.one_def, TopCat.hom_id, ContinuousMap.id_apply]
    · subst hg
      simp only [smul_smul_apply, inv_mul_cancel, map_one, End.one_def, TopCat.hom_id,
        ContinuousMap.id_apply]
    · subst hg hk
      simp only [smul_smul_apply]
  have e : Quot.mk r ⁻¹' (Quot.mk r '' U) =
      ⋃ g : G, (fun p : EG.obj.V × A.obj.V =>
        ((EG.obj.ρ g).hom p.1, (A.obj.ρ g).hom p.2)) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Quot.eq, hr.eqvGen_iff]
    exact ⟨fun ⟨q, hq, h⟩ => by
        obtain ⟨g, rfl⟩ := hr.symm h
        exact ⟨g, hq⟩,
      fun ⟨g, hg⟩ => ⟨_, hg, hr.symm ⟨g, rfl⟩⟩⟩
  change IsOpen (Quot.mk r ⁻¹' (Quot.mk r '' U))
  rw [e]
  exact isOpen_iUnion fun g => hU.preimage (by fun_prop)

/-- The choices of paths in `EG` from `e` to `g e`, for every point `e` and every `g`, continuous
in `(e, g)` and equivariant, `G` acting on itself by conjugation. -/
def PathToTranslate : Type u :=
  {p : C(I × (EG.obj.V × G), EG.obj.V) //
    (∀ e g, p (0, e, g) = e) ∧ (∀ e g, p (1, e, g) = (EG.obj.ρ g).hom e) ∧
      ∀ (k : G) t e g, p (t, (EG.obj.ρ k).hom e, k * g * k⁻¹) = (EG.obj.ρ k).hom (p (t, e, g))}

/-- The paths of a choice. -/
def PathToTranslate.path {EG : TopGSpace G} (R : PathToTranslate EG) :
    C(I × (EG.obj.V × G), EG.obj.V) :=
  R.1

omit [IsTopologicalGroup G] in
/-- The paths start at `e`. -/
theorem PathToTranslate.path_zero {EG : TopGSpace G} (R : PathToTranslate EG) (e : EG.obj.V)
    (g : G) : R.path (0, e, g) = e :=
  R.2.1 e g

omit [IsTopologicalGroup G] in
/-- The paths end at `g e`. -/
theorem PathToTranslate.path_one {EG : TopGSpace G} (R : PathToTranslate EG) (e : EG.obj.V)
    (g : G) : R.path (1, e, g) = (EG.obj.ρ g).hom e :=
  R.2.2.1 e g

omit [IsTopologicalGroup G] in
/-- The choice is equivariant. -/
theorem PathToTranslate.path_smul {EG : TopGSpace G} (R : PathToTranslate EG) (k : G) (t : I)
    (e : EG.obj.V) (g : G) :
    R.path (t, (EG.obj.ρ k).hom e, k * g * k⁻¹) = (EG.obj.ρ k).hom (R.path (t, e, g)) :=
  R.2.2.2 k t e g

/-- The maps `G → EG`, with `k` acting by `f ↦ (g ↦ k f (k⁻¹ g k))`. -/
def mapsFromGroup [LocallyCompactSpace G] : TopGSpace G :=
  ⟨{  V := TopCat.of C(G, EG.obj.V)
      ρ :=
        { toFun k := TopCat.ofHom
            ⟨fun f => ⟨fun g => (EG.obj.ρ k).hom (f (k⁻¹ * g * k)), by fun_prop⟩,
              continuous_of_continuous_uncurry _ ((EG.obj.ρ k).hom.continuous.comp
                (continuous_fst.eval ((continuous_const.mul continuous_snd).mul continuous_const)))⟩
          map_one' := TopCat.ext fun f : C(G, EG.obj.V) => ContinuousMap.ext fun g => by
            change (EG.obj.ρ 1).hom (f (1⁻¹ * g * 1)) = f g
            simp
          map_mul' k l := TopCat.ext fun f : C(G, EG.obj.V) => ContinuousMap.ext fun g => by
            change (EG.obj.ρ (k * l)).hom (f ((k * l)⁻¹ * g * (k * l))) =
              (EG.obj.ρ k).hom ((EG.obj.ρ l).hom (f (l⁻¹ * (k⁻¹ * g * k) * l)))
            rw [smul_smul_apply]
            simp [mul_assoc] } },
    show Continuous fun p : G × C(G, EG.obj.V) =>
        (⟨fun g => (EG.obj.ρ p.1).hom (p.2 (p.1⁻¹ * g * p.1)), by fun_prop⟩ : C(G, EG.obj.V)) from
      continuous_of_continuous_uncurry _ (EG.property.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).eval
            (((continuous_fst.comp continuous_fst).inv.mul continuous_snd).mul
              (continuous_fst.comp continuous_fst)))))⟩

/-- A universal free space of a locally compact group has equivariant paths from `e` to `g e`:
the two maps `e ↦ (g ↦ e)` and `e ↦ (g ↦ g e)` to the maps `G → EG` are equivariantly
homotopic. -/
theorem nonempty_pathToTranslate [LocallyCompactSpace G] (hEG : IsUniversalFree G EG) :
    Nonempty (PathToTranslate EG) := by
  have := hEG.2
  have : ContractibleSpace (mapsFromGroup EG).obj.V :=
    ContinuousMap.contractibleSpace_of_contractibleSpace (A := G) (Y := EG.obj.V)
  let f₀ : EG ⟶ mapsFromGroup EG := ObjectProperty.homMk
    ⟨TopCat.ofHom (Y := TopCat.of C(G, EG.obj.V))
      ⟨fun e => ContinuousMap.const G e, continuous_of_continuous_uncurry _ continuous_fst⟩,
      fun _ => rfl⟩
  let f₁ : EG ⟶ mapsFromGroup EG := ObjectProperty.homMk
    ⟨TopCat.ofHom (Y := TopCat.of C(G, EG.obj.V))
      ⟨fun e => ⟨fun g => (EG.obj.ρ g).hom e,
          EG.property.comp (continuous_id.prodMk continuous_const)⟩,
        continuous_of_continuous_uncurry _
          (EG.property.comp (continuous_snd.prodMk continuous_fst))⟩,
      fun k => TopCat.ext fun e => ContinuousMap.ext fun g => by
        change (EG.obj.ρ g).hom ((EG.obj.ρ k).hom e) =
          (EG.obj.ρ k).hom ((EG.obj.ρ (k⁻¹ * g * k)).hom e)
        simp only [smul_smul_apply]
        simp [mul_assoc]⟩
  obtain ⟨H, h₀, h₁, hH⟩ := hEG.1.exists_homotopy f₀ f₁
  let F : C(I × EG.obj.V, C(G, EG.obj.V)) := H
  exact ⟨⟨⟨fun p => F (p.1, p.2.1) p.2.2,
      (F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).eval
        (continuous_snd.comp continuous_snd)⟩,
    fun e g => congrArg (fun f : C(G, EG.obj.V) => f g) (h₀ e),
    fun e g => congrArg (fun f : C(G, EG.obj.V) => f g) (h₁ e),
    fun k t e g => by
      refine (congrArg (fun f : C(G, EG.obj.V) => f (k * g * k⁻¹)) (hH k t e)).trans ?_
      let f : C(G, EG.obj.V) := F (t, e)
      change (EG.obj.ρ k).hom (f (k⁻¹ * (k * g * k⁻¹) * k)) = (EG.obj.ρ k).hom (f g)
      rw [show k⁻¹ * (k * g * k⁻¹) * k = g by group]⟩⟩

variable {EG} (R : PathToTranslate EG)

/-- The image in `BG` of the chosen paths, a family of paths on `EG ×_G G`. -/
def PathToTranslate.orbitPath :
    C(I × (borelConstruction EG).obj (conjugation G), Action.orbitSpace.obj EG.obj) where
  toFun z := Quot.lift (fun p : EG.obj.V × G => Action.orbitProjection EG.obj (R.path (z.1, p)))
    (fun p q ⟨k, hk⟩ => by
      obtain rfl : ((EG.obj.ρ k).hom p.1, k * p.2 * k⁻¹) = q := hk
      rw [R.path_smul]
      exact Quot.sound ⟨k, rfl⟩) z.2
  continuous_toFun := by
    refine ((IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_diagonalOrbit EG (conjugation G))).isQuotientMap.continuous_iff).2 ?_
    exact (Action.orbitProjection EG.obj).hom.continuous.comp R.path.continuous

/-- The two ends of each of these paths agree, as `e` and `g e` have one image in `BG`. -/
theorem PathToTranslate.orbitPath_one (x : (borelConstruction EG).obj (conjugation G)) :
    R.orbitPath (1, x) = R.orbitPath (0, x) :=
  Quot.inductionOn x fun p => (Quot.sound ⟨p.2,
    (congrArg (EG.obj.ρ p.2).hom (R.path_zero p.1 p.2)).trans (R.path_one p.1 p.2).symm⟩).symm

/-- The loop of a class `[e, g]`: the image in `BG` of the path from `e` to `g e`, as a map of
the circle. -/
def PathToTranslate.loop :
    C((borelConstruction EG).obj (conjugation G), C(Circle, Action.orbitSpace.obj EG.obj)) :=
  loopsOfPaths R.orbitPath R.orbitPath_one

/-- The loops of two choices of paths are homotopic: both choices are maps of `EG` to the
families of paths with the end the translate of the start, a contractible space with an action
of `G`, so they are equivariantly homotopic. -/
theorem PathToTranslate.loop_homotopic [LocallyCompactSpace G] (hEG : IsUniversalFree G EG)
    (R' : PathToTranslate EG) : R.loop.Homotopic R'.loop := by
  have := hEG.2
  let T : C(G × EG.obj.V, EG.obj.V) := ⟨fun p => (EG.obj.ρ p.1).hom p.2, EG.property⟩
  let J : C((G × TwistedPath T) × (I × G), EG.obj.V) :=
    ⟨fun z => (EG.obj.ρ z.1.1).hom (z.1.2.1 (z.2.1, z.1.1⁻¹ * z.2.2 * z.1.1)),
      EG.property.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
          ((continuous_fst.comp continuous_snd).prodMk
            (((continuous_fst.comp continuous_fst).inv.mul
              (continuous_snd.comp continuous_snd)).mul (continuous_fst.comp continuous_fst)))))⟩
  have hJ : ∀ (k : G) (γ : TwistedPath T) (g : G),
      J.curry (k, γ) (1, g) = T (g, J.curry (k, γ) (0, g)) := fun k γ g => by
    change (EG.obj.ρ k).hom (γ.1 (1, k⁻¹ * g * k)) =
      (EG.obj.ρ g).hom ((EG.obj.ρ k).hom (γ.1 (0, k⁻¹ * g * k)))
    rw [γ.2 (k⁻¹ * g * k)]
    change (EG.obj.ρ k).hom ((EG.obj.ρ (k⁻¹ * g * k)).hom _) = _
    simp only [smul_smul_apply]
    simp [mul_assoc]
  let act : C(G × TwistedPath T, TwistedPath T) :=
    ⟨fun p => ⟨J.curry p, hJ p.1 p.2⟩, J.curry.continuous.subtype_mk _⟩
  let Z : TopGSpace G :=
    ⟨{  V := TopCat.of (TwistedPath T)
        ρ :=
          { toFun k := TopCat.ofHom (act.curry k)
            map_one' := TopCat.ext fun γ : TwistedPath T =>
              Subtype.ext (ContinuousMap.ext fun q => by
                change (EG.obj.ρ 1).hom (γ.1 (q.1, 1⁻¹ * q.2 * 1)) = γ.1 q
                simp)
            map_mul' k l := TopCat.ext fun γ : TwistedPath T =>
              Subtype.ext (ContinuousMap.ext fun q => by
                change (EG.obj.ρ (k * l)).hom (γ.1 (q.1, (k * l)⁻¹ * q.2 * (k * l))) =
                  (EG.obj.ρ k).hom ((EG.obj.ρ l).hom (γ.1 (q.1, l⁻¹ * (k⁻¹ * q.2 * k) * l)))
                rw [smul_smul_apply]
                simp [mul_assoc]) } },
      show Continuous fun p : G × TwistedPath T => act p from act.continuous⟩
  have : ContractibleSpace Z.obj.V := TwistedPath.contractibleSpace T
  let φ : PathToTranslate EG → (EG ⟶ Z) := fun S => ObjectProperty.homMk
    ⟨TopCat.ofHom (Y := TopCat.of (TwistedPath T))
      ⟨fun e => ⟨(S.path.comp ⟨fun z : EG.obj.V × (I × G) => (z.2.1, z.1, z.2.2),
          by fun_prop⟩).curry e, fun g =>
          (S.path_one e g).trans (congrArg (EG.obj.ρ g).hom (S.path_zero e g)).symm⟩,
        (S.path.comp ⟨fun z : EG.obj.V × (I × G) => (z.2.1, z.1, z.2.2),
          by fun_prop⟩).curry.continuous.subtype_mk _⟩,
      fun k => TopCat.ext fun e => Subtype.ext (ContinuousMap.ext fun q => by
        change S.path (q.1, (EG.obj.ρ k).hom e, q.2) =
          (EG.obj.ρ k).hom (S.path (q.1, e, k⁻¹ * q.2 * k))
        rw [← S.path_smul k q.1 e (k⁻¹ * q.2 * k)]
        simp [mul_assoc])⟩
  obtain ⟨H, h₀, h₁, hH⟩ := hEG.1.exists_homotopy (φ R) (φ R')
  let F : C(I × EG.obj.V, TwistedPath T) := H
  -- the family of loops of the homotopy
  let P : I × (I × (EG.obj.V × G)) → Action.orbitSpace.obj EG.obj := fun z =>
    Action.orbitProjection EG.obj ((F (z.2.1, z.2.2.1)).1 (z.1, z.2.2.2))
  let B := (borelConstruction EG).obj (conjugation G)
  let K : I × (I × B) → Action.orbitSpace.obj EG.obj := fun z =>
    Quot.lift (fun p : EG.obj.V × G => P (z.1, z.2.1, p)) (fun p q ⟨k, hk⟩ => by
      obtain rfl : ((EG.obj.ρ k).hom p.1, k * p.2 * k⁻¹) = q := hk
      have e : F (z.2.1, (EG.obj.ρ k).hom p.1) = (Z.obj.ρ k).hom (F (z.2.1, p.1)) :=
        hH k z.2.1 p.1
      change Action.orbitProjection EG.obj _ = Action.orbitProjection EG.obj _
      rw [e]
      refine Quot.sound ⟨k, ?_⟩
      change _ = (EG.obj.ρ k).hom ((F (z.2.1, p.1)).1 (z.1, k⁻¹ * (k * p.2 * k⁻¹) * k))
      simp [mul_assoc]) z.2.2
  have hK : Continuous K := by
    refine ((IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_diagonalOrbit EG (conjugation G)))).isQuotientMap.continuous_iff).2 ?_
    exact (Action.orbitProjection EG.obj).hom.continuous.comp
      ((continuous_subtype_val.comp (F.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).eval
          (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hends : ∀ x, K (1, x) = K (0, x) := fun x => by
    obtain ⟨s, b⟩ := x
    induction b using Quot.ind with
    | mk p => exact (Quot.sound ⟨p.2, ((F (s, p.1)).2 p.2).symm⟩).symm
  let L := loopsOfPaths ⟨K, hK⟩ hends
  have hL : ∀ (S : PathToTranslate EG) (s : I),
      (∀ e, F (s, e) = (φ S).hom.hom e) → ∀ b, L (s, b) = S.loop b := fun S s hS b => by
    refine ContinuousMap.ext fun w => ?_
    obtain ⟨⟨t, y⟩, hw⟩ := (isQuotientMap_circleSweep B).surjective (w, b)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hw
    change L (s, y) (Circle.exp (2 * Real.pi * t)) = S.loop y (Circle.exp (2 * Real.pi * t))
    rw [PathToTranslate.loop, loopsOfPaths_circleExp, loopsOfPaths_circleExp]
    induction y using Quot.ind with
    | mk p => exact congrArg (fun γ : TwistedPath T =>
        Action.orbitProjection EG.obj (γ.1 (t, p.2))) (hS p.1)
  exact ⟨{ toContinuousMap := L
           map_zero_left := hL R 0 h₀
           map_one_left := hL R' 1 h₁ }⟩

/-- The transgression `H^(n+1)(BG; ℤ) → H^n_G(G; ℤ)` to the conjugation action, where
`H^n_G(G; ℤ) = H^n(EG ×_G G; ℤ)`: a class is pulled back along the evaluation `S¹ × LBG → BG`,
slanted with the fundamental class of the circle, and carried to `EG ×_G G` along the standard
map `EG ×_G G → LBG`, which takes `[e, g]` to the image of a path from `e` to `g e` and is a weak
homotopy equivalence (`Supplements.isWeakHomotopyEquiv_loop`); all choices of the paths give
one transgression (`TopGSpace.transgression_eq`).  For `n = 3` it takes a level `λ` to the
twisting `τ(λ)` that it determines.

See more: standard textbooks
Convention: any degree n, levels are n = 3; G any locally compact topological group, EG any model; the standard equivalence enters as the map [e, g] ↦ loop of an equivariantly chosen path e → g e, any choice giving one transgression; the circle is the first factor and counterclockwise. -/
def transgression [LocallyCompactSpace G] (EG : TopGSpace G) (hEG : IsUniversalFree G EG) (n : ℕ) :
    singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (n + 1) →ₗ[ℤ]
      singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation G)) ℤ n :=
  (singularCohomologyB.map ℤ ℤ n (Classical.choice (nonempty_pathToTranslate EG hEG)).loop).comp
    (freeLoopTransgression (Action.orbitSpace.obj EG.obj) n)

/-- The transgression computed with any equivariant choice of paths. -/
theorem transgression_eq [LocallyCompactSpace G] (EG : TopGSpace G) (hEG : IsUniversalFree G EG)
    (n : ℕ) (R : PathToTranslate EG) :
    transgression EG hEG n =
      (singularCohomologyB.map ℤ ℤ n R.loop).comp
        (freeLoopTransgression (Action.orbitSpace.obj EG.obj) n) := by
  rw [transgression,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ n (R.loop_homotopic hEG _).symm]

end TopGSpace
