import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor.Sanity
import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating
import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Sanity
import Canon.Lemmas.ComplementaryLemmas.WSpace.Adjunction
import Canon.Lemmas.ComplementaryLemmas.WSpace.IdentityFunctor
import Canon.Lemmas.ComplementaryLemmas.WSpace.SuspensionLambda
import Canon.Models.CirclePair

/-!
# Tests for free W-spaces, the map `λ` and the generating set `K`

* Free W-spaces (`WSpace.FreeOn`): for a locally compact Hausdorff based space `K` there is one on
  `K` at every `A`, its value at `B` is `W(A, B) ∧ K`, and it is unique up to isomorphism.  At `S⁰`
  the wedge of countably many copies of the inclusion is free.
* The map `λ` (`WSpace.suspensionLambda`) sends `f ∧ v` to `a ↦ f(a ∧ v)`; composition with it is
  `σ̃`, and other choices give an isomorphic map.  At `S⁰` it is the evaluation `W(S¹, B) ∧ S¹ → B`.
* The prespectra `{Sⁿ ∧ A}` for `A = S⁰` and `A = S¹`, and `X[A]` there.
* The sets `I` and `J`, skeletons of `W`, and the members of `K`.
-/

section

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval PointedTop MatrixGroupSpectrum

noncomputable section

namespace WSpace.AbsoluteStableSanity

variable (hS : ∀ n, IsFiniteCW ((sphere ℝ).level n))

section Lambda

variable {A B : FiniteCW.{0}} (φ : Pairing A.obj ((sphere ℝ).level 1) B.obj)
  (P : FreeOn B ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0))

/-- `λ_A^*` is `σ̃`: for `f : F_AS⁰ → Y` (i.e. `y = f(η(1)) ∈ Y(A)`), `f ∘ λ_A` sends `η(v)` to
`σ(y, v) ∈ Y(ΣA)`. Catches `λ_A` built on the basepoint `∞ ∈ S⁰` (the zero map).
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem lambda_comp_unit {Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))}
    (f : Q.obj ⟶ Y) (v : (sphere ℝ).level 1) :
    ((lambda φ P Q ≫ f).hom.app B).1 (P.unit.1 v) = (Y.assembly φ).toFun
      ((f.hom.app A).1 (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) v :=
  (congrArg (f.hom.app B).1 (congrArg (fun g : (sphere ℝ).level 1 ⟶ Q.obj.obj B => g.1 v)
    (P.lift_unit ((Q.obj.assembly φ).swap.slice
      (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))))).trans
    (congrArg (fun g : Q.obj.obj A ⟶ Y.obj B =>
      g.1 (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))
      (f.hom.naturality (ObjectProperty.homMk (φ.slice v))))

/-- `λ_A` is the only map `F_{ΣA}S¹ → F_AS⁰` sending `η(v)` to `σ(η(1), v)`.
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem lambda_unique (g : P.obj ⟶ Q.obj) (hg : ∀ v, (g.hom.app B).1 (P.unit.1 v) =
    (Q.obj.assembly φ).toFun (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v) :
    g = lambda φ P Q :=
  P.lift_unique _ g (Subtype.ext (ContinuousMap.ext hg))

/-- Degenerate: the extension of the unit `η : K → (F_A K)(A)` itself is the identity of `F_A K`.
Catches free objects without unique extension.
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem freeOn_lift_unit {A : FiniteCW.{0}} {K : PointedTop.{0}} (R : FreeOn A K) :
    R.lift R.unit = 𝟙 R.obj :=
  (R.lift_unique R.unit (𝟙 R.obj)
    (by simp only [InducedCategory.id_hom, NatTrans.id_app, Category.comp_id])).symm

end Lambda

/-- The case `A = S⁰` (`ΣS⁰ = S¹` by the sphere pairing `S⁰ ∧ S¹ → S¹`): `λ_{S⁰}^*` is the
structure map `Y(S⁰) ∧ S¹ → Y(S¹)` of the underlying prespectrum `Y(S)`, as for `λ₀` of §8.
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem lambda_sphereZero (P : FreeOn ⟨_, hS 1⟩ ((sphere ℝ).level 1))
    (Q : FreeOn ⟨_, hS 0⟩ ((sphere ℝ).level 0))
    {Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))} (f : Q.obj ⟶ Y)
    (v : (sphere ℝ).level 1) :
    ((lambda ((sphere ℝ).σPairing 0 1 1 rfl) P Q ≫ f).hom.app ⟨_, hS 1⟩).1 (P.unit.1 v) =
      (evS Y hS).σ 0 1 1 rfl
        ((f.hom.app ⟨_, hS 0⟩).1 (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) v :=
  lambda_comp_unit _ P Q f v

/-- `{Sⁿ ∧ S⁰} = {Sⁿ}`, the sphere prespectrum. -/
noncomputable def sphereZeroSuspension : SuspensionPrespectrum ⟨(sphere ℝ).level 0, hS 0⟩ where
  spec := toPrespectrum.obj (sphere ℝ)
  isFiniteCW := hS
  smash := smashZeroPairing
  isUniversal := smashZeroPairing_isUniversal
  σ_smash _ _ _ a _ := by cases a <;> rfl

/-- `X[S⁰] = UX`, the underlying prespectrum `{X(Sⁿ)}` of `X`.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
theorem bracket_sphereZero (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) :
    bracket X (sphereZeroSuspension hS) = toPrespectrum.obj (evS X hS) :=
  rfl

/-- `σ[S⁰]ₙ : X(Sⁿ) ∧ S⁰ → X(Sⁿ)` is `x ∧ 1 ↦ x`. Catches a comparison not built on `Sⁿ ∧ A`.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
theorem bracketComparison_sphereZero (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (n : ℕ) (x : (evS X hS).X n) :
    (bracketComparison hS X (sphereZeroSuspension hS) n).toFun x
      ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = x :=
  congrArg (fun φ => φ.1 x) (X.map_id (⟨_, hS n⟩ : FiniteCW.{0}))

/-- `σ[A]` is a map of prespectra: `σ[A]ₙ₊ₘ(σ(x, v) ∧ a) = σ(σ[A]ₙ(x ∧ a), v)`.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
theorem bracketComparison_σ (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) (n m : ℕ)
    (x : (evS X hS).X n) (a : A.obj) (v : OnePoint (Fin m → ℝ)) :
    (bracketComparison hS X E (n + m)).toFun ((evS X hS).σ n m (n + m) rfl x v) a =
      (bracket X E).σ n m (n + m) rfl ((bracketComparison hS X E n).toFun x a) v := by
  have hc : ∀ {K L M : FiniteCW.{0}} (f : K.obj ⟶ L.obj) (g : L.obj ⟶ M.obj) (y : X.obj K),
      (X.map (ObjectProperty.homMk g)).1 ((X.map (ObjectProperty.homMk f)).1 y) =
        (X.map (ObjectProperty.homMk (f ≫ g))).1 y := fun f g y =>
    (congrArg (fun φ => φ.1 y) (X.map_comp (ObjectProperty.homMk f) (ObjectProperty.homMk g))).symm
  exact (hc (K := ⟨_, hS n⟩) (L := ⟨_, hS (n + m)⟩) (M := ⟨_, E.isFiniteCW (n + m)⟩) _ _ x).trans
    ((congrArg (fun f => (X.map (ObjectProperty.homMk f)).1 x)
      (Subtype.ext (ContinuousMap.ext fun u => (E.σ_smash n m u a v).symm))).trans
      (hc (K := ⟨_, hS n⟩) (L := ⟨_, E.isFiniteCW n⟩) (M := ⟨_, E.isFiniteCW (n + m)⟩)
        _ _ x).symm)

/-- The pairings `Sⁿ ∧ A → Eₙ` are jointly epimorphic: based maps out of `Eₙ` agreeing on every
`u ∧ a` are equal.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
theorem smash_ext {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) (n : ℕ) {N : PointedTop.{0}}
    (g g' : E.spec.level n ⟶ N)
    (h : ∀ u a, g.1 ((E.smash n).toFun u a) = g'.1 ((E.smash n).toFun u a)) : g = g' := by
  obtain ⟨g₀, -, hg₀⟩ := E.isUniversal n N ((E.smash n).postcomp g)
  exact (hg₀ g fun _ _ => rfl).trans (hg₀ g' fun u a => (h u a).symm).symm

section GeneratingSet

variable (Sk : Set FiniteCW.{0}) (T : Tensor) (E : ∀ A, SuspensionPrespectrum A)
  (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1)) (Q : ∀ A, FreeOn A ((sphere ℝ).level 0))
  (F : FiniteCW.{0} → TopCat.{0} ⥤ InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
  (adj : ∀ A, F A ⊣ eval A)

/-- `FJ ⊆ K`. Catches `K` taken as the maps `k_A □ i` alone.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem relativeGenerating_le (Igen : MorphismProperty CompHaus.{0})
    (Jgen : MorphismProperty TopCat.{0}) :
    generatingMapsOn eval Sk F adj Jgen ≤
      absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj Igen Jgen :=
  le_sup_left

/-- `k_A □ i ∈ K` for `A ∈ Sk`, `k_A` the free end (`1`) of a mapping cylinder glued at `0`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pushoutProduct_mem (Igen : MorphismProperty CompHaus.{0})
    (Jgen : MorphismProperty TopCat.{0}) (A : FiniteCW.{0})
    (hA : A ∈ Sk) (M : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (inl : _ ⟶ M) (inr : (Q A).obj ⟶ M)
    (h : IsPushout (T.endInclusion (P A).obj 0) (lambda ((E A).smash 1).swap (P A) (Q A)) inl inr)
    {K L : CompHaus.{0}} (i : K ⟶ L) (hi : Igen i)
    (po : T.obj.PushoutObjObj (T.endInclusion (P A).obj 1 ≫ inl) i) :
    absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj Igen Jgen po.ι :=
  Or.inr ⟨A, hA, M, inl, inr, h, K, L, i, hi, po, rfl⟩

/-- Degenerate: for the empty skeleton, `K` is empty.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem absoluteGenerating_empty (Igen : MorphismProperty CompHaus.{0})
    (Jgen : MorphismProperty TopCat.{0}) :
    absoluteGeneratingAcyclicQCofibrations ∅ T E P Q F adj Igen Jgen ≤ ⊥ := by
  rintro _ _ f (⟨c, hc, -⟩ | ⟨A, hA, -⟩)
  · exact (hc : False).elim
  · exact (hA : False).elim

/-- The end inclusion is `x ↦ x ∧ t` levelwise (through `(X ∧ I₊)(B) ≅ X(B) ∧ I₊`, `I` compact).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem levelHomeo_endInclusion (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (t : I) (B : FiniteCW.{0}) (x : X.obj B) :
    T.levelHomeo X _ B (((T.endInclusion X t).hom.app B).1 x) =
      SmashProduct.mk _ _ x (Sum.inl t) := by
  change T.levelHomeo X _ B ((((T.obj.obj X).map _).hom.app B).1
    (((T.unit.hom.app X).hom.app B).1 x)) = _
  rw [T.levelHomeo_mapRight, T.levelHomeo_unit]
  rfl

end GeneratingSet

section PrintedK

/-- `λ_A^*` is `σ̃ : X(A) → ΩX(ΣA)` at `ΣA = A ∧ S¹`: for `f : F_AS⁰ → Y` (`y = f(η(1))`),
`f ∘ λ_A` sends `η(v)` to `σ(y, v) ∈ Y(ΣA)`, `σ` the assembly along the universal pairing
`A ∧ S¹ → ΣA`. Catches `λ_A` built along another pairing `A ∧ S¹ → ΣA` (e.g. the constant one).
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem suspensionLambda_comp_unit {A : FiniteCW.{0}} (E : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0))
    {Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))}
    (f : Q.obj ⟶ Y) (v : (sphere ℝ).level 1) :
    ((suspensionLambda E P Q ≫ f).hom.app E.suspension).1 (P.unit.1 v) =
      (Y.assembly (E.smash 1).swap).toFun
        ((f.hom.app A).1 (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) v :=
  lambda_comp_unit _ P Q f v

/-- `λ_A` is the only map `F_{ΣA}S¹ → F_AS⁰` sending `η(v)` to `σ(η(1), v)`.
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
theorem suspensionLambda_unique {A : FiniteCW.{0}} (E : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0))
    (g : P.obj ⟶ Q.obj) (hg : ∀ v, (g.hom.app E.suspension).1 (P.unit.1 v) =
      (Q.obj.assembly (E.smash 1).swap).toFun
        (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v) :
    g = suspensionLambda E P Q :=
  lambda_unique _ P Q g hg

/-- `∂D⁰ = S⁻¹` is empty.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem diskBoundaryCompHaus_zero_isEmpty : IsEmpty (diskBoundaryCompHaus 0) :=
  ⟨fun x => by
    have h := x.down.2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim x.down.1 0, norm_zero] at h
    exact zero_ne_one h⟩

/-- `D⁰ = ∗` is not empty.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem diskCompHaus_zero_nonempty : Nonempty (diskCompHaus 0) :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

/-- `I` contains a map out of the empty space into a non-empty one: `∅ = ∂D⁰ → D⁰ = ∗`, which is
`∗ → S⁰` once base points are added. Catches `I` empty.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphereDiskInclusions_exists_empty_source :
    ∃ (K L : CompHaus.{0}) (i : K ⟶ L), sphereDiskInclusions i ∧ IsEmpty K ∧ Nonempty L :=
  ⟨_, _, _, MorphismProperty.ofHoms.mk 0, diskBoundaryCompHaus_zero_isEmpty,
    diskCompHaus_zero_nonempty⟩

/-- Every map in `I` is injective (a boundary inclusion). Catches `I` taken as all maps.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphereDiskInclusions_injective {K L : CompHaus.{0}} (i : K ⟶ L)
    (hi : sphereDiskInclusions i) : Function.Injective i := by
  obtain ⟨n⟩ := hi
  exact (TopCat.mono_iff_injective (TopCat.diskBoundaryInclusion.{0} n)).mp inferInstance

/-- `J` contains a map out of a non-empty space that is not onto: `i₀ : D⁰ → D⁰ × I` misses
`(∗, 1)`. Catches `J` empty.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem diskCylinderInclusions_exists_not_surjective :
    ∃ (X Y : TopCat.{0}) (j : X ⟶ Y), diskCylinderInclusions j ∧ Nonempty X ∧
      ¬ Function.Surjective j :=
  ⟨_, _, _, MorphismProperty.ofHoms.mk 0, diskCompHaus_zero_nonempty, fun h => by
    obtain ⟨x, hx⟩ := h (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1)
    exact zero_ne_one (congrArg (fun p : TopCat.disk.{0} 0 × I => (p.2 : ℝ)) hx)⟩

/-- The empty set is not a skeleton of `W` (`S⁰ ∈ W`). Catches `Sk` left unconstrained.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem not_isSkeletonW_empty (hS : ∀ n, IsFiniteCW ((sphere ℝ).level n)) :
    ¬ IsSkeletonW (∅ : Set FiniteCW.{0}) := fun h => by
  obtain ⟨B, hB, -⟩ := h.1 ⟨_, hS 0⟩
  exact hB

variable (Sk : Set FiniteCW.{0}) (hSk : IsSkeletonW Sk) (T : Tensor)
  (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
  (Q : ∀ A, FreeOn A ((sphere ℝ).level 0))
  (F : FiniteCW.{0} → TopCat.{0} ⥤ InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
  (adj : ∀ A, F A ⊣ eval A)

/-- `FJ ⊆ K`, `J` the end inclusions `Dⁿ → Dⁿ × I`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem absoluteGeneratingSetK_relativeGenerating_le :
    generatingMapsOn eval Sk F adj diskCylinderInclusions ≤
      absoluteGeneratingSetK Sk hSk T E P Q F adj :=
  le_sup_left

/-- `k_A □ (Sⁿ⁻¹ → Dⁿ) ∈ K` for `A ∈ Sk`, `k_A` the free end (`1`) of a mapping cylinder of `λ_A`
glued at `0`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem absoluteGeneratingSetK_pushoutProduct_mem (A : FiniteCW.{0}) (hA : A ∈ Sk)
    (M : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (inl : _ ⟶ M) (inr : (Q A).obj ⟶ M)
    (h : IsPushout (T.endInclusion (P A).obj 0) (suspensionLambda (E A) (P A) (Q A)) inl inr)
    (n : ℕ) (po : T.obj.PushoutObjObj (T.endInclusion (P A).obj 1 ≫ inl)
      (ConcreteCategory.ofHom (TopCat.diskBoundaryInclusion.{0} n).hom :
        diskBoundaryCompHaus n ⟶ diskCompHaus n)) :
    absoluteGeneratingSetK Sk hSk T E P Q F adj po.ι :=
  Or.inr ⟨A, hA, M, inl, inr, h, _, _, _, MorphismProperty.ofHoms.mk n, po, rfl⟩

end PrintedK

end WSpace.AbsoluteStableSanity

namespace WSpace.AbsoluteStableSanity

section Inhabitants

open ComplementaryLemmas.WSpaceRepresented Models.CirclePair

/-- The prespectrum `{Sⁿ ∧ S⁰} = {Sⁿ}` of `A = S⁰` with the spheres in `W`: the closed form of
`sphereZeroSuspension`, its hypothesis discharged by the finite CW structure of `Sⁿ = (ℝⁿ)⁺`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5
(p. 49), which defines the suspension prespectrum used here at `A = S⁰`. -/
noncomputable def sphereSuspensionPrespectrum : SuspensionPrespectrum (sphereW 0) :=
  sphereZeroSuspension sphere_isFiniteCW

/-- Identification: the levels of `{Sⁿ ∧ S⁰}` are the spheres `Sⁿ` themselves. -/
theorem sphereSuspensionPrespectrum_spec :
    sphereSuspensionPrespectrum.spec = toPrespectrum.obj (sphere ℝ) :=
  rfl

/-- The source's first assertion at the term: `X[S⁰] = UX`, the underlying prespectrum of `X`.
See more: Mandell–May–Schwede–Shipley, Definition 17.5 (p. 49). Here it holds by `rfl`, with
`X[S⁰]` the bracket of `X` with `sphereSuspensionPrespectrum`. -/
theorem bracket_sphereSuspensionPrespectrum (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) :
    bracket X sphereSuspensionPrespectrum = toPrespectrum.obj (evS X sphere_isFiniteCW) :=
  rfl

/-- The free W-space `F_A S⁰ = W(A, -) ∧ S⁰ = W(A, -)` on `S⁰` at `A` (the formula at `B = S⁰`,
the smash unit; the source does not print this case) (Yoneda): the unit `1 ↦ id_A` and the
extension `f ↦ Y(f)(y)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13), which describes the spaces of the free W-space `F_A B`. -/
noncomputable def freeOnSphereZero (A : FiniteCW.{0}) : FreeOn A ((sphere ℝ).level 0) where
  obj := representedW A
  unit := representedUnit A
  lift := representedLift A
  lift_unit := representedLift_unit A
  lift_unique := representedLift_unique A

/-- `F_{S¹}S⁰ = W(S¹, -)`, the free W-space on `S⁰` at the circle `S¹ = (ℝ¹)⁺`: the pair
`A = S¹`, `K = S⁰` of `λ_A`'s target `F_A S⁰`. `K = S⁰` is the unit of the smash product, so this is
the bare representable.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 48, pdf p. 48); the source prints the definition,
not this instance. -/
noncomputable def freeOnCircle : FreeOn (sphereW 1) ((sphere ℝ).level 0) :=
  freeOnSphereZero (sphereW 1)

/-- Identification: the unit of `F_{S¹}S⁰ = W(S¹, -)` sends `1 ∈ S⁰` to the identity of `S¹`. -/
theorem freeOnCircle_unit_one : freeOnCircle.unit.1 one = 𝟙 (sphereW 1).obj :=
  rfl

/-- The hom-bijection of `F_{S¹} ⊣ Ev_{S¹}` at `K = S⁰` only (no naturality, no functor in `K`);
it repackages `lift`, `lift_unit` and `lift_unique` and holds of every `R : FreeOn A K`:
`W T(F_{S¹}S⁰, Y) ≅ T(S⁰, Y(S¹))`, `φ ↦ φ ∘ η`.
See more: Mandell–May–Schwede–Shipley, §17 (printed p. 48, pdf p. 48), which presents `F_A` as
left adjoint to evaluation at `A`. -/
noncomputable def freeOnCircle_homEquiv (Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) :
    (freeOnCircle.obj ⟶ Y) ≃ ((sphere ℝ).level 0 ⟶ Y.obj (sphereW 1)) where
  toFun φ := freeOnCircle.unit ≫ φ.hom.app (sphereW 1)
  invFun := freeOnCircle.lift
  left_inv φ := (freeOnCircle.lift_unique _ φ rfl).symm
  right_inv g := freeOnCircle.lift_unit g

/-- Check on the model, not a separation between terms (no term of `FreeOn S¹ S⁰` has zero unit,
by `lift_unit` at `Y = W(S¹, -)`; the same holds at `A = S⁰`): the unit of `F_{S¹}S⁰` sends `1`
off the basepoint (`id_{S¹}` is not constant), so `F_{S¹}S⁰` is not the zero object `F_∗S⁰` and
its unit not the zero map. -/
theorem freeOnCircle_unit_ne_base :
    freeOnCircle.unit.1 one ≠ (freeOnCircle.obj.obj (sphereW 1)).base :=
  representedUnit_one_ne_base

/-- The reflection `a ↦ -a` of the circle `S¹ = (ℝ¹)⁺`, fixing `∞`. -/
noncomputable def circleNeg : (sphereW 1).obj ⟶ (sphereW 1).obj :=
  ⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
    (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩

/-- Separation from `A = S⁰` (where the unit `S⁰ → W(S⁰, S⁰)` is onto; not proved here): the
unit `S⁰ → W(S¹, S¹)` of `F_{S¹}S⁰` is not onto, since its image is `{∗, id}` and misses the
third point `a ↦ -a`. -/
theorem freeOnCircle_unit_ne_circleNeg (s : (sphere ℝ).level 0) :
    freeOnCircle.unit.1 s ≠ circleNeg := by
  intro h
  induction s using OnePoint.rec with
  | infty =>
    exact coe_ne_infty (-(0 : Fin 1 → ℝ)) (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h).symm
  | coe x =>
    have h1 := OnePoint.coe_injective (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
    have h2 := congrFun h1 0
    norm_num at h2

/-- Identification (the `lift` field read by `rfl`; the source prints the spaces of `F_A B`,
not this formula): the extension of `g` is `f ↦ Y(f)(g(1))` on `W(S¹, B)`.
See more: Mandell–May–Schwede–Shipley, Example 4.6 (printed p. 13, pdf p. 13). -/
theorem freeOnCircle_lift_app {Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))}
    (g : (sphere ℝ).level 0 ⟶ Y.obj (sphereW 1))
    (B : FiniteCW.{0}) (f : (sphereW 1).obj ⟶ B.obj) :
    ((freeOnCircle.lift g).hom.app B).1 f = (Y.map (ObjectProperty.homMk f)).1 (g.1 one) :=
  representedLift_app (sphereW 1) g B f

/-- The smash `X ∧ K₊` of a W-space with a compact Hausdorff space `K`: `(X ∧ K₊)(B) = X(B) ∧ K₊`
on the nose, `levelHomeo` the identity, the unit `x ↦ x ∧ ∗`. The smash product of a W-space with a
based space is a W-space (`ComplementaryLemmas.smashBasedW`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49, pdf p. 49); the source prints the definition, not this instance. -/
noncomputable def tensor : Tensor where
  obj := smashBifunctor
  levelHomeo _ _ _ := Homeomorph.refl _
  levelHomeo_mapLeft := by intros; rfl
  levelHomeo_mapRight := by intros; rfl
  levelHomeo_mapW := by intros; rfl
  unit := unitIso
  levelHomeo_unit := by intros; rfl

/-- Identification: `(X ∧ K₊)(B)` is the smash product `X(B) ∧ K₊` itself. -/
theorem tensor_obj (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (K : CompHaus.{0}) (B : FiniteCW.{0}) :
    ((tensor.obj.obj X).obj K).obj B =
      ⟨SmashProduct (X.obj B).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1}), SmashProduct.base _ _⟩ :=
  rfl

/-- Holds of every `T : Tensor` (by `levelHomeo_endInclusion`), stated at `tensor`: the two ends
of the cylinder `X ∧ I₊`, `x ↦ x ∧ 0` and `x ↦ x ∧ 1`, differ at every point `x` off the
basepoint.
See more: Mandell–May–Schwede–Shipley (printed p. 7, pdf p. 7), where the cylinder `X ∧ I₊` and
its end inclusions appear. -/
theorem tensor_endInclusion_ne (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (B : FiniteCW.{0}) (x : X.obj B)
    (hx : x ≠ (X.obj B).base) :
    ((tensor.endInclusion X 0).hom.app B).1 x ≠ ((tensor.endInclusion X 1).hom.app B).1 x :=
  fun h => smash_mk_zero_ne_one hx ((levelHomeo_endInclusion tensor X 0 B x).symm.trans
    ((congrArg (tensor.levelHomeo X _ B) h).trans (levelHomeo_endInclusion tensor X 1 B x)))

/-- The two ends of the cylinder `W(S¹, -) ∧ I₊` differ at `id_{S¹}`: `tensor_endInclusion_ne`
closed at `X = F_{S¹}S⁰` and the unit's value `η(1) = id_{S¹}`. -/
theorem tensor_endInclusion_freeOnCircle_ne :
    ((tensor.endInclusion freeOnCircle.obj 0).hom.app (sphereW 1)).1 (freeOnCircle.unit.1 one) ≠
      ((tensor.endInclusion freeOnCircle.obj 1).hom.app (sphereW 1)).1
        (freeOnCircle.unit.1 one) :=
  tensor_endInclusion_ne _ _ _ freeOnCircle_unit_ne_base

/-- `{Sⁿ ∧ S¹} = {S¹⁺ⁿ}`, the prespectrum of the circle `A = S¹ = (ℝ¹)⁺`: level `n` is `S¹⁺ⁿ`,
the universal pairing `Sⁿ ∧ S¹ → S¹⁺ⁿ` is `u ∧ a ↦ (a, u)`, structure maps those of the sphere
spectrum.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5
(printed p. 49, pdf p. 49), which defines the prespectrum `{Sⁿ ∧ A}` for general `A` (the source
names no `A = S¹`). -/
noncomputable def circleSuspensionPrespectrum : SuspensionPrespectrum (sphereW 1) where
  spec := circleSpec
  isFiniteCW n := sphere_isFiniteCW (1 + n)
  smash := circlePair
  isUniversal := circlePair_isUniversal
  σ_smash := circleSpec_σ_smash

/-- Identification: level `n` of `{Sⁿ ∧ S¹}` is the sphere `S¹⁺ⁿ`. -/
theorem circleSuspensionPrespectrum_level (n : ℕ) :
    circleSuspensionPrespectrum.spec.level n = (sphere ℝ).level (1 + n) :=
  rfl

/-- Identification (the definition of `bracket` read at the term; it unfolds `bracket`, holds for
any `E` with this `spec`, and reads neither `smash`, `isUniversal` nor `σ_smash`):
`X[S¹]ₙ = X(S¹⁺ⁿ)`.
See more: Mandell–May–Schwede–Shipley, Definition 17.5 (printed p. 49, pdf p. 49), which defines
the levels of `X[A]` by evaluating `X`. -/
theorem bracket_circleSuspensionPrespectrum_level
    (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (n : ℕ) :
    (bracket X circleSuspensionPrespectrum).level n = X.obj ⟨_, sphere_isFiniteCW (1 + n)⟩ :=
  rfl

/-- Separation from `sphereSuspensionPrespectrum` (`A = S⁰`, where `u ∧ a` takes one value off
the base): for `u` off the base, `a ↦ u ∧ a` is injective on the continuum `ℝ¹ ⊂ S¹`. -/
theorem circleSuspensionPrespectrum_smash_injective (n : ℕ) (u : Fin n → ℝ)
    (a a' : Fin 1 → ℝ)
    (h : (circleSuspensionPrespectrum.smash n).toFun (u : OnePoint (Fin n → ℝ))
        (a : OnePoint (Fin 1 → ℝ)) =
      (circleSuspensionPrespectrum.smash n).toFun (u : OnePoint (Fin n → ℝ))
        (a' : OnePoint (Fin 1 → ℝ))) :
    a = a' :=
  (circlePair_coe_inj n h).2

/-- Identification: `ΣS¹ = S²` (level `1`). -/
theorem circleSuspensionPrespectrum_suspension :
    circleSuspensionPrespectrum.suspension.obj = (sphere ℝ).level 2 :=
  rfl

/-- `σ[S¹]ₙ` at `X = F_{S¹}S⁰ = W(S¹, -)` is the canonical map
`W(S¹, Sⁿ) ∧ S¹ → W(S¹, Sⁿ ∧ S¹)`, `f ∧ a ↦ (b ↦ f(b) ∧ a)`: it reads the pairing `smash` of
`{Sⁿ ∧ S¹}`.
See more: Mandell–May–Schwede–Shipley, proof of Proposition 17.6 (p. 50). The statement below
unfolds the bracket comparison at the free `W`-space on `S¹`: evaluating it at `f`, `a` and then
at `b` gives the circle pairing of `f(b)` and `a`, and this holds by definition. -/
theorem bracketComparison_freeOnCircle (n : ℕ) (f : (sphereW 1).obj ⟶ (sphere ℝ).level n)
    (a b : (sphereW 1).obj) :
    ((bracketComparison sphere_isFiniteCW freeOnCircle.obj circleSuspensionPrespectrum n).toFun
      f a).1 b = (circlePair n).toFun (f.1 b) a :=
  rfl

/-- The structure maps of `X[S¹]` are those of `X[S⁰] = UX` shifted by one:
`X(S¹⁺ⁿ) ∧ Sᵐ → X(S¹⁺ⁿ⁺ᵐ)` is `σ₁₊ₙ,ₘ` of `UX`. -/
theorem bracket_circleSuspensionPrespectrum_σ (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (n m : ℕ)
    (x : (bracket X circleSuspensionPrespectrum).X n) (v : OnePoint (Fin m → ℝ)) :
    (bracket X circleSuspensionPrespectrum).σ n m (n + m) rfl x v =
      (evS X sphere_isFiniteCW).σ (1 + n) m (1 + (n + m)) (by omega) x v :=
  rfl

end Inhabitants

end WSpace.AbsoluteStableSanity

namespace ComplementaryLemmas.FreeWSpace

open _root_.WSpace WSpace.AbsoluteStableSanity WSpaceRepresented ContinuousFunctor

/-- For every `A` in `W` and every locally compact Hausdorff based space `K` there is a free W-space
on `K` at `A`; so `F_{ΣA} S¹` and `F_A S⁰` exist. -/
theorem nonempty_freeOn (A : FiniteCW.{0}) (K : PointedTop.{0}) [LocallyCompactSpace K]
    [T2Space K] : Nonempty (FreeOn A K) :=
  ⟨freeSmash A K⟩

/-- Two free W-spaces on `K` at `A` are isomorphic, compatibly with the units. -/
theorem exists_iso_freeOn {A : FiniteCW.{0}} {K : PointedTop.{0}} (P Q : FreeOn A K) :
    ∃ e : P.obj ≅ Q.obj, P.unit ≫ e.hom.hom.app A = Q.unit :=
  ⟨freeIso P Q, P.lift_unit Q.unit⟩

/-- **The values of a free W-space.** For a locally compact Hausdorff based space `K`, the value at
`B` of the free W-space on `K` at `A` is the smash product `W(A, B) ∧ K`, with the compact-open
topology on `W(A, B)`: the point `f ∧ x` is the image of `x` under `f`. -/
theorem exists_homeomorph_freeOn {A : FiniteCW.{0}} {K : PointedTop.{0}} [LocallyCompactSpace K]
    [T2Space K] (P : FreeOn A K) (B : FiniteCW.{0}) :
    ∃ e : P.obj.obj B ≃ₜ SmashProduct (const A.obj B.obj) K.base,
      ∀ (f : A ⟶ B) (x : K), e ((P.obj.map f).1 (P.unit.1 x)) = SmashProduct.mk _ _ f.hom x :=
  ⟨freeHomeomorph P B, freeHomeomorph_apply P⟩

attribute [local instance] sphereZero_discrete

/-- For a W-space `Y` and a map `g` from the natural numbers to `Y(S⁰)`, the map from the wedge of
countably many copies of `B` to `Y(B)` which sends the point `b` of the copy `n` to the image of
`g n` under the map `S⁰ → B` with value `b`. -/
noncomputable def copiesLiftApp {hS : IsFiniteCW ((sphere ℝ).level 0)} {Y : WT}
    (g : (⟨ℕ ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0}) ⟶ Y.obj ⟨_, hS⟩)
    (B : FiniteCW.{0}) : copies B.obj ⟶ Y.obj B :=
  have h0 (n : ℕ) : (Y.map (ObjectProperty.homMk (pointMap B.obj.base) : ⟨_, hS⟩ ⟶ B)).1
      (g.1 (Sum.inl n)) = (Y.obj B).base := by
    rw [show pointMap B.obj.base = const _ _ from sphereZero_hom_ext rfl, Y.map_const]
    rfl
  ⟨⟨Quot.lift (fun p : B.obj × ℕ =>
      (Y.map (ObjectProperty.homMk (pointMap p.1) : ⟨_, hS⟩ ⟶ B)).1 (g.1 (Sum.inl p.2)))
        fun p q h => by rw [h.1, h.2, h0, h0],
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun n =>
      (Y.continuous_map ⟨_, hS⟩ B pointMap (continuous_pointMap B.obj)).comp
        (continuous_id.prodMk (continuous_const (y := g.1 (Sum.inl n)))))⟩, h0 0⟩

/-- The free W-space on the natural numbers with a disjoint base point, at `S⁰`, sends `B` to the
wedge of countably many copies of `B`. -/
noncomputable def freeCopies (hS : IsFiniteCW ((sphere ℝ).level 0)) :
    FreeOn ⟨_, hS⟩ ⟨ℕ ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ where
  obj := wedgeOfCopies IsFiniteCW
  unit := ⟨⟨Sum.elim (fun n => inCopy n one) fun _ => (copies _).base,
    continuous_of_discreteTopology⟩, rfl⟩
  lift {Y} g := ⟨{
    app := copiesLiftApp g
    naturality B B' h := Subtype.ext (ContinuousMap.ext (Quot.ind fun p => by
      have e : (ObjectProperty.homMk (pointMap (h.hom.1 p.1)) : ⟨_, hS⟩ ⟶ B') =
          ObjectProperty.homMk (pointMap p.1) ≫ h :=
        ObjectProperty.hom_ext _ (sphereZero_hom_ext rfl)
      exact congrArg (fun k => k.1 (g.1 (Sum.inl p.2)))
        ((congrArg Y.map e).trans (Y.map_comp _ h)))) }⟩
  lift_unit {Y} g := Subtype.ext (ContinuousMap.ext fun s => by
    cases s with
    | inl n =>
      have e : (ObjectProperty.homMk (pointMap one) : (⟨_, hS⟩ : FiniteCW.{0}) ⟶ ⟨_, hS⟩) = 𝟙 _ :=
        ObjectProperty.hom_ext _ (sphereZero_hom_ext rfl)
      exact congrArg (fun k => k.1 (g.1 (Sum.inl n))) ((congrArg Y.map e).trans (Y.map_id _))
    | inr _ => exact (copiesLiftApp g _).2.trans g.2.symm)
  lift_unique {Y} g φ h := wHom_ext fun B => Quot.ind fun p =>
    (congrArg (fun k => k.1 (inCopy p.2 one)) (φ.hom.naturality
      (ObjectProperty.homMk (pointMap p.1) : ⟨_, hS⟩ ⟶ B))).trans
        (congrArg (fun k => (Y.map (ObjectProperty.homMk (pointMap p.1) : ⟨_, hS⟩ ⟶ B)).1
          (k.1 (Sum.inl p.2))) h)

/-- The wedge of countably many copies of the inclusion is a free W-space at `S⁰`, although its
evaluation maps are not jointly continuous for the product topology. -/
theorem exists_freeOn_copies (hS : IsFiniteCW ((sphere ℝ).level 0)) :
    ∃ P : FreeOn ⟨_, hS⟩ ⟨ℕ ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩,
      P.obj.toFunctor = IsFiniteCW.ι ⋙ copiesFunctor :=
  ⟨freeCopies hS, rfl⟩

/-- On unbased spaces the evaluation at `A` has a left adjoint, as `absoluteGeneratingSetK` asks. -/
theorem exists_adjunction_eval (A : FiniteCW.{0}) :
    ∃ F : TopCat.{0} ⥤ WT, Nonempty (F ⊣ eval A) :=
  ⟨_, ⟨ComplementaryLemmas.WSpace.freeWAdjunction A⟩⟩

/-- **The values of `λ`.** The map `λ : F_{ΣA} S¹ → F_A S⁰` sends `f ∧ v`, for a based map
`f : ΣA → B` and a point `v` of `S¹`, to the map `a ↦ f(a ∧ v)`. -/
theorem suspensionLambda_apply_apply {A B : FiniteCW.{0}} (E : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (f : E.suspension ⟶ B)
    (v : (sphere ℝ).level 1) (a : A.obj) :
    (((suspensionLambda E P (freeOnSphereZero A)).hom.app B).1
      ((P.obj.map f).1 (P.unit.1 v))).1 a = f.hom.1 ((E.smash 1).toFun v a) :=
  congrArg (fun k => k.1 a)
    (lambda_apply (E.smash 1).swap P (freeOnSphereZero A) f v)

/-- The space `ΣA` is the smash product `A ∧ S¹`: the pairing of `A` and `S¹` is universal. -/
theorem isUniversal_smash_swap {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) :
    (E.smash 1).swap.IsUniversal :=
  isUniversal_swap (E.isUniversal 1)

/-- At `A = S⁰` the map `λ` is the evaluation `W(S¹, B) ∧ S¹ → B`. -/
theorem suspensionLambda_sphereZero {B : FiniteCW.{0}}
    (P : FreeOn (sphereW 1) ((sphere ℝ).level 1)) (f : sphereW 1 ⟶ B) (v : (sphere ℝ).level 1) :
    (((suspensionLambda sphereSuspensionPrespectrum P
      (freeOnSphereZero (sphereW 0))).hom.app B).1
        ((P.obj.map f).1 (P.unit.1 v))).1 one = f.hom.1 v :=
  suspensionLambda_apply_apply sphereSuspensionPrespectrum P f v one

/-- The map `λ` does not depend on the choices, up to isomorphism. -/
theorem nonempty_iso_suspensionLambda {A : FiniteCW.{0}} (E E' : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (P' : FreeOn E'.suspension ((sphere ℝ).level 1))
    (Q Q' : FreeOn A ((sphere ℝ).level 0)) :
    Nonempty (Arrow.mk (suspensionLambda E P Q) ≅ Arrow.mk (suspensionLambda E' P' Q')) :=
  exists_iso_suspensionLambda E E' P P' Q Q'

end ComplementaryLemmas.FreeWSpace

end
end
