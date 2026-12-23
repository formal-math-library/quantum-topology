import Canon.AlgebraicGeometry.Stack.BunG.NilpotentCone
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmCoefficient
import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.LeftTorsor

/-!
# Higgs bundles for the multiplicative group

Let `X` be a scheme over `k` with a coordinate `x`. A function `f` on `X` gives the Higgs bundle
`(𝒪, f dx)`. It is nilpotent if and only if `f` vanishes at every point.

## Main definitions

* `ComplementaryLemmas.HiggsForms.trivialBundle`: the trivial line bundle, as a point of `Bun`.
* `ComplementaryLemmas.HiggsForms.fieldBundle`: the Higgs bundle `(𝒪, f dx)`.

## Main results

* `ComplementaryLemmas.HiggsForms.exists_zero_eq`, `ComplementaryLemmas.HiggsForms.mem_nilpotentLocus_iff`: the
  nilpotent cone is the zero section.
* `ComplementaryLemmas.HiggsForms.fieldBundle_nilpotent_iff`: `(𝒪, f dx)` is nilpotent if and only if `f`
  vanishes at every point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj AddMonObj

namespace ComplementaryLemmas.HiggsForms

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {x : Γ(X, ⊤)}
  (hx : IsCoordinate p x)

variable (p) in
/-- The trivial line bundle on `X ×_S T`. -/
def trivialBundle (T : Over (Spec (.of k))) : Bun p (gmOver p) :=
  ⟨T, HiggsWeight.leftTorsor (SchemeTorsor.trivial (gmOver p) ((Over.pullback p).obj T))⟩

/-- The map to the affine line of a function `f` on `X`. -/
def ofFunction (T : Over X) (f : Γ(X, ⊤)) : T ⟶ affineLineOver X :=
  (functionEquiv T).symm (T.hom.appTop f)

theorem comp_ofFunction {T T' : Over X} (h : T' ⟶ T) (f : Γ(X, ⊤)) :
    h ≫ ofFunction T f = ofFunction T' f := by
  apply (functionEquiv _).injective
  rw [functionEquiv_comp, ofFunction, ofFunction, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]

/-- The Higgs bundle `(𝒪, f dx)` of a function `f` on `X`. -/
def fieldBundle (T : Over (Spec (.of k))) (f : Γ(X, ⊤)) : HiggsStack p (gmCoefficient hx) where
  toBun := trivialBundle p T
  sec := ofFunction (trivialBundle p T).torsor.tot f
  isModHom := ⟨(comp_ofFunction _ f).trans ((comp_ofFunction (snd (gmOver p) _) f).symm.trans
    (whiskerLeft_snd (gmOver p) (ofFunction (trivialBundle p T).torsor.tot f)).symm)⟩

variable (X) in
/-- The coordinate of the affine line. -/
def lineCoord : Γ((affineLineOver X).left, ⊤) := functionEquiv _ (𝟙 (affineLineOver X))

theorem appTop_lineCoord {T : Over X} (h : T ⟶ affineLineOver X) :
    h.left.appTop (lineCoord X) = functionEquiv T h := by
  rw [lineCoord, ← functionEquiv_comp, Category.comp_id]

theorem functionEquiv_zero : functionEquiv (𝟙_ (Over X)) ζ[affineLineOver X] = 0 :=
  Equiv.apply_symm_apply _ _

/-- A point of the affine line at which the coordinate vanishes lies on the zero section. -/
theorem exists_zero_eq {a : (affineLineOver X).left}
    (ha : a ∉ (affineLineOver X).left.basicOpen (lineCoord X)) :
    ∃ y, ζ[affineLineOver X].left y = a := by
  let A := affineLineOver X
  let i : Over.mk (A.left.fromSpecResidueField a ≫ A.hom) ⟶ A :=
    Over.homMk (A.left.fromSpecResidueField a)
  have hi (y : Spec (A.left.residueField a)) : i.left y = a :=
    A.left.fromSpecResidueField_apply a y
  have h : i = toUnit _ ≫ ζ[A] := by
    apply (functionEquiv _).injective
    rw [functionEquiv_comp, functionEquiv_zero, map_zero, ← appTop_lineCoord]
    have : IsReduced (Over.mk (A.left.fromSpecResidueField a ≫ A.hom)).left :=
      inferInstanceAs (IsReduced (Spec (A.left.residueField a)))
    rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top]
    ext y
    change i.left y ∈ A.left.basicOpen (lineCoord X) ↔ False
    rw [hi y]
    exact iff_of_false ha id
  let y : Spec (A.left.residueField a) := ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨(toUnit (Over.mk (A.left.fromSpecResidueField a ≫ A.hom))).left y,
    (congrArg (fun f => f.left y) h).symm.trans (hi y)⟩

/-- The zero section of a coefficient scheme of Higgs fields lies in its nilpotent cone. -/
theorem zero_mem_nilpotentLocus {Z S : Scheme.{u}} {q : Z ⟶ S} {𝒢 : Over Z} [GrpObj 𝒢]
    (A : HiggsCoefficient q 𝒢) (y : (𝟙_ (Over Z)).left) : ζ[A.tot].left y ∈ A.nilpotentLocus := by
  intro U f _ hf hy
  have hU : y ∈ (𝟙_ (Over Z)).hom ⁻¹ᵁ U := by
    have h := A.tot.left.basicOpen_le f hy
    change (ζ[A.tot].left ≫ A.tot.hom) y ∈ U at h
    rwa [Over.w ζ[A.tot]] at h
  have e := Scheme.basicOpen_appLE ζ[A.tot].left ((𝟙_ (Over Z)).hom ⁻¹ᵁ U) (A.tot.hom ⁻¹ᵁ U)
    (le_of_eq (congrArg (· ⁻¹ᵁ U) (Over.w ζ[A.tot]).symm)) f
  have hmem : y ∈ (𝟙_ (Over Z)).hom ⁻¹ᵁ U ⊓ ζ[A.tot].left ⁻¹ᵁ A.tot.left.basicOpen f := ⟨hU, hy⟩
  rw [← e] at hmem
  unfold HiggsCoefficient.VanishesOnZero at hf
  rw [hf, Scheme.basicOpen_zero] at hmem
  exact hmem

/-- The nilpotent cone of the multiplicative group is the zero section. -/
theorem mem_nilpotentLocus_iff (a : (affineLineOver X).left) :
    a ∈ (gmCoefficient hx).nilpotentLocus ↔
      a ∉ (affineLineOver X).left.basicOpen (lineCoord X) := by
  refine ⟨fun h => h ⊤ (lineCoord X) rfl ?_, fun h => ?_⟩
  · have h0 : ζ[affineLineOver X].left.appLE ⊤ ⊤ le_top (lineCoord X) = 0 := by
      rw [show ζ[affineLineOver X].left.appLE ⊤ ⊤ le_top = ζ[affineLineOver X].left.appTop from
        Scheme.Hom.appLE_eq_app _, appTop_lineCoord, functionEquiv_zero]
    exact h0
  · obtain ⟨y, rfl⟩ := exists_zero_eq h
    exact zero_mem_nilpotentLocus (gmCoefficient hx) y

/-- The Higgs bundle `(𝒪, f dx)` is nilpotent if and only if `f` vanishes at every point. -/
theorem fieldBundle_nilpotent_iff (T : Over (Spec (.of k))) (f : Γ(X, ⊤)) :
    globalNilpotentCone p (gmCoefficient hx) (fieldBundle hx T f) ↔
      ∀ y : ((Over.pullback p).obj T).left, ((Over.pullback p).obj T).hom y ∉ X.basicOpen f := by
  let P := (trivialBundle p T).torsor
  have h (y : P.tot.left) : (ofFunction P.tot f).left y ∈ (gmCoefficient hx).nilpotentLocus ↔
      P.tot.hom y ∉ X.basicOpen f := by
    have e : (ofFunction P.tot f).left ⁻¹ᵁ (affineLineOver X).left.basicOpen (lineCoord X) =
        P.tot.hom ⁻¹ᵁ X.basicOpen f := by
      rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top, appTop_lineCoord]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
    rw [mem_nilpotentLocus_iff]
    exact not_congr (SetLike.ext_iff.1 e y)
  have hP (y : P.tot.left) : ((Over.pullback p).obj T).hom (P.proj.left y) = P.tot.hom y :=
    congrArg (fun g => g y) (Over.w P.proj)
  refine (forall_congr' h).trans ⟨fun h y => ?_, fun h y => ?_⟩
  · obtain ⟨z, rfl⟩ := P.surjective.surj y
    rw [hP z]
    exact h z
  · rw [← hP y]
    exact h _

/-- The Higgs bundle `(𝒪, 0)` is nilpotent. -/
theorem fieldBundle_zero_nilpotent (T : Over (Spec (.of k))) :
    globalNilpotentCone p (gmCoefficient hx) (fieldBundle hx T 0) :=
  (fieldBundle_nilpotent_iff hx T 0).2 fun y h => by
    rw [Scheme.basicOpen_zero] at h
    exact h

/-- The Higgs bundle `(𝒪, dx)` is not nilpotent. -/
theorem not_fieldBundle_one_nilpotent [Nonempty X] :
    ¬ globalNilpotentCone p (gmCoefficient hx) (fieldBundle hx (Over.mk (𝟙 _)) 1) := fun h => by
  let y : ((Over.pullback p).obj (Over.mk (𝟙 _))).left :=
    pullback.lift (f := 𝟙 (Spec (.of k))) p (𝟙 X) (by simp) (Classical.arbitrary X)
  refine (fieldBundle_nilpotent_iff hx _ 1).1 h y ?_
  rw [Scheme.basicOpen_one]
  trivial

end ComplementaryLemmas.HiggsForms
