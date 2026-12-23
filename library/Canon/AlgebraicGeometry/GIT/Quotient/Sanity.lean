import Canon.AlgebraicGeometry.GIT.Quotient
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.Algebra.Polynomial

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CategoryTheory

/-- A representable functor is corepresented by its representing object via the identity.
Catches a wrong composition order or a uniqueness clause Yoneda does not satisfy.
Catalogue: rt-def-corepresents-functor. -/
theorem corepresents_id {C : Type u} [Category.{v} C] (Y : C) :
    Corepresents (𝟙 (yoneda.obj Y)) := fun W ψ =>
  ⟨yoneda.preimage ψ, by simp, fun f hf => yoneda.map_injective (by simpa using hf)⟩

/-- The arrow `0` of the one-object category of the monoid `(ZMod 2, ·)`. -/
def zeroArrow : SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2) := (0 : ZMod 2)

/-- The arrow `1` of the one-object category of the monoid `(ZMod 2, ·)`. -/
def oneArrow : SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2) := (1 : ZMod 2)

/-- In the one-object category of the monoid `(ZMod 2, ·)`, the arrow `0` does not corepresent:
`0 ≫ f = 0` for both `f = 0, 1`, so factorisations are not unique. Catches dropping uniqueness.
Catalogue: rt-def-corepresents-functor. -/
theorem not_corepresents_zero : ¬ Corepresents (yoneda.map zeroArrow) := by
  intro h
  obtain ⟨f, -, hu⟩ := h _ (yoneda.map zeroArrow)
  have hz : ∀ a : SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2), zeroArrow ≫ a = zeroArrow :=
    fun a => (SingleObj.comp_as_mul (f := zeroArrow) (g := a)).trans (mul_zero (M₀ := ZMod 2) a)
  have h0 := hu zeroArrow (by beta_reduce; rw [← Functor.map_comp, hz])
  have h1 := hu oneArrow (by beta_reduce; rw [← Functor.map_comp, hz])
  have e : (0 : ZMod 2) = 1 := h0.trans h1.symm
  exact absurd e (by decide)

/-- Agreement with Mathlib: `φ` corepresents `F` iff `φ` is a universal arrow from `F` to
`yoneda`, i.e. `StructuredArrow.mk φ` is initial in `StructuredArrow F yoneda`. Catches dropping
uniqueness or reversing the composition `φ ≫ yoneda.map f`.
Catalogue: rt-def-corepresents-functor. -/
theorem corepresents_iff_isUniversal {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v} {Y : C}
    (φ : F ⟶ yoneda.obj Y) :
    Corepresents φ ↔ Nonempty (StructuredArrow.mk (T := yoneda) φ).IsUniversal := by
  constructor
  · intro h
    refine ⟨IsInitial.ofUniqueHom (fun g => StructuredArrow.homMk (h g.right g.hom).choose
      (h g.right g.hom).choose_spec.1) fun g m => ?_⟩
    apply StructuredArrow.ext
    exact (h g.right g.hom).unique (StructuredArrow.w m) (h g.right g.hom).choose_spec.1
  · rintro ⟨hi⟩ W ψ
    refine ⟨(hi.to (StructuredArrow.mk ψ)).right, StructuredArrow.w (hi.to _), fun f hf => ?_⟩
    exact congrArg CommaMorphism.right (IsInitial.hom_ext hi
      (StructuredArrow.homMk f hf : StructuredArrow.mk φ ⟶ StructuredArrow.mk (T := yoneda) ψ)
      (hi.to _))

end CategoryTheory

namespace AlgebraicGeometry

/-- The functor of points of `Spec k` over itself is a subsingleton at every `k`-algebra.
Catches points taken as all maps `Spec A ⟶ X` rather than maps over `Spec k`.
Catalogue: rt-not-functor-points. -/
theorem Space.ofScheme_terminal_subsingleton (k : CommRingCat.{u}) (A : CommAlgCat.{u} k) :
    Subsingleton ((Space.ofScheme (Over.mk (𝟙 (Spec k)))).obj A) :=
  ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩

/-- The functor of points of `Spec k` over itself is nonempty at every `k`-algebra.
Catches an empty or wrongly based carrier (e.g. maps `X ⟶ Spec A`).
Catalogue: rt-not-functor-points. -/
theorem Space.ofScheme_terminal_nonempty (k : CommRingCat.{u}) (A : CommAlgCat.{u} k) :
    Nonempty ((Space.ofScheme (Over.mk (𝟙 (Spec k)))).obj A) :=
  ⟨Over.mkIdTerminal.from _⟩

variable {S : Scheme.{u}} {G Z Y : Over S}

private lemma desc_comp_iff {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y} (h : σ ≫ φ = snd G Z ≫ φ) {W : Over S}
    {ψ : Z ⟶ W} (hψ : σ ≫ ψ = snd G Z ≫ ψ) (f : Y ⟶ W) :
    quotientFunctor.desc σ φ h ≫ yoneda.map f = quotientFunctor.desc σ ψ hψ ↔ φ ≫ f = ψ := by
  constructor
  · intro e
    apply yoneda.map_injective
    have := coequalizer.π _ _ ≫= e
    simp only [quotientFunctor.desc, coequalizer.π_desc_assoc, coequalizer.π_desc] at this
    rw [Functor.map_comp]
    exact this
  · rintro rfl
    apply coequalizer.hom_ext
    simp [quotientFunctor.desc]

/-- Agreement with Mumford's definition: `φ` is a categorical quotient iff it is `G`-invariant and
every `G`-invariant `ψ : Z ⟶ W` factors uniquely through `φ` (Mumford Def. 0.5). Catches
corepresenting the wrong functor (the functor of points of `Z`).
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem isCategoricalQuotient_iff (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) :
    IsCategoricalQuotient σ φ ↔ σ ≫ φ = snd G Z ≫ φ ∧
      ∀ (W : Over S) (ψ : Z ⟶ W), σ ≫ ψ = snd G Z ≫ ψ → ∃! f : Y ⟶ W, φ ≫ f = ψ := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨h, fun W ψ hψ => ?_⟩
    obtain ⟨f, hf, hu⟩ := hc W (quotientFunctor.desc σ ψ hψ)
    exact ⟨f, (desc_comp_iff h hψ f).1 hf, fun f' hf' => hu f' ((desc_comp_iff h hψ f').2 hf')⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, fun W ψ' => ?_⟩
    obtain ⟨ψ, hψ'⟩ : ∃ ψ : Z ⟶ W,
        yoneda.map ψ = coequalizer.π (yoneda.map σ) (yoneda.map (snd G Z)) ≫ ψ' :=
      ⟨_, yoneda.map_preimage _⟩
    have hψ : σ ≫ ψ = snd G Z ≫ ψ := yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hψ']; exact coequalizer.condition_assoc _ _ _)
    obtain rfl : ψ' = quotientFunctor.desc σ ψ hψ :=
      coequalizer.hom_ext (by rw [← hψ']; exact (coequalizer.π_desc _ _).symm)
    obtain ⟨f, hf, hfu⟩ := hu W ψ hψ
    exact ⟨f, (desc_comp_iff h hψ f).2 hf, fun f' hf' => hfu f' ((desc_comp_iff h hψ f').1 hf')⟩

/-- For the trivial action `σ = pr₂`, the identity `Z ⟶ Z` is a categorical quotient.
Catches a quotient functor that does not collapse to `Z` for the trivial action.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem isCategoricalQuotient_snd_id : IsCategoricalQuotient (snd G Z) (𝟙 Z) :=
  (isCategoricalQuotient_iff _ _).2
    ⟨rfl, fun _ ψ _ => ⟨ψ, Category.id_comp ψ, fun f hf => by simpa using hf⟩⟩

/-- A universal categorical quotient is a categorical quotient (base change along `𝟙 Y`).
Catches base change with the wrong projection of `Z ×_Y Y'`.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem IsUniversalCategoricalQuotient.isCategoricalQuotient {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}
    (h : IsUniversalCategoricalQuotient σ φ) : IsCategoricalQuotient σ φ := by
  have hc := (isCategoricalQuotient_iff _ _).1 (h.universal Y (𝟙 Y))
  refine (isCategoricalQuotient_iff σ φ).2 ⟨h.invariant, fun W ψ hψ => ?_⟩
  have e : pullback.snd φ (𝟙 Y) = pullback.fst φ (𝟙 Y) ≫ φ := by
    rw [pullback.condition, Category.comp_id]
  have hψ' : pullbackAction σ h.invariant (𝟙 Y) ≫ pullback.fst φ (𝟙 Y) ≫ ψ =
      snd G _ ≫ pullback.fst φ (𝟙 Y) ≫ ψ := by
    simp only [pullbackAction, pullback.lift_fst_assoc, Category.assoc, hψ,
      whiskerLeft_snd_assoc]
  obtain ⟨f, hf, hu⟩ := hc.2 W _ hψ'
  refine ⟨f, ?_, fun f' hf' => hu f' ?_⟩
  · rw [e, Category.assoc] at hf
    exact (cancel_epi _).1 hf
  · beta_reduce at hf' ⊢
    rw [e, Category.assoc, hf']

/-- The induced action on `Z ×_Y Y'` covers `σ` on `Z`. Catches an induced action that forgets
`σ` (the trivial action on the pullback).
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem pullbackAction_fst (σ : G ⊗ Z ⟶ Z) {φ : Z ⟶ Y} (h : σ ≫ φ = snd G Z ≫ φ) {Y' : Over S}
    (g : Y' ⟶ Y) :
    pullbackAction σ h g ≫ pullback.fst φ g = G ◁ pullback.fst φ g ≫ σ :=
  pullback.lift_fst _ _ _

/-- The induced action on `Z ×_Y Y'` is trivial on the `Y'` factor. Catches an induced action
that moves the base `Y'`.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem pullbackAction_snd (σ : G ⊗ Z ⟶ Z) {φ : Z ⟶ Y} (h : σ ≫ φ = snd G Z ≫ φ) {Y' : Over S}
    (g : Y' ⟶ Y) :
    pullbackAction σ h g ≫ pullback.snd φ g = snd G _ ≫ pullback.snd φ g :=
  pullback.lift_snd _ _ _

/-- For the trivial action `σ = pr₂`, the identity `Z ⟶ Z` is a universal categorical quotient.
Catches base change with the wrong projection, or a wrongly induced action on the pullback.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem isUniversalCategoricalQuotient_snd_id :
    IsUniversalCategoricalQuotient (snd G Z) (𝟙 Z) := by
  refine ⟨rfl, fun Y' g => ?_⟩
  have e : pullbackAction (snd G Z) (φ := 𝟙 Z) rfl g = snd G _ :=
    pullback.hom_ext (by simp only [pullbackAction, pullback.lift_fst, whiskerLeft_snd])
      (by simp only [pullbackAction, pullback.lift_snd])
  rw [e]
  exact (isCategoricalQuotient_iff _ _).2 ⟨rfl, fun _ ψ _ =>
    ⟨inv (pullback.snd (𝟙 Z) g) ≫ ψ, by simp, fun f hf => by simp [← hf]⟩⟩

/-- Over a good quotient the preimage of an affine open is affine (the source's consequence).
Catches replacing ⸢affine morphism⸣ by a weaker condition.
Catalogue: rt-def-good-quotient. -/
theorem IsGoodQuotient.isAffineOpen_preimage {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}
    (h : IsGoodQuotient σ φ) {U : Y.left.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (φ.left ⁻¹ᵁ U) :=
  haveI := h.isAffineHom
  hU.preimage φ.left

/-- A good quotient is a categorical quotient. Catches a good quotient not extending the
universal categorical quotient.
Catalogue: rt-def-good-quotient. -/
theorem IsGoodQuotient.isCategoricalQuotient {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}
    (h : IsGoodQuotient σ φ) : IsCategoricalQuotient σ φ :=
  h.toIsUniversalCategoricalQuotient.isCategoricalQuotient

/-- A quasi-projective `S`-scheme is separated over `S`. Catches dropping the immersion (any
quasi-compact `S`-map to `ℙⁿ_S` would do, e.g. a doubled point).
Catalogue: rt-def-good-quotient. -/
theorem IsQuasiProjectiveOver.isSeparated (h : IsQuasiProjectiveOver Y) :
    IsSeparated Y.hom := by
  obtain ⟨n, i, hi, -, e⟩ := h
  rw [← e]
  exact MorphismProperty.comp_mem _ _ _ inferInstance
    (IsSeparated.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      inferInstance)

/-- `ℙⁿ_S ⟶ S` is proper (`Proj` of a finitely generated graded ring with `𝒜₀ = ℤ`, base changed
to `S`). Catches affine space `Spec ℤ[x₀, …, xₙ] ×_{Spec ℤ} S` in place of `Proj`.
Catalogue: rt-def-good-quotient. -/
theorem projectiveSpaceOver_isProper (n : ℕ) (S : Scheme.{u}) :
    IsProper (show projectiveSpaceOver n S ⟶ S from pullback.snd _ _) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ)) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, eq_top_iff.2 fun p _ => ?_⟩⟩
    clear ‹p ∈ ⊤›
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
        (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ a)⟩ : 𝒜 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (by simp))
  have hs : Function.Surjective (algebraMap (ULift.{u} ℤ) (𝒜 0)) := by
    intro x
    obtain ⟨p, hp⟩ := x
    have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).totalDegree_le)
    exact ⟨p.coeff 0, Subtype.ext e.symm⟩
  let f : CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of (𝒜 0) :=
    CommRingCat.ofHom (by exact algebraMap (ULift.{u} ℤ) (𝒜 0))
  have := IsClosedImmersion.spec_of_surjective f hs
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  have e : terminal.from (Proj 𝒜) = Proj.toSpecZero 𝒜 ≫ Spec.map f ≫ terminal.from _ :=
    terminal.hom_ext _ _
  have : IsProper (terminal.from (Proj 𝒜)) := by rw [e]; infer_instance
  exact IsProper.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
    inferInstance

/-- For a geometric quotient, `𝒪_Y ⟶ φ_* 𝒪_Z` is injective on sections. Catches reading
`𝒪_Y = (φ_* 𝒪_Z)^G` as surjectivity onto the invariants only.
Catalogue: rt-def-geometric-quotient. -/
theorem IsGeometricQuotient.app_injective {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}
    (h : IsGeometricQuotient σ φ) (U : Y.left.Opens) : Function.Injective (φ.left.app U) := by
  intro t₁ t₂ e
  obtain ⟨t, -, hu⟩ := h.invariants U (φ.left.app U t₂)
    (ConcreteCategory.congr_hom
      (Scheme.Hom.congr_app (congrArg CommaMorphism.left h.invariant) U) t₂)
  exact (hu t₁ e).trans (hu t₂ rfl).symm

/-- For a universal geometric quotient, every base change is injective on sections. Catches a
⸢universal⸣ quotient that is only geometric itself.
Catalogue: rt-def-geometric-quotient. -/
theorem IsUniversalGeometricQuotient.app_injective_pullback {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}
    (h : IsUniversalGeometricQuotient σ φ) {Y' : Over S} (g : Y' ⟶ Y) (U : Y'.left.Opens) :
    Function.Injective ((pullback.snd φ g).left.app U) :=
  (h.universal Y' g).app_injective U

/-- Two GIT quotients are isomorphic under `Z`. Catches a carrier recording only an invariant
map, with no universal property.
Catalogue: rt-con-git-quotient. -/
theorem GITQuotient.exists_iso {σ : G ⊗ Z ⟶ Z} (Q Q' : GITQuotient σ) :
    ∃ e : Q.obj ≅ Q'.obj, Q.π ≫ e.hom = Q'.π := by
  have h := (isCategoricalQuotient_iff _ _).1
    Q.isUniversalCategoricalQuotient.isCategoricalQuotient
  have h' := (isCategoricalQuotient_iff _ _).1
    Q'.isUniversalCategoricalQuotient.isCategoricalQuotient
  obtain ⟨f, hf, -⟩ := h.2 _ Q'.π h'.1
  obtain ⟨f', hf', -⟩ := h'.2 _ Q.π h.1
  refine ⟨⟨f, f', ?_, ?_⟩, hf⟩
  · exact (h.2 _ Q.π h.1).unique (by rw [← Category.assoc, hf, hf']) (Category.comp_id _)
  · exact (h'.2 _ Q'.π h'.1).unique (by rw [← Category.assoc, hf', hf]) (Category.comp_id _)

/-- The quotient map `Z ⟶ Z/G` of a GIT quotient is an epimorphism. Catches a carrier recording
only an invariant map (uniqueness of factorisations fails, e.g. for `Z ⟶ Z ⊔ Z`).
Catalogue: rt-con-git-quotient. -/
theorem GITQuotient.epi_π {σ : G ⊗ Z ⟶ Z} (Q : GITQuotient σ) : Epi Q.π := by
  have h := (isCategoricalQuotient_iff _ _).1
    Q.isUniversalCategoricalQuotient.isCategoricalQuotient
  exact ⟨fun {W} f g e =>
    (h.2 W (Q.π ≫ f) (by rw [reassoc_of% h.1])).unique rfl e.symm⟩

/-- For the trivial action the identity is a GIT quotient (helper for `GITQuotient.point`). -/
noncomputable def GITQuotient.ofTrivial : GITQuotient (snd G Z) :=
  ⟨Z, 𝟙 Z, isUniversalCategoricalQuotient_snd_id⟩

/-- The GIT quotient of the point `Spec ℂ` by the trivial group over `Spec ℂ`. -/
noncomputable def GITQuotient.point :
    GITQuotient (snd (Over.mk (𝟙 (Spec (.of ℂ)))) (Over.mk (𝟙 (Spec (.of ℂ))))) :=
  GITQuotient.ofTrivial

/-- For the trivial action all of `Sym(𝔤)` is invariant: `c(𝔤) = 𝔤*`. Catches invariants
cut out by a condition the identity fails (e.g. `ρ h x = -x`).
Catalogue: rt-def-adjoint-quotient. -/
theorem symInvariants_trivial (H 𝔤 : Type) [Group H] [AddCommGroup 𝔤] [Module ℚ 𝔤] :
    symInvariants (Representation.trivial ℚ H 𝔤) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Algebra.mem_iInf.2 fun h => ?_
  have e : Representation.trivial ℚ H 𝔤 h = LinearMap.id :=
    LinearMap.ext fun v => Representation.trivial_apply ℚ h v
  rw [AlgHom.mem_equalizer, e, LinearMap.comp_id, SymmetricAlgebra.lift_ι]

/-- Under the sign action of `-1` on `ℚ`, the linear form `ι 1 ∈ Sym(ℚ)` is not invariant.
Catches invariance under SOME `h` (the supremum) instead of every `h`.
Catalogue: rt-def-adjoint-quotient. -/
theorem iota_one_not_mem_symInvariants :
    SymmetricAlgebra.ι ℚ ℚ 1 ∉ symInvariants (Units.coeHom (Module.End ℚ ℚ)) := by
  intro hx
  have h := Algebra.mem_iInf.1 hx (-1)
  rw [AlgHom.mem_equalizer, SymmetricAlgebra.lift_ι_apply] at h
  have h2 := congrArg (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) h
  norm_num [SymmetricAlgebra.lift_ι_apply] at h2

/-- The fibre of the identity of a space over a point is a subsingleton at every algebra.
Catches a fibre ignoring the basepoint.
Catalogue: rt-con-g-acts-fiberwise-m. -/
theorem Space.fibre_id_subsingleton {k : CommRingCat.{u}} {X : Space k} (x : X.obj (.of k k))
    (A : CommAlgCat.{u} k) : Subsingleton ((Space.fibre (𝟙 X) x).obj A) :=
  ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- Transport along the identity isomorphism is the original action. Catches a transport that
discards the action (the trivial action).
Catalogue: rt-con-g-acts-fiberwise-m. -/
theorem Space.GroupAction.transport_refl_smul {k : CommRingCat.{u}}
    {Γ : CommAlgCat.{u} k ⥤ GrpCat.{u}} {F : Space k} (a : Space.GroupAction Γ F)
    (A : CommAlgCat.{u} k) (g : Γ.obj A) (x : F.obj A) :
    (a.transport (Iso.refl Γ)).smul A g x = a.smul A g x :=
  rfl

/-- The trivial action of a group-valued space on a space. -/
def Space.GroupAction.trivial {k : CommRingCat.{u}} (Γ : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (F : Space k) : Space.GroupAction Γ F where
  smul _ _ x := x
  one_smul _ _ := rfl
  mul_smul _ _ _ _ := rfl
  naturality _ _ _ := rfl

/-- The trivial group acting on the point `Spec ℤ` over itself. -/
noncomputable def Space.GroupAction.trivialPoint :
    Space.GroupAction ((Functor.const (CommAlgCat.{0} (CommRingCat.of ℤ))).obj (GrpCat.of PUnit))
      (Space.ofScheme (Over.mk (𝟙 (Spec (.of ℤ))))) :=
  Space.GroupAction.trivial _ _

/-- The `ℂ`-points of `Spec ℂ` over itself form a subsingleton. Catches `ℂ`-points not
required to lie over `Spec ℂ` (the identity and complex conjugation would be two points).
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.subsingleton_terminal :
    Subsingleton (ComplexPoints (Over.mk (𝟙 (Spec (.of ℂ))))) :=
  ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩

/-- No point satisfies `f(x) ∈ ∅`. Catches a basic set that drops the condition `f(x) ∈ W`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.evalSet_empty (X : Over (Spec (.of ℂ))) (V : X.left.Opens)
    (f : Γ(X.left, V)) : ComplexPoints.evalSet X V f ∅ = ∅ := by
  ext x
  simp [ComplexPoints.evalSet]

/-- With `W = ℂ` the basic set is the set of points lying in `V`. Catches a basic set that
drops (or inverts) the condition `x ∈ V`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.evalSet_univ (X : Over (Spec (.of ℂ))) (V : X.left.Opens)
    (f : Γ(X.left, V)) :
    ComplexPoints.evalSet X V f Set.univ = {x | ⊤ ≤ x.left ⁻¹ᵁ V} := by
  ext x
  simp [ComplexPoints.evalSet]

/-- `{x ∈ V | f(x) ∈ W}` is open in the analytic topology for `W` open. Catches a topology
generated from closed `W` (or the indiscrete topology).
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.isOpen_evalSet (X : Over (Spec (.of ℂ))) (V : X.left.Opens)
    (f : Γ(X.left, V)) {W : Set ℂ} (hW : IsOpen W) : IsOpen (ComplexPoints.evalSet X V f W) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, f, W, hW, rfl⟩

/-- The projection of a total analytic space with nonempty fibres is surjective. Catches charts
not required to lie over `T`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem TotalAnalyticSpace.proj_surjective {T : Type} [TopologicalSpace T]
    (Z : TotalAnalyticSpace T) (hne : ∀ i, Nonempty (ComplexPoints (Z.fibre i))) :
    Function.Surjective Z.proj := by
  intro t
  have ht : t ∈ ⨆ i, Z.cover i := by rw [Z.iSup_cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 ht
  obtain ⟨z⟩ := hne i
  refine ⟨((Z.triv i).symm (⟨t, hi⟩, z)).1, ?_⟩
  have := Z.triv_fst i ((Z.triv i).symm (⟨t, hi⟩, z))
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

/-- The empty total analytic space over the empty base. -/
def TotalAnalyticSpace.empty : TotalAnalyticSpace Empty where
  E := Empty
  proj := ContinuousMap.id _
  ι := Empty
  cover := Empty.elim
  iSup_cover := by ext x; exact x.elim
  fibre := Empty.elim
  locallyOfFiniteType i := i.elim
  triv i := i.elim
  triv_fst i := i.elim
  transition i := i.elim

/-- If all families are isomorphic (codiscrete `Bool`) the moduli functor is a subsingleton.
Catches a moduli functor of families rather than isomorphism classes.
Catalogue: rt-def-analytic-moduli-functor-m. -/
theorem moduliFunctor_codiscrete_subsingleton {C : Type} [Category.{0} C] (T : Cᵒᵖ) :
    Subsingleton ((moduliFunctor ((Functor.const Cᵒᵖ).obj (Cat.of (Codiscrete Bool)))).obj T) :=
  ⟨fun a b => Quot.induction_on₂ a b fun _ _ =>
    Quot.sound ⟨Codiscrete.iso _ _⟩⟩

/-- Non-isomorphic families give distinct points of the moduli functor (discrete `Bool`).
Catches a moduli functor collapsing non-isomorphic families (e.g. connected components).
Catalogue: rt-def-analytic-moduli-functor-m. -/
theorem moduliFunctor_discrete_ne {C : Type} [Category.{0} C] (T : Cᵒᵖ) :
    (Quot.mk _ ⟨true⟩ : (moduliFunctor ((Functor.const Cᵒᵖ).obj (Cat.of (Discrete Bool)))).obj T) ≠
      Quot.mk _ ⟨false⟩ := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  exact absurd (Discrete.eq_of_hom e.hom) (by decide)

section Split

variable {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}

/-- Equal composites have equal `appLE`. -/
private lemma appLE_comp_eq {X X₁ X₂ W : Scheme.{u}} {f : X ⟶ X₁} {g : X₁ ⟶ W} {f' : X ⟶ X₂}
    {g' : X₂ ⟶ W} (e : f ≫ g = f' ≫ g') (U : W.Opens) (V : X.Opens) (h h') :
    g.app U ≫ f.appLE _ V h = g'.app U ≫ f'.appLE _ V h' := by
  have : ∀ (k : X ⟶ W) (_ : k = f' ≫ g') (h₁ : V ≤ k ⁻¹ᵁ U),
      k.appLE U V h₁ = (f' ≫ g').appLE U V h' := by
    rintro k rfl _; rfl
  exact (Scheme.Hom.comp_appLE f g U V h).symm.trans
    ((this _ e h).trans (Scheme.Hom.comp_appLE f' g' U V h'))

/-- Elementwise form of `appLE_comp_eq`. -/
private lemma appLE_comp_eq_apply {X X₁ X₂ W : Scheme.{u}} {f : X ⟶ X₁} {g : X₁ ⟶ W}
    {f' : X ⟶ X₂} {g' : X₂ ⟶ W} (e : f ≫ g = f' ≫ g') (U : W.Opens) (V : X.Opens) (h h')
    (x : Γ(W, U)) :
    f.appLE _ V h (g.app U x) = f'.appLE _ V h' (g'.app U x) := by
  simpa only [CommRingCat.comp_apply] using
    ConcreteCategory.congr_hom (appLE_comp_eq e U V h h') x

/-- A split invariant map is a categorical quotient. -/
private theorem isCategoricalQuotient_of_split (h : σ ≫ φ = snd G Z ≫ φ) (s : Y ⟶ Z)
    (ℓ : Z ⟶ G ⊗ Z) (hs : s ≫ φ = 𝟙 Y) (hℓ₁ : ℓ ≫ σ = 𝟙 Z) (hℓ₂ : ℓ ≫ snd G Z = φ ≫ s) :
    IsCategoricalQuotient σ φ :=
  (isCategoricalQuotient_iff σ φ).2 ⟨h, fun _ ψ hψ => ⟨s ≫ ψ, by
    calc φ ≫ s ≫ ψ = ℓ ≫ snd G Z ≫ ψ := by rw [reassoc_of% hℓ₂]
      _ = ℓ ≫ σ ≫ ψ := by rw [hψ]
      _ = ψ := by rw [reassoc_of% hℓ₁], fun f hf => by rw [← hf, reassoc_of% hs]⟩⟩

/-- A split invariant map with a section of the orbit map is a geometric quotient. -/
private theorem isGeometricQuotient_of_split (h : σ ≫ φ = snd G Z ≫ φ) (s : Y ⟶ Z)
    (ℓ : Z ⟶ G ⊗ Z) (hs : s ≫ φ = 𝟙 Y) (hℓ₁ : ℓ ≫ σ = 𝟙 Z) (hℓ₂ : ℓ ≫ snd G Z = φ ≫ s)
    (r : pullback φ φ ⟶ G ⊗ Z) (hr : r ≫ pullback.lift σ (snd G Z) h = 𝟙 _) :
    IsGeometricQuotient σ φ := by
  have hs' : s.left ≫ φ.left = 𝟙 _ := congrArg CommaMorphism.left hs
  have hℓ₁' : ℓ.left ≫ σ.left = 𝟙 _ := congrArg CommaMorphism.left hℓ₁
  have hℓ₂' : ℓ.left ≫ (snd G Z).left = φ.left ≫ s.left := congrArg CommaMorphism.left hℓ₂
  have hr' : r.left ≫ (pullback.lift σ (snd G Z) h).left = 𝟙 _ := congrArg CommaMorphism.left hr
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · have : Surjective (s.left ≫ φ.left) := by rw [hs']; infer_instance
    exact Surjective.of_comp s.left φ.left
  · have : Surjective (r.left ≫ (pullback.lift σ (snd G Z) h).left) := by
      rw [hr']; infer_instance
    exact Surjective.of_comp r.left _
  · refine Topology.IsQuotientMap.of_inverse (f := s.left) s.left.continuous
      φ.left.continuous fun y => ?_
    rw [← Scheme.Hom.comp_apply, hs']
    rfl
  · intro U x hx
    have hU : s.left ⁻¹ᵁ φ.left ⁻¹ᵁ U = U := congrArg (· ⁻¹ᵁ U) hs'
    have hW : ℓ.left ⁻¹ᵁ σ.left ⁻¹ᵁ φ.left ⁻¹ᵁ U = φ.left ⁻¹ᵁ U :=
      congrArg (· ⁻¹ᵁ φ.left ⁻¹ᵁ U) hℓ₁'
    have hW' : ℓ.left ⁻¹ᵁ (snd G Z).left ⁻¹ᵁ φ.left ⁻¹ᵁ U =
        φ.left ⁻¹ᵁ s.left ⁻¹ᵁ φ.left ⁻¹ᵁ U :=
      congrArg (· ⁻¹ᵁ φ.left ⁻¹ᵁ U) hℓ₂'
    have e₁ : ℓ.left ≫ σ.left = 𝟙 Z.left ≫ 𝟙 Z.left := by rw [hℓ₁', Category.comp_id]
    have key : x = φ.left.appLE (s.left ⁻¹ᵁ φ.left ⁻¹ᵁ U) (φ.left ⁻¹ᵁ U)
        (by rw [hU]) (s.left.app _ x) := by
      calc x = Scheme.Hom.appLE (𝟙 Z.left) _ (φ.left ⁻¹ᵁ U) le_rfl
            (Scheme.Hom.app (𝟙 Z.left) _ x) := by
            simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
            exact (ConcreteCategory.congr_hom (Z.left.presheaf.map_id _) x).symm
        _ = ℓ.left.appLE _ (φ.left ⁻¹ᵁ U) hW.ge (σ.left.app _ x) :=
            (appLE_comp_eq_apply e₁ _ _ _ _ x).symm
        _ = ℓ.left.appLE _ (φ.left ⁻¹ᵁ U) (hW.ge.trans (Scheme.Hom.preimage_mono _
              (leOfHom (eqToHom (congrArg (fun f : G ⊗ Z ⟶ Y => f.left ⁻¹ᵁ U) h)))))
              ((snd G Z).left.app _ x) := by
            rw [hx, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]; rfl
        _ = _ := appLE_comp_eq_apply hℓ₂' _ _ _ _ x
    have ex : φ.left.app U (Y.left.presheaf.map (eqToHom hU.symm).op (s.left.app _ x)) = x := by
      rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      exact key.symm
    refine ⟨_, ex, fun t ht => ?_⟩
    have e₂ : s.left ≫ φ.left = 𝟙 Y.left ≫ 𝟙 Y.left := by rw [hs', Category.comp_id]
    have h₁ : t = s.left.appLE (φ.left ⁻¹ᵁ U) U hU.ge (φ.left.app U t) := by
      calc t = Scheme.Hom.appLE (𝟙 Y.left) U U le_rfl (Scheme.Hom.app (𝟙 Y.left) U t) := by
            simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
            exact (ConcreteCategory.congr_hom (Y.left.presheaf.map_id _) t).symm
        _ = _ := (appLE_comp_eq_apply e₂ U U _ _ t).symm
    rw [h₁, ht, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

end Split

/-- The trivial group acting trivially: any isomorphism out of `Z` is a geometric quotient. -/
private theorem isGeometricQuotient_unit_of_isIso (φ : Z ⟶ Y) [IsIso φ] :
    IsGeometricQuotient (snd (𝟙_ (Over S)) Z) φ :=
  isGeometricQuotient_of_split rfl (inv φ) (lift (toUnit Z) (𝟙 Z)) (IsIso.inv_hom_id φ)
    (lift_snd _ _) (by rw [lift_snd, IsIso.hom_inv_id]) (lift (toUnit _) (pullback.fst φ φ))
    (pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, lift_snd, Category.id_comp])
      (by rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
          exact (cancel_mono φ).1 pullback.condition))

/-- Degenerate case: the trivial group `𝟙_ (Over S)` acting on `Z` by `pr₂` has the identity of
`Z` as geometric quotient. Catches orbit or submersion conditions that fail for a trivial action.
Catalogue: rt-def-geometric-quotient. -/
theorem isGeometricQuotient_snd_id : IsGeometricQuotient (snd (𝟙_ (Over S)) Z) (𝟙 Z) :=
  isGeometricQuotient_unit_of_isIso (𝟙 Z)

/-- Degenerate case: the trivial group `𝟙_ (Over S)` acting on `Z` by `pr₂` has the identity of
`Z` as universal geometric quotient. Catches base change with the wrong projection, or a wrongly
induced action on `Z ×_Z Y'`.
Catalogue: rt-def-geometric-quotient. -/
theorem isUniversalGeometricQuotient_snd_id :
    IsUniversalGeometricQuotient (snd (𝟙_ (Over S)) Z) (𝟙 Z) := by
  refine ⟨rfl, fun Y' g => ?_⟩
  have e : pullbackAction (snd (𝟙_ (Over S)) Z) (φ := 𝟙 Z) rfl g = snd _ _ :=
    pullback.hom_ext (by simp only [pullbackAction, pullback.lift_fst, whiskerLeft_snd])
      (by simp only [pullbackAction, pullback.lift_snd])
  rw [e]
  exact isGeometricQuotient_unit_of_isIso _

section Translation

open MonObj

variable (G : Over S) [GrpObj G]

/-- The structure map `G ⟶ S` is invariant under left translation. -/
private lemma mul_toUnit : μ[G] ≫ toUnit G = snd G G ≫ toUnit G := toUnit_unique _ _

/-- The unit section of the base change `G ×_S Y' ⟶ Y'`. -/
private noncomputable def unitSection {Y' : Over S} (g : Y' ⟶ 𝟙_ (Over S)) :
    Y' ⟶ pullback (toUnit G) g :=
  pullback.lift (toUnit Y' ≫ η) (𝟙 Y') (toUnit_unique _ _)

/-- `(a, y) ↦ (a, (1, y))`, so that `(a, y) = a · (1, y)`. -/
private noncomputable def splitting {Y' : Over S} (g : Y' ⟶ 𝟙_ (Over S)) :
    pullback (toUnit G) g ⟶ G ⊗ pullback (toUnit G) g :=
  lift (pullback.fst _ _) (pullback.snd _ _ ≫ unitSection G g)

private lemma splitting_action {Y' : Over S} (g : Y' ⟶ 𝟙_ (Over S)) :
    splitting G g ≫ pullbackAction μ[G] (mul_toUnit G) g = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackAction_fst, Category.id_comp, splitting, lift_whiskerLeft_assoc,
      Category.assoc, unitSection, pullback.lift_fst, ← Category.assoc]
    exact lift_comp_one_right _ _
  · rw [Category.assoc, pullbackAction_snd, Category.id_comp, splitting, lift_snd_assoc,
      Category.assoc, unitSection, pullback.lift_snd, Category.comp_id]

/-- `((a, y), (b, y)) ↦ (a b⁻¹, (b, y))`: a section of the orbit map of the base change. -/
private noncomputable def orbitSection {Y' : Over S} (g : Y' ⟶ 𝟙_ (Over S)) :
    pullback (pullback.snd (toUnit G) g) (pullback.snd (toUnit G) g) ⟶
      G ⊗ pullback (toUnit G) g :=
  lift ((pullback.fst _ _ ≫ pullback.fst _ _) * (pullback.snd _ _ ≫ pullback.fst _ _)⁻¹)
    (pullback.snd _ _)

private lemma orbitSection_lift {Y' : Over S} (g : Y' ⟶ 𝟙_ (Over S)) :
    orbitSection G g ≫ pullback.lift (pullbackAction μ[G] (mul_toUnit G) g)
      (snd G _) (pullbackAction_snd _ _ _) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackAction_fst, orbitSection, lift_whiskerLeft_assoc,
        ← Hom.mul_def, inv_mul_cancel_right]
    · rw [Category.assoc, pullbackAction_snd, orbitSection, lift_snd_assoc, pullback.condition]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp, orbitSection, lift_snd]

/-- Left translation on `G` has categorical quotient the structure map `G ⟶ S`. -/
private theorem isCategoricalQuotient_mul : IsCategoricalQuotient μ[G] (toUnit G) :=
  isCategoricalQuotient_of_split (mul_toUnit G) η[G] (lift (𝟙 G) (toUnit G ≫ η))
    (toUnit_unique _ _) (lift_comp_one_right _ _) (lift_snd _ _)

/-- Left translation on `G` has universal categorical quotient `G ⟶ S`. -/
private theorem isUniversalCategoricalQuotient_mul :
    IsUniversalCategoricalQuotient μ[G] (toUnit G) :=
  ⟨mul_toUnit G, fun _ g => isCategoricalQuotient_of_split (pullbackAction_snd _ _ _)
    (unitSection G g) (splitting G g) (pullback.lift_snd _ _ _) (splitting_action G g)
    (lift_snd _ _)⟩

/-- Left translation on `G` has geometric quotient `G ⟶ S`. -/
private theorem isGeometricQuotient_mul : IsGeometricQuotient μ[G] (toUnit G) := by
  refine isGeometricQuotient_of_split (mul_toUnit G) η[G] (lift (𝟙 G) (toUnit G ≫ η))
    (toUnit_unique _ _) (lift_comp_one_right _ _) (lift_snd _ _)
    (lift (pullback.fst _ _ * (pullback.snd _ _)⁻¹) (pullback.snd _ _)) ?_
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Hom.mul_def,
      inv_mul_cancel_right]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp, lift_snd]

/-- Left translation on `G` has universal geometric quotient `G ⟶ S`. -/
private theorem isUniversalGeometricQuotient_mul :
    IsUniversalGeometricQuotient μ[G] (toUnit G) :=
  ⟨mul_toUnit G, fun _ g => isGeometricQuotient_of_split (pullbackAction_snd _ _ _)
    (unitSection G g) (splitting G g) (pullback.lift_snd _ _ _) (splitting_action G g)
    (lift_snd _ _) (orbitSection G g) (orbitSection_lift G g)⟩

end Translation

/-- Degenerate case: the base `S` is quasi-projective over itself, via the point `[1] ∈ ℙ⁰_S` (a
section of the separated `ℙ⁰_S ⟶ S`, hence a closed immersion). Catches a quasi-projectivity
that no base satisfies (e.g. an empty or non-immersive `ℙ⁰_S`).
Catalogue: rt-def-good-quotient. -/
theorem isQuasiProjectiveOver_tensorUnit (S : Scheme.{u}) :
    IsQuasiProjectiveOver (𝟙_ (Over S)) := by
  let x : MvPolynomial (Fin (0 + 1)) (ULift.{u} ℤ) := MvPolynomial.X 0
  have f_deg : x ∈ MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ) 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)
  let ev : MvPolynomial (Fin (0 + 1)) (ULift.{u} ℤ) →+* Γ(S, ⊤) :=
    MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) fun _ => 1
  have hu : IsUnit (ev x) := by simp [ev, x]
  let ρ : HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) x →+* Γ(S, ⊤) :=
    (IsLocalization.Away.lift (S := Localization.Away x) x hu).comp
      (algebraMap (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) x) (Localization.Away x))
  let a : S ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) :=
    S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) _ f_deg one_pos
  let i : S ⟶ projectiveSpaceOver 0 S := pullback.lift a (𝟙 S) (terminal.hom_ext _ _)
  have hi : i ≫ pullback.snd _ _ = 𝟙 S := pullback.lift_snd _ _ _
  have h₁ : IsSeparated (pullback.snd _ _ : projectiveSpaceOver 0 S ⟶ S) :=
    IsSeparated.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      inferInstance
  have h₂ : IsClosedImmersion (i ≫ pullback.snd _ _) := by rw [hi]; infer_instance
  have : IsClosedImmersion i := @IsClosedImmersion.of_comp _ _ _ i _ h₂ h₁
  exact ⟨0, i, inferInstance, inferInstance, hi⟩

section Gm

open MonObj

/-- The multiplicative group `𝔾ₘ = Spec ℂ[T, T⁻¹]` over `Spec ℂ`, a group object via the Hopf
algebra `ℂ[T, T⁻¹] = ℂ[ℤ]`. -/
noncomputable abbrev gmC : Over (Spec (.of ℂ)) :=
  (Spec (.of (LaurentPolynomial ℂ))).asOver (Spec (.of ℂ))

/-- `𝔾ₘ` acting on itself by left translation: the structure map `𝔾ₘ ⟶ Spec ℂ` is a
categorical quotient (Mumford, GIT, Def. 0.5; the quotient of a trivial torsor).
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem isCategoricalQuotient_Gm : IsCategoricalQuotient μ[gmC] (toUnit gmC) :=
  isCategoricalQuotient_mul gmC

/-- `𝔾ₘ` acting on itself by left translation: `𝔾ₘ ⟶ Spec ℂ` is a universal categorical
quotient.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
theorem isUnivCatQuotient_Gm :
    IsUniversalCategoricalQuotient μ[gmC] (toUnit gmC) :=
  isUniversalCategoricalQuotient_mul gmC

/-- `𝔾ₘ` acting on itself by left translation: `𝔾ₘ ⟶ Spec ℂ` is a good quotient (affine map,
quasi-projective base `Spec ℂ = ℙ⁰_ℂ`).
Catalogue: rt-def-good-quotient. -/
theorem isGoodQuotient_Gm : IsGoodQuotient μ[gmC] (toUnit gmC) where
  toIsUniversalCategoricalQuotient := isUniversalCategoricalQuotient_mul gmC
  isAffineHom := isAffineHom_of_isAffine (X := Spec (.of (LaurentPolynomial ℂ)))
    (Y := Spec (.of ℂ)) _
  isQuasiProjective := isQuasiProjectiveOver_tensorUnit _

/-- `𝔾ₘ` acting on itself by left translation: `𝔾ₘ ⟶ Spec ℂ` is a geometric quotient
(Mumford, GIT, Def. 0.6).
Catalogue: rt-def-geometric-quotient. -/
theorem isGeometricQuotient_Gm : IsGeometricQuotient μ[gmC] (toUnit gmC) :=
  isGeometricQuotient_mul gmC

/-- `𝔾ₘ` acting on itself by left translation: `𝔾ₘ ⟶ Spec ℂ` is a universal geometric quotient
(Mumford, GIT, Def. 0.7).
Catalogue: rt-def-geometric-quotient. -/
theorem isUnivGeomQuotient_Gm :
    IsUniversalGeometricQuotient μ[gmC] (toUnit gmC) :=
  isUniversalGeometricQuotient_mul gmC

/-- The GIT quotient `𝔾ₘ / 𝔾ₘ = Spec ℂ` of `𝔾ₘ` by left translation.
Catalogue: rt-con-git-quotient. -/
noncomputable def gitQuotient_Gm : GITQuotient μ[gmC] :=
  ⟨𝟙_ _, toUnit gmC, isUniversalCategoricalQuotient_mul gmC⟩

end Gm

/-- The group-valued space `𝔾ₘ : A ↦ Aˣ` over `ℂ`. -/
def Space.unitsC : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)

/-- The affine line `𝔸¹ : A ↦ A` over `ℂ`, as a space. -/
abbrev Space.affineLineC : Space (CommRingCat.of ℂ) :=
  forget (CommAlgCat.{0} (CommRingCat.of ℂ))

/-- `𝔾ₘ` acting on `𝔸¹` by scaling, `u · a = u a`, naturally in the `ℂ`-algebra.
Catalogue: rt-con-g-acts-fiberwise-m. -/
def Space.GroupAction.scaling : Space.GroupAction Space.unitsC Space.affineLineC where
  smul (A : CommAlgCat.{0} (CommRingCat.of ℂ)) (u : Aˣ) (a : A) := (u : A) * a
  one_smul A a := one_mul a
  mul_smul A g h a := (congrArg (· * a) (Units.val_mul g h)).trans (_root_.mul_assoc _ _ _)
  naturality f g a := by simp [Space.unitsC]; rfl

/-- The affine line `𝔸¹_ℂ = Spec ℂ[X]` over `Spec ℂ`. -/
noncomputable abbrev a1C : Over (Spec (.of ℂ)) :=
  (Spec (.of (Polynomial ℂ))).asOver (Spec (.of ℂ))

/-- The total analytic space of the constant local system `𝔸¹` over `ℂ`: `ℂ × 𝔸¹(ℂ)^an`, one
chart, identity transitions.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
noncomputable def TotalAnalyticSpace.constant : TotalAnalyticSpace ℂ where
  E := ℂ × ComplexPoints a1C
  proj := ContinuousMap.fst
  ι := Unit
  cover _ := ⊤
  iSup_cover := iSup_const
  fibre _ := a1C
  locallyOfFiniteType _ := locallyOfFiniteType_specOverSpec
  triv _ :=
    { toFun e := (⟨e.1.1, trivial⟩, e.1.2)
      invFun p := ⟨(p.1.1, p.2), trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  triv_fst _ _ := rfl
  transition _ _ _ _ _ := ⟨⊤, trivial, Iso.refl _, fun _ _ _ _ => (Category.comp_id _).symm⟩

/-- Post-composition `X(ℂ) ⟶ X'(ℂ)` with a morphism `g : X ⟶ X'` over `Spec ℂ`. -/
noncomputable def ComplexPoints.map {X X' : Over (Spec (.of ℂ))} (g : X ⟶ X') :
    ComplexPoints X → ComplexPoints X' := fun x => x ≫ g

/-- Post-composition with a morphism over `Spec ℂ` is continuous in the analytic topology
(helper: the preimage of `{x ∈ V | f(x) ∈ W}` is `{x ∈ g⁻¹V | (g^* f)(x) ∈ W}`). -/
theorem ComplexPoints.continuous_map {X X' : Over (Spec (.of ℂ))} (g : X ⟶ X') :
    Continuous (ComplexPoints.map g) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, f, W, hW, rfl⟩
  convert ComplexPoints.isOpen_evalSet X (g.left ⁻¹ᵁ V) (g.left.app V f) hW using 1
  ext x
  exact Iff.rfl

/-- The automorphism `a ↦ -a` of `𝔸¹_ℂ` over `Spec ℂ`, from `X ↦ -X` on `ℂ[X]`. -/
noncomputable def a1CNeg : a1C ≅ a1C :=
  letI : Invertible (1 : ℂ) := invertibleOne
  letI : Invertible (-1 : ℂ) := invertibleNeg 1
  let e := Polynomial.algEquivCMulXAddC (-1 : ℂ) 0
  Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = _
    rw [← Spec.map_comp]
    congr 1
    ext1
    exact RingHom.ext e.commutes)

/-- The fibre automorphism of chart `b`: the identity for `false`, `a ↦ -a` for `true`. -/
noncomputable def a1CSign : Bool → (a1C ≅ a1C)
  | false => Iso.refl _
  | true => a1CNeg

/-- A total analytic space over `ℂ` with fibre `𝔸¹` and two charts (both all of `ℂ`): the chart
`false` is `(t, a) ↦ (t, a)`, the chart `true` is `(t, a) ↦ (t, -a)`, so the transition from
`false` to `true` is the non-identity scheme automorphism `a ↦ -a` of `𝔸¹_ℂ`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
noncomputable def TotalAnalyticSpace.signFlip : TotalAnalyticSpace ℂ where
  E := ℂ × ComplexPoints a1C
  proj := ContinuousMap.fst
  ι := Bool
  cover _ := ⊤
  iSup_cover := iSup_const
  fibre _ := a1C
  locallyOfFiniteType _ := locallyOfFiniteType_specOverSpec
  triv b :=
    { toFun e := (⟨e.1.1, trivial⟩, ComplexPoints.map (a1CSign b).hom e.1.2)
      invFun p := ⟨(p.1.1, ComplexPoints.map (a1CSign b).inv p.2), trivial⟩
      left_inv e := Subtype.ext (Prod.ext rfl ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (a1CSign b).hom_inv_id).trans (Category.comp_id _))))
      right_inv p := Prod.ext rfl ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (a1CSign b).inv_hom_id).trans (Category.comp_id _)))
      continuous_toFun := by
        have := ComplexPoints.continuous_map (a1CSign b).hom
        fun_prop
      continuous_invFun := by
        have := ComplexPoints.continuous_map (a1CSign b).inv
        fun_prop }
  triv_fst _ _ := rfl
  transition i j _ _ _ := ⟨⊤, trivial, (a1CSign i).symm ≪≫ a1CSign j,
    fun e _ _ _ => (congrArg (e.2 ≫ ·) ((a1CSign i).hom_inv_id_assoc (a1CSign j).hom).symm).trans
      (Category.assoc _ _ _).symm⟩

/-- The `ℂ`-point `c` of `𝔸¹_ℂ`, from evaluation `ℂ[X] → ℂ` at `c`. -/
noncomputable def a1CPoint (c : ℂ) : ComplexPoints a1C :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext1
    exact RingHom.ext fun z => Polynomial.eval_C)

/-- A global section `p` of `Spec R`, pulled back along `Spec φ` and read in `Γ(Spec S, ⊤) ≅ S`,
is `φ p`. -/
theorem spec_appLE_top {R S : CommRingCat} (φ : R ⟶ S) (h) (p : R) :
    (Scheme.ΓSpecIso S).hom ((Spec.map φ).appLE ⊤ ⊤ h ((Scheme.ΓSpecIso R).inv p)) = φ p := by
  have := congrArg (fun g => g.hom ((Scheme.ΓSpecIso R).inv p)) (Scheme.ΓSpecIso_naturality φ)
  simp only [CommRingCat.comp_apply] at this
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at this
  exact this.trans (by simp only [Iso.inv_hom_id_apply])

/-- The point `c` lies in `D(r) ⊆ 𝔸¹_ℂ` iff `r(c) ≠ 0`. -/
theorem a1CPoint_mem_basicOpen (c : ℂ) (r : Polynomial ℂ) (pt : Spec (.of ℂ)) :
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))).base pt ∈
      (PrimeSpectrum.basicOpen r : (Spec (.of (Polynomial ℂ))).Opens) ↔ r.eval c ≠ 0 := by
  have hb : (pt : PrimeSpectrum ℂ).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime (pt : PrimeSpectrum ℂ))
  show r ∉ Ideal.comap (Polynomial.evalRingHom c) (pt : PrimeSpectrum ℂ).asIdeal ↔ _
  rw [hb, Ideal.mem_comap, Ideal.mem_bot]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Near a point of `V ⊆ Spec R`, a section `f` over `V` is a fraction `a / rⁿ` on `D(r) ⊆ V`,
so at every `ℂ`-point `φ : R → ℂ` of `D(r)` its value times `φ(r)ⁿ` is `φ(a)`. -/
theorem exists_basicOpen_value_mul_pow {R : CommRingCat} (V : (Spec R).Opens) (f : Γ(Spec R, V))
    {p : Spec R} (hp : p ∈ V) : ∃ (r : R) (n : ℕ) (a : R),
      p ∈ (PrimeSpectrum.basicOpen r : (Spec R).Opens) ∧
      (PrimeSpectrum.basicOpen r : (Spec R).Opens) ≤ V ∧
      ∀ (φ : R ⟶ .of ℂ) (_ : ⊤ ≤ Spec.map φ ⁻¹ᵁ PrimeSpectrum.basicOpen r)
        (h : ⊤ ≤ Spec.map φ ⁻¹ᵁ V),
        (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec.map φ).appLE V ⊤ h f) * φ r ^ n = φ a := by
  obtain ⟨_, ⟨r, rfl⟩, hr, hrV⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.1 PrimeSpectrum.isBasis_basic_opens) hp
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := Γ(Spec R, PrimeSpectrum.basicOpen r)) r
    ((Spec R).presheaf.map (homOfLE hrV).op f)
  refine ⟨r, n, a, hr, hrV, fun φ hD h => ?_⟩
  have h1 : (Spec.map φ).appLE _ ⊤ hD ((Spec R).presheaf.map (homOfLE hrV).op f) =
      (Spec.map φ).appLE V ⊤ h f := by
    exact congrArg (fun g => g.hom f) (Scheme.Hom.map_appLE (Spec.map φ) hD (homOfLE hrV).op)
  have h2 : ∀ b : R, (Scheme.ΓSpecIso (.of ℂ)).hom
      ((Spec.map φ).appLE _ ⊤ hD (algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r) b)) = φ b := by
    intro b
    exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom.hom (congrArg (fun g => g.hom
      ((Scheme.ΓSpecIso R).inv b)) (Scheme.Hom.map_appLE (Spec.map φ) hD
        (homOfLE le_top).op))).trans (spec_appLE_top φ _ b)
  have e := congrArg (fun s => (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec.map φ).appLE _ ⊤ hD s)) ha
  simp only [map_mul, map_pow, h1, h2] at e
  exact e

/-- `c ↦ (evaluation at c)` is continuous `ℂ → 𝔸¹(ℂ)^an`: on `D(r)` a section is `a / rⁿ`,
a continuous function of `c`. -/
theorem continuous_a1CPoint : Continuous a1CPoint := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, f, W, hW, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  rintro c ⟨h, hc⟩
  obtain ⟨r, n, a, hr, hrV, key⟩ := exists_basicOpen_value_mul_pow V f
    (h (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial))
  have hD : ∀ c', r.eval c' ≠ 0 →
      ⊤ ≤ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c')) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen r : (Spec (.of (Polynomial ℂ))).Opens) :=
    fun c' hc' p _ => (a1CPoint_mem_basicOpen c' r p).2 hc'
  have val : ∀ c' (hc' : r.eval c' ≠ 0) (h' : ⊤ ≤ (a1CPoint c').left ⁻¹ᵁ V),
      (Scheme.ΓSpecIso (.of ℂ)).hom ((Spec (.of ℂ)).presheaf.map (homOfLE h').op
        ((a1CPoint c').left.app V f)) = a.eval c' / r.eval c' ^ n :=
    fun c' hc' h' => (eq_div_iff (pow_ne_zero _ hc')).2 (key _ (hD c' hc') h')
  have hc0 : r.eval c ≠ 0 := (a1CPoint_mem_basicOpen c r (default : Spec (.of ℂ))).1 hr
  refine ⟨{c' | r.eval c' ≠ 0 ∧ a.eval c' / r.eval c' ^ n ∈ W}, ?_, ?_, ?_⟩
  · rintro c' ⟨hc', hW'⟩
    have h' : ⊤ ≤ (a1CPoint c').left ⁻¹ᵁ V := (hD c' hc').trans fun p hp => hrV hp
    exact ⟨h', (val c' hc' h').symm ▸ hW'⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => ((Polynomial.continuous a).continuousAt.div
        ((Polynomial.continuous r).pow n).continuousAt (pow_ne_zero _ hx)).continuousWithinAt)
      (isOpen_ne_fun (Polynomial.continuous r) continuous_const) hW
  · exact ⟨hc0, val c hc0 h ▸ hc⟩

/-- The value `x(X) ∈ ℂ` of the coordinate `X` at a `ℂ`-point `x` of `𝔸¹_ℂ`. -/
noncomputable def a1CEval (x : ComplexPoints a1C) : ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom (x.left.appLE ⊤ ⊤ le_top
    ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X))

/-- Evaluation at `X` of the point `c` is `c`. -/
theorem a1CEval_a1CPoint (c : ℂ) : a1CEval (a1CPoint c) = c :=
  (spec_appLE_top _ _ _).trans Polynomial.eval_X

/-- Every `ℂ`-point of `𝔸¹_ℂ` is evaluation at its value at `X`. -/
theorem a1CPoint_a1CEval (x : ComplexPoints a1C) : a1CPoint (a1CEval x) = x := by
  obtain ⟨left, right, w⟩ := x
  obtain ⟨φ, rfl⟩ : ∃ φ : CommRingCat.of (Polynomial ℂ) ⟶ .of ℂ, Spec.map φ = left :=
    ⟨_, Spec.map_preimage _⟩
  have hC : CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]
    exact w
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map φ
  congr 1
  ext1
  refine Polynomial.ringHom_ext (fun z => ?_) ?_
  · exact (Polynomial.eval_C).trans (congrArg (fun g => g.hom z) hC).symm
  · exact (Polynomial.eval_X).trans (spec_appLE_top φ _ Polynomial.X)

/-- Evaluation at `X` is continuous `𝔸¹(ℂ)^an → ℂ`: the preimage of `W` is a basic open. -/
theorem continuous_a1CEval : Continuous a1CEval := by
  refine continuous_def.2 fun W hW => ?_
  convert ComplexPoints.isOpen_evalSet a1C ⊤
    ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) hW using 1
  ext x
  exact ⟨fun hx => ⟨le_top, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- Characterisation 2 at `n = 1`: evaluation at `X` is a homeomorphism `𝔸¹(ℂ)^an ≃ₜ ℂ`, so the
analytic topology on `𝔸¹(ℂ)` is the Euclidean one. Catches the discrete topology and any
topology strictly finer or coarser than the Euclidean one on `𝔸¹(ℂ)`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.nonempty_homeomorph_a1C : Nonempty (ComplexPoints a1C ≃ₜ ℂ) :=
  ⟨{ toFun := a1CEval
     invFun := a1CPoint
     left_inv := a1CPoint_a1CEval
     right_inv := a1CEval_a1CPoint
     continuous_toFun := continuous_a1CEval
     continuous_invFun := continuous_a1CPoint }⟩

/-- `𝔸¹(ℂ)` in the analytic topology is not discrete (`ℂ` is connected and `c ↦ c` is a
continuous injection `ℂ → 𝔸¹(ℂ)^an`). Catches the discrete topology `⊥`.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
theorem ComplexPoints.not_discreteTopology_a1C : ¬ DiscreteTopology (ComplexPoints a1C) := by
  intro _
  have h01 := PreconnectedSpace.constant inferInstance continuous_a1CPoint (x := 0) (y := 1)
  have := (a1CEval_a1CPoint 0).symm.trans ((congrArg a1CEval h01).trans (a1CEval_a1CPoint 1))
  exact zero_ne_one this

end AlgebraicGeometry
