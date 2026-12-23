import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.AlgebraicGeometry.EtaleCohomology.FundamentalGroup

universe w v u₁ u

open CategoryTheory Opposite Limits

noncomputable section

namespace CategoryTheory.Functor

/-- A corepresentable functor `F ≅ Hom(X₀, -)` is pro-represented by the one-term
system `(X₀)` over the one-point directed set. -/
def proRepresentationOfIso {C : Type u₁} [Category.{v} C] {F : C ⥤ Type v} (X₀ : C)
    (e : coyoneda.obj (op X₀) ≅ F) : F.ProRepresentation.{0} where
  I := PUnit
  system := (Functor.const _).obj X₀
  ι := { app _ := e.hom, naturality _ _ _ := by ext; simp }
  isColimit Y := Types.FilteredColimit.isColimitOf _ _
    (fun y => ⟨PUnit.unit, e.inv.app Y y, by simp⟩)
    (fun i j a b h => by
      cases i; cases j
      have hab := congrArg (e.inv.app Y) h
      simp only [mapCocone_ι_app, evaluation_obj_map, Iso.hom_inv_id_app_apply] at hab
      exact ⟨PUnit.unit, 𝟙 _, 𝟙 _, by rw [hab]⟩)

/-- The constant functor with value `Bool` on a one-object category with only the identity
morphism is not pro-representable. `Hom(X_i, Y)` is a point, so over a directed set the colimit
has at most one element. Over the non-directed set `{a, b}` (two incomparable points) the
colimit would be the two-element coproduct `Bool`.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
theorem ProRepresentation.isEmpty_const_bool :
    IsEmpty (((Functor.const (Discrete PUnit.{1})).obj Bool).ProRepresentation.{w}) := by
  refine ⟨fun P => ?_⟩
  let Y : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let t := ((evaluation _ (Type)).obj Y).mapCocone ⟨_, P.ι⟩
  obtain ⟨i, f, hf⟩ := Types.jointly_surjective_of_isColimit (P.isColimit Y) (t := t) true
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit (P.isColimit Y) (t := t) false
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have e1 := ConcreteCategory.congr_hom (t.w (homOfLE hik)) f
  have e2 := ConcreteCategory.congr_hom (t.w (homOfLE hjk)) g
  rw [ConcreteCategory.comp_apply] at e1 e2
  have h : true = false := by
    rw [← hf, ← hg, ← e1, ← e2]
    congr 1
    exact Subsingleton.elim (α := P.system.obj (op k) ⟶ Y) _ _
  exact Bool.noConfusion h

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

/-- If a geometric point `x̄ : Spec Ω → X` is itself finite étale, the one-term system `(x̄)`
is a universal covering system at `x̄`: the fibre functor `Hom_X(x̄, -)` is corepresented by
`x̄` in `FEt_X`.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
theorem exists_universalCoveringSystem_of_finite_etale {X : Scheme.{u}} (x : X.GeometricPoint)
    (h : IsFinite x.hom ∧ Etale x.hom) :
    ∃ P : UniversalCoveringSystem.{0} x, Nonempty P.I ∧
      ∀ i, P.system.obj (op i) = MorphismProperty.Over.mk ⊤ x.hom h := by
  let hF := Functor.FullyFaithful.ofFullyFaithful
    (MorphismProperty.Over.forget (@IsFinite ⊓ @Etale) ⊤ X)
  let e : coyoneda.obj (op (MorphismProperty.Over.mk ⊤ x.hom h)) ≅
      FiniteEtale.fiberFunctor x :=
    NatIso.ofComponents (fun Y => Equiv.toIso hF.homEquiv) fun f => by
      ext g
      exact Functor.map_comp (MorphismProperty.Over.forget (@IsFinite ⊓ @Etale) ⊤ X) g f
  exact ⟨Functor.proRepresentationOfIso _ e, ⟨PUnit.unit⟩, fun _ => rfl⟩

/-- `Spec ℂ → Spec ℝ` is finite and étale. -/
theorem complex_real_finite_etale_aux_etCoh :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  have : Algebra.Etale ℝ ℂ :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  refine ⟨(IsFinite.SpecMap_iff _).mpr ?_, HasRingHomProperty.Spec_iff.mpr ?_⟩
  · exact RingHom.finite_algebraMap.mpr inferInstance
  · exact RingHom.etale_algebraMap.mpr this

/-- At the geometric point `x̄ : Spec ℂ → Spec ℝ`, the cover `Spec ℂ → Spec ℝ` alone is a
universal covering system. With `Hom_X(X, -)` (sections) in place of the fibre functor this
fails, because `Spec ℝ` has no `ℝ`-morphism to `Spec ℂ`.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
theorem exists_universalCoveringSystem_complex_real :
    ∃ P : UniversalCoveringSystem.{0}
        (⟨ℂ, Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))⟩ : (Spec (.of ℝ)).GeometricPoint),
      Nonempty P.I ∧ ∀ i, P.system.obj (op i) =
        MorphismProperty.Over.mk ⊤ _ complex_real_finite_etale_aux_etCoh :=
  exists_universalCoveringSystem_of_finite_etale _ complex_real_finite_etale_aux_etCoh

/-- `π₁(X, x̄)` acts faithfully on the family of fibres: an element acting trivially on every
`F(Y)` is the identity.
Catalogue: nt-con-continuous-action-of-the-tale-fundamental-group-on-the-fibre. -/
theorem EtaleFundamentalGroup.eq_one_of_forall_fiberAction {X : Scheme.{u}}
    {x : X.GeometricPoint} (σ : EtaleFundamentalGroup X x)
    (h : ∀ Y y, ConcreteCategory.hom (((EtaleFundamentalGroup.fiberAction x).obj Y).ρ σ) y = y) :
    σ = 1 := by
  apply Iso.ext
  ext Y y
  exact h Y y

/-- The action of the étale fundamental group on the fibre is continuous: each orbit map
`σ ↦ σ • y` is continuous into the discrete space `F(Y)`.
Catalogue: nt-con-continuous-action-of-the-tale-fundamental-group-on-the-fibre. -/
theorem EtaleFundamentalGroup.continuous_fiberAction {X : Scheme.{u}} (x : X.GeometricPoint)
    (Y : X.FiniteEtale) (y : ((EtaleFundamentalGroup.fiberAction x).obj Y).V) :
    @Continuous _ _ _ ⊥
      (fun σ : EtaleFundamentalGroup X x =>
        ConcreteCategory.hom (((EtaleFundamentalGroup.fiberAction x).obj Y).ρ σ) y) :=
  continuous_iInf_dom (i := Y) (continuous_iInf_dom (i := y) continuous_induced_dom)

/-- Degenerate case: the fibre of the identity cover `𝟙 : X → X` is a single point (`x̄` itself),
so every `σ ∈ π₁(X, x̄)` acts trivially on it.
Catalogue: nt-con-continuous-action-of-the-tale-fundamental-group-on-the-fibre. -/
theorem EtaleFundamentalGroup.card_fiberAction_obj_id {X : Scheme.{u}} (x : X.GeometricPoint) :
    let V := ((EtaleFundamentalGroup.fiberAction x).obj
      (MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩)).V
    Nat.card V = 1 ∧ ∀ (σ : EtaleFundamentalGroup X x) (y : V),
      ConcreteCategory.hom (((EtaleFundamentalGroup.fiberAction x).obj
        (MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩)).ρ σ) y = y := by
  intro V
  have hs : ∀ a b : V, a = b := fun a b => by
    change Over.mk x.hom ⟶ Over.mk (𝟙 X) at a b
    have ha := Over.w a
    have hb := Over.w b
    simp only [Over.mk_hom] at ha hb
    exact Over.OverMorphism.ext (ha.trans hb.symm)
  have y₀ : V := Over.homMk x.hom (Category.comp_id x.hom)
  refine ⟨?_, fun σ y => hs _ _⟩
  have : Unique V := ⟨⟨y₀⟩, fun a => hs a y₀⟩
  exact Nat.card_unique

/-- `π₁(X, x̄)` acts freely on `F(x̄)` when the geometric point `x̄` is itself finite étale: an
element fixing the tautological point `𝟙 ∈ Hom_X(x̄, x̄)` is the identity (Yoneda). False for the
trivial action, since `π₁(Spec ℝ, Spec ℂ) = Gal(ℂ/ℝ)` is not trivial.
Catalogue: nt-con-continuous-action-of-the-tale-fundamental-group-on-the-fibre. -/
theorem EtaleFundamentalGroup.eq_one_of_fiberAction_apply_id {X : Scheme.{u}}
    (x : X.GeometricPoint) (h : IsFinite x.hom ∧ Etale x.hom) (σ : EtaleFundamentalGroup X x)
    (hσ : ConcreteCategory.hom (((EtaleFundamentalGroup.fiberAction x).obj
      (MorphismProperty.Over.mk ⊤ x.hom h)).ρ σ) (𝟙 (Over.mk x.hom)) = 𝟙 (Over.mk x.hom)) :
    σ = 1 := by
  let hF := Functor.FullyFaithful.ofFullyFaithful
    (MorphismProperty.Over.forget (@IsFinite ⊓ @Etale) ⊤ X)
  apply Iso.ext
  ext Y y
  let F := FiniteEtale.fiberFunctor x
  let C₀ : X.FiniteEtale := MorphismProperty.Over.mk ⊤ x.hom h
  change Over.mk x.hom ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj Y at y
  let g : C₀ ⟶ Y := hF.preimage y
  have hy : F.map g (𝟙 (Over.mk x.hom)) = y :=
    (Category.id_comp _).trans (hF.map_preimage (X := C₀) (Y := Y) y)
  have hn : σ.hom.app Y (F.map g (𝟙 _)) = F.map g (σ.hom.app C₀ (𝟙 _)) :=
    ConcreteCategory.congr_hom (σ.hom.naturality g) _
  change σ.hom.app Y y = y
  rw [← hy, hn]
  exact congrArg (F.map g) hσ

end AlgebraicGeometry.Scheme

namespace CommAlgCat.FiniteEtale

/-- `ℂ` itself, as a finite Galois extension of `ℝ` inside `ℂ`. -/
def complexTopAux : FiniteGaloisIntermediateField ℝ ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  haveI : IsGalois ℝ (⊤ : IntermediateField ℝ ℂ) := isGalois_iff_isGalois_top.mpr inferInstance
  haveI : FiniteDimensional ℝ (⊤ : IntermediateField ℝ ℂ) :=
    IntermediateField.topEquiv.symm.toLinearEquiv.finiteDimensional
  ⟨⊤⟩

/-- Some term of `ℝ̃` (at `Ω = ℂ`) has a fibre `Hom_ℝ(k_i, ℂ)` with two points. A constant
system `(ℝ)` has one-point fibres.
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
theorem exists_card_fiber_galoisSystem_eq_two :
    ∃ L, Nat.card ((fiber ℝ ℂ).obj (op ((galoisSystem ℝ ℂ).obj L).left)) = 2 := by
  refine ⟨complexTopAux, ?_⟩
  change Nat.card (↥(⊤ : IntermediateField ℝ ℂ) →ₐ[ℝ] ℂ) = 2
  have : FiniteDimensional ℝ (⊤ : IntermediateField ℝ ℂ) :=
    IntermediateField.topEquiv.symm.toLinearEquiv.finiteDimensional
  rw [Nat.card_eq_fintype_card, AlgHom.card, IntermediateField.finrank_top',
    Complex.finrank_real_complex]

/-- The points `k_i ↪ Ω` of `ℝ̃` exhaust `ℂ = ℝ^sep`: every `z ∈ ℂ` is the image of a point of
some `k_i`. The union of the `k_i` is the separable closure of `k` in `Ω`.
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
theorem exists_galoisSystem_hom_eq (z : ℂ) :
    ∃ L, ∃ a : ((galoisSystem ℝ ℂ).obj L).left.obj, ((galoisSystem ℝ ℂ).obj L).hom.hom a = z :=
  ⟨complexTopAux, (⟨z, trivial⟩ : (⊤ : IntermediateField ℝ ℂ)), rfl⟩

section Degenerate

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- Degenerate case: the term of `k̃` at the bottom index is `k` itself, of dimension one over
`k`, so its fibre `Hom_k(k, Ω)` is a point.
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
theorem finrank_galoisSystem_obj_bot :
    Module.finrank k ((galoisSystem k Ω).obj ⊥).left.obj = 1 := by
  change Module.finrank k (⊥ : IntermediateField k Ω) = 1
  exact IntermediateField.finrank_bot

/-- The fibre `Hom_k(k_i, Ω)` of the term of `k̃` at a finite Galois `k_i ⊆ Ω` has `[k_i : k]`
points. A constant system has one-point fibres.
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
theorem card_fiber_galoisSystem_obj (L : FiniteGaloisIntermediateField k Ω) :
    Nat.card ((fiber k Ω).obj (op ((galoisSystem k Ω).obj L).left)) =
      Module.finrank k L.toIntermediateField := by
  have hL : ∀ a : L.toIntermediateField,
      ((minpoly k a).map (algebraMap k Ω)).Splits := by
    intro a
    have := (Normal.splits (inferInstance : Normal k L.toIntermediateField) a).map
      (algebraMap L.toIntermediateField Ω)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  exact AlgHom.natCard_of_splits k L.toIntermediateField Ω hL

end Degenerate

section ProRepresentation

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The terms `k_i` of `k̃`, as a projective system in `(Et/k)ᵒᵖ`. -/
abbrev galoisProSystemAux :
    (FiniteGaloisIntermediateField k Ω)ᵒᵖ ⥤ (FiniteEtale.{u} k)ᵒᵖ :=
  (galoisSystem k Ω ⋙ CostructuredArrow.proj _ _).op

/-- Over a Galois extension `Ω/k`, every `k`-map `A → Ω` out of a finite étale algebra
lands in some finite Galois subextension `k_i`. -/
theorem exists_mem_of_algHom_aux [IsGalois k Ω] (A : FiniteEtale.{u} k) (φ : A →ₐ[k] Ω) :
    ∃ L : FiniteGaloisIntermediateField k Ω, ∀ a, φ a ∈ L.toIntermediateField := by
  let b := Module.finBasis k A
  refine ⟨.adjoin k (Set.range (φ ∘ b)), fun a => ?_⟩
  rw [← b.sum_repr a, map_sum]
  refine IntermediateField.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact IntermediateField.smul_mem _
    (FiniteGaloisIntermediateField.subset_adjoin k _ (Set.mem_range_self (f := φ ∘ b) i))

/-- Over a Galois extension `Ω/k`, the system `k̃` of finite Galois subextensions, with
the points `k_i ↪ Ω`, pro-represents the fibre functor `A ↦ Hom_k(A, Ω)` on `Et/k`:
`Hom_k(A, Ω) = colim_i Hom_k(A, k_i)` (Milne, p. 28). -/
def galoisProRepresentationAux [IsGalois k Ω] :
    (fiber.{u} k Ω ⋙ forget FintypeCat).ProRepresentation.{u} where
  I := FiniteGaloisIntermediateField k Ω
  system := galoisProSystemAux k Ω
  ι :=
    { app L :=
        { app Y := TypeCat.ofHom fun f =>
            ((galoisSystem k Ω).obj L).hom.hom.comp f.unop.hom.hom
          naturality _ _ _ := rfl }
      naturality _ _ _ := by ext; rfl }
  isColimit Y := by
    have : Nonempty (FiniteGaloisIntermediateField k Ω) := ⟨⊥⟩
    refine Types.FilteredColimit.isColimitOf' _ _ (fun φ => ?_) (fun L f g h => ?_)
    · obtain ⟨L, hL⟩ := exists_mem_of_algHom_aux k Ω Y.unop φ
      exact ⟨L, (FiniteEtale.ofHom (T := L)
        (φ.codRestrict L.toIntermediateField.toSubalgebra hL : Y.unop →ₐ[k] L)).op, rfl⟩
    · refine ⟨L, 𝟙 _, ?_⟩
      simp only [CategoryTheory.Functor.map_id]
      have h' : (IsScalarTower.toAlgHom k L Ω).comp f.unop.hom.hom =
          (IsScalarTower.toAlgHom k L Ω).comp g.unop.hom.hom := h
      apply Quiver.Hom.unop_inj
      ext a
      exact Subtype.ext (DFunLike.congr_fun h' a)

/-- `ℚ̄ = AlgebraicClosure ℚ` is a Galois extension of `ℚ`. -/
theorem isGalois_algebraicClosure_rat_aux : IsGalois ℚ (AlgebraicClosure ℚ) :=
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  haveI : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  ⟨⟩

end ProRepresentation

end CommAlgCat.FiniteEtale

namespace CategoryTheory.Functor

/-- Inhabitant: the fibre functor `A ↦ Hom_ℚ(A, ℚ̄)` on `Et/ℚ` is pro-represented by the
infinite directed system `ℚ̃` of all finite Galois extensions of `ℚ` inside `ℚ̄`.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
example : ProRepresentation (CommAlgCat.FiniteEtale.fiber ℚ (AlgebraicClosure ℚ) ⋙
    forget FintypeCat) :=
  haveI := CommAlgCat.FiniteEtale.isGalois_algebraicClosure_rat_aux
  CommAlgCat.FiniteEtale.galoisProRepresentationAux ℚ (AlgebraicClosure ℚ)

end CategoryTheory.Functor

namespace Given_3652d53d

namespace GivenExample

def target : Prop :=
    ∃ (C : Type)
      (inst1 : CategoryTheory.Category.{0, 0} C)
      (F : CategoryTheory.Functor.{0, 0, 0, 1} C Type)
      (s : CategoryTheory.Functor.ProRepresentation.{0, 0, 0} F),
      Nontrivial.{0} C ∧
      Nontrivial.{0} (CategoryTheory.Functor.ProRepresentation.I.{0, 0, 0} s) ∧
      ∀ (X : C), IsEmpty (CategoryTheory.Iso F (CategoryTheory.coyoneda.obj (Opposite.op X)))

end GivenExample

open CategoryTheory Opposite Limits

namespace GivenExample

namespace Sol

/-- The projective system `i ↦ -i` in the preorder category `ℤ`. -/
def sys : ℕᵒᵖ ⥤ ℤ where
  obj i := -(i.unop : ℤ)
  map {i j} f := homOfLE (by
    have h : j.unop ≤ i.unop := leOfHom f.unop
    omega)

/-- The terminal copresheaf on `ℤ`: the constant functor with value `PUnit`. -/
def F : ℤ ⥤ Type := (Functor.const ℤ).obj PUnit

/-- The cocone maps `Hom(-i, Y) → PUnit`. -/
def iota : sys.rightOp ⋙ coyoneda ⟶ (Functor.const ℕ).obj F where
  app i := { app := fun Y => ↾fun _ => PUnit.unit }

/-- For every `Y`, the one-point set `F(Y)` is the colimit of the sets `Hom(-i, Y)`. -/
noncomputable def isCol (Y : ℤ) :
    IsColimit (((evaluation ℤ Type).obj Y).mapCocone ⟨F, iota⟩) := by
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  ·
    intro x
    refine ⟨(-Y).toNat, homOfLE ?_, rfl⟩
    change -(((-Y).toNat : ℕ) : ℤ) ≤ Y
    omega
  ·
    intro i j xi xj _
    exact ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j),
      Subsingleton.elim (α := (sys.obj (op (max i j)) ⟶ Y)) _ _⟩

/-- The pro-representation of `F` by the system `(-i)_{i ∈ ℕ}`. -/
noncomputable def proRep : Functor.ProRepresentation.{0, 0, 0} F where
  I := ℕ
  system := sys
  ι := iota
  isColimit := isCol

/-- `F` is not representable, because `ℤ` has no least element. -/
theorem not_rep (X : ℤ) : IsEmpty (F ≅ coyoneda.obj (op X)) := by
  refine ⟨fun e => ?_⟩
  have f : X ⟶ X - 1 := e.hom.app (X - 1) PUnit.unit
  have h : X ≤ X - 1 := leOfHom f
  omega

end Sol

theorem solution : GivenExample.target :=
  ⟨ℤ, inferInstance, Sol.F, Sol.proRep, inferInstance,
    (inferInstance : Nontrivial ℕ), Sol.not_rep⟩

end GivenExample

end Given_3652d53d

