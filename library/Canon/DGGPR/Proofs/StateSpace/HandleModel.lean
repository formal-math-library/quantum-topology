/-
Models of handlebody fillings of a closed surface, and the dual of their state space.
-/
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DGGPR.Proofs.StateSpace.Minimal.Presentation
import Canon.DGGPR.Proofs.StateSpace.Quotient

/-!
# The state space of a modelled surface

A model of a closed connected surface `S` gives, at two sites, the surfaces with one pair of
points of a projective colour `P`, and the surfaces with both pairs. Fillings by handlebodies
with one coupon `P ⟶ X` span, and the closings pair a coupon with a form `φ : X ⟶ 𝟙` by the trace.
Then the dual of the space of the surface is the space of the forms.

## Main definitions

* `DGGPR.StateSpace.HandleModel`: a model of the fillings of a surface by handlebodies.
* `DGGPR.StateSpace.HandleModel.ActsAs`: a twist acts on the coupons by an automorphism.

## Main results

* `DGGPR.StateSpace.HandleModel.exists_dualEquiv`: the dual of the space of the surface.
-/

open CategoryTheory MonoidalCategory Canon Function DGGPR.Spanning

noncomputable section

universe v

namespace DGGPR.StateSpace

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {L : CobordismLaws C}

/-- The kernel on fillings of the surfaces with projective points. -/
abbrev fillingKernel (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) : FillingKernel (Cob L) k :=
  minimalKernel τ fun R : Cob L => HasProjectivePoints R.surface

/-- A model of the fillings of the surface `S` by handlebodies whose coupons go into `X`, for
the trace `t`: the colours at the sites are projective objects `P`, a pair of which stands for
the bundle `bundle P` with the vector `unit P`. -/
structure HandleModel (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (S : Cob L) (X : C) where
  /-- The surface under a cap at one of two sites. -/
  under : Bool × (isProjective C).FullSubcategory → Cob L
  /-- The cap. -/
  cap : ∀ i, under i ⟶ S
  /-- The surface under the caps at both sites. -/
  double : (isProjective C).FullSubcategory × (isProjective C).FullSubcategory → Cob L
  /-- The cap at the second site. -/
  capSecond : ∀ p, double p ⟶ under (false, p.1)
  /-- The cap at the first site. -/
  capFirst : ∀ p, double p ⟶ under (true, p.2)
  cap_comm : ∀ p, capSecond p ≫ cap (false, p.1) = capFirst p ≫ cap (true, p.2)
  /-- Every morphism from a surface with projective points lifts through a cap. -/
  exists_lift : ∀ Q : Cob L, HasProjectivePoints Q.surface →
    ∀ f : Q ⟶ S, ∃ i F, F ≫ cap i = f
  /-- Two lifts of one filling are linked. -/
  linked : ∀ i j (a : 𝟙_ (Cob L) ⟶ under i) (b : 𝟙_ (Cob L) ⟶ under j),
    a ≫ cap i = b ≫ cap j →
      Linked (s := fun p : (isProjective C).FullSubcategory × (isProjective C).FullSubcategory =>
          (false, p.1))
        (t := fun p : (isProjective C).FullSubcategory × (isProjective C).FullSubcategory =>
          (true, p.2))
        capSecond capFirst ⟨i, a⟩ ⟨j, b⟩
  /-- The bundle of a pair of points. -/
  bundle : (isProjective C).FullSubcategory → (isProjective C).FullSubcategory
  /-- The vector of a capped pair. -/
  unit : ∀ P, 𝟙_ C ⟶ (bundle P).obj
  /-- The colour whose caps span. -/
  generator : (isProjective C).FullSubcategory
  unit_ne_zero : unit generator ≠ 0
  /-- The coupon fillings under one cap. -/
  fill : ∀ i, ((bundle i.2).obj ⟶ X) →ₗ[k] (fillingKernel τ).Space (under i)
  /-- The coupon fillings under both caps. -/
  fillDouble : ∀ p, ((bundle p.1).obj ⊗ (bundle p.2).obj ⟶ X) →ₗ[k]
    (fillingKernel τ).Space (double p)
  surjective_fillDouble : ∀ p, Surjective (fillDouble p)
  capSecond_fillDouble : ∀ p f, FillingKernel.map (capSecond p) (fillDouble p f) =
    fill (false, p.1) ((ρ_ (bundle p.1).obj).inv ≫ ((bundle p.1).obj ◁ unit p.2) ≫ f)
  capFirst_fillDouble : ∀ p f, FillingKernel.map (capFirst p) (fillDouble p f) =
    fill (true, p.2) ((λ_ (bundle p.2).obj).inv ≫ (unit p.1 ▷ (bundle p.2).obj) ≫ f)
  /-- The closing by a form. -/
  closing : (X ⟶ 𝟙_ C) → ∀ i, (fillingKernel τ).Space (under i) →ₗ[k] k
  closing_fill : ∀ φ i f, closing φ i (fill i f) = t (bundle i.2) (f ≫ φ ≫ unit i.2)
  /-- The generator at the first site spans. -/
  span_fill : Surjective fun f =>
    FillingKernel.map (cap (false, generator)) (fill (false, generator) f)
  /-- The two sites give one filling. -/
  cap_fill : ∀ f, FillingKernel.map (cap (false, generator)) (fill (false, generator) f) =
    FillingKernel.map (cap (true, generator)) (fill (true, generator) f)

namespace HandleModel

variable {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {S : Cob L} {X : C}

/-- An endomorphism of the surface takes, up to a non-zero scalar, the coupon `f` to a lift with
the closings of `f ≫ A`. -/
def ActsAs (M : HandleModel τ t S X) (m : S ⟶ S) (A : X ⟶ X) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∀ f, ∃ y, FillingKernel.map (M.cap (false, M.generator)) y =
      FillingKernel.map m (FillingKernel.map (M.cap (false, M.generator))
        (M.fill (false, M.generator) f)) ∧
    ∀ φ, M.closing φ (false, M.generator) y = c * t (M.bundle M.generator)
      ((f ≫ A) ≫ φ ≫ M.unit M.generator)

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  (M : HandleModel τ t S X) (h1P : HasProjectivePoints (𝟙_ (Cob L)).surface)

include ht h1P in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A form gives a functional on the space of the surface. -/
theorem exists_functional (φ : X ⟶ 𝟙_ C) :
    ∃ Λ : (fillingKernel τ).Space S →ₗ[k] k,
      ∀ i, Λ ∘ₗ FillingKernel.map (M.cap i) = M.closing φ i := by
  refine (existsUnique_map_of_lifts (P := fun R : Cob L => HasProjectivePoints R.surface)
    (g := M.cap)
    (s := fun p : (isProjective C).FullSubcategory × (isProjective C).FullSubcategory =>
      (false, p.1)) (t := fun p => (true, p.2))
    (c := M.capSecond) (c' := M.capFirst) h1P M.exists_lift M.linked (M.closing φ)
    fun p => LinearMap.ext fun y => ?_).exists
  obtain ⟨f, rfl⟩ := M.surjective_fillDouble p y
  have hPQ : isProjective C ((M.bundle p.1).obj ⊗ (M.bundle p.2).obj) :=
    (ht.2.1.2 _ (M.bundle p.2).obj (M.bundle p.1).property).1
  simp only [LinearMap.comp_apply, M.capSecond_fillDouble, M.capFirst_fillDouble, M.closing_fill,
    Category.assoc]
  rw [← Category.assoc (ρ_ _).inv, ht.2.2.1 (M.bundle p.1) ⟨_, hPQ⟩,
    ← Category.assoc (λ_ _).inv, ht.2.2.1 (M.bundle p.2) ⟨_, hPQ⟩]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, whisker_exchange,
    unitors_inv_equal]

include hC h1 hu ht ht0 h1P in
/-- **The dual of the space of a modelled surface.** It is the space of forms `X ⟶ 𝟙`, the form
`φ` taking the coupon `f` to the trace of `f ≫ φ ≫ η`; an endomorphism that acts on the coupons
as the isomorphism `A` has, up to a scalar, the transpose `φ ↦ A ≫ φ`. -/
theorem exists_dualEquiv :
    ∃ E : Module.Dual k ((fillingKernel τ).Space S) ≃ₗ[k] (X ⟶ 𝟙_ C),
      ∀ (m : S ⟶ S) (A : X ≅ X), M.ActsAs m A.hom → ∃ c : k, c ≠ 0 ∧
        ∀ α, E (α ∘ₗ FillingKernel.map m) = c • (A.hom ≫ E α) := by
  choose Λ hΛ using M.exists_functional ht h1P
  set G := (false, M.generator)
  set u : ((M.bundle M.generator).obj ⟶ X) →ₗ[k] (fillingKernel τ).Space S :=
    FillingKernel.map (M.cap G) ∘ₗ M.fill G with hu'
  have hΛu : ∀ φ f, Λ φ (u f) = t (M.bundle M.generator) (f ≫ φ ≫ M.unit M.generator) :=
    fun φ f => (LinearMap.congr_fun (hΛ φ G) (M.fill G f)).trans (M.closing_fill φ G f)
  obtain ⟨e, he⟩ := exists_dual_quotient_equiv hC h1 hu ht ht0 (M.bundle M.generator)
    M.unit_ne_zero X
  have hker : LinearMap.range (Linear.leftComp k X ((λ_ _).inv ≫ M.unit M.generator ▷ _ -
      (ρ_ _).inv ≫ (M.bundle M.generator).obj ◁ M.unit M.generator)) ≤ LinearMap.ker u := by
    rintro _ ⟨f, rfl⟩
    have h := congrArg (FillingKernel.map (M.cap G))
      (M.capSecond_fillDouble (M.generator, M.generator) f)
    have h' := congrArg (FillingKernel.map (M.cap (true, M.generator)))
      (M.capFirst_fillDouble (M.generator, M.generator) f)
    rw [FillingKernel.map_map] at h h'
    simp only [LinearMap.mem_ker, Linear.leftComp_apply, Preadditive.sub_comp, Category.assoc,
      map_sub, sub_eq_zero]
    rw [hu', LinearMap.comp_apply, LinearMap.comp_apply]
    refine (M.cap_fill _).trans (h'.symm.trans (Eq.trans ?_ h))
    rw [M.cap_comm]
  have hsurj : Surjective u := M.span_fill
  let v := Submodule.liftQ _ u hker
  let E : Module.Dual k ((fillingKernel τ).Space S) →ₗ[k] (X ⟶ 𝟙_ C) :=
    e.symm.toLinearMap ∘ₗ v.dualMap
  have hE : ∀ α f, α (u f) = t (M.bundle M.generator) (f ≫ E α ≫ M.unit M.generator) := by
    intro α f
    rw [← he (E α) f]
    show α (v (Submodule.Quotient.mk f)) = e (e.symm (v.dualMap α)) _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hinj : Injective E := fun α β h => by
    refine LinearMap.ext fun y => ?_
    obtain ⟨f, rfl⟩ := hsurj y
    rw [hE, hE, h]
  have hEΛ : ∀ φ, E (Λ φ) = φ := fun φ => by
    refine e.injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_))
    show e (E (Λ φ)) (Submodule.Quotient.mk f) = e φ (Submodule.Quotient.mk f)
    rw [he, he, ← hE, hΛu]
  have hbij : Bijective E := ⟨hinj, fun φ => ⟨Λ φ, hEΛ φ⟩⟩
  refine ⟨LinearEquiv.ofBijective E hbij, fun m A hA => ?_⟩
  obtain ⟨c, hc, hm⟩ := hA
  refine ⟨c, hc, fun α => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Λ φ = α := ⟨E α, hinj (hEΛ _)⟩
  simp only [LinearEquiv.ofBijective_apply, hEΛ]
  refine e.injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_))
  obtain ⟨y, hy, hyφ⟩ := hm f
  show e (E _) (Submodule.Quotient.mk f) = e (c • _) (Submodule.Quotient.mk f)
  rw [map_smul, LinearMap.smul_apply, he, he, ← hE, smul_eq_mul]
  show Λ φ (FillingKernel.map m (u f)) = _
  rw [show FillingKernel.map m (u f) = _ from hy.symm, Category.assoc A.hom φ]
  refine (LinearMap.congr_fun (hΛ φ _) y).trans ((hyφ φ).trans ?_)
  simp only [Category.assoc]

end HandleModel

end DGGPR.StateSpace
