/-
The dual of the space of a surface with two modelled sites.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.Forms
import Canon.DGGPR.StateSpace.Proofs.Presentation.Monoidal

/-!
# The space of a surface with two modelled sites

At a pair of sites the spaces of the surfaces under one finger are the coupons into an object `X`
and those of the surfaces under both fingers are images of coupons.  When the pair presents the
surface, the dual of its space is the space of the morphisms `X ⟶ 𝟙`, and an endomorphism that
acts on coupons as an automorphism of `X` acts on it by precomposition.

## Main definitions

* `FieldTheoryResults.DGGPR.SiteModel`: the coupons at a pair of sites.
* `FieldTheoryResults.DGGPR.SiteModel.ActsAs`.

## Main results

* `FieldTheoryResults.DGGPR.SiteModel.exists_dualEquiv`.
-/

open CategoryTheory MonoidalCategory TensorCat Canon DGGPR DGGPR.Spanning DGGPR.StateSpace

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {L : CobordismLaws C}

/-- The coupons at a pair of sites: a pair of points of colour `A` stands for the projective
`bundle A` with the vector `unit A`, the surface under one finger has as space the coupons into
`X`, and coupons give all vectors of the surface under both fingers. -/
structure SiteModel (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) {S : DecoratedSurface C}
    (P : SitePair S) (X : C) where
  /-- The bundle of a pair of points. -/
  bundle : (isProjective C).FullSubcategory → (isProjective C).FullSubcategory
  /-- The vector of a capped pair. -/
  unit : ∀ A, 𝟙_ C ⟶ (bundle A).obj
  /-- A colour with a non-zero vector. -/
  generator : (isProjective C).FullSubcategory
  unit_ne_zero : unit generator ≠ 0
  /-- The coupons under one finger. -/
  fill : ∀ i : Member C, ((bundle i.2).obj ⟶ X) ≃ₗ[k] (pointedKernel τ).Space (P.under i)
  /-- The coupons under both fingers. -/
  fillDouble : ∀ p : ColourPair C, ((bundle p.1).obj ⊗ (bundle p.2).obj ⟶ X) →ₗ[k]
    (pointedKernel τ).Space (⟨P.double false p.1.obj p.2.obj⟩ : Cob L)
  surjective_fillDouble : ∀ p, Function.Surjective (fillDouble p)
  capSecond_fillDouble : ∀ p f, FillingKernel.map (P.capSecond p) (fillDouble p f) =
    fill (firstMember p) ((ρ_ (bundle p.1).obj).inv ≫ ((bundle p.1).obj ◁ unit p.2) ≫ f)
  capFirst_fillDouble : ∀ p f, FillingKernel.map (P.capFirst p) (fillDouble p f) =
    fill (secondMember p) ((λ_ (bundle p.2).obj).inv ≫ (unit p.1 ▷ (bundle p.2).obj) ≫ f)

namespace SiteModel

variable {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {S : DecoratedSurface C} {P : SitePair S} {X : C}
  (M : SiteModel τ P X)

/-- A coupon of the generator at the first site, as a vector of the surface. -/
def vector : ((M.bundle M.generator).obj ⟶ X) →ₗ[k] (pointedKernel τ).Space (⟨S⟩ : Cob L) :=
  FillingKernel.map (P.cap (false, M.generator)) ∘ₗ (M.fill (false, M.generator)).toLinearMap

/-- An endomorphism of the surface takes, up to a non-zero scalar, the coupon `f` at the first
site to the coupon `f ≫ A`. -/
def ActsAs (m : (⟨S⟩ : Cob L) ⟶ ⟨S⟩) (A : X ⟶ X) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∀ f, FillingKernel.map m (M.vector f) = c • M.vector (f ≫ A)

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  (hpres : IsPresented (fun T : Cob L => HasProjectivePoints T.surface)
    (X := (⟨S⟩ : Cob L)) P.cap P.capSecond P.capFirst)

include hC h1 hu ht ht0 hpres in
/-- **A functional on the space comes from a form** `X ⟶ 𝟙`. -/
theorem exists_form (α : Module.Dual k ((pointedKernel τ).Space (⟨S⟩ : Cob L))) :
    ∃ x : X ⟶ 𝟙_ C, ∀ i f, α (FillingKernel.map (P.cap i) (M.fill i f)) =
      t (M.bundle i.2) (f ≫ x ≫ M.unit i.2) := by
  have hfin : ∀ Y : C, FiniteDimensional k (Y ⟶ X) := fun Y => by
    have := Lyubashenko.isTensor hC h1
    have := hC.2
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    have := TensorCat.isFiniteTensorCategory_of_isTensor k C
    exact IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  -- the form at a member of a functional
  have hread : ∀ (i : Member C) (α : Module.Dual k ((M.bundle i.2).obj ⟶ X)),
      ∃ b : X ⟶ (M.bundle i.2).obj, ∀ f, t (M.bundle i.2) (f ≫ b) = α f := fun i α => by
    let B : (X ⟶ (M.bundle i.2).obj) →ₗ[k] Module.Dual k ((M.bundle i.2).obj ⟶ X) :=
      LinearMap.mk₂ k (fun b f => t (M.bundle i.2) (f ≫ b))
        (fun b b' f => by rw [Preadditive.comp_add, map_add])
        (fun c b f => by rw [Linear.comp_smul, map_smul])
        (fun b f f' => by rw [Preadditive.add_comp, map_add])
        (fun c b f => by rw [Linear.smul_comp, map_smul])
    have hB : Function.Surjective B := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
      have := hfin (M.bundle i.2).obj
      obtain ⟨z, rfl⟩ := (Module.evalEquiv k ((M.bundle i.2).obj ⟶ X)).surjective ψ
      refine hψ0 ?_
      rw [(trace_comp_nondegenerate hC h1 hu ht ht0 (M.bundle i.2) X).2 z
        fun b => LinearMap.mem_ker.1 (hψ (LinearMap.mem_range_self B b)), map_zero]
    obtain ⟨b, hb⟩ := hB α
    exact ⟨b, fun f => LinearMap.congr_fun hb f⟩
  choose b hb using fun i : Member C =>
    hread i (α ∘ₗ FillingKernel.map (P.cap i) ∘ₗ (M.fill i).toLinearMap)
  obtain ⟨x, hx⟩ := exists_common_form hC h1 (fun A => (M.bundle A).obj)
    (fun A => (M.bundle A).property) M.unit M.unit_ne_zero (fun A => b (false, A))
    (fun A => b (true, A)) fun A A' => by
      have hPQ : isProjective C ((M.bundle A).obj ⊗ (M.bundle A').obj) :=
        (ht.2.1.2 _ (M.bundle A').obj (M.bundle A).property).1
      refine sub_eq_zero.1 ((trace_comp_nondegenerate hC h1 hu ht ht0 ⟨_, hPQ⟩ X).1 _ fun h => ?_)
      have e := congrArg (fun v => α v) <| (FillingKernel.map_map (P.capSecond (A, A'))
        (P.cap (false, A)) (M.fillDouble (A, A') h)).trans ((congrArg (fun q =>
          FillingKernel.map q (M.fillDouble (A, A') h)) (hpres.comm (A, A'))).trans
        (FillingKernel.map_map (P.capFirst (A, A')) (P.cap (true, A')) _).symm)
      rw [M.capSecond_fillDouble, M.capFirst_fillDouble] at e
      have e' := ((hb (false, A) _).trans e).trans (hb (true, A') _).symm
      rw [Preadditive.comp_sub, map_sub, sub_eq_zero, ← Category.assoc h, ← Category.assoc h,
        ← ht.2.2.1 (M.bundle A) ⟨_, hPQ⟩ _ (h ≫ b (false, A)),
        ← ht.2.2.1 (M.bundle A') ⟨_, hPQ⟩ _ (h ≫ b (true, A'))]
      simpa only [Category.assoc] using e'
  refine ⟨x, fun i f => (hb i f).symm.trans ?_⟩
  obtain ⟨⟨⟩ | ⟨⟩, A⟩ := i
  exacts [by rw [(hx A).1], by rw [(hx A).2]]

include hC h1 hu ht ht0 hpres in
/-- **The dual of the space of a surface with two modelled sites.** It is the space of the
morphisms `X ⟶ 𝟙`; an endomorphism that acts on coupons as an isomorphism `A` has, up to a scalar,
the transpose `φ ↦ A ≫ φ`. -/
theorem exists_dualEquiv :
    ∃ E : Module.Dual k ((pointedKernel τ).Space (⟨S⟩ : Cob L)) ≃ₗ[k] (X ⟶ 𝟙_ C),
      ∀ (m : (⟨S⟩ : Cob L) ⟶ ⟨S⟩) (A : X ≅ X), M.ActsAs m A.hom → ∃ c : k, c ≠ 0 ∧
        ∀ α, E (α ∘ₗ FillingKernel.map m) = c • (A.hom ≫ E α) := by
  have h0 : HasProjectivePoints (𝟙_ (Cob L)).surface := fun z => isEmptyElim
    (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) z
  -- a form gives a functional
  have hfun : ∀ x : X ⟶ 𝟙_ C, ∃ Λ : Module.Dual k ((pointedKernel τ).Space (⟨S⟩ : Cob L)),
      ∀ i f, Λ (FillingKernel.map (P.cap i) (M.fill i f)) =
        t (M.bundle i.2) (f ≫ x ≫ M.unit i.2) := fun x => by
    let lam : ∀ i : Member C, (pointedKernel τ).Space (P.under (L := L) i) →ₗ[k] k := fun i =>
      (t (M.bundle i.2) ∘ₗ Linear.rightComp k _ (x ≫ M.unit i.2)) ∘ₗ (M.fill i).symm.toLinearMap
    obtain ⟨Λ, hΛ, -⟩ := existsUnique_map_of_lifts h0 hpres.exists_lift hpres.linked lam
      fun p => LinearMap.ext fun y => by
        obtain ⟨f, rfl⟩ := M.surjective_fillDouble p y
        simpa [lam, M.capSecond_fillDouble, M.capFirst_fillDouble] using
          trace_double_eq ht (M.bundle p.1) (M.bundle p.2) (M.unit p.1) (M.unit p.2) f x
    refine ⟨Λ, fun i f => (LinearMap.congr_fun (hΛ i) _).trans ?_⟩
    simp [lam]
  choose Λ hΛ using hfun
  choose E hE using M.exists_form hC h1 hu ht ht0 hpres
  have hdet : ∀ x x' : X ⟶ 𝟙_ C, (∀ f, t (M.bundle M.generator) (f ≫ x ≫ M.unit M.generator) =
      t (M.bundle M.generator) (f ≫ x' ≫ M.unit M.generator)) → x = x' := fun x x' h =>
    sub_eq_zero.1 (eq_zero_of_trace_comp_unit_eq_zero hC h1 hu ht ht0 (M.bundle M.generator)
      M.unit_ne_zero fun f => by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, map_sub, h, sub_self])
  let El : Module.Dual k ((pointedKernel τ).Space (⟨S⟩ : Cob L)) →ₗ[k] (X ⟶ 𝟙_ C) :=
    { toFun := E
      map_add' := fun α β => hdet _ _ fun f => by
        rw [Preadditive.add_comp, Preadditive.comp_add, map_add, ← hE (α + β) (false, M.generator),
          ← hE α (false, M.generator), ← hE β (false, M.generator), LinearMap.add_apply]
      map_smul' := fun c α => hdet _ _ fun f => by
        rw [RingHom.id_apply, Linear.smul_comp, Linear.comp_smul, map_smul,
          ← hE (c • α) (false, M.generator), ← hE α (false, M.generator), LinearMap.smul_apply] }
  have hinj : Function.Injective El := fun α β h =>
    (existsUnique_map_of_lifts h0 hpres.exists_lift hpres.linked
      (fun i => α ∘ₗ FillingKernel.map (P.cap i)) fun p => LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, FillingKernel.map_map, hpres.comm p]).unique
      (fun i => rfl) fun i => LinearMap.ext fun y => by
        obtain ⟨f, rfl⟩ := (M.fill i).surjective y
        show β _ = α _
        rw [hE, hE]
        exact congrArg (fun x => t _ (f ≫ x ≫ _)) h.symm
  refine ⟨LinearEquiv.ofBijective El ⟨hinj, fun x => ⟨Λ x, hdet _ _ fun f =>
    (hE _ (false, M.generator) f).symm.trans (hΛ x (false, M.generator) f)⟩⟩, ?_⟩
  rintro m A ⟨c, hc, hm⟩
  refine ⟨c, hc, fun α => hdet _ _ fun f => ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, map_smul]
  show t _ (f ≫ E _ ≫ _) = c • t _ (f ≫ (A.hom ≫ E α) ≫ _)
  rw [← hE _ (false, M.generator) f, Category.assoc A.hom, ← Category.assoc f,
    ← hE α (false, M.generator) (f ≫ A.hom), ← map_smul]
  exact congrArg α (hm f)

end SiteModel

end FieldTheoryResults.DGGPR

end
