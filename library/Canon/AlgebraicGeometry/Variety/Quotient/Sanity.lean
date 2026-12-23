import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower
import Canon.AlgebraicGeometry.Variety.Quotient
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Complex.Module

universe u v

open CategoryTheory Limits

open scoped TensorProduct

/-- The trivial extension `k / k` is regular: `kᵃ ⊗_k k = kᵃ` is a domain.

Catalogue: nt-def-regular-extension-of-fields. -/
theorem Algebra.isRegularExtension_self (k : Type u) [Field k] :
    Algebra.IsRegularExtension k k where
  fg_top := ⟨∅, by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty]
    exact le_antisymm bot_le fun x _ ↦ IntermediateField.algebraMap_mem ⊥ x⟩
  isDomain_tensor :=
    MulEquiv.isDomain _ (Algebra.TensorProduct.rid k k (AlgebraicClosure k)).toMulEquiv

/-- `ℂ / ℝ` is not regular: `ℝᵃ ⊗_ℝ ℂ ≅ ℂ × ℂ` has zero divisors, although it is reduced (so
`ℂ / ℝ` is separable and geometrically reduced).

Catalogue: nt-def-regular-extension-of-fields. -/
theorem Algebra.not_isRegularExtension_complex : ¬ Algebra.IsRegularExtension ℝ ℂ := by
  intro h
  have := h.isDomain_tensor
  let φ : ℂ →ₐ[ℝ] AlgebraicClosure ℝ := IsAlgClosed.lift
  have ha : φ Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have ha0 : φ Complex.I ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have hxy : (φ Complex.I ⊗ₜ[ℝ] (1 : ℂ) - 1 ⊗ₜ Complex.I) * (φ Complex.I ⊗ₜ 1 + 1 ⊗ₜ Complex.I)
      = 0 := by
    rw [mul_comm, ← sq_sub_sq, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, ha,
      one_pow, one_pow, Complex.I_sq, TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_self]
  rcases mul_eq_zero.mp hxy with hx | hy
  · have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℝ _)
      (φ.comp Complex.conjAe.toAlgHom)) hx
    simp [Complex.conjAe_coe] at this
  · have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℝ _) φ) hy
    simp at this

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- `Spec k'` over itself carries the canonical descent datum of `Spec k ×_k k'` relative to any
finite Galois `k' / k`: `φ_σ = Spec(σ⁻¹)`.

Catalogue: nt-def-descent-datum. -/
theorem nonempty_galoisDescentDatum_spec (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] :
    Nonempty (GaloisDescentDatum k (𝟙 (Spec (.of k')))) := by
  let e (σ : k' ≃ₐ[k] k') : Spec (.of k') ≅ Spec (.of k') :=
    { hom := Spec.map (CommRingCat.ofHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom)
      inv := Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x
        exact (σ⁻¹ : k' ≃ₐ[k] k').apply_symm_apply x
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x
        exact σ.apply_symm_apply x }
  exact ⟨{ φ := e
           hom_comp σ := by simp [e]
           mul σ τ := Iso.ext <| by
             simp only [e, Iso.trans_hom]
             rw [← Spec.map_comp]; congr 1 }⟩

/-- On `Spec k'` over itself, `φ_σ = id` forces `σ = 1`: the `φ_σ` must lie over `Spec(σ⁻¹)`.

Catalogue: nt-def-descent-datum. -/
theorem GaloisDescentDatum.eq_one_of_φ_eq_refl {k' : Type u} [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] (D : GaloisDescentDatum k (𝟙 (Spec (.of k'))))
    (σ : k' ≃ₐ[k] k') (h : D.φ σ = Iso.refl _) : σ = 1 := by
  have h1 := D.hom_comp σ
  simp only [h, Iso.refl_hom, Category.id_comp] at h1
  rw [← Spec.map_id, Spec.map_inj] at h1
  have h2 : σ⁻¹ = 1 := AlgEquiv.ext fun x ↦ (congrArg (fun φ ↦ φ.hom x) h1).symm
  exact inv_eq_one.mp h2

/-- The base change `a × 1 : V_{k'} ⟶ W_{k'}` of a `k`-morphism `a : V ⟶ W` preserves the
canonical descent data: it is a morphism of descent data.

Catalogue: nt-def-descent-datum. -/
theorem GaloisDescentDatum.nonempty_hom_baseChange (k' : Type u) [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] {V W : Scheme.{u}} {h : V ⟶ Spec (.of k)}
    {h' : W ⟶ Spec (.of k)} (a : V ⟶ W) (ha : a ≫ h' = h) :
    Nonempty ((baseChange k (k' := k') h).Hom (baseChange k (k' := k') h')) :=
  ⟨{ hom := pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ha])
        (by rw [Category.comp_id, Category.id_comp])
     w := by rw [pullback.lift_snd, Category.comp_id]
     comm σ := by
       apply pullback.hom_ext
       · simp only [baseChange, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
           Category.comp_id]
       · simp only [baseChange, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
           Category.comp_id] }⟩

namespace GaloisDescentDatum

variable {Y Z : Scheme.{u}}

/-- The structure sheaf `𝒪_X` as an `𝒪_X`-module. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The canonical morphism `𝒪_Y ⟶ h_*𝒪_X`, `h^#` on sections. -/
noncomputable def unitToPushforward (h : X ⟶ Y) :
    structureModule Y ⟶
      (Scheme.Modules.pushforward h).obj (structureModule X) :=
  SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom

/-- The canonical morphism `h^*𝒪_Y ⟶ 𝒪_X`, adjoint to `h^#`. -/
noncomputable def pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullback h).obj (structureModule Y) ⟶
      structureModule X :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm (unitToPushforward h)

/-- `pullbackUnit` is adjoint to `unitToPushforward`. -/
theorem homEquiv_pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnit h) =
      unitToPushforward h :=
  Equiv.apply_symm_apply _ _

/-- `h^*𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_pullbackUnit (h : X ⟶ Y) : IsIso (pullbackUnit h) := by
  have : (TopologicalSpace.Opens.map h.base).Final :=
    Functor.final_of_exists_of_isFiltered _ (fun _ ↦ ⟨⊤, ⟨homOfLE le_top⟩⟩)
      (fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
  have : (SheafOfModules.pushforward h.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isRightAdjoint
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal h.toRingCatSheafHom

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with pullbacks along equal maps. -/
theorem pullbackCongr_pullbackUnit {h h' : X ⟶ Y} (e : h = h') :
    (Scheme.Modules.pullbackCongr e).hom.app (structureModule Y) ≫
      pullbackUnit h' = pullbackUnit h := by
  subst e
  simp [Scheme.Modules.pullbackCongr]

/-- `h^#` is compatible with composition. -/
theorem unitToPushforward_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    unitToPushforward b ≫ (Scheme.Modules.pushforward b).map (unitToPushforward a) ≫
        (Scheme.Modules.pushforwardComp a b).hom.app (structureModule X) =
      unitToPushforward (a ≫ b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  rfl

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with the composition of pullbacks. -/
theorem pullbackComp_pullbackUnit (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp a b).inv.app (structureModule Z) ≫
        (Scheme.Modules.pullback a).map (pullbackUnit b) ≫ pullbackUnit a =
      pullbackUnit (a ≫ b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (Scheme.Modules.pushforwardComp a b).hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit, Category.assoc,
    unitToPushforward_comp]

variable {k' : Type u} [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
  {f : X ⟶ Spec (.of k')}

/-- The structure sheaf `𝒪_X` carries the canonical descent datum over any descent datum `D` on
`X`: `ψ_σ : σ^*𝒪_X ≅ 𝒪_X` the canonical isomorphism (Milne's module datum on `𝒪_{V'}`).

Catalogue: nt-def-descent-datum. -/
theorem nonempty_moduleDatum_unit (D : GaloisDescentDatum k f) :
    Nonempty (D.ModuleDatum (structureModule X)) :=
  ⟨{ ψ σ := asIso (pullbackUnit (D.φ σ).inv)
     cocycle σ τ := by
       simp only [asIso_hom]
       rw [pullbackComp_pullbackUnit, pullbackCongr_pullbackUnit] }⟩

/-- The cocycle forces `φ_1 = 1`. -/
theorem φ_one_inv (D : GaloisDescentDatum k f) : (D.φ 1).inv = 𝟙 X := by
  have h := congrArg Iso.hom (D.mul 1 1)
  simp only [mul_one, Iso.trans_hom] at h
  have h1 : (D.φ 1).hom = 𝟙 X := by
    rw [← cancel_epi (D.φ 1).hom, Category.comp_id]; exact h.symm
  simpa [h1] using (D.φ 1).hom_inv_id

/-- A morphism `a : 1^*M ⟶ M` solving the cocycle equation at `(1, 1)` is the canonical
isomorphism `1^*M ≅ M`. -/
theorem eq_pullbackId_of_cocycle {g : X ⟶ X} (hg : g = 𝟙 X) (e : g = g ≫ g) {M : X.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ M) [IsIso a]
    (h : a = (Scheme.Modules.pullbackCongr e).hom.app M ≫
      (Scheme.Modules.pullbackComp g g).inv.app M ≫ (Scheme.Modules.pullback g).map a ≫ a) :
    a = (Scheme.Modules.pullbackCongr hg).hom.app M ≫ (Scheme.Modules.pullbackId X).hom.app M := by
  subst hg
  have h1 : 𝟙 _ = (Scheme.Modules.pullbackCongr e).hom.app M ≫
      (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app M ≫
        (Scheme.Modules.pullback (𝟙 X)).map a := by
    rw [← cancel_mono a, Category.id_comp]; simpa only [Category.assoc] using h
  have hu := congrArg (fun t ↦ t.app M)
    (Scheme.Modules.pseudofunctor_right_unitality (𝟙 X))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at hu
  have hn := (Scheme.Modules.pullbackId X).hom.naturality a
  simp only [Functor.id_map] at hn
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  calc a = (Scheme.Modules.pullbackCongr e).hom.app M ≫
        ((Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app M ≫
          (Scheme.Modules.pullbackId X).hom.app _) ≫ a := by
        have h2 : (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app M ≫
            (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj M) =
              eqToHom (by simp) := by
          refine Eq.trans ?_ hu
          exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm
        rw [h2]; simp [Scheme.Modules.pullbackCongr, eqToHom_app]
    _ = (Scheme.Modules.pullbackId X).hom.app M := by
        rw [Category.assoc, ← hn, ← reassoc_of% h1]

/-- The cocycle condition forces `ψ_1 : 1^*M ≅ M` to be the canonical isomorphism
(`φ_1 = 1`, and `1^*M ≅ M` is `pullbackId`). This is a consequence of the cocycle at
`(1, 1)` together with the invertibility of `ψ_1`, not a restatement of it.

Catalogue: nt-def-descent-datum. -/
theorem ModuleDatum.ψ_one_hom {D : GaloisDescentDatum k f} {M : X.Modules}
    (ψ : D.ModuleDatum M) :
    (ψ.ψ 1).hom = (Scheme.Modules.pullbackCongr D.φ_one_inv).hom.app M ≫
      (Scheme.Modules.pullbackId X).hom.app M := by
  have transport (σ₁ σ₂ : k' ≃ₐ[k] k') (e : σ₁ = σ₂) : (ψ.ψ σ₁).hom =
      (Scheme.Modules.pullbackCongr (congrArg (fun σ ↦ (D.φ σ).inv) e)).hom.app M ≫
        (ψ.ψ σ₂).hom := by
    subst e; simp [Scheme.Modules.pullbackCongr]
  have c := ψ.cocycle 1 1
  rw [transport _ _ (mul_one 1)] at c
  have c' := (Iso.inv_hom_id_app_assoc _ M (ψ.ψ 1).hom).symm.trans
    (congrArg ((Scheme.Modules.pullbackCongr
      (congrArg (fun σ ↦ (D.φ σ).inv) (mul_one (1 : k' ≃ₐ[k] k')))).inv.app M ≫ ·) c)
  refine eq_pullbackId_of_cocycle D.φ_one_inv
    ((congrArg (fun σ ↦ (D.φ σ).inv) (mul_one 1)).symm.trans (by rw [D.mul]; rfl)) _
    (c'.trans ?_)
  rw [← Category.assoc]
  congr 1

end GaloisDescentDatum

/-- The trivial action of any group: the identity is the quotient `X / G = X`.

Catalogue: nt-con-quotient-of-a-variety-by-a-finite-group. -/
theorem isGroupQuotient_one_id (G : Type v) [Group G] (f : X ⟶ Spec (.of k)) :
    IsGroupQuotient (1 : G →* Aut (Over.mk f)) (𝟙 (Over.mk f)) where
  comp_eq _ := Category.comp_id _
  isFinite := inferInstanceAs (IsFinite (𝟙 X))
  isQuotientMap := Topology.IsQuotientMap.id
  fiber_iff _ _ := ⟨fun h ↦ ⟨1, h⟩, fun ⟨_, h⟩ ↦ h⟩
  app_injective _ _ := fun _ _ h ↦ h
  mem_range _ _ s _ := ⟨s, rfl⟩

/-- The closed point `Spec k → Spec k[ε]` of the dual numbers, as a `k`-morphism. -/
noncomputable def dualNumberClosedPoint (k : Type u) [Field k] :
    Over.mk (𝟙 (Spec (.of k))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) <| by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1

/-- For the trivial group, the homeomorphism `Spec k → Spec k[ε]` is not a quotient map: it
is not injective on sections (`ε ↦ 0`).

Catalogue: nt-con-quotient-of-a-variety-by-a-finite-group. -/
theorem not_isGroupQuotient_dualNumberPoint (k : Type u) [Field k] :
    ¬ IsGroupQuotient (1 : Unit →* Aut (Over.mk (𝟙 (Spec (.of k))))) (dualNumberClosedPoint k) := by
  intro h
  have hinj := h.app_injective ⊤ (isAffineOpen_top _)
  let φ : CommRingCat.of (DualNumber k) ⟶ .of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  have key (a : DualNumber k) : (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso _).inv.hom a) =
      (Scheme.ΓSpecIso _).inv.hom (φ.hom a) :=
    (congrArg (fun m ↦ m.hom a) (Scheme.ΓSpecIso_inv_naturality φ)).symm
  have e1 : (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso _).inv.hom DualNumber.eps) = 0 := by
    rw [key]; simp [φ]
  have e2 : (Scheme.ΓSpecIso (.of (DualNumber k))).inv.hom DualNumber.eps = 0 :=
    hinj (e1.trans (map_zero _).symm)
  have e3 := congrArg (Scheme.ΓSpecIso (.of (DualNumber k))).hom.hom e2
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    RingHom.id_apply, map_zero] at e3
  exact absurd (congrArg TrivSqZeroExt.snd e3) (by simp)

/-- The trivial action has no branch points, whatever the group.

Catalogue: nt-def-branch-point. -/
theorem not_isBranchPoint_one (G : Type v) [Group G] (f : X ⟶ Spec (.of k)) (x : X) :
    ¬ IsBranchPoint (1 : G →* Aut (Over.mk f)) x :=
  fun ⟨_, _, h, _⟩ ↦ h rfl

/-- `Spec(σ⁻¹)` as an automorphism of `Spec A`. -/
noncomputable def specIso (k A : Type u) [Field k] [CommRing A] [Algebra k A] (σ : A ≃ₐ[k] A) :
    Spec (.of A) ≅ Spec (.of A) where
  hom := Spec.map (CommRingCat.ofHom (σ⁻¹ : A ≃ₐ[k] A).toAlgHom.toRingHom)
  inv := Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x
    exact (σ⁻¹ : A ≃ₐ[k] A).apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x
    exact σ.apply_symm_apply x

/-- `Spec(σ⁻¹)` as a `k`-automorphism of `Spec A`. -/
noncomputable def specAut (k A : Type u) [Field k] [CommRing A] [Algebra k A] (σ : A ≃ₐ[k] A) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  Over.isoMk (specIso k A σ) <| by
    simp only [Over.mk_hom, specIso]
    rw [← Spec.map_comp]; congr 1; ext x; simp

/-- The action of `A ≃ₐ[k] A` on `Spec A` over `Spec k` by `σ ↦ Spec(σ⁻¹)`. -/
noncomputable def specAction (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    (A ≃ₐ[k] A) →* Aut (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) where
  toFun σ := specAut k A σ
  map_one' := Iso.ext <| Over.OverMorphism.ext <| by
    simp only [specAut, specIso, Over.isoMk_hom_left, inv_one]
    exact Spec.map_id _
  map_mul' σ τ := by
    change specAut k A (σ * τ) = specAut k A τ ≪≫ specAut k A σ
    apply Iso.ext; apply Over.OverMorphism.ext
    simp only [Iso.trans_hom, Over.comp_left, specAut, Over.isoMk_hom_left, specIso]
    rw [← Spec.map_comp]; rfl

/-- On `Spec A`, `ρ σ ≠ 1` as soon as `σ ≠ 1`. -/
theorem specAction_ne_one {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {σ : A ≃ₐ[k] A} (hσ : σ ≠ 1) : specAction k A σ ≠ 1 := fun h ↦ hσ <| by
  have h1 : Spec.map (CommRingCat.ofHom (σ⁻¹ : A ≃ₐ[k] A).toAlgHom.toRingHom) =
      𝟙 (Spec (.of A)) := congrArg (fun e ↦ e.hom.left) h
  rw [← Spec.map_id, Spec.map_inj] at h1
  have h2 : σ⁻¹ = 1 := AlgEquiv.ext fun x ↦ congrArg (fun φ ↦ φ.hom x) h1
  exact inv_eq_one.mp h2

/-- The action of `Spec.map φ` on global sections, through `Γ(Spec R, ⊤) ≅ R`. -/
theorem Spec_map_appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r) =
      (Scheme.ΓSpecIso S).inv.hom (φ.hom r) :=
  (congrArg (fun m ↦ m.hom r) (Scheme.ΓSpecIso_inv_naturality φ)).symm

/-- A ring map out of the residue field of an affine scheme is determined by its
composite with the evaluation of global sections. -/
theorem residueField_hom_ext {X : Scheme.{u}} [IsAffine X] (x : X) {R : CommRingCat.{u}}
    {φ ψ : X.residueField x ⟶ R}
    (h : ∀ a, φ.hom (X.Γevaluation x a) = ψ.hom (X.Γevaluation x a)) : φ = ψ := by
  rw [← cancel_epi (X.residue x)]
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf
    (⟨x, trivial⟩ : (⊤ : X.Opens))
  have := (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  ext1
  exact IsLocalization.ringHom_ext
    ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
    (RingHom.ext fun a ↦ h a)

/-- A scheme automorphism fixing `x` acts trivially on `κ(x)` iff it preserves the
evaluations at `x` of the global sections (on an affine scheme). -/
theorem residueFieldMap_eq_iff {X : Scheme.{u}} [IsAffine X] (g : X ⟶ X) (x : X)
    (hx : g.base x = x) :
    g.residueFieldMap x = (X.residueFieldCongr hx).hom ↔
      ∀ a, X.Γevaluation x (g.appTop.hom a) = X.Γevaluation x a := by
  have hc : ∀ (y : X) (e : y = x) (a), (X.residueFieldCongr e).hom.hom (X.Γevaluation y a) =
      X.Γevaluation x a := by
    intro y e a; subst e; rfl
  constructor
  · intro h a
    rw [← Scheme.Γevaluation_naturality_apply, h, hc]
  · intro h
    refine residueField_hom_ext _ fun a ↦ ?_
    rw [Scheme.Γevaluation_naturality_apply, hc, h]

section DualNumber

variable (k)

/-- The `k`-automorphism `ε ↦ -ε` of the dual numbers `k[ε]`. -/
noncomputable def dualNumberNeg : DualNumber k ≃ₐ[k] DualNumber k :=
  AlgEquiv.ofAlgHom (TrivSqZeroExt.map (-LinearMap.id)) (TrivSqZeroExt.map (-LinearMap.id))
    (DualNumber.algHom_ext (by ext <;> simp)) (DualNumber.algHom_ext (by ext <;> simp))

/-- `Spec k[ε]` has a single point. -/
theorem spec_dualNumber_subsingleton : Subsingleton (Spec (.of (DualNumber k))) := by
  change Subsingleton (PrimeSpectrum (DualNumber k))
  refine ⟨fun P Q ↦ PrimeSpectrum.ext ?_⟩
  have key (P : PrimeSpectrum (DualNumber k)) :
      P.asIdeal = Ideal.span {(DualNumber.eps : DualNumber k)} := by
    refine (DualNumber.isMaximal_span_singleton_eps.eq_of_le P.2.ne_top ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact P.2.mem_of_pow_mem 2 (by simp [pow_two])
  rw [key P, key Q]

/-- The closed point of `Spec k[ε]` is a branch point of the action of `Aut_k(k[ε])` when
`char k ≠ 2`: `ε ↦ -ε` acts nontrivially on `Spec k[ε]`, fixes its point and acts trivially on
its residue field `k` (the quotient `Spec k[ε] → Spec k[ε²] = Spec k` is ramified).

Catalogue: nt-def-branch-point. -/
theorem isBranchPoint_dualNumber (hk : (2 : k) ≠ 0) (x : Spec (.of (DualNumber k))) :
    IsBranchPoint (specAction k (DualNumber k)) x := by
  have := spec_dualNumber_subsingleton k
  refine ⟨Set.Subsingleton.isClosed Set.subsingleton_singleton, dualNumberNeg k,
    specAction_ne_one fun h ↦ hk ?_, Subsingleton.elim (α := Spec (.of (DualNumber k))) _ _,
    ?_⟩
  · have h1 := congrArg (fun σ : DualNumber k ≃ₐ[k] DualNumber k ↦ (σ DualNumber.eps).snd) h
    simp [dualNumberNeg] at h1
    linear_combination -h1
  · refine (residueFieldMap_eq_iff (X := Spec (.of (DualNumber k))) _ _ _).mpr fun a ↦ ?_
    obtain ⟨b, rfl⟩ : ∃ b, (Scheme.ΓSpecIso _).inv.hom b = a :=
      ⟨(Scheme.ΓSpecIso _).hom.hom a, by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          RingHom.id_apply]⟩
    change Scheme.Γevaluation _ x ((Spec.map _).appTop.hom _) = _
    rw [Spec_map_appTop_ΓSpecIso_inv, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine pow_eq_zero_iff (n := 2) two_ne_zero |>.mp ?_
    have hsq : ((dualNumberNeg k)⁻¹ b - b) ^ 2 = 0 := by
      simp [dualNumberNeg, pow_two, TrivSqZeroExt.ext_iff]
    rw [← map_pow, ← map_pow]
    change Scheme.Γevaluation _ x ((Scheme.ΓSpecIso _).inv.hom (((dualNumberNeg k)⁻¹ b - b) ^ 2))
      = 0
    rw [hsq, map_zero, map_zero]

end DualNumber

/-- No point of `Spec A`, `A / k` a field extension, is a branch point of the Galois
action: the residue field map of `Spec(σ⁻¹)` is `σ⁻¹` on `A ⊆ κ(x)`. -/
theorem not_isBranchPoint_spec_field (k A : Type u) [Field k] [Field A] [Algebra k A]
    (x : Spec (.of A)) : ¬ IsBranchPoint (specAction k A) x := by
  rintro ⟨-, σ, hσ, hx, hres⟩
  refine hσ ?_
  replace hres := (residueFieldMap_eq_iff (X := Spec (.of A)) _ _ _).mp hres
  have hinj : Function.Injective
      ((Scheme.Γevaluation _ x).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) :=
    RingHom.injective _
  have h1 : σ⁻¹ = 1 := AlgEquiv.ext fun b ↦ hinj <| by
    have := hres ((Scheme.ΓSpecIso (.of A)).inv.hom b)
    change Scheme.Γevaluation _ x ((Spec.map _).appTop.hom _) = _ at this
    rw [Spec_map_appTop_ΓSpecIso_inv] at this
    exact this
  rw [inv_eq_one.mp h1, map_one]

/-- Over `ℝ`, the étale quotient `Spec ℂ → Spec ℝ` by `Gal(ℂ/ℝ)` has no branch point: complex
conjugation fixes the point of `Spec ℂ` (it lies in the decomposition group) but acts
nontrivially on its residue field `ℂ` (it is not in the inertia group).

Catalogue: nt-def-branch-point. -/
theorem not_isBranchPoint_spec_complex (x : Spec (.of ℂ)) :
    ¬ IsBranchPoint (specAction ℝ ℂ) x :=
  not_isBranchPoint_spec_field ℝ ℂ x

variable {K : Type u} [Field K] [Fintype K]

/-- On an affine `𝔽_q`-scheme `Spec R` the Frobenius map is `Spec` of `r ↦ r^q`.

Catalogue: nt-def-frobenius-endomorphism. -/
theorem Scheme.frobenius_spec (R : Type u) [CommRing R] [Algebra K R] :
    Scheme.frobenius (Spec.map (CommRingCat.ofHom (algebraMap K R))) =
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K R).toRingHom) := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (.of R)).hom, Scheme.ΓSpecIso_naturality]
  ext s
  exact map_pow (Scheme.ΓSpecIso (.of R)).hom.hom s _

/-- On affine space `𝔸ⁿ = Spec 𝔽_q[t₁, …, tₙ]` the Frobenius map is `tᵢ ↦ tᵢ^q`; for `n = 1`
it is `a ↦ a^q`.

Catalogue: nt-def-frobenius-endomorphism. -/
theorem Scheme.frobenius_affineSpace (n : ℕ) :
    Scheme.frobenius (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval fun i ↦
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ Fintype.card K).toRingHom) := by
  rw [frobenius_spec]
  congr 3
  exact MvPolynomial.algHom_ext fun i ↦ by simp

/-- The Frobenius map is a morphism of `𝔽_q`-schemes: `π_X ≫ f = f`.

Catalogue: nt-def-frobenius-endomorphism. -/
theorem Scheme.frobenius_comp (f : X ⟶ Spec (.of K)) : Scheme.frobenius f ≫ f = f := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop]
  ext s
  obtain ⟨a, rfl⟩ : ∃ a, (Scheme.ΓSpecIso (.of K)).inv.hom a = s :=
    ⟨(Scheme.ΓSpecIso (.of K)).hom.hom s, by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
        RingHom.id_apply]⟩
  change (f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) ^ Fintype.card K = _
  rw [← map_pow, ← map_pow, FiniteField.pow_card]

/-- Two endomorphisms of `X` that are the identity on points and `s ↦ s ^ m` on the
sections over every open are equal. -/
theorem Scheme.Hom.eq_of_pow_appLE {g g' : X ⟶ X} (m : ℕ) (hb : ∀ x, g.base x = x)
    (hb' : ∀ x, g'.base x = x)
    (hs : ∀ U (h : U ≤ g ⁻¹ᵁ U) (s : Γ(X, U)), (g.appLE U U h).hom s = s ^ m)
    (hs' : ∀ U (h : U ≤ g' ⁻¹ᵁ U) (s : Γ(X, U)), (g'.appLE U U h).hom s = s ^ m) :
    g = g' := by
  have hbase : g.base = g'.base := by ext x; rw [hb, hb']
  refine Scheme.Hom.ext hbase fun U ↦ ?_
  have hV : g' ⁻¹ᵁ U = U := by ext x; exact iff_of_eq (congrArg (· ∈ U) (hb' x))
  have hU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ by
    change g.base x ∈ U; rw [hb]; exact hx
  refine Eq.trans (?_ : _ = g.appLE U U hU ≫ X.presheaf.map (homOfLE hV.le).op) ?_
  · rw [Scheme.Hom.appLE_map]; rfl
  · rw [g'.app_eq_appLE, ← g'.appLE_map hV.ge (homOfLE hV.le).op]
    congr 1
    ext s
    rw [hs, hs']

variable (p : ℕ) [Fact p.Prime]

/-- The `n`-th power of the absolute Frobenius is the identity on points, and on the sections
over every open `U` it acts as `s ↦ s ^ p ^ n`. -/
theorem endPow_absoluteFrobenius (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    (∀ x, (End.of (X.absoluteFrobenius p h) ^ n : X ⟶ X).base x = x) ∧
      ∀ U (hU : U ≤ (End.of (X.absoluteFrobenius p h) ^ n : X ⟶ X) ⁻¹ᵁ U) (s : Γ(X, U)),
        ((End.of (X.absoluteFrobenius p h) ^ n : X ⟶ X).appLE U U hU).hom s = s ^ p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero (End.of _)]
    refine ⟨fun _ ↦ rfl, fun U hU s ↦ ?_⟩
    simp only [pow_zero, pow_one]
    change X.presheaf.map (𝟙 (Opposite.op U)) s = s
    rw [X.presheaf.map_id]
    rfl
  | succ n ih =>
    rw [pow_succ (End.of _), End.mul_def]
    refine ⟨fun x ↦ ih.1 _, fun U hU s ↦ ?_⟩
    have h₁ : U ≤ (End.of (X.absoluteFrobenius p h) ^ n : X ⟶ X) ⁻¹ᵁ U := fun x hx ↦ by
      change _ ∈ U; rw [ih.1]; exact hx
    have h₂ : U ≤ X.absoluteFrobenius p h ⁻¹ᵁ U := fun x hx ↦ hx
    rw [← Scheme.Hom.appLE_comp_appLE _ _ U U U h₁ h₂, CommRingCat.hom_comp,
      RingHom.comp_apply, ih.2, pow_succ, pow_mul]
    change X.presheaf.map (𝟙 (Opposite.op U)) ((s ^ p ^ n) ^ p) = _
    rw [X.presheaf.map_id]
    rfl

/-- The Frobenius map `π_X` of an `𝔽_q`-scheme is Canon's `q`-power Frobenius
`Scheme.frobeniusOver p` (rt-con-frobenius-morphism), the `log_p q`-fold iterate of the absolute
`p`-Frobenius: the two constructions agree.

Catalogue: nt-def-frobenius-endomorphism. -/
theorem Scheme.frobenius_eq_frobeniusOver [CharP K p] (f : X ⟶ Spec (.of K)) :
    Scheme.frobenius f = Scheme.frobeniusOver p f := by
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  have hh : (p : Γ(X, ⊤)) = 0 := by
    have e := congrArg (fun a : K ↦ f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a))
      (CharP.cast_eq_zero K p)
    simpa only [map_natCast, map_zero] using e
  have hF :
      Scheme.frobeniusOver p f = (End.of (X.absoluteFrobenius p hh) ^ (n : ℕ) : X ⟶ X) := by
    rw [Scheme.frobeniusOver, Scheme.iterateFrobenius, hn,
      Nat.log_pow (Fact.out : p.Prime).one_lt]
  rw [hF]
  refine Scheme.Hom.eq_of_pow_appLE (p ^ (n : ℕ)) (fun _ ↦ rfl)
    (endPow_absoluteFrobenius p hh (n : ℕ)).1 (fun U hU s ↦ ?_)
    (endPow_absoluteFrobenius p hh (n : ℕ)).2
  change X.presheaf.map (𝟙 (Opposite.op U)) (s ^ Fintype.card K) = _
  rw [X.presheaf.map_id, hn]
  rfl

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace QuotientPrep

open Polynomial

section Plumbing

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']

/-- The coefficientwise maps of `k'[X]` compose as the automorphisms of `k'` do. -/
theorem ofHom_mapRingHom_comp (σ τ : k' ≃ₐ[k] k') :
    CommRingCat.ofHom (mapRingHom σ.toAlgHom.toRingHom) ≫
        CommRingCat.ofHom (mapRingHom τ.toAlgHom.toRingHom) =
      CommRingCat.ofHom (mapRingHom (τ * σ).toAlgHom.toRingHom) := by
  rw [← CommRingCat.ofHom_comp, mapRingHom_comp]; rfl

/-- The coefficientwise map of the identity automorphism is the identity of `k'[X]`. -/
theorem ofHom_mapRingHom_one :
    CommRingCat.ofHom (mapRingHom (1 : k' ≃ₐ[k] k').toAlgHom.toRingHom) =
      𝟙 (CommRingCat.of k'[X]) := by
  show CommRingCat.ofHom (mapRingHom (RingHom.id k')) = _
  rw [mapRingHom_id]; rfl

variable (R : Type) [CommRing R] in
/-- Every global section of `Spec R` comes from `R`. -/
theorem ΓSpecIso_inv_surjective (s : Γ(Spec (.of R), ⊤)) :
    ∃ r : R, (Scheme.ΓSpecIso (.of R)).inv.hom r = s :=
  ⟨(Scheme.ΓSpecIso (.of R)).hom.hom s, CommRingCat.hom_inv_apply _ s⟩

variable (R : Type) [CommRing R] in
/-- `R ⟶ Γ(Spec R, ⊤)` is injective. -/
theorem ΓSpecIso_inv_injective : Function.Injective (Scheme.ΓSpecIso (.of R)).inv.hom :=
  fun a b h ↦ by
    simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom.hom h

/-- An open of a one-point space is `⊥` or `⊤`. -/
theorem opens_eq_bot_or_top {T : Type*} [TopologicalSpace T] [Unique T]
    (U : TopologicalSpace.Opens T) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (default : T) ∈ U
  · exact .inr (eq_top_iff.mpr fun x _ ↦ Unique.eq_default x ▸ h)
  · exact .inl (eq_bot_iff.mpr fun x hx ↦ h (Unique.eq_default x ▸ hx))

end Plumbing

/-- The structure morphism `𝔸¹_{k'} = Spec k'[X] ⟶ Spec k'`. -/
noncomputable def affineLine (k' : Type u) [Field k'] : Spec (.of k'[X]) ⟶ Spec (.of k') :=
  Spec.map (CommRingCat.ofHom (algebraMap k' k'[X]))

/-- The squaring map `𝔸¹_{k'} ⟶ 𝔸¹_{k'}`, `t ↦ t²`: `Spec` of `p ↦ p(X²)`. -/
noncomputable def affineLineSq (k' : Type u) [Field k'] : Spec (.of k'[X]) ⟶ Spec (.of k'[X]) :=
  Spec.map (CommRingCat.ofHom (compRingHom (X ^ 2)))

section AffineLine

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']

/-- `Spec` of the coefficientwise action of `σ⁻¹` on `k'[X]`, an automorphism of `𝔸¹_{k'}`. -/
noncomputable def affineLineConj (σ : k' ≃ₐ[k] k') : Spec (.of k'[X]) ≅ Spec (.of k'[X]) where
  hom := Spec.map (CommRingCat.ofHom (mapRingHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom))
  inv := Spec.map (CommRingCat.ofHom (mapRingHom σ.toAlgHom.toRingHom))
  hom_inv_id := by
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, inv_mul_cancel, ofHom_mapRingHom_one,
      Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, mul_inv_cancel, ofHom_mapRingHom_one,
      Spec.map_id]

variable [FiniteDimensional k k'] [IsGalois k k']

/-- The canonical descent datum on `𝔸¹_{k'} = (𝔸¹_k)_{k'}`: `φ_σ = Spec(σ⁻¹)` on coefficients. -/
noncomputable def affineLineDescentDatum : GaloisDescentDatum k (affineLine k') where
  φ := affineLineConj
  hom_comp σ := by
    simp only [affineLineConj, affineLine]
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext x
    simp
  mul σ τ := Iso.ext <| by
    simp only [affineLineConj, Iso.trans_hom]
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, mul_inv_rev]

/-- The squaring map of `𝔸¹_{k'}` is the base change of that of `𝔸¹_k`, so it commutes with
the canonical descent datum. -/
noncomputable def affineLineSqHom :
    GaloisDescentDatum.Hom (affineLineDescentDatum (k := k) (k' := k'))
      affineLineDescentDatum where
  hom := affineLineSq k'
  w := by
    simp only [affineLineSq, affineLine]
    rw [← Spec.map_comp]; congr 1; ext x; simp
  comm σ := by
    simp only [affineLineDescentDatum, affineLineConj, affineLineSq]
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [Polynomial.map_comp]

end AffineLine

section StructureSheaf

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
  [IsGalois k k'] {X : Scheme.{u}} {f : X ⟶ Spec (.of k')}

/-- Over any descent datum `D` on `X`, the structure sheaf `𝒪_X` carries the canonical descent
datum `ψ_σ : σ^*𝒪_X ≅ 𝒪_X`. -/
noncomputable def structureModuleDatum (D : GaloisDescentDatum k f) :
    GaloisDescentDatum.ModuleDatum D (GaloisDescentDatum.structureModule X) where
  ψ σ := asIso (GaloisDescentDatum.pullbackUnit (D.φ σ).inv)
  cocycle σ τ := by
    simp only [asIso_hom]
    rw [GaloisDescentDatum.pullbackComp_pullbackUnit,
      GaloisDescentDatum.pullbackCongr_pullbackUnit]

end StructureSheaf

/-- `ℂ / ℝ` is Galois (`ℂ` is an algebraic closure of `ℝ`). -/
instance isGalois_real_complex : IsGalois ℝ ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Over an algebraically closed field `k`, the algebraic closure `kᵃ` is `k`. -/
noncomputable def algebraicClosureEquiv (k : Type u) [Field k] [IsAlgClosed k] :
    AlgebraicClosure k ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (AlgebraicClosure k))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- The rational function field `k(t)` over an algebraically closed field `k` is regular:
`k(t) = k⟮t⟯` and `kᵃ ⊗_k k(t) = k(t)` is a domain.

Catalogue: nt-def-regular-extension-of-fields. -/
theorem isRegularExtension_ratFunc (k : Type u) [Field k] [IsAlgClosed k] :
    Algebra.IsRegularExtension k (RatFunc k) where
  fg_top := ⟨{RatFunc.X}, by rw [Finset.coe_singleton, RatFunc.adjoin_X]⟩
  isDomain_tensor := MulEquiv.isDomain (RatFunc k)
    ((Algebra.TensorProduct.congr (algebraicClosureEquiv k) AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k (RatFunc k))).toMulEquiv

/-- The structure morphism `Spec ℂ ⟶ Spec ℝ`. -/
noncomputable abbrev specComplexReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- `Spec ℂ ⟶ Spec ℝ` as a morphism of `ℝ`-schemes. -/
noncomputable def galoisQuotientMap :
    Over.mk specComplexReal ⟶ Over.mk (𝟙 (Spec (.of ℝ))) :=
  Over.homMk specComplexReal (Category.comp_id _)

end QuotientPrep

open QuotientPrep Polynomial

/-- The canonical Galois descent datum on the affine line `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ` relative to
`ℂ / ℝ`: complex conjugation acts on `ℂ[X]` coefficientwise, `φ_σ = Spec(σ⁻¹)`.

Catalogue: nt-def-descent-datum. -/
noncomputable def galoisDescentDatum_prepWitness :
    GaloisDescentDatum ℝ (QuotientPrep.affineLine ℂ) :=
  QuotientPrep.affineLineDescentDatum

/-- For complex conjugation, `φ_conj` is not the identity of `𝔸¹_ℂ` (the datum is not
degenerate): it lies over `Spec(conj) ≠ id`.

Catalogue: nt-def-descent-datum. -/
theorem galoisDescentDatum_prepWitness_φ_conj_ne :
    galoisDescentDatum_prepWitness.φ Complex.conjAe ≠ Iso.refl _ := by
  intro h
  have h1 := congrArg Iso.hom h
  simp only [galoisDescentDatum_prepWitness, QuotientPrep.affineLineDescentDatum,
    QuotientPrep.affineLineConj, Iso.refl_hom] at h1
  rw [← Spec.map_id, Spec.map_inj] at h1
  have h2 := congrArg (fun φ ↦ coeff (φ.hom (C Complex.I)) 0) h1
  simp at h2
  have h3 : Complex.conjAe.symm Complex.I = -Complex.I := by
    rw [AlgEquiv.symm_apply_eq]; simp [Complex.conjAe_coe]
  rw [h3, neg_eq_iff_add_eq_zero, ← two_mul] at h2
  simp at h2

/-- The squaring map `t ↦ t²` of `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ`, a morphism of the canonical descent datum
`galoisDescentDatum_prepWitness` relative to `ℂ / ℝ` to itself.

Catalogue: nt-def-descent-datum. -/
noncomputable def galoisDescentDatumHom_prepWitness :
    GaloisDescentDatum.Hom galoisDescentDatum_prepWitness galoisDescentDatum_prepWitness :=
  QuotientPrep.affineLineSqHom

/-- The squaring morphism is not the identity (the instance is not degenerate).

Catalogue: nt-def-descent-datum. -/
theorem galoisDescentDatumHom_prepWitness_ne_id :
    galoisDescentDatumHom_prepWitness.hom ≠ 𝟙 _ := by
  intro h
  simp only [galoisDescentDatumHom_prepWitness, QuotientPrep.affineLineSqHom,
    QuotientPrep.affineLineSq] at h
  rw [← Spec.map_id, Spec.map_inj] at h
  have h1 := congrArg (fun φ ↦ natDegree (φ.hom (X : ℂ[X]))) h
  simp at h1

/-- The canonical descent datum on the structure sheaf `𝒪` of `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ` relative to
`ℂ / ℝ`, over the datum `galoisDescentDatum_prepWitness`: `ψ_σ : σ^*𝒪 ≅ 𝒪` canonical.

Catalogue: nt-def-descent-datum. -/
noncomputable def moduleDatum_prepWitness :
    GaloisDescentDatum.ModuleDatum galoisDescentDatum_prepWitness
      (GaloisDescentDatum.structureModule (Spec (.of ℂ[X]))) :=
  QuotientPrep.structureModuleDatum _

/-- `ℂ(t) / ℂ`, the function field of the projective line `ℙ¹_ℂ`, is a regular extension.

Catalogue: nt-def-regular-extension-of-fields. -/
theorem isRegularExtension_prepWitness : Algebra.IsRegularExtension ℂ (RatFunc ℂ) :=
  QuotientPrep.isRegularExtension_ratFunc ℂ

/-- The Galois quotient `Spec ℂ ⟶ Spec ℝ = Spec ℂ / Gal(ℂ/ℝ)` of `ℝ`-schemes, by the action of
`Gal(ℂ/ℝ)` (of order `2`, acting by `Spec` of complex conjugation): the invariants of `ℂ` under
complex conjugation are `ℝ`.

Catalogue: nt-con-quotient-of-a-variety-by-a-finite-group. -/
theorem isGroupQuotient_prepWitness :
    IsGroupQuotient (specAction ℝ ℂ) QuotientPrep.galoisQuotientMap where
  comp_eq σ := Over.OverMorphism.ext (Over.w (specAction ℝ ℂ σ).hom)
  isFinite := by
    change IsFinite QuotientPrep.specComplexReal
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  isQuotientMap := by
    have e : ⇑QuotientPrep.galoisQuotientMap.left.base =
        ⇑(Homeomorph.homeomorphOfUnique (Spec (.of ℂ)) (Spec (.of ℝ))) :=
      _root_.funext fun _ ↦ Subsingleton.elim (α := Spec (.of ℝ)) _ _
    rw [e]
    exact (Homeomorph.homeomorphOfUnique (Spec (.of ℂ)) (Spec (.of ℝ))).isQuotientMap
  fiber_iff _ _ := ⟨fun _ ↦ ⟨1, Subsingleton.elim (α := Spec (.of ℂ)) _ _⟩,
    fun _ ↦ Subsingleton.elim (α := Spec (.of ℝ)) _ _⟩
  app_injective U _ := by
    obtain rfl | rfl := QuotientPrep.opens_eq_bot_or_top U
    · exact Function.injective_of_subsingleton _
    · intro a b hab
      change QuotientPrep.specComplexReal.appTop.hom a =
        QuotientPrep.specComplexReal.appTop.hom b at hab
      obtain ⟨a, rfl⟩ := QuotientPrep.ΓSpecIso_inv_surjective ℝ a
      obtain ⟨b, rfl⟩ := QuotientPrep.ΓSpecIso_inv_surjective ℝ b
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv,
        AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv] at hab
      have := QuotientPrep.ΓSpecIso_inv_injective ℂ hab
      simp only [CommRingCat.hom_ofHom] at this
      rw [(algebraMap ℝ ℂ).injective this]
  mem_range U _ s hs := by
    obtain rfl | rfl := QuotientPrep.opens_eq_bot_or_top U
    · exact ⟨0, Subsingleton.elim (α := Γ(Spec (.of ℂ), ⊥)) _ _⟩
    · obtain ⟨c, rfl⟩ := QuotientPrep.ΓSpecIso_inv_surjective ℂ s
      have h := hs Complex.conjAe
      change ((specAction ℝ ℂ Complex.conjAe).hom.left.appLE ⊤
        ((specAction ℝ ℂ Complex.conjAe).hom.left ⁻¹ᵁ ⊤) le_rfl).hom _ = _ at h
      rw [Scheme.Hom.appLE_eq_app] at h
      change (Spec.map (CommRingCat.ofHom
        (Complex.conjAe⁻¹ : ℂ ≃ₐ[ℝ] ℂ).toAlgHom.toRingHom)).appTop.hom _ = _ at h
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv] at h
      have hc := QuotientPrep.ΓSpecIso_inv_injective ℂ h
      simp only [CommRingCat.hom_ofHom] at hc
      have hc' : (starRingEnd ℂ) c = c := by
        have h2 : Complex.conjAe.symm c = c := hc
        rw [AlgEquiv.symm_apply_eq] at h2
        simpa [Complex.conjAe_coe] using h2.symm
      refine ⟨(Scheme.ΓSpecIso (.of ℝ)).inv.hom c.re, ?_⟩
      change QuotientPrep.specComplexReal.appTop.hom _ = _
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv]
      congr 1
      exact Complex.conj_eq_iff_re.mp hc'

end AlgebraicGeometry

