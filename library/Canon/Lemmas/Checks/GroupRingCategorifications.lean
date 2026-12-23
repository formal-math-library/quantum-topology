/-
The categorifications of the group ring of a finite group.
-/
import Canon.Lemmas.BundledBasedRing.Examples
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.Lemmas.TambaraYamagami.CategorificationEquivalent
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.CategorificationEquivalence

/-!
# The categorifications of the group ring of a finite group

Over an algebraically closed field `k` the categorifications of the group ring of a finite group
`G` are the categories `Vec_G^ω`, and up to equivalence they are the classes of `H³(G, kˣ)`
(Etingof, Gelaki, Nikshych and Ostrik, Tensor categories, Proposition 4.10.3):
`Checks.GroupRingCategorification.exists_equiv_groupCohomology`.

The cocycle of a categorification is read off the associativity constraint of the simple objects,
and an equivalence that keeps their classes changes it by a coboundary. The categories alone are
classified by the cocycles up to coboundaries and isomorphisms of the groups (Remark 4.10.4), see
`Checks.GradedVectorSpaces.isTensorEquivalent_iff`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PointedCenter
  groupCohomology

namespace Checks.GroupRingCategorification

universe w v v' u u' u₁

section Family

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G]

/-- The associativity scalar of a group family is determined by its relation with the associativity
constraint. -/
theorem assoc_scalar_eq (P : GroupFamily k D G) {a b c : G} {x : kˣ}
    (h : (α_ (P.obj a) (P.obj b) (P.obj c)).hom ≫ P.obj a ◁ (P.mulIso b c).hom ≫
        (P.mulIso a (b * c)).hom =
      (x : k) • ((P.mulIso a b).hom ▷ P.obj c ≫ (P.mulIso (a * b) c).hom ≫
        P.eqHom (a * b * c) (a * (b * c)))) : P.ω a b c = x := by
  rw [P.associator_comp_mulIso] at h
  let e : P.obj (a * b * c) ≅ P.obj (a * (b * c)) := P.eqIso (mul_assoc a b c)
  refine Units.ext (P.smul_iso_injective e ?_)
  have h' := congrArg (fun f => (P.mulIso (a * b) c).inv ≫ (P.mulIso a b).inv ▷ P.obj c ≫ f) h
  simpa [Linear.comp_smul, P.eqIso_hom, e, ← comp_whiskerRight_assoc] using h'

/-- Two group families with isomorphic members have cohomologous associativity scalars. -/
theorem exists_coboundary_of_iso [MonoidalPreadditive D] [MonoidalLinear k D]
    (P Q : GroupFamily k D G) (e : ∀ g, P.obj g ≅ Q.obj g) :
    ∃ ψ : G → G → kˣ, ∀ a b c,
      Q.ω a b c = P.ω a b c * (ψ a b * ψ (a * b) c * (ψ b c * ψ a (b * c))⁻¹) := by
  have hη : ∀ a b, ∃ x : kˣ, ((e a).hom ⊗ₘ (e b).hom) ≫ (Q.mulIso a b).hom =
      (x : k) • ((P.mulIso a b).hom ≫ (e (a * b)).hom) := fun a b => by
    obtain ⟨x, hx⟩ := P.exists_units_smul_iso (e (a * b))
      ((P.mulIso a b).symm ≪≫ (e a ⊗ᵢ e b) ≪≫ Q.mulIso a b)
    refine ⟨x, ?_⟩
    have h := congrArg (fun f => (P.mulIso a b).hom ≫ f) hx
    simpa [Linear.comp_smul] using h
  choose η hη using hη
  have he : ∀ {a b : G} (h : a = b), (e a).hom ≫ Q.eqHom a b = P.eqHom a b ≫ (e b).hom := by
    rintro a _ rfl
    simp
  have hl : ∀ a b c, (((e a).hom ⊗ₘ (e b).hom) ⊗ₘ (e c).hom) ≫
      (α_ (Q.obj a) (Q.obj b) (Q.obj c)).hom ≫ Q.obj a ◁ (Q.mulIso b c).hom ≫
        (Q.mulIso a (b * c)).hom =
      ((η b c * η a (b * c) : kˣ) : k) • ((α_ (P.obj a) (P.obj b) (P.obj c)).hom ≫
        P.obj a ◁ (P.mulIso b c).hom ≫ (P.mulIso a (b * c)).hom ≫ (e (a * (b * c))).hom) := by
    intro a b c
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hη,
      Category.comp_id]
    have h1 : (e a).hom ⊗ₘ ((η b c : k) • ((P.mulIso b c).hom ≫ (e (b * c)).hom)) =
        (η b c : k) • (P.obj a ◁ (P.mulIso b c).hom ≫ ((e a).hom ⊗ₘ (e (b * c)).hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      simp [MonoidalCategory.tensorHom_def]
    rw [h1, Linear.smul_comp, Linear.comp_smul, Category.assoc, hη, Linear.comp_smul,
      Linear.comp_smul, smul_smul, Units.val_mul]
  have hr : ∀ a b c, (((e a).hom ⊗ₘ (e b).hom) ⊗ₘ (e c).hom) ≫
      (Q.mulIso a b).hom ▷ Q.obj c ≫ (Q.mulIso (a * b) c).hom ≫
        Q.eqHom (a * b * c) (a * (b * c)) =
      ((η a b * η (a * b) c : kˣ) : k) • ((P.mulIso a b).hom ▷ P.obj c ≫
        (P.mulIso (a * b) c).hom ≫ P.eqHom (a * b * c) (a * (b * c)) ≫
          (e (a * (b * c))).hom) := by
    intro a b c
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hη, Category.comp_id]
    have h1 : ((η a b : k) • ((P.mulIso a b).hom ≫ (e (a * b)).hom)) ⊗ₘ (e c).hom =
        (η a b : k) • ((P.mulIso a b).hom ▷ P.obj c ≫ ((e (a * b)).hom ⊗ₘ (e c).hom)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      simp [MonoidalCategory.tensorHom_def]
    rw [h1, Linear.smul_comp, Category.assoc, ← Category.assoc ((e (a * b)).hom ⊗ₘ (e c).hom), hη,
      Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, he (mul_assoc a b c),
      Units.val_mul]
  refine ⟨fun a b => (η a b)⁻¹, fun a b c => ?_⟩
  have h := congrArg (fun f => (((e a).hom ⊗ₘ (e b).hom) ⊗ₘ (e c).hom) ≫ f)
    (Q.associator_comp_mulIso a b c)
  have hP := congrArg (fun f => f ≫ (e (a * (b * c))).hom) (P.associator_comp_mulIso a b c)
  simp only [Category.assoc, Linear.smul_comp] at hP
  simp only [Linear.comp_smul] at h
  rw [hl, hr, hP, smul_smul, smul_smul] at h
  have h' := congrArg (fun f => (P.mulIso (a * b) c).inv ≫ (P.mulIso a b).inv ▷ P.obj c ≫ f) h
  have key : ((η b c * η a (b * c) : kˣ) : k) * (P.ω a b c : k) =
      (Q.ω a b c : k) * ((η a b * η (a * b) c : kˣ) : k) := by
    refine P.smul_iso_injective (P.eqIso (mul_assoc a b c) ≪≫ e (a * (b * c))) ?_
    simpa only [Linear.comp_smul, Iso.trans_hom, P.eqIso_hom, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc] using h'
  have key' : η b c * η a (b * c) * P.ω a b c = Q.ω a b c * (η a b * η (a * b) c) :=
    Units.ext (by simpa using key)
  rw [eq_comm, ← eq_mul_inv_iff_mul_eq] at key'
  rw [key']
  simp only [mul_inv_rev, inv_inv]
  ac_rfl

/-- A fully faithful linear monoidal functor keeps the associativity scalars of a group family. -/
theorem assoc_scalar_map {E : Type u'} [Category.{v'} E] [MonoidalCategory E]
    [Preadditive E] [Linear k E] (P : GroupFamily k D G) (F : D ⥤ E) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] (a b c : G) : (P.map F).ω a b c = P.ω a b c := by
  have he : ∀ {a b : G}, (P.map F).eqHom a b = F.map (P.eqHom a b) := by
    intro a b
    by_cases h : a = b
    · subst h
      simp
    · simp [GroupFamily.eqHom, h]
  refine assoc_scalar_eq (P.map F) ?_
  have h := congrArg (fun f => (Functor.LaxMonoidal.μ F (P.obj a) (P.obj b) ▷ F.obj (P.obj c)) ≫
    Functor.LaxMonoidal.μ F (P.obj a ⊗ P.obj b) (P.obj c) ≫ F.map f)
    (P.associator_comp_mulIso a b c)
  simp only [F.map_comp, F.map_smul, he] at h ⊢
  simpa using h

end Family

section GradedSpaces

variable {k : Type u₁} [Field k] {G : Type w} [Group G]

/-- The associativity constraint of three one-dimensional graded spaces is the value of the
cocycle. -/
theorem associator_single (ω : mulCocycles₃ G kˣ) (a b c : G)
    (f : VecG.single k ω (a * b * c) ⟶ VecG.single k ω (a * (b * c)))
    (hf : VecG.mat f PUnit.unit PUnit.unit = 1) :
    (α_ (VecG.single k ω a) (VecG.single k ω b) (VecG.single k ω c)).hom ≫
        VecG.single k ω a ◁ (VecG.singleMulIso b c (b * c) rfl).hom ≫
          (VecG.singleMulIso a (b * c) (a * (b * c)) rfl).hom =
      (ω.1 a b c : k) • ((VecG.singleMulIso a b (a * b) rfl).hom ▷ VecG.single k ω c ≫
        (VecG.singleMulIso (a * b) c (a * b * c) rfl).hom ≫ f) := by
  refine VecG.hom_ext ?_
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟩
  rw [VecG.mat_smul_apply,
    VecG.mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
    VecG.mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
    VecG.mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
    VecG.mat_comp_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), hf, VecG.mat_whiskerLeft,
    VecG.mat_whiskerRight, VecG.mat_singleMulIso_hom, VecG.mat_singleMulIso_hom,
    VecG.mat_singleMulIso_hom, VecG.mat_singleMulIso_hom, VecG.mat_associator_hom]
  simp

/-- The one-dimensional graded spaces as a group family of `Vec_G^ω`. -/
noncomputable def lines (ω : mulCocycles₃ G kˣ) : GroupFamily k (VecG k ω) G where
  obj := VecG.single k ω
  mulIso a b := VecG.singleMulIso a b (a * b) rfl
  unitIso := VecG.nonempty_unit_iso_single.some
  exists_smul _ f := ⟨_, VecG.single_hom_eq_smul_id f⟩
  id_ne_zero := VecG.id_single_ne_zero

/-- The associativity scalars of the one-dimensional graded spaces are the cocycle. -/
theorem assoc_scalar_lines (ω : mulCocycles₃ G kˣ) (a b c : G) : (lines ω).ω a b c = ω.1 a b c := by
  have he : ∀ {a b : G} (_ : a = b), VecG.mat ((lines ω).eqHom a b) PUnit.unit PUnit.unit = 1 := by
    rintro a _ rfl
    rw [GroupFamily.eqHom_self]
    exact VecG.mat_id_apply_self _ _
  exact assoc_scalar_eq (lines ω) (associator_single ω a b c _ (he (mul_assoc a b c)))

end GradedSpaces

section Categorification

variable {k : Type u₁} [Field k] {G : Type w} [Group G]

/-- A categorification of the group ring **is `Vec_G^ω`** when a tensor equivalence from `Vec_G^ω`
sends the one-dimensional space of each degree `g` to an object whose class is that of `g`. -/
def IsGradedSpaces (𝒞 : Categorification.{u₁, w, v, u} k (BundledBasedRing.groupRing G))
    (ω : mulCocycles₃ G kˣ) : Prop :=
  ∃ (F : VecG k ω ⥤ 𝒞.carrier) (_ : F.Monoidal) (_ : F.IsEquivalence), IsTensorFunctor k F ∧
    ∀ g : G, 𝒞.iso (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (F.obj (VecG.single k ω g))

/-- Over an algebraically closed field every categorification of the group ring is a category
`Vec_G^ω`. -/
theorem exists_isGradedSpaces [IsAlgClosed k]
    (𝒞 : Categorification.{u₁, w, v, u} k (BundledBasedRing.groupRing G)) :
    ∃ ω : mulCocycles₃ G kˣ, IsGradedSpaces 𝒞 ω := by
  have := 𝒞.isMultifusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := 𝒞.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := 𝒞.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts k 𝒞.carrier
  have := IsLocallyFinite.hasKernels k 𝒞.carrier
  let i : MonoidAlgebra ℤ G ≃+* TensorCat.GrothendieckRing 𝒞.carrier := 𝒞.iso
  have himg : i '' Set.range (MonoidAlgebra.of ℤ G) = GrothendieckRing.simpleClasses 𝒞.carrier :=
    BundledBasedRing.range_basis_groupRing G ▸ 𝒞.map_basis
  have hX : ∀ g : G, ∃ X : 𝒞.carrier, Simple X ∧
      i (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk X := fun g =>
    himg.subset ⟨_, ⟨g, rfl⟩, rfl⟩
  choose X hX hmk using hX
  have hof : Function.Injective fun g : G => i (MonoidAlgebra.of ℤ G g) :=
    i.injective.comp MonoidAlgebra.of_injective
  let P : GroupFamily k 𝒞.carrier G :=
    { obj := X
      mulIso := fun a b => (GrothendieckRing.nonempty_iso_of_mk_eq k (by
        rw [GrothendieckRing.mk_tensor, ← hmk, ← hmk, ← hmk, ← map_mul, ← map_mul])).some
      unitIso := (GrothendieckRing.nonempty_iso_of_mk_eq k (by
        rw [GrothendieckRing.mk_unit, ← hmk, map_one, map_one])).some
      exists_smul := fun a f => FSymbol.exists_eq_smul_id_of_simple (k := k) (X a) f
      id_ne_zero := fun a => id_nonzero (X a) }
  have hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (hof ((hmk a).trans ((GrothendieckRing.mk_eq_of_iso (asIso f)).trans (hmk b).symm)))
  have hsum : ∀ Y : 𝒞.carrier, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
    have hg : ∀ i, ∃ g : G, Nonempty (X g ≅ S i) := fun i => by
      obtain ⟨_, ⟨g, rfl⟩, h⟩ := himg.superset ⟨S i, hS i, rfl⟩
      exact ⟨g, GrothendieckRing.nonempty_iso_of_mk_eq k ((hmk g).symm.trans h)⟩
    choose a ha using hg
    exact ⟨n, a, ⟨biproduct.mapIso (fun i => (ha i).some) ≪≫ (biproduct.uniqueUpToIso S hb).symm ≪≫
      e.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  refine ⟨P.cocycle, P.vecFunctor, inferInstance, inferInstance,
    IsTensorFunctor.of_isEquivalence P.vecFunctor, fun g => (hmk g).trans ?_⟩
  exact GrothendieckRing.mk_eq_of_iso (biproductUniqueIso fun _ : PUnit => X g).symm

end Categorification

section Classes

variable {k : Type u₁} [Field k] {G : Type w} [Group G]
  {𝒞 𝒟 : Categorification.{u₁, w, v, u} k (BundledBasedRing.groupRing G)}
  {ω ω' : mulCocycles₃ G kˣ}

/-- Two categorifications of the group ring that are the same category `Vec_G^ω` are
equivalent. -/
theorem IsGradedSpaces.isEquivalent (h : IsGradedSpaces 𝒞 ω) (h' : IsGradedSpaces 𝒟 ω) :
    𝒞.IsEquivalent 𝒟 := by
  obtain ⟨F, hM, hE, hT, hF⟩ := h
  obtain ⟨F', hM', hE', hT', hF'⟩ := h'
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := hM
  have : e.functor.Additive := hT.additive
  have : e.functor.Linear k := hT.linear
  have : F'.Additive := hT'.additive
  have : F'.Linear k := hT'.linear
  let _ := e.inverseMonoidal
  refine ⟨e.inverse ⋙ F', inferInstance, inferInstance,
    (IsTensorFunctor.of_isEquivalence e.inverse).comp hT', ?_⟩
  refine Categorification.comp_iso_eq_of_basis (MonoidAlgebra.basis G ℤ) 𝒞 𝒟 _ fun g => ?_
  have hg : MonoidAlgebra.basis G ℤ g = MonoidAlgebra.of ℤ G g := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  exact ⟨F.obj (VecG.single k ω g), (congrArg 𝒞.iso hg).trans (hF g), (congrArg 𝒟.iso hg).trans
    ((hF' g).trans (GrothendieckRing.mk_eq_of_iso (F'.mapIso (e.unitIso.app _))))⟩

/-- Cohomologous cocycles describe the same categorifications. -/
theorem IsGradedSpaces.of_coboundary (h : IsGradedSpaces 𝒞 ω') {ψ : G → G → kˣ}
    (hψ : ∀ a b c, ω'.1 a b c = ω.1 a b c * (ψ a b * ψ (a * b) c * (ψ b c * ψ a (b * c))⁻¹)) :
    IsGradedSpaces 𝒞 ω := by
  obtain ⟨F, hM, hE, hT, hF⟩ := h
  have hψ' : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
    intro a b c
    rw [hψ, mul_assoc, mul_assoc (ω.1 a b c) (_ * _), inv_mul_cancel_right, mul_assoc]
  let _ := VecG.relabelMonoidal ψ hψ'
  exact ⟨VecG.relabel ω' ⋙ F, inferInstance, inferInstance,
    (IsTensorFunctor.of_isEquivalence (VecG.relabel ω')).comp hT, hF⟩

/-- Equivalent categorifications have cohomologous cocycles. -/
theorem exists_coboundary_of_isEquivalent [IsAlgClosed k] (h : IsGradedSpaces 𝒞 ω)
    (h' : IsGradedSpaces 𝒟 ω') (e : 𝒞.IsEquivalent 𝒟) :
    ∃ ψ : G → G → kˣ, ∀ a b c,
      ω'.1 a b c = ω.1 a b c * (ψ a b * ψ (a * b) c * (ψ b c * ψ a (b * c))⁻¹) := by
  obtain ⟨F, hM, hE, hT, hF⟩ := h
  obtain ⟨F', hM', hE', hT', hF'⟩ := h'
  obtain ⟨H, hM'', hE'', hT'', hH⟩ := e
  have := 𝒟.isMultifusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := 𝒟.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := 𝒟.carrier)
  have := hT.additive
  have := hT.linear
  have := hT'.additive
  have := hT'.linear
  have := hT''.additive
  have := hT''.linear
  let P : GroupFamily k 𝒟.carrier G := (lines ω).map (F ⋙ H)
  let Q : GroupFamily k 𝒟.carrier G := (lines ω').map F'
  have hPQ : ∀ g, Nonempty (P.obj g ≅ Q.obj g) := fun g => by
    refine GrothendieckRing.nonempty_iso_of_mk_eq k ?_
    refine Eq.trans ?_ (hF' g)
    have h1 := congrFun (congrArg DFunLike.coe hH) (MonoidAlgebra.of ℤ G g)
    refine Eq.trans ?_ h1
    exact (GrothendieckRing.map_mk H _).symm.trans (congrArg _ (hF g).symm)
  obtain ⟨ψ, hψ⟩ := exists_coboundary_of_iso P Q fun g => (hPQ g).some
  refine ⟨ψ, fun a b c => ?_⟩
  have h2 := hψ a b c
  rwa [assoc_scalar_map, assoc_scalar_map, assoc_scalar_lines, assoc_scalar_lines] at h2

end Classes

section Theorem

universe x

variable (k : Type x) [Field k] (G : Type x) [Group G]

/-- For a finite group every category `Vec_G^ω` is a categorification of the group ring. -/
theorem exists_categorification [Finite G] (ω : mulCocycles₃ G kˣ) :
    ∃ 𝒞 : Categorification.{x, x, x, max 1 x} k (BundledBasedRing.groupRing G),
      IsGradedSpaces 𝒞 ω := by
  obtain ⟨i, hi, himg⟩ := VecG.exists_ringEquiv_grothendieckRing k ω
  exact ⟨{ carrier := VecG k ω
           isMultifusion := (VecG.isFusion (k := k) (ω := ω)).toIsMultifusion
           iso := i
           map_basis := (BundledBasedRing.range_basis_groupRing G).symm ▸ himg },
    𝟭 _, inferInstance, inferInstance, IsTensorFunctor.id k _, hi⟩

/-- **Proposition 4.10.3.** Let `k` be an algebraically closed field and `G` a finite group. The
equivalence classes of categorifications of the group ring of `G` correspond to the classes of
`H³(G, kˣ)`: a categorification belongs to the class of a cocycle `ω` exactly when it is
`Vec_G^ω`. -/
theorem exists_equiv_groupCohomology [IsAlgClosed k] [Finite G] :
    ∃ e : Quot (@Categorification.IsEquivalent.{x, x, x, max 1 x} k _
        (BundledBasedRing.groupRing G)) ≃ groupCohomology (unitsModule k G) 3,
      ∀ 𝒞 (ω : mulCocycles₃ G kˣ), e (Quot.mk _ 𝒞) = π (unitsModule k G) 3 (mkCocycle₃ ω.1 ω.2) ↔
        IsGradedSpaces 𝒞 ω := by
  let c (𝒞 : Categorification.{x, x, x, max 1 x} k (BundledBasedRing.groupRing G)) :
      groupCohomology (unitsModule k G) 3 :=
    π (unitsModule k G) 3 (mkCocycle₃ (exists_isGradedSpaces 𝒞).choose.1
      (exists_isGradedSpaces 𝒞).choose.2)
  have hc : ∀ 𝒞 (ω : mulCocycles₃ G kˣ), c 𝒞 = π (unitsModule k G) 3 (mkCocycle₃ ω.1 ω.2) ↔
      IsGradedSpaces 𝒞 ω := fun 𝒞 ω => by
    have h := (exists_isGradedSpaces 𝒞).choose_spec
    constructor
    · intro h'
      obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff ω.2 _).1 h'.symm
      exact h.of_coboundary hψ
    · exact fun h' => (π_mkCocycle₃_eq_iff _ ω.2).2
        (exists_coboundary_of_isEquivalent h h' (h.isEquivalent h))
  have hlift : ∀ 𝒞 𝒟, 𝒞.IsEquivalent 𝒟 → c 𝒞 = c 𝒟 := fun 𝒞 𝒟 h =>
    (π_mkCocycle₃_eq_iff _ _).2 (exists_coboundary_of_isEquivalent
      (exists_isGradedSpaces 𝒞).choose_spec (exists_isGradedSpaces 𝒟).choose_spec h)
  refine ⟨Equiv.ofBijective (Quot.lift c hlift) ⟨?_, fun x => ?_⟩, hc⟩
  · rintro ⟨𝒞⟩ ⟨𝒟⟩ h
    exact Quot.sound (((hc 𝒞 _).1 h).isEquivalent (exists_isGradedSpaces 𝒟).choose_spec)
  · obtain ⟨ω, hω, rfl, -⟩ := exists_unital_π_eq x
    obtain ⟨𝒞, h⟩ := exists_categorification k G ⟨ω, hω⟩
    exact ⟨Quot.mk _ 𝒞, (hc 𝒞 ⟨ω, hω⟩).2 h⟩

end Theorem

end Checks.GroupRingCategorification
