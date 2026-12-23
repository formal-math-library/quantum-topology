import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.LeftResolutionWeakEquivalence
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TotalQuasiIso
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact

/-!
# The derived tensor product respects quasi-isomorphisms

Over a field `k` acting centrally, `K ↦ T ⊗^L_{f⁻¹R} f⁻¹K` sends quasi-isomorphisms of complexes of
sheaves of modules to quasi-isomorphisms. A presheaf sheafifies to zero exactly when its sections
are locally zero, so the exact functors `M ↦ B ⊗_k M`, which preserve these presheaves, respect
maps that become quasi-isomorphisms after sheafification. The resolution terms are composites of
such functors, and the total complex is handled row by row.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.DerivedTensor

variable {X Y : TopCat.{u}}

section Sheafify

variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

instance : (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).Additive :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).left_adjoint_additive

/-- A presheaf of modules sheafifies to zero if and only if all its sections are locally zero. -/
theorem isZero_sheafification_iff (M : PresheafOfModules.{u} R.obj) :
    IsZero ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M) ↔ IsLocallyZero M := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have := adj.right_adjoint_additive
  refine ⟨fun h U m x hx => ?_, fun h => ?_⟩
  · have h0 : adj.unit.app M = 0 :=
      ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map_isZero h).eq_of_tgt _ _
    have h1 : CategoryTheory.toSheafify (Opens.grothendieckTopology Y) M.presheaf = 0 :=
      (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R.obj) M).symm.trans
        ((congrArg (PresheafOfModules.toPresheaf R.obj).map h0).trans (Functor.map_zero _ _ _))
    obtain ⟨V, i, hi, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Y)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) M.presheaf) (X := op U) m 0
      (by rw [h1]; exact (map_zero _).symm) x hx
    exact ⟨V, i.le, hxV, hi.trans (map_zero _)⟩
  · refine (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv _ _).injective ?_)
    generalize adj.homEquiv _ _ (𝟙 _) = g
    generalize adj.homEquiv _ _ 0 = g'
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    choose V hV hx hm using h U.unop m
    refine SheafOfModules.eq_of_locally_eq _ (fun x : {x // x ∈ U.unop} => V x.1 x.2)
      (fun x => hV x.1 x.2) (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx x hxU⟩) _ _ fun x => ?_
    exact (PresheafOfModules.naturality_apply g (homOfLE (hV x.1 x.2)).op m).symm.trans
      ((congrArg (g.app _) (hm x.1 x.2)).trans ((map_zero _).trans
        ((map_zero _).symm.trans ((congrArg (g'.app _) (hm x.1 x.2)).symm.trans
          (PresheafOfModules.naturality_apply g' (homOfLE (hV x.1 x.2)).op m)))))

/-- A sheaf of modules is the sheafification of its underlying presheaf. -/
def forgetSheafificationIso : SheafOfModules.forget R ⋙ PresheafOfModules.sheafification (𝟙 R.obj) ≅
    𝟭 (SheafOfModules.{u} R) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _) :
      SheafOfModules.forget R ≅ SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj))
    (PresheafOfModules.sheafification (𝟙 R.obj)) ≪≫
    asIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).counit

end Sheafify

section Exact

variable {C D : Type*} [Category C] [Category D]

/-- An exact functor inverts a morphism if and only if it kills its kernel and cokernel. -/
theorem isIso_map_iff_isZero [Abelian C] [Preadditive D] [HasKernels D] [HasCokernels D] [Balanced D]
    (E : C ⥤ D) [E.Additive] [E.PreservesHomology] {A B : C} (g : A ⟶ B) :
    IsIso (E.map g) ↔ IsZero (E.obj (kernel g)) ∧ IsZero (E.obj (cokernel g)) := by
  have := Functor.PreservesHomology.preservesKernel E g
  have := Functor.PreservesHomology.preservesCokernel E g
  refine ⟨fun _ => ⟨(isZero_kernel_of_mono (E.map g)).of_iso (PreservesKernel.iso E g),
    (isZero_cokernel_of_epi (E.map g)).of_iso (PreservesCokernel.iso E g)⟩, fun ⟨hk, hc⟩ => ?_⟩
  have := Preadditive.mono_of_isZero_kernel _ (hk.of_iso (PreservesKernel.iso E g).symm)
  have := Preadditive.epi_of_isZero_cokernel _ (hc.of_iso (PreservesCokernel.iso E g).symm)
  exact isIso_of_mono_of_epi _

/-- An exact functor sends a morphism of complexes to a quasi-isomorphism if and only if it inverts
the maps induced on homology. -/
theorem quasiIso_map_iff_isIso_map [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C]
    [CategoryWithHomology D] (E : C ⥤ D) [E.PreservesZeroMorphisms] [E.PreservesHomology]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso ((E.mapHomologicalComplex _).map φ) ↔
      ∀ i, IsIso (E.map (HomologicalComplex.homologyMap φ i)) := by
  rw [quasiIso_iff]
  refine forall_congr' fun i => ?_
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  exact NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso E)
    ((HomologicalComplex.shortComplexFunctor C _ i).map φ)

end Exact

/-- In degree `-n`, a chain complex extended to a cochain complex is its term of degree `n`. -/
def extendEvalIso {A C D : Type*} [Category A] [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroObject C] [HasZeroMorphisms D] (G : A ⥤ ChainComplex C ℕ) (H : C ⥤ D)
    [H.PreservesZeroMorphisms] (n : ℕ) :
    G ⋙ ComplexShape.embeddingDownNat.extendFunctor C ⋙ H.mapHomologicalComplex _ ⋙
        HomologicalComplex.eval D _ (-(n : ℤ)) ≅
      (G ⋙ HomologicalComplex.eval C _ n) ⋙ H :=
  NatIso.ofComponents
    (fun M => H.mapIso (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) from rfl)))
    fun g => by
      change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
      rw [← H.map_comp, ← H.map_comp]
      congr 1
      change (HomologicalComplex.extendMap (G.map g) ComplexShape.embeddingDownNat).f (-(n : ℤ)) ≫ _ = _
      exact (Iso.eq_comp_inv _).1 ((HomologicalComplex.extendMap_f _ _ rfl).trans
        (Category.assoc _ _ _).symm)

variable {k : Type u} [Field k] {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- An exact functor of presheaves of modules preserving locally zero ones respects morphisms that
become quasi-isomorphisms after sheafification. -/
theorem quasiIso_sheafification_map (E : PresheafOfModules.{u} R.obj ⥤ PresheafOfModules.{u} S.obj)
    [E.Additive] [E.PreservesHomology] (hE : ∀ M, IsLocallyZero M → IsLocallyZero (E.obj M))
    {K L : CochainComplex (PresheafOfModules.{u} R.obj) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso (((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex _).map φ)) :
    QuasiIso (((E ⋙ PresheafOfModules.sheafification (𝟙 S.obj)).mapHomologicalComplex _).map φ) := by
  have := Functor.preservesFiniteLimits_of_preservesHomology E
  have := Functor.preservesFiniteColimits_of_preservesHomology E
  have := comp_preservesFiniteLimits E (PresheafOfModules.sheafification.{u} (𝟙 S.obj))
  have := comp_preservesFiniteColimits E (PresheafOfModules.sheafification.{u} (𝟙 S.obj))
  rw [quasiIso_map_iff_isIso_map] at hφ ⊢
  intro i
  obtain ⟨hk, hc⟩ := (isIso_map_iff_isZero _ _).1 (hφ i)
  exact (isIso_map_iff_isZero _ _).2
    ⟨(isZero_sheafification_iff _).2 (hE _ ((isZero_sheafification_iff _).1 hk)),
      (isZero_sheafification_iff _).2 (hE _ ((isZero_sheafification_iff _).1 hc))⟩

/-- `M ↦ B ⊗_k M` respects morphisms that become quasi-isomorphisms after sheafification. -/
theorem quasiIso_sheafification_tensor_map (α : constRing Y k ⟶ R.obj)
    (B : RelativeBimodule f S.obj (constRing Y k))
    {K L : CochainComplex (PresheafOfModules.{u} R.obj) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso (((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex _).map φ)) :
    QuasiIso ((((PresheafOfModules.restrictScalars α ⋙ B.tensor) ⋙
      PresheafOfModules.sheafification (𝟙 S.obj)).mapHomologicalComplex _).map φ) := by
  have := preservesHomology_restrictScalars_tensor B α
  exact quasiIso_sheafification_map _ (fun M hM => isLocallyZero_tensor B
    (show IsLocallyZero ((PresheafOfModules.restrictScalars α).obj M) from hM)) φ hφ

/-- A quasi-isomorphism of complexes of sheaves stays one after sheafifying. -/
theorem quasiIso_sheafification_forget_map {K L : CochainComplex (SheafOfModules.{u} R) ℤ}
    (φ : K ⟶ L) [hφ : QuasiIso φ] :
    QuasiIso (((SheafOfModules.forget R ⋙ PresheafOfModules.sheafification
      (𝟙 R.obj)).mapHomologicalComplex _).map φ) :=
  (quasiIso_map_iff_of_natIso forgetSheafificationIso φ).2 hφ

variable (α : constRing Y k ⟶ R.obj) (T : RelativeBimodule f S.obj R.obj)

/-- `T ⊗ (R ⊗_k -)` sheafified is `T ⊗_k -` sheafified. -/
def coverTensorIso : (PresheafOfModules.restrictScalars α ⋙ (restrictAct α T).tensor) ⋙
    PresheafOfModules.sheafification (𝟙 S.obj) ≅ (inducedResolution α).F ⋙ T.sheafTensor :=
  Functor.isoWhiskerRight (tensorInducedIso α T) (PresheafOfModules.sheafification (𝟙 S.obj)) ≪≫
    Functor.associator (induced α) T.tensor (PresheafOfModules.sheafification (𝟙 S.obj))

/-- A functor with values zero sends every morphism of complexes to a quasi-isomorphism. -/
theorem quasiIso_map_of_isZero {A B : Type*} [Category A] [Category B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] [CategoryWithHomology B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (hF : ∀ M, IsZero (F.obj M)) {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_exactAt _ _ (.of_isZero (hF _))]
  exact .of_isZero (hF _)

section Rows

variable {A B D : Type*} [Category A] [Category B] [Category D]

/-- Each row of the bicomplex with `H` applied to the resolutions of the terms of a complex respects
morphisms that `a` sends to quasi-isomorphisms. -/
theorem quasiIso_map_extendedResolution [Abelian A] [Abelian B] [HasZeroMorphisms A]
    [HasZeroMorphisms D] [CategoryWithHomology D] (Λ : Abelian.LeftResolution (𝟭 A))
    [Λ.F.PreservesZeroMorphisms] [Λ.chainComplexFunctor.PreservesZeroMorphisms] (a : A ⥤ B)
    [a.PreservesZeroMorphisms] [a.Additive] [a.PreservesHomology] (H : A ⥤ D)
    [H.PreservesZeroMorphisms]
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    (hH : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ H).mapHomologicalComplex _).map φ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hφ : QuasiIso ((a.mapHomologicalComplex _).map φ))
    (q : ℤ) :
    QuasiIso (((Λ.chainComplexFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⋙
      H.mapHomologicalComplex _ ⋙ HomologicalComplex.eval D _ q).mapHomologicalComplex _).map φ) := by
  rcases le_or_gt q 0 with hq | hq
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = -(n : ℤ) := ⟨(-q).toNat, by omega⟩
    exact (quasiIso_map_iff_of_natIso (extendEvalIso Λ.chainComplexFunctor H n) _).2
      (quasiIso_map_resolutionTerm' Λ a H hF hH φ hφ n)
  · refine quasiIso_map_of_isZero _ (fun M => ?_) _
    exact H.map_isZero (HomologicalComplex.isZero_extend_X _ _ q fun n (hn : -(n : ℤ) = q) => by omega)

/-- The rows of the bicomplex that composite functors make from a complex. -/
theorem quasiIso_flipFunctor_map {A' C : Type*} [Category A'] [Category C] [HasZeroMorphisms A]
    [HasZeroMorphisms A'] [HasZeroMorphisms B] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [CategoryWithHomology D] (a : A' ⥤ A) (G : A ⥤ B) (E : B ⥤ C) (H : C ⥤ CochainComplex D ℤ)
    [a.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [E.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms]
    (F : CochainComplex A' ℤ ⥤ HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (hF : F = (a ⋙ G ⋙ E ⋙ H).mapHomologicalComplex _) {K L : CochainComplex A' ℤ} (φ : K ⟶ L)
    (q : ℤ) (h : QuasiIso (((G ⋙ E ⋙ H ⋙ HomologicalComplex.eval D _ q).mapHomologicalComplex _).map
      ((a.mapHomologicalComplex _).map φ))) :
    QuasiIso (((HomologicalComplex₂.flipFunctor D _ _).map (F.map φ)).f q) := by
  subst hF
  exact h

end Rows

/-- In positive degrees the extended resolution vanishes. -/
theorem isZero_extendedResolution (q : ℤ) (hq : 0 < q) (M : PresheafOfModules.{u} R.obj) :
    IsZero (((inducedResolution α).chainComplexFunctor ⋙
      ComplexShape.embeddingDownNat.extendFunctor _ ⋙ T.sheafTensor.mapHomologicalComplex _ ⋙
        HomologicalComplex.eval (SheafOfModules.{u} S) _ q).obj M) :=
  T.sheafTensor.map_isZero (HomologicalComplex.isZero_extend_X _ _ q fun n (hn : -(n : ℤ) = q) => by
    omega)

/-- Each row of the bicomplex of the derived tensor product respects quasi-isomorphisms. -/
theorem quasiIso_tensorBicomplex_row {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (q : ℤ) :
    QuasiIso ((((inducedResolution α).chainComplexFunctor ⋙
      ComplexShape.embeddingDownNat.extendFunctor _ ⋙ T.sheafTensor.mapHomologicalComplex _ ⋙
        HomologicalComplex.eval (SheafOfModules.{u} S) _ q).mapHomologicalComplex _).map
          (((SheafOfModules.forget R).mapHomologicalComplex _).map φ)) :=
  quasiIso_map_extendedResolution (inducedResolution α)
    (PresheafOfModules.sheafification (𝟙 R.obj)) T.sheafTensor
    (fun ψ hψ => quasiIso_sheafification_tensor_map α (scalarBimodule α) ψ hψ)
    (fun ψ hψ => (quasiIso_map_iff_of_natIso (coverTensorIso α T) ψ).1
      (quasiIso_sheafification_tensor_map α (restrictAct α T) ψ hψ))
    (((SheafOfModules.forget R).mapHomologicalComplex _).map φ)
    (quasiIso_sheafification_forget_map φ) q

/-- `quasiIso_total_map` for sheaves of modules. -/
theorem quasiIso_total_map_sheafOfModules
    {K L : HomologicalComplex₂ (SheafOfModules.{u} S) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    (ψ : K ⟶ L) (hK : ∀ p q, 0 < q → IsZero ((K.X p).X q))
    (hL : ∀ p q, 0 < q → IsZero ((L.X p).X q))
    (hψ : ∀ q, QuasiIso (((HomologicalComplex₂.flipFunctor (SheafOfModules.{u} S) _ _).map ψ).f q)) :
    QuasiIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ)).map ψ) := by
  have := SheafOfModules.isGrothendieckAbelian S
  exact quasiIso_total_map ψ hK hL hψ

/-- `K ↦ T ⊗^L_{f⁻¹R} f⁻¹K` sends quasi-isomorphisms to quasi-isomorphisms, over a field. -/
theorem quasiIso_tensorComplex_map {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] : QuasiIso ((RelativeBimodule.tensorComplex α T).map φ) :=
  quasiIso_total_map_sheafOfModules ((RelativeBimodule.tensorBicomplex α T).map φ)
    (fun _ q hq => isZero_extendedResolution α T q hq _)
    (fun _ q hq => isZero_extendedResolution α T q hq _)
    (fun q => quasiIso_flipFunctor_map (SheafOfModules.forget R)
      (inducedResolution α).chainComplexFunctor (ComplexShape.embeddingDownNat.extendFunctor _)
      (T.sheafTensor.mapHomologicalComplex _) (RelativeBimodule.tensorBicomplex α T) rfl φ q
      (quasiIso_tensorBicomplex_row α T φ q))

end ClassicalLanglands.DerivedTensor
