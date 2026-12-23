/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks

/-!
# The complex of homomorphisms is local on the space

On an open `U` the complex of homomorphisms into a K-injective complex only depends on the
restriction of the source to `U`: a map of sources that is a quasi-isomorphism after passing to
the sections supported in `U` induces one.

## Main results

* `ClassicalLanglands.SheafHomComplex.quasiIso_supported_complexMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement
  SheafOfModules

namespace LanglandsStatement

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U : Opens T}
  {M N : SheafOfModules.{u} R}

/-- A map which is an isomorphism on the stalks in `U` is one on the sections supported in `U`. -/
theorem isIso_sectionsSupportedInMap_of_stalks (f : M ⟶ N)
    (h : ∀ x ∈ U, IsIso ((stalkAb R x).map f)) : IsIso (sectionsSupportedInMap f U) := by
  have hx' : ∀ x, IsIso ((stalkAb R x).map (sectionsSupportedInMap f U)) := fun x => by
    by_cases hx : x ∈ U
    · have := h x hx
      have := isIso_stalkAb_sectionsSupportedInι (R := R) M hx
      have := isIso_stalkAb_sectionsSupportedInι (R := R) N hx
      have e := congrArg (stalkAb R x).map (sectionsSupportedInMap_ι f U)
      rw [Functor.map_comp, Functor.map_comp] at e
      have : IsIso ((stalkAb R x).map (sectionsSupportedInMap f U) ≫
          (stalkAb R x).map (sectionsSupportedInι N U)) := e ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ ((stalkAb R x).map (sectionsSupportedInι N U))
    · exact (isZero_stalkAb_sectionsSupportedIn M hx).isIso
        (isZero_stalkAb_sectionsSupportedIn N hx) _
  exact isIso_of_stalkAb _ hx'

/-- Maps to a direct image from an open inside `U` only see the sections supported in `U`. -/
theorem bijective_sectionsSupportedInι_comp {V : Opens T} (hV : V ≤ U)
    (A B : SheafOfModules.{u} R) :
    Function.Bijective fun g : A ⟶ (openDirectImage V).obj B => sectionsSupportedInι A U ≫ g := by
  let e : ∀ A', ((sectionsSupportedInFunctor V).obj A' ⟶ B) ≃ (A' ⟶ (openDirectImage V).obj B) :=
    fun A' => (openDirectImageAdj V).homEquiv A' B
  have : IsIso ((sectionsSupportedInFunctor V).map (sectionsSupportedInι A U)) :=
    isIso_sectionsSupportedInMap_of_stalks _ fun x hx =>
      isIso_stalkAb_sectionsSupportedInι A (hV hx)
  have key : ∀ g : A ⟶ (openDirectImage V).obj B,
      sectionsSupportedInι A U ≫ g =
        e _ ((sectionsSupportedInFunctor V).map (sectionsSupportedInι A U) ≫ (e A).symm g) :=
    fun g => by
      rw [← (openDirectImageAdj V).homEquiv_naturality_left_symm]
      exact ((e _).apply_symm_apply _).symm
  have hb : Function.Bijective fun g : (sectionsSupportedInFunctor V).obj A ⟶ B =>
      (sectionsSupportedInFunctor V).map (sectionsSupportedInι A U) ≫ g :=
    ⟨fun g g' hg => (cancel_epi ((sectionsSupportedInFunctor V).map
      (sectionsSupportedInι A U))).1 hg,
      fun g => ⟨inv ((sectionsSupportedInFunctor V).map (sectionsSupportedInι A U)) ≫ g,
        IsIso.hom_inv_id_assoc _ g⟩⟩
  rw [funext key]
  exact (e _).bijective.comp (hb.comp (e A).symm.bijective)

/-- Maps of complexes which are natural in each degree are natural. -/
private theorem map_comp_of_app {C : Type*} [Category* C] [HasZeroMorphisms C]
    {s : ComplexShape ℤ} {F : C ⥤ C} [F.PreservesZeroMorphisms] (τ : F ⟶ 𝟭 C)
    {K L : HomologicalComplex C s} {k : (F.mapHomologicalComplex s).obj K ⟶ K}
    {l : (F.mapHomologicalComplex s).obj L ⟶ L} (hk : ∀ n, k.f n = τ.app (K.X n))
    (hl : ∀ n, l.f n = τ.app (L.X n)) (f : K ⟶ L) :
    (F.mapHomologicalComplex s).map f ≫ l = k ≫ f := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, hk, hl]
  exact τ.naturality (f.f n)

theorem complexSupportedι_naturality {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L) :
    ((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
      complexSupportedι U L = complexSupportedι U K ≫ f :=
  map_comp_of_app (supportedι U) (fun _ => rfl) (fun _ => rfl) f

end LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) {U : Opens T}

/-- On `U` the homomorphisms out of a complex only see its sections supported in `U`. -/
theorem isIso_supported_complexMap_ι (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    IsIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (complexMap hcomm I (complexSupportedι U K))) := by
  have : ∀ n, IsIso ((((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (complexMap hcomm I (complexSupportedι U K))).f n) := fun n => by
    refine isIso_sectionsSupportedInMap_of_stalks _ fun x hx =>
      isIso_stalkAb_map_of_bijective U _ (fun V hV => ?_) hx
    have hb := fun p q => bijective_sectionsSupportedInι_comp (R := R) hV (K.X p)
      (((SheafOfModules.restrictScalars φ).obj (I.X q)))
    have hval : ∀ (z : Sections I K n φ V) (p q : ℤ) (hpq : p + n = q),
        ((HomComplex.Cochain.ofHom (complexSupportedι U K)).comp z (zero_add n)).v p q hpq =
          sectionsSupportedInι (K.X p) U ≫ z.v p q hpq := fun z p q hpq =>
      (HomComplex.Cochain.zero_cochain_comp_v _ z p q hpq).trans
        (congrArg (· ≫ z.v p q hpq) (HomComplex.Cochain.ofHom_v _ p))
    constructor
    · intro z z' h
      refine HomComplex.Cochain.ext _ _ fun p q hpq => (hb p q).1 ?_
      exact (hval z p q hpq).symm.trans ((congrArg
        (fun w : Sections I _ n φ V => HomComplex.Cochain.v w p q hpq) h).trans (hval z' p q hpq))
    · intro y
      let y' : Sections I (((sectionsSupportedInFunctor U).mapHomologicalComplex _).obj K) n φ V :=
        y
      let z : Sections I K n φ V :=
        HomComplex.Cochain.mk fun p q hpq => ((hb p q).2 (y'.v p q hpq)).choose
      refine ⟨z, HomComplex.Cochain.ext _ _ fun p q hpq => (hval z p q hpq).trans ?_⟩
      exact (congrArg (sectionsSupportedInι (K.X p) U ≫ ·)
        (HomComplex.Cochain.mk_v _ p q hpq)).trans ((hb p q).2 (y'.v p q hpq)).choose_spec
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The complex of homomorphisms reverses compositions. -/
theorem complexMap_comp {K L M : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L)
    (g : L ⟶ M) : complexMap hcomm I (f ≫ g) = complexMap hcomm I g ≫ complexMap hcomm I f :=
  (functor hcomm I).map_comp (X := op M) (Y := op L) (Z := op K) g.op f.op

/-- The complex of homomorphisms reverses commutative squares. -/
theorem complexMap_square {A B A' B' : CochainComplex (SheafOfModules.{u} R) ℤ} (a : A ⟶ A')
    (b : A ⟶ B) (c : A' ⟶ B') (d : B ⟶ B') (e : a ≫ c = b ≫ d) :
    complexMap hcomm I d ≫ complexMap hcomm I b = complexMap hcomm I c ≫ complexMap hcomm I a := by
  rw [← complexMap_comp, ← complexMap_comp, e]

/-- Passing to supported sections keeps quasi-isomorphisms. -/
theorem quasiIso_supported_map {A B : CochainComplex (SheafOfModules.{u} S) ℤ} (g : A ⟶ B)
    (hg : QuasiIso g) : QuasiIso (((sectionsSupportedInFunctor (R := S) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) :=
  HomologicalComplex.quasiIso_map_of_preservesHomology (c := ComplexShape.up ℤ) g
    (sectionsSupportedInFunctor U)

/-- A side of a commutative square whose other sides are quasi-isomorphisms is one. -/
theorem quasiIso_of_square {C : Type*} [Category C] [Abelian C] {A B A' B' : CochainComplex C ℤ}
    (a : A ⟶ B) (b : B ⟶ B') (c : A ⟶ A') (d : A' ⟶ B') (e : a ≫ b = c ≫ d)
    (hb : IsIso b) (hc : IsIso c) (hd : QuasiIso d) : QuasiIso a := by
  have : QuasiIso (a ≫ b) := e ▸ inferInstance
  exact quasiIso_of_comp_right a b

/-- The same for the image of a square. -/
private theorem quasiIso_map_of_square {D C : Type*} [Category* D] [Category* C]
    [HasZeroMorphisms C] {s : ComplexShape ℤ} (Γ : D ⥤ HomologicalComplex C s) {A B A' B' : D}
    [∀ i, (Γ.obj A).HasHomology i] [∀ i, (Γ.obj B).HasHomology i] [∀ i, (Γ.obj A').HasHomology i]
    [∀ i, (Γ.obj B').HasHomology i] {a : A ⟶ B} {b : B ⟶ B'} {c : A ⟶ A'} {d : A' ⟶ B'}
    (e : a ≫ b = c ≫ d) (hb : IsIso (Γ.map b)) (hc : IsIso (Γ.map c)) (hd : QuasiIso (Γ.map d)) :
    QuasiIso (Γ.map a) := by
  have : QuasiIso (Γ.map a ≫ Γ.map b) := by
    rw [← Γ.map_comp, e, Γ.map_comp]
    infer_instance
  exact quasiIso_of_comp_right (Γ.map a) (Γ.map b)

/-- **Homomorphisms into a K-injective complex are local**: a map which is a quasi-isomorphism on
the sections supported in `U` induces one. -/
theorem quasiIso_supported_complexMap
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L)
    [QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map f)] :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (complexMap hcomm I f)) := by
  exact quasiIso_map_of_square _ (complexMap_square hcomm I _ _ (complexSupportedι U L) f
      (complexSupportedι_naturality f)) (isIso_supported_complexMap_ι hcomm I K)
    (isIso_supported_complexMap_ι hcomm I L)
    (quasiIso_supported_map _ (quasiIso_complexMap I hcomm _))

end ClassicalLanglands.SheafHomComplex

end
