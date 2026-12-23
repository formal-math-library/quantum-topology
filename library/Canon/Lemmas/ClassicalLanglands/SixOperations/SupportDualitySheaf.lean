import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedSupport

/-!
# The dual of a complex vanishes where the complex does

Homomorphisms on an open `V` out of a complex of sheaves only see the sections supported in `V`,
and these form an acyclic complex when the complex vanishes on an open containing `V`. So the
complex of sheaves of homomorphisms into a K-injective complex, and with it the duality of
D-modules, keeps the complexes with support outside a given open.

## Main results

* `CategoryTheory.Adjunction.eq_δ_of_cocycle`: cocycles into the right adjoint of a K-injective
  complex from a complex the left adjoint makes acyclic.
* `ClassicalLanglands.SheafHomComplex.isZero_restrict_complex`
* `ClassicalLanglands.supportOutside_duality`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

include adj in
/-- A cocycle into the image of a K-injective complex under a right adjoint is a coboundary when
the left adjoint makes its source acyclic. -/
theorem eq_δ_of_cocycle {K : CochainComplex C ℤ} {J : CochainComplex D ℤ} [J.IsKInjective]
    (hK : ((F.mapHomologicalComplex _).obj K).Acyclic) {m n : ℤ} (hmn : m + 1 = n)
    (z : HomComplex.Cochain K ((G.mapHomologicalComplex _).obj J) n)
    (hz : HomComplex.δ n (n + 1) z = 0) :
    ∃ a : HomComplex.Cochain K ((G.mapHomologicalComplex _).obj J) m,
      HomComplex.δ m n a = z := by
  let e : ∀ i : ℤ, HomComplex.Cochain K ((G.mapHomologicalComplex _).obj J) i →
      HomComplex.Cochain ((F.mapHomologicalComplex _).obj K) J i := fun i a =>
    .mk fun p q hpq => (adj.homAddEquiv _ _).symm (a.v p q hpq)
  have he : ∀ (i j : ℤ), i + 1 = j → ∀ a, HomComplex.δ i j (e i a) = e j (HomComplex.δ i j a) := by
    intro i j hij a
    ext p q hpq
    show (HomComplex.δ i j (e i a)).v p q hpq =
      (adj.homAddEquiv (K.X p) (J.X q)).symm ((HomComplex.δ i j a).v p q hpq)
    rw [HomComplex.δ_v i j hij _ p q hpq (q - 1) (p + 1) rfl rfl,
      HomComplex.δ_v i j hij _ p q hpq (q - 1) (p + 1) rfl rfl, Units.smul_def, Units.smul_def]
    refine Eq.trans ?_ ((map_add (adj.homAddEquiv (K.X p) (J.X q)).symm _ _).trans
      (congrArg (_ + ·) (map_zsmul (adj.homAddEquiv (K.X p) (J.X q)).symm _ _))).symm
    exact congrArg₂ (· + ·) (adj.homEquiv_naturality_right_symm _ _).symm
      (congrArg _ (adj.homEquiv_naturality_left_symm _ _).symm)
  obtain ⟨a', ha'⟩ := IsKInjective.eq_δ_of_cocycle (HomComplex.Cocycle.mk (e n z) (n + 1) rfl
    ((he n (n + 1) rfl z).trans
      (by rw [hz]; ext p q hpq; exact map_zero (adj.homAddEquiv _ _).symm))) hK m hmn
  let a : HomComplex.Cochain K ((G.mapHomologicalComplex _).obj J) m :=
    .mk fun p q hpq => adj.homAddEquiv _ _ (a'.v p q hpq)
  refine ⟨a, ?_⟩
  have h : e n (HomComplex.δ m n a) = e n z := by
    rw [← he m n hmn, show e m a = a' by ext p q hpq; exact AddEquiv.symm_apply_apply _ _]
    exact ha'
  ext p q hpq
  exact (adj.homAddEquiv _ _).symm.injective (congrArg (fun b => b.v p q hpq) h)

include adj in
/-- `eq_δ_of_cocycle` for a complex `L` which is the image under the right adjoint. -/
private theorem eq_δ_of_cocycle_of_eq {K L : CochainComplex C ℤ} {J : CochainComplex D ℤ}
    [J.IsKInjective] {m n : ℤ} (hmn : m + 1 = n)
    (z : HomComplex.Cochain K L n) (hz : HomComplex.δ n (n + 1) z = 0)
    (hK : ((F.mapHomologicalComplex _).obj K).Acyclic)
    (hL : L = (G.mapHomologicalComplex _).obj J) :
    ∃ a : HomComplex.Cochain K L m, HomComplex.δ m n a = z := by
  subst hL
  exact adj.eq_δ_of_cocycle hK hmn z hz

end CategoryTheory.Adjunction

namespace CategoryTheory.ShortComplex

/-- A short complex of functors is exact when it is exact at every object. -/
theorem exact_of_forall_exact_evaluation {T : Type u} [Category.{v} T] {V : Type u'}
    [Category.{v'} V] [Abelian V] (S : ShortComplex (T ⥤ V))
    (h : ∀ j, (S.map ((evaluation T V).obj j)).Exact) : S.Exact :=
  (exact_iff_isZero_homology _).2 (Functor.isZero _ fun j =>
    ((exact_iff_isZero_homology _).1 (h j)).of_iso
      (S.mapHomologyIso ((evaluation T V).obj j)).symm)

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

/-- Two exact functors: where one kills no more objects than the other, it makes no more complexes
acyclic. -/
private theorem acyclic_of_forall_isZero {C : Type*} [Category* C] {pC : Preadditive C}
    {D : Type*} [Category* D] {pD : Preadditive D} {E : Type*} [Category* E] {pE : Preadditive E}
    {aC : Abelian C} {aD : Abelian D} {aE : Abelian E} (F : C ⥤ D) (G : C ⥤ E) [F.Additive]
    [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    (h : ∀ M, IsZero (F.obj M) → IsZero (G.obj M)) {K : CochainComplex C ℤ}
    (hK : ((F.mapHomologicalComplex _).obj K).Acyclic) (hC : aC.toPreadditive = pC)
    (hD : aD.toPreadditive = pD) (hE : aE.toPreadditive = pE) :
    ((G.mapHomologicalComplex _).obj K).Acyclic := by
  subst hC hD hE
  exact fun i => (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    ((h _ (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hK i)).of_iso
      ((K.sc i).mapHomologyIso F).symm)).of_iso ((K.sc i).mapHomologyIso G))

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- An exact functor kills a complex in the derived category when it makes the complex acyclic. -/
private theorem isZero_mapDerivedCategory_Q_iff [HasDerivedCategory.{w} C]
    [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : CochainComplex C ℤ) :
    IsZero (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ↔
      ((F.mapHomologicalComplex _).obj K).Acyclic := by
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((DerivedCategory.homologyFunctor _ n).map_isZero
      (h.of_iso (F.mapDerivedCategoryFactors.app K).symm)).of_iso
      ((DerivedCategory.homologyFunctorFactors _ n).app _).symm
  · refine IsZero.of_iso ?_ (F.mapDerivedCategoryFactors.app K)
    have hn (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj
        ((F.mapHomologicalComplex _).obj K))) :=
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h n)).of_iso
        ((DerivedCategory.homologyFunctorFactors _ n).app _)
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have : IsIso (0 : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) ⟶
        DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K)) :=
      (DerivedCategory.isIso_iff _ _).2 fun n => ⟨0, (hn n).eq_of_src _ _, (hn n).eq_of_src _ _⟩
    exact (cancel_epi (0 : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K))).1 (by simp)

end CategoryTheory.Functor

namespace ClassicalLanglands

open LanglandsStatement

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The sections supported in an open inside `W` of a module which vanishes on `W` are zero. -/
theorem isZero_sectionsSupportedIn_of_isZero_restrictModules {W V : Opens T} (hV : V ≤ W)
    {M : SheafOfModules.{u} R} (hM : IsZero ((restrictModules W R).obj M)) :
    IsZero (sectionsSupportedIn M V) := by
  have hsub : ∀ A : Opens T, A ≤ W → ∀ s : M.val.obj (op A), s = 0 := by
    intro A hA
    obtain ⟨A', rfl⟩ : ∃ A', A = (openImage W).obj A' :=
      ⟨(Opens.map W.inclusion').obj A, ((TopologicalSpace.Opens.functor_map_eq_inf W A).trans
        (inf_eq_left.2 hA)).symm⟩
    exact fun s => congrArg (fun φ : (restrictModules W R).obj M ⟶ (restrictModules W R).obj M =>
      (φ.val.app (op A')).hom s) ((IsZero.iff_id_eq_zero _).1 hM)
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun A =>
    ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)))
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx => ?_
  by_cases hxV : x ∈ V
  · exact ⟨A.unop ⊓ V, inf_le_left, ⟨hx, hxV⟩,
      (hsub _ (inf_le_right.trans hV) _).trans (hsub _ (inf_le_right.trans hV) _).symm⟩
  · obtain ⟨B, hB, hxB, hsB⟩ := s.2 x hx hxV
    exact ⟨B, hB, hxB, hsB.trans (map_zero _).symm⟩

namespace SheafHomComplex

variable {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- **Homomorphisms into a K-injective complex vanish where the source does.** -/
theorem isZero_restrict_complex
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (W : Opens T) {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (hK : (((restrictModules W R).mapHomologicalComplex _).obj K).Acyclic) :
    (((restrictModules W S).mapHomologicalComplex _).obj (complex hcomm I K)).Acyclic := by
  intro n
  have hF : ∀ V ≤ W, (((sectionsSupportedInFunctor V).mapHomologicalComplex _).obj K).Acyclic :=
    fun V hV => Functor.acyclic_of_forall_isZero (restrictModules W R) _
      (fun _ h => isZero_sectionsSupportedIn_of_isZero_restrictModules hV h) hK rfl rfl rfl
  let S' := restrictSheafRing W S
  let L := ((restrictModules W S).mapHomologicalComplex _).obj (complex hcomm I K)
  let G := SheafOfModules.forget S' ⋙ PresheafOfModules.restrictScalars (𝟙 S'.obj)
  have hG : ((L.sc' (n - 1) n (n + 1)).map G).Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (PresheafOfModules.toPresheaf.{u} S'.obj)]
    refine ShortComplex.exact_of_forall_exact_evaluation _ fun V => ?_
    rw [ShortComplex.ab_exact_iff]
    intro z hz
    exact (openDirectImageAdj ((openImage W).op.obj V).unop).eq_δ_of_cocycle_of_eq
      (sub_add_cancel n 1) (z : Sections I K n φ ((openImage W).op.obj V).unop) hz
      (hF _ (Set.image_subset_iff.2 fun x _ => x.2)) rfl
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  let F := PresheafOfModules.sheafification.{u} (𝟙 S'.obj)
  have : F.Additive :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S'.obj)).left_adjoint_additive
  have : PreservesFiniteLimits F := inferInstance
  have hc : IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S'.obj)).counit :=
    inferInstance
  let e : G ⋙ F ≅ 𝟭 _ :=
    @asIso _ _ _ _ (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S'.obj)).counit hc
  exact (ShortComplex.exact_iff_of_iso ((L.sc' (n - 1) n (n + 1)).mapNatIso e)).1 (hG.map F)

end SheafHomComplex

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (W : X.left.Opens)
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X)))]

/-- **Duality keeps the complexes vanishing on an open.** -/
theorem supportOutside_duality
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : supportOutside W (differentialOperatorSheaf X) A) :
    supportOutside W (differentialOperatorSheaf X) ((duality X).obj (op A)) := by
  let r := restrictModules W (differentialOperatorSheaf X)
  let K := (DerivedCategory.Q.objPreimage A)
  have hK := (Functor.isZero_mapDerivedCategory_Q_iff _ K).1
    (hA.of_iso (r.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso A)))
  have := isKInjective_firstFactor X (dualityResolution X)
  have h := (r.isZero_mapDerivedCategory_Q_iff
    ((dualComplexFunctor X (dualityResolution X)).obj (op K))).2
      (SheafHomComplex.isZero_restrict_complex _ (dualityResolution X) W hK)
  exact h.of_iso (r.mapDerivedCategory.mapIso
    ((duality X).mapIso (DerivedCategory.Q.objObjPreimageIso A).op ≪≫
      (dualityQIso X).app (op K)))

end ClassicalLanglands

end
