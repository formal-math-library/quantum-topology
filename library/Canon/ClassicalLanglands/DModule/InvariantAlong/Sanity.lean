import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TwoPoints
import Canon.Lemmas.SatakeTheory.ModuleNotions.AdditiveGroup
import Canon.Lemmas.SatakeTheory.ModuleNotions.DeltaLine
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialLine
import Canon.Lemmas.SatakeTheory.ModuleNotions.FunctionsPullback
import Canon.Lemmas.SatakeTheory.ModuleNotions.JetEquivariance
import Canon.Lemmas.SatakeTheory.ModuleNotions.UniversalComposition
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInvariant

/-!
# Tests of inverse images and of invariance along two maps

Between smooth schemes in characteristic zero the universal maps out of a quasi-coherent `M` are
those that make `f^* M → N` an isomorphism. So `O` is the inverse image of `O`, the zero map of `O`
is not universal, and inverse images compose. A module supported at one of two points is not
invariant along the identity and the constant map to the other point.

For a connected linear algebraic group the modules invariant along an action and the projection are
the equivariant ones, whose structure is unique. On the line with its translations the module of
`exp x` is not equivariant, nor is every module at the origin. The two maps of the Satake category
are the action of the group of jets and the projection, so its sheaves are the equivariant ones; the
intersection cohomology modules of the affine Grassmannian are among them.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry TopologicalSpace

namespace ClassicalLanglands.InvariantAlongTests

universe u

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
theorem isHorizontal_app_one {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : DModuleMap (𝟙 X) (structureModule X) N) :
    IsHorizontalSection N (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
  have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
      (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 := by
    intro W hW w hw
    rw [Fin.sum_univ_zero]
    show w.1 ⟨W, le_rfl⟩ (restrictSections X hW (1 : Γ(X.left, ⊤))) = (0 : Γ(X.left, W))
    rw [map_one]
    have h := hw ⟨W, le_rfl⟩ 1 1
    simpa using h
  intro U θ
  exact ((φ.app_derivative ⊤ _ _ _ h1) U le_top θ.1 θ.2).trans (Fin.sum_univ_zero _)

/-- The identity of `O` exhibits it as its inverse image along the identity. -/
theorem isUniversal_id_structureModule :
    (DModuleMap.id (structureModule X)).IsUniversal := by
  intro N φ
  have hn := isHorizontal_app_one X φ
  have hval : ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
      φ.app U a = mulOn X U a • restrictModule X N (le_top : U ≤ ⊤)
        (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
    intro U a
    have h1 : functionSMul (structureModule X) a
        (restrictDSection (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X.left, ⊤))) = a := by
      show restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
      rw [map_one, mul_one, restrictSections_self]
    refine (congrArg (φ.app U) h1).symm.trans ((φ.app_smul U a _).trans ?_)
    exact congrArg (functionSMul N a) (φ.app_restrict le_top (1 : Γ(X.left, ⊤)))
  refine ⟨horizontalHom hn, fun U a => (hval U a).symm, fun g hg => ?_⟩
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  exact ModuleCat.hom_ext (LinearMap.ext fun (a : Γ(X.left, U.unop)) =>
    (hg U.unop a).trans (hval U.unop a))

/-- `O` is invariant along the identity. -/
theorem isInvariantAlong_structureModule :
    IsInvariantAlong (𝟙 X) (𝟙 X) (structureModule X) :=
  ⟨_, DModuleMap.id _, DModuleMap.id _, isUniversal_id_structureModule X,
    isUniversal_id_structureModule X⟩

omit [CharZero k] [Smooth X.hom] in
/-- Invariance is symmetric in the two maps. -/
theorem isInvariantAlong_comm {Z : Over (Spec (CommRingCat.of k))} (a p : Z ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsInvariantAlong a p M ↔ IsInvariantAlong p a M :=
  ⟨fun ⟨N, φ, ψ, h, h'⟩ => ⟨N, ψ, φ, h', h⟩, fun ⟨N, φ, ψ, h, h'⟩ => ⟨N, ψ, φ, h', h⟩⟩

omit [CharZero k] [Smooth X.hom] in
/-- Two inverse images along one map are isomorphic. -/
theorem nonempty_iso_of_isUniversal {Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} {φ : DModuleMap f M N}
    {φ' : DModuleMap f M N'} (h : φ.IsUniversal) (h' : φ'.IsUniversal) : Nonempty (N ≅ N') := by
  obtain ⟨g, hg, -⟩ := h N' φ'
  obtain ⟨g', hg', -⟩ := h' N φ
  refine ⟨⟨g, g', ?_, ?_⟩⟩
  · exact (h N φ).unique (fun U m => (congrArg (g'.val.app _).hom (hg U m)).trans (hg' U m))
      fun _ _ => rfl
  · exact (h' N' φ').unique (fun U m => (congrArg (g.val.app _).hom (hg' U m)).trans (hg U m))
      fun _ _ => rfl

omit [CharZero k] [Smooth X.hom] in
theorem isVectorField_algebraMap {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U}) (c : k) :
    v.1 V (algebraMap k Γ(X.left, V.1) c) = 0 := by
  have h := hv V 1 1
  simp only [mul_one, one_mul] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]

omit [CharZero k] [Smooth X.hom] in
theorem app_algebraMap {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X) (U : X.left.Opens)
    (c : k) : (f.left.app U).hom (algebraMap k Γ(X.left, U) c) = algebraMap k _ c := by
  have h : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U le_top) ≫ f.left.app U =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ (f.left ⁻¹ᵁ U) le_top := by
    rw [Scheme.Hom.app_eq_appLE]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Scheme.Hom.appLE_comp_appLE f.left X.hom ⊤ U (f.left ⁻¹ᵁ U) le_top le_rfl).trans ?_))
    congr 1
    exact Over.w f
  exact congrArg (fun φ => φ.hom c) h

/-- The pullback of functions as a map of D-modules from `O_X` to `O_Y`, where all functions on
`X` are constants. -/
def constantsMap {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    (hX : ∀ U : X.left.Opens, Function.Surjective (algebraMap k Γ(X.left, U))) :
    DModuleMap f (structureModule X) (structureModule Y) where
  app U := (f.left.app U).hom.toAddMonoidHom
  app_restrict {U U'} h (a : Γ(X.left, U)) := by
    obtain ⟨c, rfl⟩ := hX U a
    change (f.left.app U').hom (restrictSections X h (algebraMap k _ c)) =
      restrictSections Y _ ((f.left.app U).hom (algebraMap k _ c))
    rw [AlgHom.commutes, app_algebraMap, app_algebraMap, AlgHom.commutes]
  app_smul U a (m : Γ(X.left, U)) := by
    change (f.left.app U).hom (restrictSections X le_rfl a * m) =
      restrictSections Y le_rfl ((f.left.app U).hom a) * (f.left.app U).hom m
    rw [restrictSections_self, restrictSections_self, map_mul]
  app_derivative U (m : Γ(X.left, U)) r a n _ := fun U' h v hv => by
    obtain ⟨c, rfl⟩ := hX U m
    change v.1 ⟨U', le_rfl⟩ (restrictSections Y h ((f.left.app U).hom (algebraMap k _ c))) = _
    rw [app_algebraMap, AlgHom.commutes, isVectorField_algebraMap Y hv]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    obtain ⟨d, hd⟩ := hX U (a i)
    change functionSMul (structureModule Y)
      (v.1 ⟨U', le_rfl⟩ (restrictSections Y h ((f.left.app U).hom (a i)))) _ = 0
    rw [← hd, app_algebraMap, AlgHom.commutes, isVectorField_algebraMap Y hv]
    change restrictSections Y le_rfl (0 : Γ(Y.left, U')) * _ = 0
    exact (congrArg (fun t : Γ(Y.left, U') => t * _) (map_zero _)).trans (zero_mul _)

omit [Smooth X.hom] in
/-- Where all functions are constants, `O` is invariant along any map from a smooth scheme and
itself. -/
theorem isInvariantAlong_of_constants {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    (f : Y ⟶ X) (hX : ∀ U : X.left.Opens, Function.Surjective (algebraMap k Γ(X.left, U))) :
    IsInvariantAlong f f (structureModule X) := by
  suffices h : (constantsMap X f hX).IsUniversal from
    ⟨_, constantsMap X f hX, constantsMap X f hX, h, h⟩
  intro N φ
  have hn : IsHorizontalSection N (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
    have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
        (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 := by
      intro W hW w hw
      rw [Fin.sum_univ_zero]
      show w.1 ⟨W, le_rfl⟩ (restrictSections X hW (1 : Γ(X.left, ⊤))) = (0 : Γ(X.left, W))
      rw [map_one, ← map_one (algebraMap k Γ(X.left, W))]
      exact isVectorField_algebraMap X hw _ 1
    intro U θ
    exact ((φ.app_derivative ⊤ _ _ _ h1) U le_top θ.1 θ.2).trans (Fin.sum_univ_zero _)
  have hval : ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
      φ.app U a = mulOn Y (f.left ⁻¹ᵁ U) ((f.left.app U).hom a) •
        restrictModule Y N (le_top : f.left ⁻¹ᵁ U ≤ ⊤) (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
    intro U a
    have h1 : functionSMul (structureModule X) a
        (restrictDSection (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X.left, ⊤))) = a := by
      show restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
      rw [map_one, mul_one, restrictSections_self]
    refine (congrArg (φ.app U) h1).symm.trans ((φ.app_smul U a _).trans ?_)
    exact congrArg (functionSMul N _) (φ.app_restrict le_top (1 : Γ(X.left, ⊤)))
  refine ⟨horizontalHom hn, fun U a => (hval U a).symm, fun g hg => ?_⟩
  have h1 : (g.val.app (op ⊤)).hom (1 : Γ(Y.left, ⊤)) = φ.app ⊤ (1 : Γ(X.left, ⊤)) := by
    have h := hg ⊤ (1 : Γ(X.left, ⊤))
    rw [show (constantsMap X f hX).app ⊤ (1 : Γ(X.left, ⊤)) = (1 : Γ(Y.left, f.left ⁻¹ᵁ ⊤)) from
      map_one (f.left.app ⊤).hom] at h
    exact h
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (b : Γ(Y.left, U.unop)) => ?_)
  have hb : b = mulOn Y U.unop b • restrictModule Y (structureModule Y) (le_top : U.unop ≤ ⊤)
      (1 : Γ(Y.left, ⊤)) := by
    show b = restrictSections Y le_rfl b * restrictSections Y le_top (1 : Γ(Y.left, ⊤))
    rw [map_one, mul_one, restrictSections_self]
  refine (congrArg (g.val.app U).hom hb).trans (((g.val.app U).hom.map_smul _ _).trans ?_)
  refine congrArg (fun t : sectionsModule Y N U.unop => mulOn Y U.unop b • t) ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE (le_top : U.unop ≤ ⊤)).op
    (1 : Γ(Y.left, ⊤))).trans ?_
  exact congrArg (restrictModule Y N le_top) h1

section InverseImages

variable {X} {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom] {f : Y ⟶ X}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **The inverse image is `f^* M` with the induced action**: between smooth schemes in
characteristic zero a map out of a quasi-coherent `M` is universal exactly when the map
`O_Y ⊗ f⁻¹M → N` that it gives is an isomorphism. -/
theorem isUniversal_iff_isIso_pullbackHom (hM : isQuasicoherentDModule X M)
    (φ : DModuleMap f M N) : φ.IsUniversal ↔ IsIso φ.pullbackHom := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  refine ⟨fun h => h.isIso_pullbackHom, fun h => ?_⟩
  have ht := isUniversal_transferUnit f hM
  obtain ⟨g, hg, -⟩ := ht N φ
  have e : φ = DModuleMap.postHom (transferUnit f M) g :=
    DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m => (hg U m).symm)
  have e' : φ.pullbackHom = (transferUnit f M).pullbackHom ≫ (forgetAction Y).map g := by
    rw [e]
    exact (Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv_naturality_right_symm
      (transferUnit f M).toDirectImage ((forgetAction Y).map g)
  have := ht.isIso_pullbackHom
  have : IsIso ((forgetAction Y).map g) := by
    rw [e'] at h
    exact IsIso.of_isIso_comp_left (transferUnit f M).pullbackHom _
  have : IsIso g := by
    have : IsIso ((SheafOfModules.toSheaf (differentialOperatorSheaf Y)).map g) :=
      inferInstanceAs (IsIso
        ((Scheme.Modules.toAbSheaf (X := Y.left)).map ((forgetAction Y).map g)))
    exact isIso_of_reflects_iso g (SheafOfModules.toSheaf (differentialOperatorSheaf Y))
  rw [e]
  exact ht.postHom_iso (asIso g)

/-- **`f^* O_X = O_Y`**: pulling functions back exhibits `O_Y` as the inverse image of `O_X`. -/
theorem exists_isUniversal_functions (f : Y ⟶ X) :
    ∃ φ : DModuleMap f (structureModule X) (structureModule Y), φ.IsUniversal ∧
      ∀ (U : X.left.Opens) (a : Γ(X.left, U)), φ.app U a = (f.left.app U).hom a :=
  ⟨SatakeTheory.functionsMap f, SatakeTheory.isUniversal_functionsMap f, fun _ _ => rfl⟩

/-- A map `O_X → O_Y` of D-modules over `f` is universal only if its value at `1` is invertible, so
the zero map to a non-empty `Y` is not universal. -/
theorem isUniversal_iff_isUnit (φ : DModuleMap f (structureModule X) (structureModule Y)) :
    φ.IsUniversal ↔ IsUnit (show Γ(Y.left, ⊤) from φ.app ⊤ (1 : Γ(X.left, ⊤))) :=
  SatakeTheory.isUniversal_iff_isUnit_app_one φ rfl

/-- **Inverse images compose**: `g^*(f^*M) = (g ≫ f)^*M`. -/
theorem isUniversal_comp (hM : isQuasicoherentDModule X M) {g : Z ⟶ Y}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModuleMap f M N}
    {ψ : DModuleMap g N L} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    (φ.comp ψ).IsUniversal :=
  SatakeTheory.isUniversal_comp hM hφ hψ

end InverseImages

/-- The line at one of two points is not invariant along the constant map to the other point and
the identity. -/
theorem not_isInvariantAlong_skyscraper : ∀ (k : Type) [Field k],
    ¬ IsInvariantAlong (TwoPoints.toFirst k) (𝟙 (TwoPoints.space k)) (TwoPoints.skyscraper k) := by
  intro k _ ⟨N, φ, ψ, hφ, hψ⟩
  have hzero : 𝟙 N = 0 := (hφ N φ).unique (fun _ _ => rfl)
    fun U m => (TwoPoints.app_toFirst_eq_zero φ U m).symm
  obtain ⟨g, hg, -⟩ := hψ _ (DModuleMap.id (TwoPoints.skyscraper k))
  obtain ⟨m, hm⟩ := TwoPoints.exists_ne_zero (k := k)
  refine hm ((hg _ m).symm.trans ((congrArg (g.val.app _).hom ?_).trans (map_zero _)))
  exact congrArg (fun h : N ⟶ N => (h.val.app _).hom (ψ.app _ m)) hzero

section GroupActions

open MonoidalCategory CartesianMonoidalCategory MonObj SatakeTheory

variable {X} {K : Over (Spec (CommRingCat.of k))} [GrpObj K] [ModObj K X]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf (K ⊗ X))}

/-- Maps from `M` to one module on `K × X`, over the action of a group `K` on `X` and over the
projection, make `M` a `K`-equivariant module if both are inverse images, so that `act^* M` and
`pr^* M` are identified, if this is the identity of `M` at the unit of `K`, and if it satisfies the
cocycle condition: over `(g, h, x)` the identifications at `(h, x)`, `(gh, x)` and `(g, hx)`
agree. -/
def IsEquivariantStructure (a : DModuleMap γ[K, X] M N) (p : DModuleMap (snd K X) M N) : Prop :=
  a.IsUniversal ∧ p.IsUniversal ∧
    (∃ e : DModuleMap ((λ_ X).inv ≫ η[K] ▷ X) N M,
      (⟨_, a.comp e⟩ : Σ f : X ⟶ X, DModuleMap f M M) = ⟨𝟙 X, .id M⟩ ∧
        (⟨_, p.comp e⟩ : Σ f : X ⟶ X, DModuleMap f M M) = ⟨𝟙 X, .id M⟩) ∧
    ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf (K ⊗ K ⊗ X)))
      (r : DModuleMap (snd K (K ⊗ X)) N L) (m : DModuleMap ((α_ K K X).inv ≫ μ[K] ▷ X) N L)
      (q : DModuleMap (K ◁ γ[K, X]) N L), (r.IsUniversal ∧ m.IsUniversal ∧ q.IsUniversal) ∧
        (⟨_, p.comp m⟩ : Σ f : K ⊗ K ⊗ X ⟶ X, DModuleMap f M L) = ⟨_, p.comp r⟩ ∧
          (⟨_, p.comp q⟩ : Σ f : K ⊗ K ⊗ X ⟶ X, DModuleMap f M L) = ⟨_, a.comp r⟩ ∧
            (⟨_, a.comp m⟩ : Σ f : K ⊗ K ⊗ X ⟶ X, DModuleMap f M L) = ⟨_, a.comp q⟩

omit [CharZero k] [Smooth X.hom] in
theorem sigma_eq_iff {Y : Over (Spec (CommRingCat.of k))}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (s t : (⟨X, M⟩ : SchemeModule k) ⟶ ⟨Y, L⟩) :
    (⟨s.base, s.map⟩ : Σ f : Y ⟶ X, DModuleMap f M L) = ⟨t.base, t.map⟩ ↔ s = t :=
  ⟨congrArg fun x : Σ f : Y ⟶ X, DModuleMap f M L =>
    (⟨x.1, x.2⟩ : (⟨X, M⟩ : SchemeModule k) ⟶ ⟨Y, L⟩), fun h => h ▸ rfl⟩

omit [CharZero k] [Smooth X.hom] in
theorem isEquivariantStructure_iff (a : DModuleMap γ[K, X] M N) (p : DModuleMap (snd K X) M N) :
    IsEquivariantStructure a p ↔ ∃ E : EquivariantStructure K M, ∃ h : E.module = N,
      h ▸ E.action = a ∧ h ▸ E.projection = p := by
  refine ⟨fun ⟨ha, hp, ⟨e, he⟩, L, r, m, q, hu, h⟩ =>
    ⟨⟨N, a, p, ha, hp, ⟨e, ?_⟩, L, r, m, q, hu, ?_⟩, rfl, rfl, rfl⟩, ?_⟩
  · exact he.imp (sigma_eq_iff _ _).1 (sigma_eq_iff _ _).1
  · exact ⟨(sigma_eq_iff _ _).1 h.1, (sigma_eq_iff _ _).1 h.2.1, (sigma_eq_iff _ _).1 h.2.2⟩
  · rintro ⟨⟨N, a, p, ha, hp, ⟨e, he⟩, L, r, m, q, hu, h⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hp, ⟨e, he.imp (sigma_eq_iff _ _).2 (sigma_eq_iff _ _).2⟩, L, r, m, q, hu,
      (sigma_eq_iff _ _).2 h.1, (sigma_eq_iff _ _).2 h.2.1, (sigma_eq_iff _ _).2 h.2.2⟩

variable (K) [Smooth K.hom]

/-- The functions are equivariant for every action of a smooth group. -/
theorem isInvariantAlong_functions : IsInvariantAlong γ[K, X] (snd K X) (structureModule X) :=
  haveI : Smooth (K ⊗ X).hom := smooth_tensor_hom
  SatakeTheory.isInvariantAlong_structureModule _ _

variable [IsAffine K.left] [ConnectedSpace K.left]

/-- **Equivariance**: for an action of a connected linear algebraic group a module is invariant
along the action and the projection exactly when it has an equivariant structure. -/
theorem isInvariantAlong_iff_equivariant (hM : isQuasicoherentDModule X M) :
    IsInvariantAlong γ[K, X] (snd K X) M ↔
      ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf (K ⊗ X))) (a : DModuleMap γ[K, X] M N)
        (p : DModuleMap (snd K X) M N), IsEquivariantStructure a p := by
  rw [isInvariantAlong_iff_nonempty_equivariantStructure hM]
  exact ⟨fun ⟨E⟩ => ⟨_, _, _, (isEquivariantStructure_iff _ _).2 ⟨E, rfl, rfl, rfl⟩⟩,
    fun ⟨_, _, _, h⟩ => let ⟨E, _⟩ := (isEquivariantStructure_iff _ _).1 h; ⟨E⟩⟩

variable {K}

/-- **Equivariance is a property**: every map of modules commutes with equivariant structures, in
one way. With the identity of `M` this says that `M` has at most one equivariant structure. -/
theorem existsUnique_equivariant_map (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') {a : DModuleMap γ[K, X] M N} {p : DModuleMap (snd K X) M N}
    {a' : DModuleMap γ[K, X] M' N'} {p' : DModuleMap (snd K X) M' N'}
    (h : IsEquivariantStructure a p) (h' : IsEquivariantStructure a' p') (f : M ⟶ M') :
    ∃! g : N ⟶ N', ∀ (U : X.left.Opens) (m : DSections M U),
      (g.val.app (op (γ[K, X].left ⁻¹ᵁ U))).hom (a.app U m) =
          a'.app U ((f.val.app (op U)).hom m) ∧
        (g.val.app (op ((snd K X).left ⁻¹ᵁ U))).hom (p.app U m) =
          p'.app U ((f.val.app (op U)).hom m) := by
  obtain ⟨E, rfl, rfl, rfl⟩ := (isEquivariantStructure_iff _ _).1 h
  obtain ⟨E', rfl, rfl, rfl⟩ := (isEquivariantStructure_iff _ _).1 h'
  obtain ⟨g, ⟨h₁, h₂⟩, hg⟩ := E.existsUnique_map hM hM' E' f
  refine ⟨g, fun U m => ⟨DFunLike.congr_fun (congrFun (congrArg DModuleMap.app h₁) U) m,
    DFunLike.congr_fun (congrFun (congrArg DModuleMap.app h₂) U) m⟩, fun g' hg' => hg g' ⟨?_, ?_⟩⟩
  · exact DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m => (hg' U m).1)
  · exact DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m => (hg' U m).2)

/-- The map `g` *lies over* the map `f` of modules if it commutes with maps `a` and `a'` to inverse
images. -/
def LiesOver {Y : Over (Spec (CommRingCat.of k))} {φ : Y ⟶ X}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : DModuleMap φ M N)
    (a' : DModuleMap φ M' N') (f : M ⟶ M') (g : N ⟶ N') : Prop :=
  ∀ (U : X.left.Opens) (m : DSections M U),
    (g.val.app (op (φ.left ⁻¹ᵁ U))).hom (a.app U m) = a'.app U ((f.val.app (op U)).hom m)

/-- In short: a map of modules has exactly one map of equivariant structures over it. -/
theorem existsUnique_liesOver (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') {a : DModuleMap γ[K, X] M N} {p : DModuleMap (snd K X) M N}
    {a' : DModuleMap γ[K, X] M' N'} {p' : DModuleMap (snd K X) M' N'}
    (h : IsEquivariantStructure a p) (h' : IsEquivariantStructure a' p') (f : M ⟶ M') :
    ∃! g : N ⟶ N', LiesOver a a' f g ∧ LiesOver p p' f g := by
  simpa only [LiesOver, forall_and] using existsUnique_equivariant_map hM hM' h h' f

variable (k)

attribute [local instance] additiveGroup sectionsAlgebra smooth_affineLineOver

/-- On the line with its translations the module of `exp x` is not equivariant, nor is some module
supported at the origin. -/
theorem translations_of_line :
    ¬ IsInvariantAlong μ[affineLineOver k] (snd _ _)
        (exponentialModule ((affineLineCoordinate k).coord 0)) ∧
      ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)),
        isQuasicoherentDModule _ M ∧ IsZeroOn M (puncturedLine k) ∧
          ¬ IsInvariantAlong μ[affineLineOver k] (snd _ _) M :=
  ⟨not_isInvariantAlong_exponentialModule, (exists_isZeroOn_puncturedLine_not_isInvariantAlong
    k).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩⟩

end GroupActions

section AffineGrassmannian

open CartesianMonoidalCategory LanglandsStatement MonObj MonoidalCategory SatakeTheory.JetGroup
open SatakePackage.LanglandsStatement.MatrixRealisation

/-- **The maps of the Satake category are an action and a projection**: the jets of a group form a
group scheme that acts on the ambient variety of the affine Grassmannian, and the same ambient over
the jets is the product, with these two maps to the ambient. -/
theorem exists_iso_jets {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) :
    ∃ e : affineJetScheme k H (2 * N) ⊗ ρ.latticeAmbient N k ≅
        (Over.map (affineJetScheme k H (2 * N)).hom).obj
          (ρ.latticeAmbient N (JetAlgebra k H (2 * N))),
      e.hom ≫ ρ.ambientAction N = γ[affineJetScheme k H (2 * N), ρ.latticeAmbient N k] ∧
        e.hom ≫ ρ.ambientProjection N _ = snd _ _ :=
  ⟨(jetAmbientIso ρ N).symm, rfl, (Iso.inv_comp_eq _).2 (jetAmbientIso_hom_snd ρ N).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- **The sheaves of the Satake category are the equivariant ones**: for a connected reductive group
a module on the ambient variety is invariant along the two maps exactly when it has an equivariant
structure for the group of jets. -/
theorem isInvariantAlong_jets_iff_equivariant
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule _ M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M ↔
      ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf
          (affineJetScheme k H (2 * N) ⊗ ρ.latticeAmbient N k)))
        (a : DModuleMap γ[affineJetScheme k H (2 * N), ρ.latticeAmbient N k] M L)
        (p : DModuleMap (snd _ _) M L), IsEquivariantStructure a p := by
  have := hG.1
  have := ρ.smooth_latticeAmbient N k
  have := smooth_affineJetScheme (k := k) (H := H) (2 * N)
  have := connectedSpace_affineJetScheme (k := k) (H := H) (2 * N)
  have : IsAffine (affineJetScheme k H (2 * N)).left := inferInstanceAs (IsAffine (Spec _))
  rw [isInvariantAlong_ambientAction_iff ρ N hM]
  exact isInvariantAlong_iff_equivariant _ hM

/-- On the ambient variety of the affine Grassmannian of a connected reductive group the
intersection cohomology module of each Schubert variety exists and is equivariant for the jets of
the group. -/
theorem exists_intersectionCohomology_isInvariantAlong {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ) {m : Λ →+ ℤ}
    (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ M, ρ.IsIntersectionCohomology P N m M ∧ IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M :=
  (exists_isIntersectionCohomology hG P ρ hm hb).imp fun _ hM =>
    ⟨hM, IsIntersectionCohomology.isInvariantAlong hG P ρ hm hM⟩

end AffineGrassmannian

end ClassicalLanglands.InvariantAlongTests

end
