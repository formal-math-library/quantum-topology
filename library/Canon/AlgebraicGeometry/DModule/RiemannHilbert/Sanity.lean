import Canon.AlgebraicGeometry.DModule.RiemannHilbert
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

noncomputable section

open CategoryTheory Opposite Limits

universe w w' u

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 : Sheaf J RingCat.{u}}
  {k : Type u} [CommRing k] (κ : (Functor.const Cᵒᵖ).obj (RingCat.of k) ⟶ 𝒟.obj)
  (hκ : ∀ (U : Cᵒᵖ) (c : k) (r : 𝒟.obj.obj U), (κ.app U).hom c * r = r * (κ.app U).hom c)

/-- The solution of the free module `𝒟` over `U` determined by a section `x` of `N` over `U`:
the family `W ↦ x|_W` of sections of `N|_U`.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def unitSection (N : SheafOfModules.{u} 𝒟) (U : C) (x : N.val.obj (op U)) :
    (N.over U).val.sections where
  val W := N.val.map W.unop.hom.op x
  property {W W'} f := by
    have e : W.unop.hom.op ≫ f.unop.left.op = W'.unop.hom.op := by
      rw [← op_comp, Over.w f.unop]
    exact (congrArg (fun t => t.hom x)
      (N.val.presheaf.map_comp W.unop.hom.op f.unop.left.op)).symm.trans
      (congrArg (fun t => (N.val.presheaf.map t).hom x) e)

/-- `Hom_{𝒟|_U}(𝒟|_U, N|_U) ≅ N(U)` as `k`-modules: `φ ↦ φ(1)` at `U` itself.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def unitHomIsoApp (N : SheafOfModules.{u} 𝒟) (U : Cᵒᵖ) :
    (homPresheaf κ hκ (unit 𝒟) N).obj U ≅ ((toModuleSheaf κ).obj N).obj.obj U :=
  letI : Module k (N.val.obj U) := Module.compHom _ (κ.app U).hom
  letI : Module k ((unit 𝒟).over U.unop ⟶ N.over U.unop) := homModule κ hκ (unit 𝒟) N U.unop
  LinearEquiv.toModuleIso
    { toFun := fun φ => (φ.val.app (op (Over.mk (𝟙 U.unop)))).hom (1 : 𝒟.obj.obj (op U.unop))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => (N.over U.unop).unitHomEquiv.symm (unitSection N U.unop x)
      left_inv := fun φ => (N.over U.unop).unitHomEquiv.injective <| by
        rw [Equiv.apply_symm_apply]
        ext W
        have := congrArg (fun t => t.hom (1 : 𝒟.obj.obj (op U.unop)))
          (φ.val.naturality (Over.homMk (U := W.unop) (V := Over.mk (𝟙 U.unop)) W.unop.hom).op)
        exact this.symm.trans (congrArg (φ.val.app W).hom (map_one (𝒟.obj.map W.unop.hom.op).hom))
      right_inv := fun x =>
        (congrArg (fun s => s.val (op (Over.mk (𝟙 U.unop))))
          ((N.over U.unop).unitHomEquiv.apply_symm_apply (unitSection N U.unop x))).trans
            (congrArg (fun t => t.hom x) (N.val.presheaf.map_id (op U.unop))) }

/-- `𝓗om_𝒟(𝒟, N) ≅ N` as presheaves of `k`-modules, naturally in `N`.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
def unitHomIso :
    (homPresheafBifunctor κ hκ).obj (op (unit 𝒟)) ≅
      toModuleSheaf κ ⋙ ObjectProperty.ι (Presheaf.IsSheaf J (A := ModuleCat.{u} k)) :=
  NatIso.ofComponents
    (fun N => NatIso.ofComponents (unitHomIsoApp κ hκ N) fun {U V} f => by
      ext φ
      have := congrArg (fun t => t.hom (1 : 𝒟.obj.obj (op U.unop))) (φ.val.naturality
        (Over.homMk (U := (Over.map f.unop).obj (Over.mk (𝟙 V.unop)))
          (V := Over.mk (𝟙 U.unop)) f.unop (by simp)).op)
      exact (congrArg (φ.val.app _).hom (map_one (𝒟.obj.map f).hom)).symm.trans this)
    fun _ => rfl

/-- The solutions of the free module of rank one `𝒟` in `𝒪` are the sections of `𝒪`:
`𝓗om_𝒟(𝒟, 𝒪) ≅ 𝒪` as presheaves of `k`-modules.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem homPresheaf_unit_iso (𝒪 : SheafOfModules.{u} 𝒟) :
    Nonempty (homPresheaf κ hκ (unit 𝒟) 𝒪 ≅ ((toModuleSheaf κ).obj 𝒪).obj) :=
  ⟨(unitHomIso κ hκ).app 𝒪⟩

/-- `𝓗om_𝒟(𝒟, 𝒪) ≅ 𝒪` as presheaves of abelian groups (the underlying presheaf of `𝒪`).
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem homPresheaf_unit_iso_presheaf (𝒪 : SheafOfModules.{u} 𝒟) :
    Nonempty (homPresheaf κ hκ (unit 𝒟) 𝒪 ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} ≅
      𝒪.val.presheaf) :=
  ⟨Functor.isoWhiskerRight ((unitHomIso κ hκ).app 𝒪) (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})⟩

/-- The solution sheaf of the free module `𝒟` is `𝒪` (as a sheaf of `k`-modules).
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem solutionSheaf_unit (𝒪 : SheafOfModules.{u} 𝒟) :
    Nonempty ((solutionSheaf κ hκ 𝒪).obj (op (unit 𝒟)) ≅ (toModuleSheaf κ).obj 𝒪) :=
  ⟨(presheafToSheaf J _).mapIso ((unitHomIso κ hκ).app 𝒪) ≪≫
    (asIso ((sheafificationAdjunction J _).counit.app _))⟩

variable [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))]

/-- Degree convention: the underived solution complex of a module `M` placed in degree `0` is
`𝓗om_𝒟(M, 𝒪)` placed in degree `0`.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem solutionComplex_single (𝒪 M : SheafOfModules.{u} 𝒟) :
    Nonempty ((solutionComplex κ hκ 𝒪).obj
        (op ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((solutionSheaf κ hκ 𝒪).obj (op M))) := by
  let F := solutionSheaf κ hκ 𝒪
  let K := (CochainComplex.opEquivalence (SheafOfModules.{u} 𝒟)).functor.obj
    (op ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))
  have hK : ∀ n : ℤ, n ≠ 0 → IsZero (((F.mapHomologicalComplex _).obj K).X n) := fun n hn =>
    F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (-n)
      (by omega)).op
  let e : (F.mapHomologicalComplex _).obj K ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (F.obj (op M)) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => if hn : n = 0 then
          F.mapIso (HomologicalComplex.singleObjXIsoOfEq _ 0 M (-n) (by omega)).op.symm ≪≫
            (HomologicalComplex.singleObjXIsoOfEq _ 0 (F.obj (op M)) n hn).symm
        else (hK n hn).iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn))
      (fun i j hij => by
        by_cases hi : i = 0
        · have hj : j ≠ 0 := by simp at hij; omega
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
        · exact (hK i hi).eq_of_src _ _)
  exact ⟨DerivedCategory.Q.mapIso e ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (F.obj (op M))).symm⟩

/-- With the zero resolution (`𝒪 = 0`, `I = 0`), `RHom_𝒟(M, 𝒪)` is zero for every module `M`.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem solutionFunctor_isZero_of_isZero (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ)
    [I.IsKInjective] (hI : ∀ n, IsZero (I.X n)) (M : SheafOfModules.{u} 𝒟) :
    IsZero ((solutionFunctor κ hκ I).obj (op M)) := by
  have hx : ∀ n (X : Cᵒᵖ) (x : (I.X n).val.obj X), x = 0 := fun n X x =>
    congrArg (fun f : I.X n ⟶ I.X n => (f.val.app X).hom x) ((hI n).eq_of_src (𝟙 _) 0)
  have h : ∀ n, IsZero ((presheafToSheaf J _).obj (homPresheaf κ hκ M (I.X n))) := fun n =>
    (presheafToSheaf J _).map_isZero (Functor.isZero _ fun U =>
      (IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext
        fun (φ : M.over U.unop ⟶ (I.X n).over U.unop) => hom_ext (PresheafOfModules.hom_ext
          fun W => ModuleCat.hom_ext (LinearMap.ext fun _ =>
            (hx _ _ _).trans (hx _ _ _).symm)))))
  exact DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => (h n).eq_of_src _ _))

/-- Raising the perverse normalisation `n` (the dimension `dim_ℂ X`) by one shifts the
Riemann–Hilbert functor by `[1]`: `RH_{n+1}(M) ≅ RH_n(M)[1]`.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem riemannHilbert_shift_succ (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ)
    [I.IsKInjective] (rh : ObjectProperty (SheafOfModules.{u} 𝒟))
    (M : rh.FullSubcategory) (n : ℤ) :
    Nonempty ((riemannHilbert κ hκ I rh (n + 1)).obj (op M) ≅
      (shiftFunctor _ (1 : ℤ)).obj ((riemannHilbert κ hκ I rh n).obj (op M))) :=
  ⟨(shiftFunctorAdd' _ n 1 (n + 1) rfl).app _⟩

/-- Forgetting a `𝒟`-module to a sheaf of `k`-modules is additive.
Catalogue: rt-def-riemann-hilbert-correspondence. -/
instance toModuleSheaf_additive : (toModuleSheaf.{u} (J := J) κ).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒟)] {𝒪 : SheafOfModules.{u} 𝒟}
  {I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ} [I.IsKInjective]
  (ι : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 𝒪 ⟶ I) [QuasiIso ι]
  [PreservesFiniteLimits (toModuleSheaf.{u} (J := J) κ)]
  [PreservesFiniteColimits (toModuleSheaf.{u} (J := J) κ)]

include ι in
/-- For a K-injective resolution `𝒪[0] ⟶ I`, the solution complex of the
free module `𝒟` is `𝒪` in degree `0`: `RHom_𝒟(𝒟, 𝒪) ≅ 𝒪[0]` in `D(Sh(C, k))`. (The exactness
of `toModuleSheaf` is a hypothesis: Mathlib does not show that `SheafOfModules.toSheaf`
preserves finite colimits.)
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem solutionFunctor_unit :
    Nonempty ((solutionFunctor κ hκ I).obj (op (unit 𝒟)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((toModuleSheaf κ).obj 𝒪)) := by
  let T := toModuleSheaf.{u} (J := J) κ
  have : IsIso (DerivedCategory.Q.map ι) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ ι).2 ‹_›
  let e : (homPresheafBifunctor κ hκ).obj (op (unit 𝒟)) ⋙ presheafToSheaf J _ ≅ T :=
    Functor.isoWhiskerRight (unitHomIso κ hκ) _ ≪≫
      Functor.isoWhiskerLeft T (asIso (sheafificationAdjunction J (ModuleCat.{u} k)).counit) ≪≫
        T.rightUnitor
  exact ⟨DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex e _).app I) ≪≫
    (T.mapDerivedCategoryFactors.app I).symm ≪≫
    T.mapDerivedCategory.mapIso ((asIso (DerivedCategory.Q.map ι)).symm ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app 𝒪).symm) ≪≫
    (T.mapDerivedCategorySingleFunctor 0).app 𝒪⟩

include ι in
/-- The Riemann–Hilbert functor on the free module: `RH_n(𝒟) ≅ 𝒪[n]` (for `X`: the shift
`RH(𝒪_X) ≅ ℂ_X[d_X]` has this form, the `𝒟_X`-module `𝒪_X` being the source's example).
Catalogue: rt-def-riemann-hilbert-correspondence. -/
theorem riemannHilbert_unit (rh : ObjectProperty (SheafOfModules.{u} 𝒟)) (h : rh (unit 𝒟))
    (n : ℤ) :
    Nonempty ((riemannHilbert κ hκ I rh n).obj (op ⟨unit 𝒟, h⟩) ≅
      (shiftFunctor _ n).obj ((DerivedCategory.singleFunctor _ 0).obj ((toModuleSheaf κ).obj 𝒪))) :=
  ⟨(shiftFunctor _ n).mapIso (solutionFunctor_unit κ hκ ι).some⟩

end SheafOfModules
