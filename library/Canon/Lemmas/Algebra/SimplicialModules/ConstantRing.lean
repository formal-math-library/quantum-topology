import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.InfinityCat.ReplacementAdjunction

/-!
# Complexes of simplicial modules over a constant simplicial ring

Over a constant simplicial ring a complex of modules gives a constant complex of simplicial
modules, and a complex of simplicial modules has its level zero.  After the replacement by the
total complexes of cotensors, whose operators are bijective on homology, the two are inverse up
to quasi-isomorphism: the complexes of simplicial modules localise at the total
quasi-isomorphisms to the derived category of the ring.

## Main results

* `SimplicialDifferential.isLocalizationAt_nerveMap_constantComplexes_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum SSet InfinityCat

noncomputable section

namespace SimplicialDifferential

variable (R : CommRingCat.{u})

/-- A ring as a constant simplicial ring. -/
abbrev constantRing : SimplicialObject CommRingCat.{u} :=
  (SimplicialObject.const CommRingCat.{u}).obj R

/-- A module as a constant simplicial module. -/
def constantModule (M : ModuleCat.{u} R) :
    PresheafOfModules.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat) :=
  @PresheafOfModules.ofPresheaf _ _ (constantRing R ⋙ forget₂ CommRingCat RingCat)
    ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of M))
    (fun _ => inferInstanceAs (Module R M)) (fun _ _ _ _ _ => rfl)

/-- Constant simplicial modules, as a functor. -/
def constantModules :
    ModuleCat.{u} R ⥤ PresheafOfModules.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat) where
  obj := constantModule R
  map f := PresheafOfModules.homMk
    { app := fun _ => AddCommGrpCat.ofHom f.hom.toAddMonoidHom }
    fun _ r m => f.hom.map_smul r m

instance additive_constantModules : (constantModules R).Additive where

/-- A complex of modules as a constant complex of simplicial modules. -/
abbrev constantComplexes :
    ChainComplex (ModuleCat.{u} R) ℤ ⥤ ModuleComplex (constantRing R) :=
  (constantModules R).mapHomologicalComplex _

/-- The level zero of a simplicial module over a constant ring. -/
def zeroLevel :
    PresheafOfModules.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat) ⥤ ModuleCat.{u} R :=
  PresheafOfModules.evaluation.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat) (op ⦋0⦌)

instance : (zeroLevel R).Additive :=
  inferInstanceAs
    (PresheafOfModules.evaluation.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat) (op ⦋0⦌)).Additive

/-- The level zero of a complex of simplicial modules. -/
abbrev zeroLevelComplexes :
    ModuleComplex (constantRing R) ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  (zeroLevel R).mapHomologicalComplex _

variable {R}

/-- The operator from the level zero of a simplicial module to a level. -/
abbrev fromZero (p : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ p :=
  (SimplexCategory.const p.unop ⦋0⦌ 0).op

/-- The level zero of a simplicial module, as constants, maps to it by the operators. -/
def constantsCounitApp (M : PresheafOfModules.{u} (constantRing R ⋙ forget₂ CommRingCat RingCat)) :
    (constantModules R).obj ((zeroLevel R).obj M) ⟶ M :=
  PresheafOfModules.homMk
    { app := fun p => AddCommGrpCat.ofHom (M.presheaf.map (fromZero p)).hom
      naturality := fun p q θ => AddCommGrpCat.ext fun (x : M.obj (op ⦋0⦌)) =>
        (M.congr_map_apply (f := fromZero q) (g := fromZero p ≫ θ)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x).trans
            (M.map_comp_apply (fromZero p) θ x) }
    fun p r x => M.map_smul (fromZero p) r x

variable (R) in
/-- The level zero, as constants, maps to the identity. -/
def constantsCounit : zeroLevel R ⋙ constantModules R ⟶ 𝟭 _ where
  app := constantsCounitApp
  naturality _ _ g := PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext <| LinearMap.ext
    fun x => by
      exact (PresheafOfModules.naturality_apply g (fromZero p) x).symm

variable (R) in
/-- The counit on complexes. -/
def complexesCounit : zeroLevelComplexes R ⋙ constantComplexes R ⟶ 𝟭 _ where
  app K :=
    { f := fun n => constantsCounitApp (K.X n)
      comm' := fun i j _ => ((constantsCounit R).naturality (K.d i j)).symm }
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun n => (constantsCounit R).naturality (g.f n)

/-- The operators of a constant complex are the identity. -/
theorem sumModule_map_constantComplexes (K : ChainComplex (ModuleCat.{u} R) ℤ)
    {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) :
    Function.Bijective ((sumModule ((constantComplexes R).obj K)).presheaf.map θ).hom := by
  have h : ∀ x, ((sumModule ((constantComplexes R).obj K)).presheaf.map θ).hom x = x :=
    fun x => DFinsupp.ext fun n => sumPart_map ((constantComplexes R).obj K) θ x n
  exact ⟨fun x y hxy => (h x).symm.trans (hxy.trans (h y)), fun y => ⟨y, h y⟩⟩

/-- The operators of a constant complex are bijective on homology. -/
theorem isHomologyEquiv_constantComplexes_map (K : ChainComplex (ModuleCat.{u} R) ℤ)
    {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) :
    IsHomologyEquiv ((sumDifferential ((constantComplexes R).obj K)).app p).hom.toAddMonoidHom
      ((sumDifferential ((constantComplexes R).obj K)).app q).hom.toAddMonoidHom
      ((sumModule ((constantComplexes R).obj K)).presheaf.map θ).hom :=
  IsHomologyEquiv.of_bijective
    (fun x => (PresheafOfModules.naturality_apply
      (sumDifferential ((constantComplexes R).obj K)) θ x).symm)
    (sumModule_map_constantComplexes K θ)

section Transfer

variable {A : SimplicialObject CommRingCat.{u}} {K L : ModuleComplex A}

/-- A total quasi-isomorphism of complexes whose operators are bijective on homology is a
quasi-isomorphism. -/
theorem quasiIso_of_totalQuasiIsos {f : K ⟶ L} (hf : totalQuasiIsos A f)
    (hK : ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
      IsHomologyEquiv ((sumDifferential K).app p).hom.toAddMonoidHom
        ((sumDifferential K).app p').hom.toAddMonoidHom ((sumModule K).presheaf.map θ).hom)
    (hL : ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
      IsHomologyEquiv ((sumDifferential L).app p).hom.toAddMonoidHom
        ((sumDifferential L).app p').hom.toAddMonoidHom ((sumModule L).presheaf.map θ).hom) :
    QuasiIso f := by
  classical
  have hd : ∀ (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p),
      (sumHom f).app p ((sumDifferential K).app p x) =
        (sumDifferential L).app p ((sumHom f).app p x) := fun p x =>
    congrArg (fun φ : sumModule K ⟶ sumModule L => φ.app p x) (sumDifferential_comp_sumHom f)
  have hzero : ∀ (M : ModuleComplex A) (x : (sumModule M).obj (op ⦋0⦌)),
      DirectSum.of (fun l : ℕ => (sumModule M).obj (op ⦋l⦌)) 0
          ((sumDifferential M).app (op ⦋0⦌) x) =
        totalMap _ (sumDifferential M)
          (DirectSum.of (fun l : ℕ => (sumModule M).obj (op ⦋l⦌)) 0 x) := fun M x =>
    (totalMap_of_zero _ _ x).symm
  have h₀ : IsHomologyEquiv ((sumDifferential K).app (op ⦋0⦌)).hom.toAddMonoidHom
      ((sumDifferential L).app (op ⦋0⦌)).hom.toAddMonoidHom
      ((sumHom f).app (op ⦋0⦌)).hom.toAddMonoidHom := by
    refine IsHomologyEquiv.of_comp_right
      (G' := DirectSum.of (fun l : ℕ => (sumModule L).obj (op ⦋l⦌)) 0) (hd _) (hzero L)
      (isHomologyEquiv_level_zero L hL) ?_
    have h : IsHomologyEquiv ((sumDifferential K).app (op ⦋0⦌)).hom.toAddMonoidHom
        (totalMap _ (sumDifferential L))
        ((totalHom _ (sumHom f)).comp
          (DirectSum.of (fun l : ℕ => (sumModule K).obj (op ⦋l⦌)) 0)) :=
      IsHomologyEquiv.comp (hzero K) (totalHom_sumHom_totalMap f)
        (isHomologyEquiv_level_zero K hK) hf
    convert h using 1
    refine AddMonoidHom.ext fun x => ?_
    exact (DirectSum.map_of (fun l : ℕ => ((sumHom f).app (op ⦋l⦌)).hom.toAddMonoidHom) 0 x).symm
  refine quasiIso_of_forall_isHomologyEquiv f fun p => ?_
  let c : op ⦋0⦌ ⟶ p := (SimplexCategory.const p.unop ⦋0⦌ 0).op
  have hc : ∀ (M : ModuleComplex A) (x : (sumModule M).obj (op ⦋0⦌)),
      ((sumModule M).presheaf.map c).hom ((sumDifferential M).app (op ⦋0⦌) x) =
        (sumDifferential M).app p (((sumModule M).presheaf.map c).hom x) := fun M x =>
    (PresheafOfModules.naturality_apply (sumDifferential M) c x).symm
  refine IsHomologyEquiv.of_comp (hc K) (hd p) (hK _ _ c) ?_
  have h := IsHomologyEquiv.comp (hd _) (hc L) h₀ (hL _ _ c)
  convert h using 1
  exact AddMonoidHom.ext fun x => PresheafOfModules.naturality_apply (sumHom f) c x

/-- The level zero of a quasi-isomorphism is one. -/
theorem quasiIso_evaluation_map (f : K ⟶ L) [QuasiIso f] (p : SimplexCategoryᵒᵖ) :
    QuasiIso (((PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat)
      p).mapHomologicalComplex _).map f) :=
  (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_forall_evaluation f n).1 inferInstance p

end Transfer

/-- A constant complex of a quasi-isomorphism is one. -/
theorem quasiIso_constantComplexes_map {K L : ChainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    [QuasiIso f] : QuasiIso ((constantComplexes R).map f) :=
  (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_forall_evaluation _ n).2 fun _ =>
    (inferInstance : QuasiIsoAt f n)

/-- The counit is a quasi-isomorphism where the operators are bijective on homology. -/
theorem quasiIso_complexesCounit (M : ModuleComplex (constantRing R))
    (hM : ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
      IsHomologyEquiv ((sumDifferential M).app p).hom.toAddMonoidHom
        ((sumDifferential M).app p').hom.toAddMonoidHom ((sumModule M).presheaf.map θ).hom) :
    QuasiIso ((complexesCounit R).app M) := by
  refine quasiIso_of_forall_isHomologyEquiv _ fun p => ?_
  let C := (constantComplexes R).obj ((zeroLevelComplexes R).obj M)
  let F : (sumModule M).obj (op ⦋0⦌) →+ (sumModule C).obj p :=
    AddMonoidHom.mk' (fun x => x) fun _ _ => rfl
  refine IsHomologyEquiv.of_square (F := F)
    (F' := AddMonoidHom.id _) ⟨fun x y h => h, fun y => ⟨y, rfl⟩⟩ Function.bijective_id
    (fun x => sum_ext C fun n => ?_) (fun _ => rfl) (fun x => sum_ext M fun n => ?_)
    (hM _ _ (fromZero p))
  · exact (sumPart_sumDifferential M (op ⦋0⦌) x n).trans
      (sumPart_sumDifferential C p (F x) n).symm
  · exact (sumPart_sumHom ((complexesCounit R).app M) p (F x) n).trans
      (sumPart_map M (fromZero p) x n).symm

variable (R) in
/-- **A localisation of complexes of simplicial modules over a constant ring is, along the
constants, one of complexes of modules.** -/
theorem isLocalizationAt_nerveMap_constantComplexes_comp {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (ModuleComplex (constantRing R)) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (totalQuasiIsos (constantRing R))) loc) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} R)
      (ComplexShape.down ℤ))) (nerveMap (constantComplexes R) ≫ loc) :=
  isLocalizationAt_nerveMap_comp_of_zigzag hloc (constantComplexes R)
    (cotensorTotal (constantRing R) ⋙ zeroLevelComplexes R)
    (fun K L f (hf : QuasiIso f) => quasiIso_le_totalQuasiIsos _
      (quasiIso_constantComplexes_map f))
    (fun K L f hf => by
      have : QuasiIso ((cotensorTotal _).map f) := quasiIso_cotensorTotal_map hf
      exact quasiIso_evaluation_map _ _)
    (MA := constantComplexes R ⋙ cotensorTotal (constantRing R) ⋙ zeroLevelComplexes R)
    { app := fun K => (zeroLevelComplexes R).map
        ((toCotensorTotal (constantRing R)).app ((constantComplexes R).obj K))
      naturality := fun K L f => ((zeroLevelComplexes R).map_comp _ _).symm.trans
        ((congrArg (zeroLevelComplexes R).map
          ((toCotensorTotal (constantRing R)).naturality ((constantComplexes R).map f))).trans
            ((zeroLevelComplexes R).map_comp _ _)) }
    (𝟙 _)
    (fun K => by
      have : QuasiIso ((toCotensorTotal (constantRing R)).app ((constantComplexes R).obj K)) :=
        quasiIso_of_totalQuasiIsos (totalQuasiIsos_toCotensorTotal _)
          (fun _ _ θ => isHomologyEquiv_constantComplexes_map K θ)
          fun _ _ θ => isHomologyEquiv_cotensorTotal_map _ θ
      exact quasiIso_evaluation_map _ _)
    (fun _ => MorphismProperty.id_mem _ _)
    (toCotensorTotal (constantRing R))
    { app := fun K => (complexesCounit R).app ((cotensorTotal (constantRing R)).obj K)
      naturality := fun _ _ f => (complexesCounit R).naturality ((cotensorTotal _).map f) }
    (fun K => totalQuasiIsos_toCotensorTotal K)
    (fun K => quasiIso_le_totalQuasiIsos _
      (quasiIso_complexesCounit _ fun _ _ θ => isHomologyEquiv_cotensorTotal_map K θ))

end SimplicialDifferential

end
