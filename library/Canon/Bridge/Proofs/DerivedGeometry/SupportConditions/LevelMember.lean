import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelPart
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.PointScalars
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ValueTransport

/-!
# Values of supported modules at a level

Along a diagram of levels the images of maps of colours over an index between supported values
are the maps between values of supported modules over the algebra of the level.  So they depend
additively on the maps, and a scalar of the unit goes to the action of homology in degree zero.

## Main definitions and results

* `DerivedGeometry.Prestack.levelMember`: the supported modules of the level, in the part.
* `DerivedGeometry.Prestack.map_mappedHom_add`
* `DerivedGeometry.Prestack.map_mappedHom_rightAct`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open DerivedGeometry.DGModule (homHomology homClass)
open DerivedGeometry.PerfectStacks (rightAct)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace CategoryTheory

/-- A conjugate along a functor, through a composite. -/
theorem Functor.exists_map_eq_conj {A B C : Type*} [Category A] [Category B] [Category C]
    {G : A ⥤ B} {H : B ⥤ C} {K : A ⥤ C} (hK : K = G ⋙ H) {x y : A} {a b : B} {m : x ⟶ y}
    {p : G.obj x = a} {p' : b = G.obj y} {g : a ⟶ b}
    (hm : G.map m = eqToHom p ≫ g ≫ eqToHom p') :
    ∃ h h', K.map m = eqToHom h ≫ H.map g ≫ eqToHom h' := by
  subst hK p p'
  exact ⟨rfl, rfl, by simp [hm]⟩

/-- Conjugates of one map are conjugate. -/
theorem conj_eq_of_conj {C : Type*} [Category C] {x y x' y' a b : C} {f : x ⟶ y} {f' : x' ⟶ y'}
    {g : a ⟶ b} {p : x = a} {p' : b = y} {r : x' = a} {r' : b = y'}
    (hf : f = eqToHom p ≫ g ≫ eqToHom p') (hf' : f' = eqToHom r ≫ g ≫ eqToHom r')
    (h : x' = x) (h' : y = y') : eqToHom h ≫ f ≫ eqToHom h' = f' := by
  subst hf hf' p p' h h'
  simp

/-- A natural endomorphism is detected through a composite with a full faithful functor. -/
theorem Functor.map_eq_of_map_conj {A B C : Type*} [Category A] [Category B] [Category C]
    {G : A ⥤ B} {H : B ⥤ C} [H.Full] [H.Faithful] {K : A ⥤ C} (hK : K = G ⋙ H)
    (s : ∀ X : B, X ⟶ X) (hs : ∀ {X X' : B} (f : X ⟶ X'), f ≫ s X' = s X ≫ f)
    {x : A} {m : x ⟶ x} {U : B} (ν : K.obj x ≅ H.obj U)
    (hm : K.map m = ν.hom ≫ H.map (s U) ≫ ν.inv) : G.map m = s (G.obj x) := by
  subst hK
  obtain ⟨w, hw⟩ := H.map_surjective (X := G.obj x) ν.hom
  refine H.map_injective ((cancel_mono ν.hom).1 ?_)
  calc H.map (G.map m) ≫ ν.hom = ν.hom ≫ H.map (s U) := by
        rw [← Functor.comp_map, hm]; simp
    _ = H.map (s (G.obj x)) ≫ ν.hom := by rw [← hw, ← H.map_comp, ← H.map_comp, hs]

end CategoryTheory

namespace DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}
  {B : Type (u + 1)} [Category.{0} B] {φ : (nerve B : SSet.{u + 1}) ⟶ nerve D} {e : B ⥤ D}
  (hφ₀ : ∀ b, φ.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))

omit [CharZero k] in
include hφ₀ in
/-- The algebra at an index is that of the level. -/
theorem levelBase_app_eq (c : B) :
    (levelBase (φ ≫ j)).app (op ⦋0⦌) (nerveEquiv.symm c) =
      algebraVertex (levelAlgebra j (e.obj c)) :=
  (congrArg (fun v => (smoothPoints.algebra Y).app (op ⦋0⦌) (j.app (op ⦋0⦌) v)) (hφ₀ c)).trans
    (algebraVertex_algebraOf _).symm

variable (N) in
include hφ₀ in
/-- Membership in the part at an index is support at the level. -/
theorem moduleToFibre_mem_iff [Quasicategory (DGAlgebra k)] (c : B)
    (v : (moduleCategory (levelAlgebra j (e.obj c))) _⦋0⦌) :
    ((moduleToFibre (levelBase_app_eq hφ₀ c)).app _ v).1 ∈ supportedLevelSet N (φ ≫ j) ↔
      v ∈ supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj c))) := by
  let w := ((moduleToFibre (levelBase_app_eq (j := j) hφ₀ c)).app _ v)
  have h₁ : (familyOver.toTotal _ _ _).app (op ⦋0⦌) w.1 =
      (moduleCategoryIncl (levelAlgebra j (e.obj c))).app _ v :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (moduleToFibre_toTotal (levelBase_app_eq hφ₀ c)) (op ⦋0⦌)) v
  have h₂ : (familyOver.proj _ _ _).app (op ⦋0⦌) w.1 = nerveEquiv.symm c :=
    (vertex_mem_fibre_iff _ _ _).1 w.2
  have key : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : (moduleFamily k) _⦋0⦌),
      y = j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj c)) →
      m = (moduleCategoryIncl (levelAlgebra j (e.obj c))).app _ v →
        (IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) m ↔
          v ∈ supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj c)))) := by
    rintro _ _ rfl rfl
    exact Iff.rfl
  exact key _ _ ((congrArg ((φ ≫ j).app _) h₂).trans (congrArg (j.app _) (hφ₀ c))) h₁

variable (j N) in
/-- **The supported modules of a level, in the part at the index.** -/
def levelMember [Quasicategory (DGAlgebra k)] (c : B) :
    (levelModules j N (e.obj c) : SSet.{u + 1}) ⟶
      (familyOver.fibrePart (supportedLevelSet N (φ ≫ j)) (nerveEquiv.symm c) : SSet.{u + 1}) :=
  Subcomplex.lift ((levelModules j N (e.obj c)).ι ≫ moduleToFibre (levelBase_app_eq hφ₀ c))
    (InfinityCat.range_le_fullSubcomplex _ fun v =>
      (moduleToFibre_mem_iff N hφ₀ c v.1).2 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2))

variable {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)
  [Quasicategory (DGAlgebra k)]

/-- The supported modules of a level go to their values. -/
theorem levelMember_mappedFibre (c : B) :
    levelMember N j hφ₀ c ≫ familyOver.mappedFibre (supportedLevelMap (φ ≫ j) hi)
        (supportedLevelMap_snd (φ ≫ j) hi) (nerveEquiv.symm c) ≫
          (levelFibreIso (q := q) (j := j) hφ₀ c).hom = toFibre (e.obj c) hi := by
  let d := e.obj c
  refine (cancel_mono (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d))).ι).1 ?_
  have hω : levelMember N j hφ₀ c ≫
      familyOver.fibrePartToPart (supportedLevelSet N (φ ≫ j)) (nerveEquiv.symm c) ≫
        (InfinityCat.fullSubcomplex _ (supportedLevelSet N (φ ≫ j))).ι =
      ((levelModules j N d).ι ≫ moduleToFibre (levelBase_app_eq hφ₀ c)) ≫
        (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j))
          (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c)).ι :=
    (congrArg (levelMember N j hφ₀ c ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (InfinityCat.fibre (familyOver.proj
        (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c)).ι)
          (Subcomplex.lift_ι _ _)))
  have hr : toFibre d hi ≫ (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d))).ι =
      (supportedFibreMap Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)) ≫
        (InfinityCat.fibre (supportedModulesProj Y N) _).ι) ≫ i :=
    (Category.assoc _ _ _).trans ((congrArg (supportedFibreMap Y N _ ≫ ·)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ hr.symm
  have h₁ : (levelFibreIso (q := q) (j := j) hφ₀ c).hom ≫
      (InfinityCat.fibre q (j.app _ (nerveEquiv.symm (e.obj c)))).ι =
        (InfinityCat.fibre (Limits.pullback.snd q (φ ≫ j)) (nerveEquiv.symm c)).ι ≫
          Limits.pullback.fst q (φ ≫ j) := Subcomplex.lift_ι _
            (InfinityCat.range_le_fibre _ _ _ (fibre_ι_comp_fst_comp hφ₀ c))
  have h₂ : familyOver.mappedFibre (supportedLevelMap (φ ≫ j) hi)
      (supportedLevelMap_snd (φ ≫ j) hi) (nerveEquiv.symm c) ≫
        (InfinityCat.fibre (Limits.pullback.snd q (φ ≫ j)) (nerveEquiv.symm c)).ι =
      familyOver.fibrePartToPart (supportedLevelSet N (φ ≫ j)) (nerveEquiv.symm c) ≫
        supportedLevelMap (φ ≫ j) hi := Subcomplex.lift_ι _ _
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₂, supportedLevelMap, Limits.pullback.lift_fst]
  simp only [← Category.assoc]
  congr 1
  refine (cancel_mono (supportedModules Y N).ι).1 ((cancel_mono (modulesOverPoints Y).ι).1 ?_)
  have hl : (supportedFibreMap Y N (j.app (op ⦋0⦌) (nerveEquiv.symm d)) ≫
      (InfinityCat.fibre (supportedModulesProj Y N) _).ι) ≫ (supportedModules Y N).ι ≫
        (modulesOverPoints Y).ι = (levelModules j N d).ι ≫
          lift (SSet.const (j.app (op ⦋0⦌) (nerveEquiv.symm d)).1) (moduleCategoryIncl _) := by
    refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
      ((Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg ((levelModules j N d).ι ≫ ·) (Subcomplex.lift_ι _ _))))
  simp only [Category.assoc] at hl hω ⊢
  rw [hl]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, levelPartModules_fst, lift_fst]
    rw [reassoc_of% hω, reassoc_of% fibre_ι_comp
      (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt.{u + 1} 1))
      (nerveEquiv.symm c)]
    refine (congrArg (fun z => (levelModules j N d).ι ≫
      moduleToFibre (levelBase_app_eq hφ₀ c) ≫ z) ((SSet.const_comp _ _).trans
        (congrArg (fun v => SSet.const (j.app (op ⦋0⦌) v).1) (hφ₀ c)))).trans ?_
    exact congrArg ((levelModules j N d).ι ≫ ·) (SSet.comp_const _ _)
  · simp only [Category.assoc, levelPartModules_snd, lift_snd]
    rw [reassoc_of% hω]
    exact congrArg ((levelModules j N d).ι ≫ ·)
      (moduleToFibre_toTotal (levelBase_app_eq hφ₀ c))

variable {hq : IsCoCartesianFamily (moduleFamilyProj k)} {c : B}
  {A A' : Colours (isOperatorCategory_homotopyIndex
    (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)))}
  {a a' : (familyOver.fibrePart (supportedLevelSet N (φ ≫ j)) (nerveEquiv.symm c) :
    SSet.{u + 1}) _⦋0⦌}
  (hA : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).obj A =
    HomotopyCategory.mk (V := (truncation 2).obj (InfinityCat.fibre
      (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt 1))
        (nerveEquiv.symm c) : SSet.{u + 1})) a.1)
  (hA' : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).obj A' =
    HomotopyCategory.mk (V := (truncation 2).obj (InfinityCat.fibre
      (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt 1))
        (nerveEquiv.symm c) : SSet.{u + 1})) a'.1)
  {F : Colours (isOperatorCategory_homotopyIndex
      (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c))) ⥤
    SSet.hoFunctor.obj (moduleCategory (levelAlgebra j (e.obj c)))}
  (hF : familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c) =
    F ⋙ mapHo (moduleToFibre (levelBase_app_eq hφ₀ c)))

include hA hF in
/-- An object of the part is a supported module of the level. -/
theorem exists_levelMember_eq :
    ∃ (M : SemifreeModule (levelAlgebra j (e.obj c)).1.obj)
      (hM : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M⟩),
      F.obj A = SSet.hoObj (moduleObject _ M) ∧
        (levelMember N j hφ₀ c).app _ (levelVertex hM) = a := by
  obtain ⟨M, hM⟩ := exists_hoObj_eq (F.obj A)
  have ha : (moduleToFibre (levelBase_app_eq hφ₀ c)).app _ (moduleObject _ M) = a.1 := by
    exact congrArg (fun z : ((truncation 2).obj (InfinityCat.fibre
        (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt.{u + 1} 1))
          (nerveEquiv.symm c) : SSet.{u + 1})).HomotopyCategory => z.as.as)
      ((congrArg (mapHo (moduleToFibre (levelBase_app_eq hφ₀ c))).obj hM).trans
        ((Functor.congr_obj hF A).symm.trans hA))
  have hmem := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2
  have h : moduleObject (levelAlgebra j (e.obj c)) M ∈
      supportedModuleObjects Y N (j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj c))) :=
    (moduleToFibre_mem_iff (j := j) N hφ₀ c _).1
      (Set.mem_of_eq_of_mem (congrArg Subtype.val ha) hmem)
  have hs : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M⟩ :=
    (isSupportedPair_iff M).2 ((isCoherentWithSupport_moduleObject_iff M).1 h)
  exact ⟨M, hs, hM.symm, Subtype.ext ha⟩

variable {M M' : SemifreeModule (levelAlgebra j (e.obj c)).1.obj}
  (hM : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M⟩)
  (hM' : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M'⟩)
  (hFA : F.obj A = SSet.hoObj (moduleObject _ M))
  (hFA' : F.obj A' = SSet.hoObj (moduleObject _ M'))

include hF in
/-- The map among the objects of the part of a map of colours is that of its class. -/
theorem partHom_eq_map_levelClass (z : DGModule.homCycles M.toDGModule M'.toDGModule 0)
    (hA : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).obj A =
      HomotopyCategory.mk ((levelMember N j hφ₀ c).app _ (levelVertex hM)).1)
    (hA' : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).obj A' =
      HomotopyCategory.mk ((levelMember N j hφ₀ c).app _ (levelVertex hM')).1)
    (m : A ⟶ A') (hy : F.map m = eqToHom hFA ≫ hoClass (homClass z) ≫ eqToHom hFA'.symm) :
    familyOver.partHom hA hA' m = (mapHo (levelMember N j hφ₀ c)).map (levelClass hM hM' z) := by
  let ω := levelMember N j hφ₀ c
  have : Quasicategory (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) (levelBase (φ ≫ j))
      (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c) : SSet.{u + 1}) :=
    have := (familyOver.isCoCartesianFibration_proj (v := NFin.pt.{u + 1} 1)
      (f := levelBase (φ ≫ j)) hq.1).1
    quasicategory_fibre _ _
  have := faithful_mapHomotopyCategory_ι {x : (InfinityCat.fibre (familyOver.proj
    (moduleFamilyProj k) (levelBase (φ ≫ j)) (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c) :
      SSet.{u + 1}) _⦋0⦌ | x.1 ∈ supportedLevelSet N (φ ≫ j)}
  refine (mapHo (familyOver.fibrePart (supportedLevelSet N (φ ≫ j))
    (nerveEquiv.symm c)).ι).map_injective ?_
  refine (familyOver.map_partHom hA hA' m).trans ?_
  have hι : mapHo ω ⋙ mapHo (familyOver.fibrePart (supportedLevelSet N (φ ≫ j))
      (nerveEquiv.symm c)).ι = mapHo (levelModules j N (e.obj c)).ι ⋙
        mapHo (moduleToFibre (levelBase_app_eq hφ₀ c)) :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo (Subcomplex.lift_ι _ _)).trans (mapHo_comp _ _))
  obtain ⟨_, _, hm⟩ := Functor.exists_map_eq_conj hF hy
  exact conj_eq_of_conj hm (Functor.congr_hom hι (levelClass hM hM' z)) _ _

include hF in
/-- **The image of a map of colours is the map of its class.** -/
theorem exists_map_mappedHom_eq (ha : (levelMember N j hφ₀ c).app _ (levelVertex hM) = a)
    (ha' : (levelMember N j hφ₀ c).app _ (levelVertex hM') = a') (m : A ⟶ A')
    (y : homHomology M.toDGModule M'.toDGModule 0)
    (hy : F.map m = eqToHom hFA ≫ hoClass y ≫ eqToHom hFA'.symm) :
    ∃ h h', (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map
        (familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
          hA hA' m) = eqToHom h ≫ pairMap hi hM hM' y ≫ eqToHom h' := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
  subst ha ha'
  let ω := levelMember N j hφ₀ c
  have hp := partHom_eq_map_levelClass hφ₀ hF hM hM' hFA hFA' z hA hA' m hy
  have hK : mapHo ω ⋙ mapHo (familyOver.mappedFibre (supportedLevelMap (φ ≫ j) hi)
      (supportedLevelMap_snd (φ ≫ j) hi) (nerveEquiv.symm c)) ⋙
        mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom = mapHo (toFibre (e.obj c) hi) := by
    rw [← mapHo_comp, ← mapHo_comp, levelMember_mappedFibre]
  have hm : familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
      hA hA' m = (mapHo (familyOver.mappedFibre (supportedLevelMap (φ ≫ j) hi)
        (supportedLevelMap_snd (φ ≫ j) hi) (nerveEquiv.symm c))).map
          ((mapHo ω).map (levelClass hM hM' z)) := congrArg _ hp
  exact ⟨_, _, (congrArg _ hm).trans (Functor.congr_hom hK (levelClass hM hM' z))⟩

variable [Preadditive (Colours (isOperatorCategory_homotopyIndex
    (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c))))]
  [Preadditive ((truncation 2).obj
    (InfinityCat.fibre q (j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj c))) :
      SSet.{u + 1})).HomotopyCategory]
  (hind : ∀ s, IsIndCompletion.{u} (fibreMap i hi s))

include hind in
/-- **Images depend additively on maps of colours.** -/
theorem map_mappedHom_add (m m' : A ⟶ A') :
    (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map
        (familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
          hA hA' (m + m')) =
      (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map
          (familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
            hA hA' m) +
        (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map
          (familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
            hA hA' m') := by
  let R := levelAlgebra j (e.obj c)
  obtain ⟨F, hFe, hF, -⟩ := exists_pointModules_scalarEnd (hq := hq) (levelBase_app_eq (j := j) hφ₀ c)
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have : Limits.HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_hoFunctor hst
  have : Limits.HasBinaryBiproducts (Colours (isOperatorCategory_homotopyIndex
      (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)))) :=
    have : Limits.HasBinaryProducts (Colours (isOperatorCategory_homotopyIndex
        (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)))) :=
      Adjunction.hasLimitsOfShape_of_equivalence F
    Limits.HasBinaryBiproducts.of_hasBinaryProducts
  have : F.IsEquivalence := hFe
  have : F.Additive := Functor.additive_of_isEquivalence F
  obtain ⟨M, hM, hFA, ha⟩ := exists_levelMember_eq hφ₀ hA hF
  obtain ⟨M', hM', hFA', ha'⟩ := exists_levelMember_eq hφ₀ hA' hF
  have hy : ∀ l : A ⟶ A', ∃ y, F.map l = eqToHom hFA ≫ hoClass y ≫ eqToHom hFA'.symm :=
    fun l => by
      obtain ⟨y, hy⟩ := hoClass_bijective.2 (eqToHom hFA.symm ≫ F.map l ≫ eqToHom hFA')
      exact ⟨y, by simp [hy]⟩
  obtain ⟨y, hy₁⟩ := hy m
  obtain ⟨y', hy₂⟩ := hy m'
  have hy₃ : F.map (m + m') = eqToHom hFA ≫ hoClass (y + y') ≫ eqToHom hFA'.symm := by
    rw [F.map_add, hy₁, hy₂, hoClass_add, Preadditive.add_comp, Preadditive.comp_add]
  obtain ⟨h, h', e₁⟩ := exists_map_mappedHom_eq hφ₀ hi hA hA' hF hM hM' hFA hFA' ha ha' m y hy₁
  obtain ⟨_, _, e₂⟩ := exists_map_mappedHom_eq hφ₀ hi hA hA' hF hM hM' hFA hFA' ha ha' m' y' hy₂
  obtain ⟨_, _, e₃⟩ :=
    exists_map_mappedHom_eq hφ₀ hi hA hA' hF hM hM' hFA hFA' ha ha' (m + m') _ hy₃
  rw [e₁, e₂, e₃, pairMap_add hi hM hM' hind, Preadditive.add_comp, Preadditive.comp_add]

omit [Preadditive (Colours (isOperatorCategory_homotopyIndex
  (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c))))] in
include hind in
/-- **Scalars of the unit go to the action of homology in degree zero.** -/
theorem map_mappedHom_rightAct (t : CommDGAlgCat.zeroHomology (levelAlgebra j (e.obj c)).1)
    {σ₀ : 𝟙_ (Colours (isOperatorCategory_homotopyIndex
        (familyOver.pointSections hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)))) ⟶ 𝟙_ _}
    {U₀ : SSet.hoFunctor.obj (moduleCategory (levelAlgebra j (e.obj c)))}
    (ν : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).obj (𝟙_ _) ≅
      (mapHo (moduleToFibre (levelBase_app_eq hφ₀ c))).obj U₀)
    (hσ : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).map σ₀ =
      ν.hom ≫ (mapHo (moduleToFibre (levelBase_app_eq hφ₀ c))).map (scalarEnd t U₀) ≫ ν.inv)
    (hM : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M⟩)
    (b : (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).obj (HomotopyCategory.mk
        ((familyOver.mappedFibre (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
          (nerveEquiv.symm c)).app _ a)) ≅ pairValue hi hM) :
    (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map
        (familyOver.mappedHom (supportedLevelMap (φ ≫ j) hi) (supportedLevelMap_snd (φ ≫ j) hi)
          hA hA (rightAct σ₀ A)) =
      b.hom ≫ pairScalars hi hM hind t ≫ b.inv := by
  let R := levelAlgebra j (e.obj c)
  obtain ⟨F, hFe, hF, hFσ⟩ := exists_pointModules_scalarEnd (hq := hq) (levelBase_app_eq (j := j) hφ₀ c)
  have : F.IsEquivalence := hFe
  have h₀ : F.map σ₀ = scalarEnd t _ := by
    let J := mapHo (moduleToFibre (levelBase_app_eq (j := j) hφ₀ c))
    have : (familyOver.colourFibre hq (levelBase (φ ≫ j)) (nerveEquiv.symm c)).IsEquivalence :=
      familyOver.isEquivalence_colourFibre _
    have : (F ⋙ J).IsEquivalence := hF ▸ this
    have : J.IsEquivalence := Functor.isEquivalence_of_comp_left F J
    exact Functor.map_eq_of_map_conj (H := J) hF (fun X => scalarEnd t X)
      (fun f => scalarEnd_naturality t f) ν hσ
  obtain ⟨M₀, hM₀, hFA₀, ha₀⟩ := exists_levelMember_eq hφ₀ hA hF
  have hy : F.map (rightAct σ₀ A) = eqToHom hFA₀ ≫
      hoClass (t • DGModule.homId M₀.toDGModule) ≫ eqToHom hFA₀.symm := by
    rw [hFσ t σ₀ h₀ A, ← scalarEnd_moduleObject]
    exact scalarEnd_eq_conj t (eqToIso hFA₀)
  obtain ⟨h, h', e₁⟩ := exists_map_mappedHom_eq hφ₀ hi hA hA hF hM₀ hM₀ hFA₀ hFA₀ ha₀ ha₀ _ _ hy
  refine e₁.trans ?_
  have hc := pairScalars_comm hi hM₀ hM hind t (eqToHom h' ≫ b.hom)
  exact ((cancel_mono b.hom).1 (by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (congrArg (eqToHom h ≫ ·) hc).trans ?_
    simp))

end DerivedGeometry.Prestack

end
