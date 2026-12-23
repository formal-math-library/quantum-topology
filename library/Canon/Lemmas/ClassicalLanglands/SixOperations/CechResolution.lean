import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Čech resolutions of modules over a sheaf of rings

For finitely many opens covering a space, the ordered Čech complex of a sheaf of modules over any
sheaf of rings, for example a D-module, resolves it: over an open inside one member of the cover
the complex of sections is contractible.

## Main results

* `ClassicalLanglands.cech_exact_succ`, `ClassicalLanglands.cech_exact_augmentation`,
  `ClassicalLanglands.mono_cechAug`: the augmented Čech complex is exact.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Sections over an open, as abelian groups. -/
def sectionsAt (W : Opens X) : SheafOfModules.{u} R ⥤ Ab.{u} :=
  SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)

instance (W : Opens X) : (sectionsAt (R := R) W).Additive where
  map_add := rfl

instance (W : Opens X) : PreservesFiniteLimits (sectionsAt (R := R) W) := by
  unfold sectionsAt; infer_instance

lemma resHom_self (M : SheafOfModules.{u} R) {V : Opens X} (h : V ≤ V) (x : M.val.obj (op V)) :
    resHom M h x = x := by
  change M.val.presheaf.map (homOfLE h).op x = x
  rw [Subsingleton.elim (homOfLE h).op (𝟙 _), CategoryTheory.Functor.map_id]
  rfl

/-- A complex of modules is exact if cycles are boundaries near every point. -/
theorem exact_of_locally_exact (S : ShortComplex (SheafOfModules.{u} R))
    (h : ∀ (U : Opens X) (s : S.X₂.val.obj (op U)), S.g.val.app (op U) s = 0 → ∀ x ∈ U,
      ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧
        ∃ t : S.X₁.val.obj (op V), S.f.val.app (op V) t = resHom S.X₂ hV s) :
    S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
  let i := kernel.ι S.g
  refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    ((SheafOfModules.toSheaf R).map (kernel.lift S.g S.f S.zero))).1 ?_
  refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U s x hx ↦ ?_
  have hs : S.g.val.app (op U) (i.val.app (op U) s) = 0 :=
    congr(($(kernel.condition S.g)).val.app (op U) s)
  obtain ⟨V, hV, hxV, t, ht⟩ := h U (i.val.app (op U) s) hs x hx
  refine ⟨V, hV, ⟨t, ?_⟩, hxV⟩
  have hi : Function.Injective ((sectionsAt V).map i) :=
    (AddCommGrpCat.mono_iff_injective _).1 ((sectionsAt V).map_mono i)
  refine hi ?_
  refine ((congr(($(kernel.lift_ι S.g S.f S.zero)).val.app (op V) t)).trans ht).trans ?_
  exact (PresheafOfModules.naturality_apply i.val (homOfLE hV).op s).symm

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → Opens X) (M : SheafOfModules.{u} R)

omit [LinearOrder ι] [Fintype ι] in
variable (R) in
/-- The extensions from the intersections of the `U i`, `i ∈ s`, as functors. -/
def cechFunctorSystem : Finset ι ⥤ SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj s := extendFromOpen (s.inf U) R
  map {_ _} h := extendFromOpenMap R (Finset.inf_mono h.le)
  map_id s := NatTrans.ext <| funext fun M ↦ SheafOfModules.hom_ext <| PresheafOfModules.hom_ext
    fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun (x : M.val.obj (op (s.inf U ⊓ W.unop))) ↦
      resHom_self M _ x
  map_comp {_ _ _} h h' := NatTrans.ext <| funext fun M ↦ SheafOfModules.hom_ext <|
    PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (resHom_resHom M (inf_le_inf_right W.unop (Finset.inf_mono h'.le))
        (inf_le_inf_right W.unop (Finset.inf_mono h.le)) x).symm

/-- The Čech system of a module. -/
abbrev cechSys : Finset ι ⥤ SheafOfModules.{u} R := (cechFunctorSystem R U).flip.obj M

/-- The ordered Čech complex of a module. -/
abbrev cech : CochainComplex (SheafOfModules.{u} R) ℕ := FinsetComplex.complex (cechSys U M)

/-- The map from the module to the component of the empty set. -/
abbrev cechUnitEmpty : M ⟶ (cechSys U M).obj ∅ :=
  (extendFromOpenUnit ((∅ : Finset ι).inf U) R).app M

/-- The augmentation of the Čech complex. -/
def cechAug : M ⟶ (cech U M).X 0 :=
  cechUnitEmpty U M ≫ FinsetComplex.augmentation (cechSys U M)

lemma cechAug_comp_d : cechAug U M ≫ (cech U M).d 0 1 = 0 := by
  have h : FinsetComplex.augmentation (cechSys U M) ≫ (cech U M).d 0 1 = 0 :=
    (congrArg (FinsetComplex.augmentation (cechSys U M) ≫ ·)
      (FinsetComplex.complex_d _ 0)).trans (FinsetComplex.augmentation_comp_d _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans comp_zero)

/-- The Čech system of sections over `W`. -/
abbrev sectionsSys (W : Opens X) : Finset ι ⥤ Ab.{u} := cechSys U M ⋙ sectionsAt W

omit [Fintype ι] in
/-- If `W` lies in `U j`, inserting `j` does not change the sections over `W`. -/
lemma isIso_trans_sectionsSys {W : Opens X} {j : ι} (hj : W ≤ U j) (s : Finset ι) :
    IsIso (FinsetComplex.trans (sectionsSys U M W) (Finset.subset_insert j s)) := by
  have hle : s.inf U ⊓ W ≤ (insert j s).inf U ⊓ W := by
    rw [Finset.inf_insert]
    exact le_inf (le_inf (inf_le_right.trans hj) inf_le_left) inf_le_right
  refine ⟨AddCommGrpCat.ofHom (resHom M hle), ?_, ?_⟩
  · exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : M.val.obj (op (s.inf U ⊓ W))) ↦
      (resHom_resHom M _ _ x).trans (resHom_self M _ x))
  · exact AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun (x : M.val.obj (op ((insert j s).inf U ⊓ W))) ↦
        (resHom_resHom M _ _ x).trans (resHom_self M _ x))

omit [LinearOrder ι] [Fintype ι] in
/-- The unit is bijective on the component of the empty set. -/
lemma bijective_unit_empty (W : Opens X) :
    Function.Bijective ((sectionsAt W).map
      ((extendFromOpenUnit ((∅ : Finset ι).inf U) R).app M)) := by
  have hle : W ≤ (∅ : Finset ι).inf U ⊓ W := le_inf (by simp) le_rfl
  refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦ resHom M hle y, fun x ↦ ?_, fun y ↦ ?_⟩ <;>
  · exact (resHom_resHom M _ _ _).trans (resHom_self M _ _)

/-- The sections of the Čech complex are the complex of the sections. -/
abbrev sectionsComplexIso (W : Opens X) :
    ((sectionsAt W).mapHomologicalComplex _).obj (cech U M) ≅
      FinsetComplex.complex (sectionsSys U M W) :=
  FinsetComplex.mapIso (cechSys U M) (sectionsAt W)

variable {U}

/-- Exactness of the Čech complex in positive degrees. -/
theorem cech_exact_succ (hU : ⨆ i, U i = ⊤) (n : ℕ) :
    ((cech U M).sc' n (n + 1) (n + 1 + 1)).Exact := by
  refine exact_of_locally_exact _ fun W s hs x hx ↦ ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : Opens X) from trivial))
  let V := W ⊓ U j
  refine ⟨V, inf_le_left, ⟨hx, hj⟩, ?_⟩
  have : ∀ t, IsIso (FinsetComplex.trans (sectionsSys U M V) (Finset.subset_insert j t)) :=
    isIso_trans_sectionsSys U M inf_le_right
  let e := sectionsComplexIso U M V
  let s' := resHom ((cech U M).X (n + 1)) (inf_le_left : V ≤ W) s
  have hs' : (sectionsAt V).map ((cech U M).d (n + 1) (n + 1 + 1)) s' = 0 :=
    (PresheafOfModules.naturality_apply ((cech U M).d (n + 1) (n + 1 + 1)).val
      (homOfLE (inf_le_left : V ≤ W)).op s).trans ((congrArg _ hs).trans (map_zero _))
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp
    (FinsetComplex.exact_succ (sectionsSys U M V) j n) (e.hom.f (n + 1) s') (by
      change FinsetComplex.d (sectionsSys U M V) (n + 1) (e.hom.f (n + 1) s') = 0
      rw [← FinsetComplex.complex_d]
      refine (ConcreteCategory.congr_hom (e.hom.comm (n + 1) (n + 1 + 1)) s').trans ?_
      exact (congrArg (fun z ↦ e.hom.f _ z) hs').trans (map_zero (e.hom.f _).hom))
  refine ⟨e.inv.f n y, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.f (n + 1))).injective
  refine (ConcreteCategory.congr_hom (e.hom.comm n (n + 1)).symm (e.inv.f n y)).trans ?_
  change (FinsetComplex.complex (sectionsSys U M V)).d n (n + 1) (e.hom.f n (e.inv.f n y)) = _
  rw [FinsetComplex.complex_d,
    show e.hom.f n (e.inv.f n y) = y from
      ConcreteCategory.congr_hom (congr(($(e.inv_hom_id)).f n)) y]
  exact hy

/-- The sections of the augmentation. -/
lemma sections_cechAug (W : Opens X) :
    (sectionsAt W).map (cechAug U M) ≫ (sectionsComplexIso U M W).hom.f 0 =
      (sectionsAt W).map (cechUnitEmpty U M) ≫
        FinsetComplex.augmentation (sectionsSys U M W) := by
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  congr 1
  refine Pi.hom_ext _ _ fun s ↦ ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (piComparison_comp_π (sectionsAt W)
    (fun t : FinsetComplex.Simplex ι 0 ↦ (cechSys U M).obj t.1) s))).trans ?_
  refine ((sectionsAt W).map_comp _ _).symm.trans ((congrArg (sectionsAt W).map ?_).trans
    (Pi.lift_π (fun t : FinsetComplex.Simplex ι 0 ↦
      FinsetComplex.trans (sectionsSys U M W) (Finset.empty_subset t.1)) s).symm)
  exact Pi.lift_π (fun t : FinsetComplex.Simplex ι 0 ↦
    FinsetComplex.trans (cechSys U M) (Finset.empty_subset t.1)) s

/-- The Čech complex resolves the module in degree zero. -/
theorem cech_exact_augmentation (hU : ⨆ i, U i = ⊤) :
    (ShortComplex.mk (cechAug U M) _ (cechAug_comp_d U M)).Exact := by
  refine exact_of_locally_exact _ fun W s hs x hx ↦ ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : Opens X) from trivial))
  let V := W ⊓ U j
  refine ⟨V, inf_le_left, ⟨hx, hj⟩, ?_⟩
  have : ∀ t, IsIso (FinsetComplex.trans (sectionsSys U M V) (Finset.subset_insert j t)) :=
    isIso_trans_sectionsSys U M inf_le_right
  let e := sectionsComplexIso U M V
  let s' := resHom ((cech U M).X 0) (inf_le_left : V ≤ W) s
  have hs' : (sectionsAt V).map ((cech U M).d 0 1) s' = 0 :=
    (PresheafOfModules.naturality_apply ((cech U M).d 0 1).val
      (homOfLE (inf_le_left : V ≤ W)).op s).trans ((congrArg _ hs).trans (map_zero _))
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp
    (FinsetComplex.exact_augmentation (sectionsSys U M V) j) (e.hom.f 0 s') (by
      change FinsetComplex.d (sectionsSys U M V) 0 (e.hom.f 0 s') = 0
      rw [← FinsetComplex.complex_d]
      refine (ConcreteCategory.congr_hom (e.hom.comm 0 1) s').trans ?_
      exact (congrArg (fun z ↦ e.hom.f _ z) hs').trans (map_zero (e.hom.f _).hom))
  obtain ⟨z, rfl⟩ := (bijective_unit_empty U M V).2 y
  refine ⟨z, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.f 0)).injective
  exact (ConcreteCategory.congr_hom (sections_cechAug M V) z).trans hy

/-- The augmentation of the Čech complex is a monomorphism. -/
theorem mono_cechAug (hU : ⨆ i, U i = ⊤) : Mono (cechAug U M) := by
  refine Preadditive.mono_of_cancel_zero _ fun {N} φ hφ ↦ ?_
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun y ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩ (fun j ↦ W.unop ⊓ U j) W.unop
    (fun j ↦ homOfLE inf_le_left)
    (fun x hx ↦ by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : Opens X) from trivial))
      exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩) _ _ fun j ↦ ?_
  let V := W.unop ⊓ U j
  have : ∀ t, IsIso (FinsetComplex.trans (sectionsSys U M V) (Finset.subset_insert j t)) :=
    isIso_trans_sectionsSys U M inf_le_right
  have hinj : Function.Injective (FinsetComplex.augmentation (sectionsSys U M V)) :=
    Function.LeftInverse.injective (g := FinsetComplex.contractionZero (sectionsSys U M V) j)
      fun z ↦ ConcreteCategory.congr_hom
        (FinsetComplex.augmentation_comp_contractionZero (sectionsSys U M V) j) z
  have hinj' : Function.Injective ((sectionsAt V).map (cechAug U M) ≫
      (sectionsComplexIso U M V).hom.f 0) := by
    rw [sections_cechAug]
    exact hinj.comp (bijective_unit_empty U M V).1
  refine (PresheafOfModules.naturality_apply φ.val (homOfLE (inf_le_left : V ≤ W.unop)).op y).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply (0 : N ⟶ M).val
      (homOfLE (inf_le_left : V ≤ W.unop)).op y))
  refine hinj' ?_
  change (sectionsComplexIso U M V).hom.f 0 ((φ ≫ cechAug U M).val.app (op V) _) =
    (sectionsComplexIso U M V).hom.f 0 (((0 : N ⟶ M) ≫ cechAug U M).val.app (op V) _)
  rw [hφ, zero_comp]

end ClassicalLanglands
