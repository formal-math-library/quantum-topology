import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The Čech complex is a resolution

For finitely many opens covering `X`, the augmented Čech complex of sheaves of a module is exact:
over an open contained in one member of the cover it is contractible. The resolution is given
as a quasi-isomorphism of complexes indexed by the integers.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- A complex of modules is exact if cycles are boundaries near every point. -/
theorem exact_of_locally_exact (S : ShortComplex X.Modules)
    (h : ∀ (U : X.Opens) (s : Γ(S.X₂, U)), S.g.app U s = 0 → ∀ x ∈ U,
      ∃ (V : X.Opens) (hV : V ≤ U), x ∈ V ∧ ∃ t : Γ(S.X₁, V), S.f.app V t = S.X₂.res hV s) :
    S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  refine epi_of_locally_surjective _ fun U s x hx ↦ ?_
  let i := kernel.ι S.g
  have hs : S.g.app U (i.app U s) = 0 := congr(($(kernel.condition S.g)).app U s)
  obtain ⟨V, hV, hxV, t, ht⟩ := h U (i.app U s) hs x hx
  refine ⟨V, hV, hxV, t, app_injective_of_mono i V ?_⟩
  rw [← res_app i hV s, ← ht]
  exact congr(($(kernel.lift_ι S.g S.f S.zero)).app V t)

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens) (M : X.Modules)

/-- The Čech system of sections over an open `W`. -/
abbrev cechSectionsSystem (W : X.Opens) : Finset ι ⥤ Ab.{u} :=
  cechSystem U M ⋙ openSectionsFunctor W

omit [Fintype ι] in
/-- If `W` lies in `U j`, inserting `j` does not change the sections over `W`. -/
lemma isIso_trans_cechSectionsSystem {W : X.Opens} {j : ι} (hj : W ≤ U j) (s : Finset ι) :
    IsIso (FinsetComplex.trans (cechSectionsSystem U M W) (Finset.subset_insert j s)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hle : s.inf U ⊓ W ≤ (insert j s).inf U ⊓ W := by
    rw [Finset.inf_insert]
    exact le_inf (le_inf (inf_le_right.trans hj) inf_le_left) inf_le_right
  have hm : (insert j s).inf U ≤ s.inf U := Finset.inf_mono (Finset.subset_insert j s)
  constructor
  · intro x y hxy
    apply (extendEquiv (s.inf U) M W).injective
    have h := congrArg (extendEquiv ((insert j s).inf U) M W) hxy
    change extendEquiv _ M W ((extendMap hm M).app W x) =
      extendEquiv _ M W ((extendMap hm M).app W y) at h
    rw [extendEquiv_map, extendEquiv_map] at h
    exact res_injective_of_le _ hle h
  · intro y
    refine ⟨(extendEquiv (s.inf U) M W).symm (M.res hle (extendEquiv _ M W y)),
      (extendEquiv ((insert j s).inf U) M W).injective ?_⟩
    change extendEquiv _ M W ((extendMap hm M).app W _) = _
    rw [extendEquiv_map, AddEquiv.apply_symm_apply, res_res]
    exact res_self _

omit [LinearOrder ι] [Fintype ι] in
/-- The augmentation from `M` is bijective on the component of the empty set. -/
lemma bijective_extendUnit_empty (W : X.Opens) :
    Function.Bijective ((extendUnit ((∅ : Finset ι).inf U) M).app W) := by
  have hle : W ≤ (∅ : Finset ι).inf U ⊓ W := le_inf (by simp) le_rfl
  constructor
  · intro x y hxy
    have h := congrArg (extendEquiv _ M W) hxy
    rw [extendEquiv_unit, extendEquiv_unit] at h
    exact res_injective_of_le _ hle h
  · intro y
    refine ⟨M.res hle (extendEquiv _ M W y), (extendEquiv _ M W).injective ?_⟩
    rw [extendEquiv_unit, res_res]
    exact res_self _

/-- The sections of the Čech complex commute with products. -/
abbrev cechObjEquiv (W : X.Opens) (n : ℕ) :
    Γ((cechComplex U M).X n, W) ≅ FinsetComplex.obj (cechSectionsSystem U M W) n :=
  PreservesProduct.iso (openSectionsFunctor W)
    fun s : FinsetComplex.Simplex ι n ↦ (cechSystem U M).obj s.1

lemma cechObjEquiv_d (W : X.Opens) (n : ℕ) (x : Γ((cechComplex U M).X n, W)) :
    (cechObjEquiv U M W (n + 1)).hom (((cechComplex U M).d n (n + 1)).app W x) =
      FinsetComplex.d (cechSectionsSystem U M W) n ((cechObjEquiv U M W n).hom x) := by
  have h := (FinsetComplex.mapIso (cechSystem U M) (openSectionsFunctor W)).hom.comm n (n + 1)
  have h' := ConcreteCategory.congr_hom h x
  rw [FinsetComplex.complex_d] at h'
  exact h'.symm

variable {U}

/-- The Čech complex of sheaves is exact in positive degrees. -/
theorem exact_cechComplex (hU : ⨆ i, U i = ⊤) (n : ℕ) :
    ((cechComplex U M).sc' n (n + 1) (n + 1 + 1)).Exact := by
  refine exact_of_locally_exact _ fun W s hs x hx ↦ ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
  let V := W ⊓ U j
  refine ⟨V, inf_le_left, ⟨hx, hj⟩, ?_⟩
  have : ∀ t, IsIso (FinsetComplex.trans (cechSectionsSystem U M V) (Finset.subset_insert j t)) :=
    isIso_trans_cechSectionsSystem U M inf_le_right
  have hex := (ShortComplex.ab_exact_iff _).mp
    (FinsetComplex.exact_succ (cechSectionsSystem U M V) j n)
  have hs' : ((cechComplex U M).d (n + 1) (n + 1 + 1)).app V
      (((cechComplex U M).X (n + 1)).res (inf_le_left : V ≤ W) s) = 0 := by
    rw [← res_app]
    exact (congrArg _ hs).trans (map_zero _)
  obtain ⟨y, hy⟩ := hex ((cechObjEquiv U M V (n + 1)).hom
      (((cechComplex U M).X (n + 1)).res (inf_le_left : V ≤ W) s))
    ((cechObjEquiv_d U M V (n + 1) _).symm.trans ((congrArg _ hs').trans (map_zero _)))
  refine ⟨(cechObjEquiv U M V n).inv y, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (cechObjEquiv U M V (n + 1)).hom).injective
  refine (cechObjEquiv_d U M V n _).trans ?_
  rw [Iso.inv_hom_id_apply]
  exact hy

lemma cechObjEquiv_augmentation (W : X.Opens) (x : Γ(M, W)) :
    (cechObjEquiv U M W 0).hom ((cechAugmentation U M).app W x) =
      FinsetComplex.augmentation (cechSectionsSystem U M W)
        ((extendUnit ((∅ : Finset ι).inf U) M).app W x) := by
  apply (Concrete.productEquiv _).injective
  funext s
  rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  refine (congr($(piComparison_comp_π (openSectionsFunctor W)
    (fun s : FinsetComplex.Simplex ι 0 ↦ (cechSystem U M).obj s.1) s)
      ((cechAugmentation U M).app W x))).trans ?_
  have h1 : cechAugmentation U M ≫ Pi.π (fun s : FinsetComplex.Simplex ι 0 ↦
      (cechSystem U M).obj s.1) s = extendUnit ((∅ : Finset ι).inf U) M ≫
        FinsetComplex.trans (cechSystem U M) (Finset.empty_subset s.1) := by
    simp [cechAugmentation, FinsetComplex.augmentation]
  have h2 : FinsetComplex.augmentation (cechSectionsSystem U M W) ≫ Pi.π _ s =
      FinsetComplex.trans (cechSectionsSystem U M W) (Finset.empty_subset s.1) := by
    simp [FinsetComplex.augmentation]
  exact (congr(($h1).app W x)).trans (ConcreteCategory.congr_hom h2 _).symm

/-- The Čech complex resolves `M` in degree zero. -/
theorem exact_cechAugmentation (hU : ⨆ i, U i = ⊤) :
    (ShortComplex.mk (cechAugmentation U M) _ (cechAugmentation_comp_d U M)).Exact ∧
      Mono (cechAugmentation U M) := by
  constructor
  · refine exact_of_locally_exact _ fun W s hs x hx ↦ ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
    let V := W ⊓ U j
    refine ⟨V, inf_le_left, ⟨hx, hj⟩, ?_⟩
    have : ∀ t, IsIso (FinsetComplex.trans (cechSectionsSystem U M V)
        (Finset.subset_insert j t)) := isIso_trans_cechSectionsSystem U M inf_le_right
    have hex := (ShortComplex.ab_exact_iff _).mp
      (FinsetComplex.exact_augmentation (cechSectionsSystem U M V) j)
    have hs' : ((cechComplex U M).d 0 1).app V
        (((cechComplex U M).X 0).res (inf_le_left : V ≤ W) s) = 0 := by
      rw [← res_app]
      exact (congrArg _ hs).trans (map_zero _)
    obtain ⟨y, hy⟩ := hex ((cechObjEquiv U M V 0).hom
        (((cechComplex U M).X 0).res (inf_le_left : V ≤ W) s))
      ((cechObjEquiv_d U M V 0 _).symm.trans ((congrArg _ hs').trans (map_zero _)))
    obtain ⟨z, rfl⟩ := (bijective_extendUnit_empty U M V).2 y
    refine ⟨z, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (cechObjEquiv U M V 0).hom).injective
    exact (cechObjEquiv_augmentation M V z).trans hy
  · refine Preadditive.mono_of_cancel_zero _ fun {N} φ hφ ↦ hom_ext _ _ fun W ↦ ?_
    ext y
    let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
    refine F.eq_of_locally_eq' (fun j ↦ W ⊓ U j) W (fun j ↦ homOfLE inf_le_left)
      (fun x hx ↦ by
        obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
        exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩) _ _ fun j ↦ ?_
    let V := W ⊓ U j
    have : ∀ t, IsIso (FinsetComplex.trans (cechSectionsSystem U M V)
        (Finset.subset_insert j t)) := isIso_trans_cechSectionsSystem U M inf_le_right
    change M.res (inf_le_left : V ≤ W) (φ.app W y) =
      M.res (inf_le_left : V ≤ W) ((0 : N ⟶ M).app W y)
    rw [res_app, res_app]
    apply (bijective_extendUnit_empty U M V).1
    have hinj : Function.Injective (FinsetComplex.augmentation (cechSectionsSystem U M V)) :=
      Function.LeftInverse.injective (g := FinsetComplex.contractionZero (cechSectionsSystem U M V) j)
        fun z ↦ ConcreteCategory.congr_hom
          (FinsetComplex.augmentation_comp_contractionZero (cechSectionsSystem U M V) j) z
    apply hinj
    rw [← cechObjEquiv_augmentation, ← cechObjEquiv_augmentation]
    congr 1
    exact (congr(($hφ).app V (N.res (inf_le_left : V ≤ W) y))).trans (map_zero _).symm

variable (U)

/-- The Čech complex indexed by the integers. -/
def cechCochainComplex : CochainComplex X.Modules ℤ :=
  (cechComplex U M).extend ComplexShape.embeddingUpNat

instance isStrictlyGE_cechCochainComplex : (cechCochainComplex U M).IsStrictlyGE 0 := by
  dsimp [cechCochainComplex]
  infer_instance

/-- The augmentation as a map of complexes indexed by the natural numbers. -/
def cechResolutionHom : (CochainComplex.single₀ X.Modules).obj M ⟶ cechComplex U M :=
  ((cechComplex U M).fromSingle₀Equiv M).symm
    ⟨cechAugmentation U M, cechAugmentation_comp_d U M⟩

/-- The augmentation as a map of complexes indexed by the integers. -/
def cechResolution : (CochainComplex.singleFunctor X.Modules 0).obj M ⟶ cechCochainComplex U M :=
  (HomologicalComplex.extendSingleIso _ _ _ _ (by simp)).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map (cechResolutionHom U M)

variable {U}

theorem quasiIso_cechResolutionHom (hU : ⨆ i, U i = ⊤) : QuasiIso (cechResolutionHom U M) := by
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 (exact_cechAugmentation M hU)
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
          simp only [cechResolutionHom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _).symm)
        (by simp)
    all_goals simp
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      exact exact_cechComplex M hU n
    · apply CochainComplex.exactAt_succ_single_obj

theorem quasiIso_cechResolution (hU : ⨆ i, U i = ⊤) : QuasiIso (cechResolution U M) := by
  have := quasiIso_cechResolutionHom M hU
  have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor X.Modules).map (cechResolutionHom U M)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 this
  dsimp only [cechResolution]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
