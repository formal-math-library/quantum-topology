/-
Cohomology of a quasi-coherent module through two affine opens.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Cohomology through two affine opens

For a separated scheme over `Spec A` that is the union of two affine opens `U₀`, `U₁`, the first
cohomology of a quasi-coherent module is the cokernel of the Čech difference
`(p, q) ↦ p| - q|` into the sections over `U₀ ⊓ U₁`, and the kernel of the difference consists of
the global sections.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.twoCechDiff`: the Čech difference.
* `AlgebraicGeometry.Scheme.Modules.cohomologyOneEquivTwoCech`: `H¹` is its cokernel.
* `AlgebraicGeometry.Scheme.Modules.sectionsEquivKerTwoCech`: the global sections are its kernel.
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)

lemma res_base_smul {W V : X.Opens} (h : V ≤ W) (a : A) (x : Γ(M, W)) :
    M.res h (baseToSections f W a • x) = baseToSections f V a • M.res h x := by
  rw [res_smul, baseToSections_res]

/-- The structure sheaf is quasi-coherent. -/
theorem isQuasicoherent_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).2 fun U hU ↦ ⟨fun g s ↦ ?_, fun g t ht ↦ ?_⟩
  all_goals have := hU.isLocalization_basicOpen g
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g (show Γ(X, X.basicOpen g) from s)
    exact ⟨n, a, ha.symm.trans (mul_comm _ _)⟩
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Γ(X, X.basicOpen g)) g
      (show algebraMap Γ(X, U) Γ(X, X.basicOpen g) (show Γ(X, U) from t) = algebraMap _ _ 0 from
        ht.trans (map_zero _).symm)
    exact ⟨n, hn.trans (mul_zero _)⟩

variable (U₀ U₁ : X.Opens)

/-- The Čech difference `(p, q) ↦ p| - q|` of two opens, linear over the base. -/
def twoCechDiff :
    letI := sectionsModuleOver f M
    Γ(M, U₀) × Γ(M, U₁) →ₗ[A] Γ(M, U₀ ⊓ U₁) :=
  letI := sectionsModuleOver f M
  { toFun := fun p ↦ M.res inf_le_left p.1 - M.res inf_le_right p.2
    map_add' := fun p q ↦ by
      simp only [res, Prod.fst_add, Prod.snd_add, map_add]
      abel
    map_smul' := fun a p ↦ by
      change M.res (inf_le_left : U₀ ⊓ U₁ ≤ U₀) (baseToSections f U₀ a • p.1) -
          M.res (inf_le_right : U₀ ⊓ U₁ ≤ U₁) (baseToSections f U₁ a • p.2) =
        baseToSections f (U₀ ⊓ U₁) a • (M.res (inf_le_left : U₀ ⊓ U₁ ≤ U₀) p.1 -
          M.res (inf_le_right : U₀ ⊓ U₁ ≤ U₁) p.2)
      rw [res_base_smul, res_base_smul, smul_sub] }

lemma twoCechDiff_apply (p : Γ(M, U₀) × Γ(M, U₁)) :
    letI := sectionsModuleOver f M
    twoCechDiff f M U₀ U₁ p = M.res inf_le_left p.1 - M.res inf_le_right p.2 :=
  rfl

section TermEquiv

variable {ι : Type} (U : ι → X.Opens)

/-- The term of the Čech system at `s` is the module of sections over `W = U_s`. -/
def cechTermLinearEquiv (s : Finset ι) {W : X.Opens} (hW : s.inf U = W) :
    letI := sectionsModuleOver f M
    (cechModuleSystem f U M).obj s ≃ₗ[A] Γ(M, W) :=
  letI := sectionsModuleOver f M
  { toFun := fun x ↦ M.res hW.ge (cechTermEquiv f U M s x)
    invFun := fun y ↦ (cechTermEquiv f U M s).symm (M.res hW.le y)
    left_inv := fun x ↦ by simp [res_res]
    right_inv := fun y ↦ by simp [res_res]
    map_add' := fun x y ↦ by simp [res]
    map_smul' := fun a x ↦ by
      rw [cechTermEquiv_smul, res_base_smul]
      rfl }

end TermEquiv

variable {U₀ U₁}

section Cohomology

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
variable [X.IsSeparated] [M.IsQuasicoherent]

/-- **`H¹` through two affine opens.** For `X = U₀ ⊔ U₁` with both opens affine, `H¹(X, M)` is the
cokernel of the Čech difference. -/
def cohomologyOneEquivTwoCech (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤) :
    letI := sectionsModuleOver f M
    (Γ(M, U₀ ⊓ U₁) ⧸ LinearMap.range (twoCechDiff f M U₀ U₁)) ≃ₗ[A] cohomologyModule f M 1 :=
  letI := sectionsModuleOver f M
  let U : Fin 2 → X.Opens := ![U₀, U₁]
  have hU : ⨆ i, U i = ⊤ :=
    eq_top_iff.2 (hcov ▸ sup_le (le_iSup U 0) (le_iSup U 1))
  have haff : ∀ i, IsAffineOpen (U i) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  let S := K.sc' 0 1 2
  have hg : S.g = 0 := by
    have : IsEmpty (FinsetComplex.Simplex (Fin 2) 2) := ⟨fun s ↦ by
      have := s.1.card_le_univ
      have := s.2
      simp at *
      omega⟩
    exact (((IsZero.iff_id_eq_zero _).2
      (Pi.hom_ext _ _ fun s ↦ isEmptyElim s)) : IsZero S.X₃).eq_of_tgt _ _
  let t₀ : FinsetComplex.Simplex (Fin 2) 1 := ⟨Finset.univ, rfl⟩
  let : Unique (FinsetComplex.Simplex (Fin 2) 1) :=
    ⟨⟨t₀⟩, fun s ↦ Subtype.ext (Finset.eq_univ_of_card _ s.2)⟩
  have hW : Finset.univ.inf U = U₀ ⊓ U₁ := by
    simp [Fin.univ_succ, U]
  let e : S.X₂ ≃ₗ[A] Γ(M, U₀ ⊓ U₁) :=
    ((ModuleCat.piIsoPi (fun s : FinsetComplex.Simplex (Fin 2) 1 ↦
      (cechModuleSystem f U M).obj s.1)).toLinearEquiv.trans (LinearEquiv.piUnique A _)).trans
        (cechTermLinearEquiv f M U Finset.univ hW)
  have hrange : (LinearMap.range S.f.hom).map e.toLinearMap =
      LinearMap.range (twoCechDiff f M U₀ U₁) := by
    have hle₀ : U₀ ≤ (Finset.univ.erase (1 : Fin 2)).inf U :=
      Finset.le_inf fun i hi ↦ by
        obtain rfl : i = 0 := by
          have := Finset.ne_of_mem_erase hi
          omega
        exact le_rfl
    have hle₁ : U₁ ≤ (Finset.univ.erase (0 : Fin 2)).inf U :=
      Finset.le_inf fun i hi ↦ by
        obtain rfl : i = 1 := by
          have := Finset.ne_of_mem_erase hi
          omega
        exact le_rfl
    let p (x : S.X₁) : Γ(M, U₀) := M.res hle₀ (cechTermEquiv f U M _
      (FinsetComplex.proj (cechModuleSystem f U M) 0 (Finset.univ.erase 1) x))
    let q (x : S.X₁) : Γ(M, U₁) := M.res hle₁ (cechTermEquiv f U M _
      (FinsetComplex.proj (cechModuleSystem f U M) 0 (Finset.univ.erase 0) x))
    have hd (x : S.X₁) : e (S.f x) = -twoCechDiff f M U₀ U₁ (p x, q x) := by
      have hf : S.f = FinsetComplex.d (cechModuleSystem f U M) 0 :=
        FinsetComplex.complex_d (cechModuleSystem f U M) 0
      have h := congr($(FinsetComplex.d_proj (cechModuleSystem f U M) 0
        (t := Finset.univ) (by simp)) x)
      rw [Fin.sum_univ_two] at h
      have hs₀ : FinsetComplex.sign (0 : Fin 2) Finset.univ = 1 := by decide
      have hs₁ : FinsetComplex.sign (1 : Fin 2) Finset.univ = -1 := by decide
      simp only [hs₀, hs₁, one_smul, neg_smul, ← sub_eq_add_neg] at h
      have hproj (y : S.X₂) :
          e y = M.res hW.ge (cechTermEquiv f U M Finset.univ
            (FinsetComplex.proj (cechModuleSystem f U M) 1 Finset.univ y)) := by
        have hπ := ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype
          (fun s : FinsetComplex.Simplex (Fin 2) 1 ↦ (cechModuleSystem f U M).obj s.1) t₀) y
        simp only [FinsetComplex.proj, Finset.card_univ, Fintype.card_fin, ↓reduceDIte]
        exact congr(M.res _ (cechTermEquiv f U M _ $hπ))
      rw [hf, hproj]
      refine (congr(M.res hW.ge (cechTermEquiv f U M Finset.univ $h))).trans ?_
      rw [twoCechDiff_apply, neg_sub]
      simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.comp_apply, map_sub]
      rw [cechTermEquiv_trans, cechTermEquiv_trans]
      simp only [res]
      change M.res _ (M.res _ _) - M.res _ (M.res _ _) =
        M.res _ (M.res _ _) - M.res _ (M.res _ _)
      rw [res_res, res_res, res_res, res_res]
    have hsurj (a : Γ(M, U₀)) (b : Γ(M, U₁)) : ∃ x : S.X₁, p x = a ∧ q x = b := by
      let Z (s : FinsetComplex.Simplex (Fin 2) 0) : Γ(M, s.1.inf U) :=
        if h : (0 : Fin 2) ∈ s.1 then M.res (Finset.inf_le h) a
        else M.res (Finset.inf_le (show (1 : Fin 2) ∈ s.1 by
          obtain ⟨i, hi⟩ := Finset.card_eq_one.1 s.2
          rw [hi] at h ⊢
          fin_cases i <;> simp_all)) b
      let x : S.X₁ := (ModuleCat.piIsoPi (fun s : FinsetComplex.Simplex (Fin 2) 0 ↦
        (cechModuleSystem f U M).obj s.1)).inv fun s ↦ (cechTermEquiv f U M s.1).symm (Z s)
      have hx (s : Finset (Fin 2)) (hs : s.card = 1) :
          cechTermEquiv f U M s (FinsetComplex.proj (cechModuleSystem f U M) 0 s x) =
            Z ⟨s, hs⟩ := by
        simp only [FinsetComplex.proj, hs, ↓reduceDIte]
        refine (congrArg (cechTermEquiv f U M s) (ConcreteCategory.congr_hom
          (ModuleCat.piIsoPi_inv_kernel_ι
            (fun s : FinsetComplex.Simplex (Fin 2) 0 ↦ (cechModuleSystem f U M).obj s.1)
              ⟨s, hs⟩) _)).trans ?_
        exact AddEquiv.apply_symm_apply _ _
      refine ⟨x, ?_, ?_⟩
      · change M.res _ _ = a
        rw [hx _ (by decide)]
        simp only [Z]
        rw [dif_pos (by decide)]
        exact (res_res _ _ _).trans (res_self a)
      · change M.res _ _ = b
        rw [hx _ (by decide)]
        simp only [Z]
        rw [dif_neg (by decide)]
        exact (res_res _ _ _).trans (res_self b)
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨-(p x, q x), (map_neg _ _).trans (hd x).symm⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      obtain ⟨x, hp, hq⟩ := hsurj (-a) (-b)
      refine ⟨S.f x, ⟨x, rfl⟩, (hd x).trans ?_⟩
      rw [hp, hq, ← map_neg]
      simp
  (Submodule.Quotient.equiv _ _ e hrange).symm.trans
    (S.moduleCatOpcyclesIso.symm ≪≫ (S.asIsoHomologyι hg).symm ≪≫
      (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).symm ≪≫
      (cechModuleComplexHomologyIso f M 1).symm ≪≫
      cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).toLinearEquiv

/-- The cokernel for the structure sheaf, whose sections are functions. -/
def cohomologyOneEquivTwoCechUnit (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤) :
    letI := sectionsModuleOver f (SheafOfModules.unit X.ringCatSheaf : X.Modules)
    (Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U₀ ⊓ U₁) ⧸
      LinearMap.range (twoCechDiff f (SheafOfModules.unit X.ringCatSheaf) U₀ U₁)) ≃ₗ[A]
        cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1 :=
  have := isQuasicoherent_unit X
  cohomologyOneEquivTwoCech f (SheafOfModules.unit X.ringCatSheaf) h₀ h₁ hcov

end Cohomology

/-- **`H⁰` through two opens.** The global sections are the kernel of the Čech difference. -/
def sectionsEquivKerTwoCech (hcov : U₀ ⊔ U₁ = ⊤) :
    letI := sectionsModuleOver f M
    (sectionsFunctor f).obj M ≃ₗ[A] LinearMap.ker (twoCechDiff f M U₀ U₁) :=
  letI := sectionsModuleOver f M
  let ρ : (sectionsFunctor f).obj M →ₗ[A] LinearMap.ker (twoCechDiff f M U₀ U₁) :=
    { toFun := fun s ↦
        ⟨(M.res le_top (sectionsFunctorEquiv f M s), M.res le_top (sectionsFunctorEquiv f M s)), by
          rw [LinearMap.mem_ker, twoCechDiff_apply, sub_eq_zero]
          exact (res_res _ _ _).trans (res_res _ _ _).symm⟩
      map_add' := fun s t ↦ by ext <;> simp [res]
      map_smul' := fun a s ↦ by
        refine Subtype.ext ?_
        rw [sectionsFunctorEquiv_smul]
        exact Prod.ext (res_base_smul f M le_top a _) (res_base_smul f M le_top a _) }
  LinearEquiv.ofBijective ρ
    ⟨fun s t h ↦ (sectionsFunctorEquiv f M).injective
      (TopCat.Sheaf.eq_of_locally_eq₂ ⟨_, M.isSheaf⟩ (homOfLE le_top) (homOfLE le_top) hcov.ge _ _
        congr(($h).1.1) congr(($h).1.2)),
    fun ⟨⟨a, b⟩, h⟩ ↦ by
      rw [LinearMap.mem_ker, twoCechDiff_apply, sub_eq_zero] at h
      let V : Bool → X.Opens := fun i ↦ if i then U₀ else U₁
      obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ V ⊤
        (fun i ↦ homOfLE le_top) (hcov ▸ sup_le (le_iSup V true) (le_iSup V false))
        (fun i ↦ match i with | true => a | false => b) (by
          intro i j
          change M.res (U := V i) (V := V i ⊓ V j) inf_le_left _ =
            M.res (U := V j) (V := V i ⊓ V j) inf_le_right _
          cases i <;> cases j
          · rfl
          · have := congr(M.res (inf_comm U₁ U₀).le $h)
            rw [res_res, res_res] at this
            exact this.symm
          · exact h
          · rfl)
      exact ⟨(sectionsFunctorEquiv f M).symm s, Subtype.ext (Prod.ext (hs true) (hs false))⟩⟩

end AlgebraicGeometry.Scheme.Modules
