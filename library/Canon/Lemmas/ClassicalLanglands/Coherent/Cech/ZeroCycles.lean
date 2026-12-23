import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex

/-!
# Global sections as cycles of degree zero in the Čech complex

An element of degree zero of the Čech complex of modules is given by its components, sections
over the opens of the cover. It is a cycle exactly when the components agree on overlaps, so the
cycles are the global sections. After a base change of an affine base the components of the
degree zero term are those of the pullback.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cechCoord`: the components.
* `AlgebraicGeometry.Scheme.Modules.exists_section_of_cycle`: cycles are global sections.
* `AlgebraicGeometry.Scheme.Modules.exists_cechCoord_baseChange`: base change.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} [LinearOrder ι]
  [Fintype ι] (U : ι → X.Opens) (M : X.Modules)

/-- The component on the intersection of a set of opens of an element of the Čech complex. -/
def cechFaceCoord (n : ℕ) (s : Finset ι) :
    (cechModuleComplex f U M).X (ComplexShape.embeddingUpNat.f n) →+ Γ(M, s.inf U) :=
  (cechTermEquiv f U M s).toAddMonoidHom.comp
    ((FinsetComplex.proj (cechModuleSystem f U M) n s).hom.toAddMonoidHom.comp
      ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
        ComplexShape.embeddingUpNat rfl).hom.hom.toAddMonoidHom)

/-- The component on one open of an element of degree zero of the Čech complex. -/
def cechCoord (a : ι) : (cechModuleComplex f U M).X 0 →+ Γ(M, U a) :=
  (M.presheaf.map (homOfLE (le_of_eq (by simp) : U a ≤ ({a} : Finset ι).inf U)).op).hom.comp
    (cechFaceCoord f U M 0 {a})

theorem cechFaceCoord_smul (n : ℕ) (s : Finset ι) (r : A)
    (x : (cechModuleComplex f U M).X (ComplexShape.embeddingUpNat.f n)) :
    cechFaceCoord f U M n s (r • x) =
      baseToSections f (s.inf U) r • cechFaceCoord f U M n s x := by
  refine (congrArg (cechTermEquiv f U M s) ?_).trans (cechTermEquiv_smul f U M s r _)
  exact LinearMap.map_smul ((FinsetComplex.proj (cechModuleSystem f U M) n s).hom ∘ₗ
    ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
      ComplexShape.embeddingUpNat rfl).hom.hom) r x

theorem cechCoord_smul (a : ι) (r : A) (x : (cechModuleComplex f U M).X 0) :
    cechCoord f U M a (r • x) = baseToSections f (U a) r • cechCoord f U M a x := by
  change M.res _ (cechFaceCoord f U M 0 {a} (r • x)) = _
  rw [cechFaceCoord_smul, res_smul, baseToSections_res]
  rfl

/-- An element of the Čech complex vanishes when all its components do. -/
theorem eq_zero_of_cechFaceCoord (n : ℕ)
    (x : (cechModuleComplex f U M).X (ComplexShape.embeddingUpNat.f n))
    (h : ∀ s : Finset ι, s.card = n + 1 → cechFaceCoord f U M n s x = 0) : x = 0 := by
  let e := (FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
    ComplexShape.embeddingUpNat (i := n) rfl
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [map_zero]
  apply (ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι n ↦
    (cechModuleSystem f U M).obj s.1).toLinearEquiv.injective
  rw [map_zero]
  funext s
  have hs := (cechTermEquiv f U M s.1).map_eq_zero_iff.1 (h s.1 s.2)
  rw [FinsetComplex.proj, dif_pos s.2] at hs
  exact (ModuleCat.piIsoPi_hom_ker_subtype_apply _ s (e.hom x)).trans hs

/-- Elements with any given components exist. -/
theorem exists_cechCoord_eq (y : ∀ a, Γ(M, U a)) :
    ∃ x, ∀ a, cechCoord f U M a x = y a := by
  let e := (FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
    ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  have hs : ∀ s : FinsetComplex.Simplex ι 0, ∃ a, s.1 = {a} := fun s =>
    Finset.card_eq_one.1 (by simpa using s.2)
  choose a ha using hs
  let z : ∀ s : FinsetComplex.Simplex ι 0, (cechModuleSystem f U M).obj s.1 := fun s =>
    (cechTermEquiv f U M s.1).symm (M.res (by rw [ha s]; simp) (y (a s)))
  obtain ⟨w, hw⟩ := (ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι 0 ↦
    (cechModuleSystem f U M).obj s.1).toLinearEquiv.surjective z
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 w
  refine ⟨x, fun b => ?_⟩
  let s : FinsetComplex.Simplex ι 0 := ⟨{b}, rfl⟩
  change M.res _ (cechTermEquiv f U M s.1 (FinsetComplex.proj (cechModuleSystem f U M) 0 s.1 (e.hom x))) = _
  rw [FinsetComplex.proj, dif_pos s.2]
  have hproj : Pi.π (fun s : FinsetComplex.Simplex ι 0 ↦ (cechModuleSystem f U M).obj s.1) s
      (e.hom x) = z s :=
    (ModuleCat.piIsoPi_hom_ker_subtype_apply _ s (e.hom x)).symm.trans (congrFun hw s)
  rw [hproj]
  have hb : a s = b := (Finset.singleton_injective (ha s).symm :)
  simp only [z, AddEquiv.apply_symm_apply, res_res]
  have : ∀ c, c = b → ∀ h : U b ≤ U c, M.res h (y c) = y b := by
    rintro c rfl h
    exact res_self _
  exact this _ hb _

/-- The differential on components: the difference of restrictions. -/
theorem cechFaceCoord_d {a b : ι} (hab : a < b) (x : (cechModuleComplex f U M).X 0) :
    cechFaceCoord f U M 1 {a, b} ((cechModuleComplex f U M).d 0 1 x) =
      M.res (by simp) (cechCoord f U M b x) - M.res (by simp) (cechCoord f U M a x) := by
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  have hd : (cechModuleComplex f U M).d 0 1 ≫
      (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom =
        (K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫ K.d 0 1 := by
    change (K.extend ComplexShape.embeddingUpNat).d 0 1 ≫ _ = _
    rw [K.extend_d_eq ComplexShape.embeddingUpNat (i' := 0) (j' := 1) (i := 0) (j := 1) rfl rfl]
    simp
  let y := (K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom x
  change cechTermEquiv f U M {a, b} (FinsetComplex.proj (cechModuleSystem f U M) 1 {a, b}
    (((cechModuleComplex f U M).d 0 1 ≫
      (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom) x)) = _
  rw [hd]
  change cechTermEquiv f U M {a, b}
    ((K.d 0 1 ≫ FinsetComplex.proj (cechModuleSystem f U M) 1 {a, b}) y) = _
  rw [FinsetComplex.complex_d, FinsetComplex.d_proj _ 0 (Finset.card_pair hab.ne),
    Finset.sum_pair hab.ne]
  have ea : ({a, b} : Finset ι).erase a = {b} := by simp [hab.ne]
  have eb : ({a, b} : Finset ι).erase b = {a} := by
    rw [Finset.pair_comm]
    simp [hab.ne']
  have sa : FinsetComplex.sign a ({a, b} : Finset ι) = 1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm hab]
  have sb : FinsetComplex.sign b ({a, b} : Finset ι) = -1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hab]
  rw [sa, sb, one_smul, neg_one_zsmul,
    FinsetComplex.proj_trans_congr _ 0 ea, FinsetComplex.proj_trans_congr _ 0 eb]
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply,
    map_add, map_neg, ModuleCat.comp_apply]
  rw [← sub_eq_add_neg]
  refine congrArg₂ (· - ·) ?_ ?_ <;>
  · rw [cechTermEquiv_trans]
    exact (res_res _ _ _).symm

/-- A cycle of degree zero is a family of sections agreeing on overlaps. -/
theorem d_eq_zero_iff (x : (cechModuleComplex f U M).X 0) :
    (cechModuleComplex f U M).d 0 1 x = 0 ↔
      ∀ a b, M.res (inf_le_left : U a ⊓ U b ≤ U a) (cechCoord f U M a x) =
        M.res inf_le_right (cechCoord f U M b x) := by
  constructor
  · intro hx
    have key : ∀ a b, a < b → M.res (inf_le_left : U a ⊓ U b ≤ U a) (cechCoord f U M a x) =
        M.res inf_le_right (cechCoord f U M b x) := fun a b hab => by
      have h := cechFaceCoord_d f U M hab x
      rw [hx, map_zero, eq_comm, sub_eq_zero] at h
      have h' := congrArg (M.res (le_of_eq (by simp) : U a ⊓ U b ≤ ({a, b} : Finset ι).inf U)) h
      rw [res_res, res_res] at h'
      exact h'.symm
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact key a b h
    · rfl
    · have h' := congrArg (M.res (le_of_eq (inf_comm _ _) : U a ⊓ U b ≤ U b ⊓ U a)) (key b a h)
      rw [res_res, res_res] at h'
      exact h'.symm
  · intro h
    refine eq_zero_of_cechFaceCoord f U M 1 _ fun t ht => ?_
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ t = {a, b} := by
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ht
      rcases lt_or_gt_of_ne hpq with hlt | hlt
      · exact ⟨p, q, hlt, rfl⟩
      · exact ⟨q, p, hlt, Finset.pair_comm p q⟩
    refine (cechFaceCoord_d f U M hab x).trans (sub_eq_zero.2 ?_)
    have h' := congrArg (M.res (by simp : ({a, b} : Finset ι).inf U ≤ U a ⊓ U b)) (h a b)
    rw [res_res, res_res] at h'
    exact h'.symm

/-- A cycle of degree zero comes from a global section. -/
theorem exists_section_of_cycle (hU : ⨆ a, U a = ⊤) (x : (cechModuleComplex f U M).X 0)
    (hx : (cechModuleComplex f U M).d 0 1 x = 0) :
    ∃ z : Γ(M, ⊤), ∀ a, M.res le_top z = cechCoord f U M a x := by
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ U ⊤
    (fun a => homOfLE le_top) hU.ge (fun a => cechCoord f U M a x)
    fun a b => (d_eq_zero_iff f U M x).1 hx a b
  exact ⟨z, hz⟩

/-- A global section gives a cycle of degree zero. -/
theorem exists_cycle_of_section (z : Γ(M, ⊤)) :
    ∃ x, (cechModuleComplex f U M).d 0 1 x = 0 ∧ ∀ a, cechCoord f U M a x = M.res le_top z := by
  obtain ⟨x, hx⟩ := exists_cechCoord_eq f U M fun a => M.res le_top z
  refine ⟨x, (d_eq_zero_iff f U M x).2 fun a b => ?_, hx⟩
  rw [hx, hx, res_res, res_res]

section BaseChange

variable {f U} {S : CommRingCat.{u}} [Algebra A S] {X' : Scheme.{u}} {f' : X' ⟶ Spec S}
  {g : X' ⟶ X}

/-- The degree zero term of the base change of the Čech complex, on components. -/
theorem exists_cechCoord_baseChange [X.IsSeparated]
    (H : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap A S)))) [M.IsQuasicoherent]
    (haff : ∀ a, IsAffineOpen (U a)) :
    ∃ Θ : S ⊗[A] (cechModuleComplex f U M).X 0 ≃+
        (cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).X 0,
      (∀ z, ((cechModuleComplex f U M).d 0 1).hom.baseChange S z = 0 ↔
        (cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).d 0 1 (Θ z) = 0) ∧
      ∀ (s : S) x a, cechCoord f' (preimageCover g U) ((pullback g).obj M) a (Θ (s ⊗ₜ x)) =
        baseToSections f' (g ⁻¹ᵁ U a) s • pullbackSectionHom g M le_rfl (cechCoord f U M a x) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A ⟶ S, φ = CommRingCat.ofHom (algebraMap A S) := ⟨_, rfl⟩
  obtain rfl : ‹Algebra A S› = φ.hom.toAlgebra := Algebra.algebra_ext _ _ fun r => by
    rw [hφ]
    rfl
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom
  let K' := FinsetComplex.complex
    (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M))
  have H' : IsPullback g f' f (Spec.map φ) := hφ ▸ H
  let ψ := cechModuleComplexMap f f' g H'.w (cechPullbackComplex g M U)
  let T := adj.transposeComplexHom ψ
  have : IsIso T := isIso_transposeComplexHom_cechPullbackComplex M H' haff
  have hbij : ∀ n, Function.Bijective (T.f n) := fun n =>
    ConcreteCategory.bijective_of_isIso (T.f n)
  refine ⟨AddEquiv.ofBijective (T.f 0).hom.toAddMonoidHom (hbij 0), fun z => ?_, fun s x a => ?_⟩
  · have hcomm := ConcreteCategory.congr_hom (T.comm 0 1) z
    constructor <;> intro h
    · exact hcomm.trans ((congrArg (T.f 1).hom h).trans (map_zero (T.f 1).hom))
    · exact (hbij 1).1 ((hcomm.symm.trans h).trans (map_zero (T.f 1).hom).symm)
  · let M' := (pullback g).obj M
    have hψ : T.f 0 (s ⊗ₜ x) = s • (show (cechModuleComplex f' (preimageCover g U) M').X 0 from
        ψ.f 0 x) := rfl
    change cechCoord f' _ M' a (T.f 0 (s ⊗ₜ x)) = _
    rw [hψ, cechCoord_smul]
    congr 1
    change M'.res _ (cechTermEquiv f' _ M' {a}
      ((FinsetComplex.proj (cechModuleSystem f' (preimageCover g U) M') 0 {a}).hom
        ((K'.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom.hom
          ((ψ.f 0).hom x)))) =
      pullbackSectionHom g M _ (M.res _ (cechTermEquiv f U M {a} _))
    rw [pullbackSection_res, ← res_pullbackSection M (inf_preimageCover g U {a}).le]
    rw [← cechTermEquiv_pullback g M U f f' H'.w {a}]
    congr 2
    have h := ConcreteCategory.congr_hom (cechModulePullback_f_proj g M U f f' H'.w 0 {a})
      (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
        ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom x)
    refine Eq.trans ?_ h
    have hf := cechModuleComplexMap_cechPullbackComplex_f g M U f f' H'.w
      (n := 0) (k := 0) rfl
    simp only [ψ, hf, ModuleCat.comp_apply]
    exact congrArg _ (Iso.inv_hom_id_apply
      ((FinsetComplex.complex (cechModuleSystem f' (preimageCover g U) M')).extendXIso
        ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl) _)
    exact le_of_eq (by simp)

end BaseChange

end AlgebraicGeometry.Scheme.Modules
