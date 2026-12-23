import Canon.Lemmas.ComplementaryLemmas.DeRham.Hodge
import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.Correspondence
import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.GlobalClass
import Canon.Lemmas.MicrolocalSheaf.SupportBridge

/-!
# The first de Rham cohomology by cocycles on affine opens

## Main results

* `ComplementaryLemmas.Hypercohomology.exists_equiv_cohomology`: on a separated quasi-compact scheme over a
  field the cocycles of one-forms and functions on the affine opens compute the first
  hypercohomology of the de Rham complex, with its Hodge filtration.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry AbelianScheme
  TopCat.SheafComplex

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

open DeRham

/-- A linear correspondence between two modules that is compatible with linear maps onto two further
modules induces an isomorphism of these, if it relates the kernels. -/
theorem exists_linearEquiv_of_correspondence {R A B C M N : Type*} [Ring R] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup M] [AddCommGroup N] [Module R A] [Module R B]
    [Module R C] [Module R M] [Module R N] (T : Submodule R (A × B × C)) {a : A →ₗ[R] M}
    {b : B →ₗ[R] N} (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hA : ∀ x, ∃ y t, (x, y, t) ∈ T) (hB : ∀ y, ∃ x t, (x, y, t) ∈ T)
    (h : ∀ x ∈ T, b x.2.1 = 0 ↔ a x.1 = 0) : ∃ e : N ≃ₗ[R] M, ∀ x ∈ T, e (b x.2.1) = a x.1 := by
  let p : T →ₗ[R] N := b ∘ₗ LinearMap.fst R B C ∘ₗ LinearMap.snd R A (B × C) ∘ₗ T.subtype
  let q : T →ₗ[R] M := a ∘ₗ LinearMap.fst R A (B × C) ∘ₗ T.subtype
  have hp : Function.Surjective p := fun z => by
    obtain ⟨y, rfl⟩ := hb z
    obtain ⟨x, t, h⟩ := hB y
    exact ⟨⟨_, h⟩, rfl⟩
  have hq : Function.Surjective q := fun z => by
    obtain ⟨x, rfl⟩ := ha z
    obtain ⟨y, t, h⟩ := hA x
    exact ⟨⟨_, h⟩, rfl⟩
  have hpq : LinearMap.ker p = LinearMap.ker q := Submodule.ext fun x => h x.1 x.2
  refine ⟨(p.quotKerEquivOfSurjective hp).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hpq ≪≫ₗ
    q.quotKerEquivOfSurjective hq, fun x hx => ?_⟩
  have : b x.2.1 = p.quotKerEquivOfSurjective hp (Submodule.Quotient.mk ⟨x, hx⟩) := rfl
  rw [this, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

attribute [local instance] sectionsAlgebra linearSheaf

variable {E : Type u} [Field E] {X : Over (Spec (.of E))} (K : Scheme.DeRhamComplex X.hom)

section Space

variable [X.left.IsSeparated] [CompactSpace X.left]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat)]

variable {K} in
/-- The first Čech–de Rham cohomology of the affine opens is the cohomology of the global sections
of a K-injective complex that is quasi-isomorphic to the de Rham complex. -/
theorem exists_equiv_of_quasiIso
    {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) ℤ}
    (φ : spaceComplex K ⟶ I) [QuasiIso φ] [I.IsKInjective] [(I.X 0).IsFlasque]
    (hI : IsZero (I.X (-1))) :
    ∃ e : CohomologyOne X (fun U : X.left.affineOpens => U.1) ≃ₗ[E]
        ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf E X.left.toTopCat) ⟶
          (DerivedCategory.Q.obj I)⟦(1 : ℤ)⟧),
      ∀ x ∈ correspondence φ, e (CohomologyOne.mk X (fun U : X.left.affineOpens => U.1) x.2.1) =
        globalClass I 1 x.1 := by
  let T := correspondence φ
  let b := CohomologyOne.mk X fun U : X.left.affineOpens => U.1
  let a := globalClass I 1
  have h₁ (x) : ∃ y t, (x, y, t) ∈ T := exists_of_section hI x
  have h₂ (y) : ∃ x t, (x, y, t) ∈ T := exists_of_cocycle y
  have h₃ (x) (hx : x ∈ T) : b x.2.1 = 0 ↔ a x.1 = 0 :=
    (mk_eq_zero_iff_of_mem hI hx).trans (globalClass_eq_zero_iff I 1 x.1).symm
  exact exists_linearEquiv_of_correspondence T (globalClass_surjective I 1)
    (CohomologyOne.mk_surjective X _) h₁ h₂ h₃

/-- The first Čech–de Rham cohomology of the affine opens is the hypercohomology of the de Rham
complex. The class of a closed global one-form is its class as a global section. -/
theorem exists_equiv_hom :
    ∃ e : CohomologyOne X (fun U : X.left.affineOpens => U.1) ≃ₗ[E]
        ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf E X.left.toTopCat) ⟶
          (DerivedCategory.Q.obj (spaceComplex K))⟦(1 : ℤ)⟧),
      ∀ (c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1))
        (z : LinearMap.ker (diff (spaceComplex K) 1 (1 + 1) ⊤)), c.1.2 = 0 →
          (∀ U, cocycleForm K c U = res (spaceComplex K) le_top z.1) →
            e (CohomologyOne.mk X (fun U : X.left.affineOpens => U.1) c) =
              globalClass (spaceComplex K) 1 z := by
  let L := spaceComplex K
  have : L.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => K.isZero_X_of_neg i hi
  obtain ⟨I, φ, _, hI, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L 0
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  have := hI 0
  have : (I.X 0).IsFlasque := MicrolocalSheaf.isFlasque_of_injective _
  obtain ⟨e, he⟩ := exists_equiv_of_quasiIso φ (I.isZero_of_isStrictlyGE 0 (-1) (by norm_num))
  let ψ := asIso ((shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map φ))
  let κ := Linear.homCongr E
    (Iso.refl ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf E X.left.toTopCat))) ψ
  have hκ (x) : κ x = x ≫ (DerivedCategory.Q.map φ)⟦(1 : ℤ)⟧' :=
    congrArg (· ≫ (shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map φ)) (Category.id_comp x)
  refine ⟨e ≪≫ₗ κ.symm, fun c z hc hz => κ.injective ?_⟩
  let y : LinearMap.ker (diff I 1 (1 + 1) ⊤) := ⟨sectionsHom φ 1 ⊤ z.1, by
    rw [LinearMap.mem_ker, diff_sectionsHom]
    exact (congrArg _ (LinearMap.mem_ker.1 z.2)).trans (map_zero _)⟩
  have h₁ := he (y, c, 0) (mem_correspondence_of_global rfl hc hz)
  have h₂ := globalClass_comp_map L 1 φ z y rfl
  exact ((κ.apply_symm_apply _).trans h₁).trans (h₂.symm.trans (hκ _).symm)

end Space

theorem isIso_truncGEι_f {p : ℕ} {i : ℤ} (h : (p : ℤ) ≤ i) : IsIso ((K.truncGEι p).f i) := by
  have h' : (K.truncGE p).X i = K.complex.X i := if_pos h
  have : (K.truncGEι p).f i = eqToHom h' := dif_pos h
  rw [this]
  infer_instance

open scoped ZeroObject in
theorem isZero_truncGE_X {p : ℕ} {i : ℤ} (h : i < p) : IsZero ((K.truncGE p).X i) := by
  have : (K.truncGE p).X i = 0 := if_neg h.not_ge
  rw [this]
  exact isZero_zero _

variable [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} E))]

/-- The derived category of sheaves on the space `X`. -/
@[instance_reducible]
def derivedSpace : HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) :=
  ‹HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} E))›

attribute [local instance] derivedSpace

/-- The class of a closed global one-form in the first de Rham cohomology. -/
def deRhamClass : LinearMap.ker (diff (spaceComplex K) 1 (1 + 1) ⊤) →ₗ[E] K.cohomology 1 :=
  globalClass (spaceComplex K) 1

/-- The first step of the Hodge filtration of the first de Rham cohomology consists of the classes
of closed global one-forms. -/
theorem mem_hodgeFiltration_iff (x : K.cohomology 1) :
    x ∈ K.hodgeFiltration 1 1 ↔ ∃ z, deRhamClass K z = x := by
  let T : CochainComplex (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) ℤ := K.truncGE 1
  let f : T ⟶ spaceComplex K := K.truncGEι 1
  have : T.IsStrictlyGE 1 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_truncGE_X K hi
  have : IsIso (f.f 1) := isIso_truncGEι_f K (p := 1) (i := 1) le_rfl
  have : IsIso (f.f (1 + 1)) := isIso_truncGEι_f K (p := 1) (i := 1 + 1) (by norm_num)
  exact exists_comp_eq_iff f 1 x

omit [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} E))] in
/-- The restrictions of a closed global section of degree one of the de Rham complex to the affine
opens are a closed global one-form. -/
theorem exists_globalOneForms [X.left.IsSeparated]
    (z : LinearMap.ker (diff (spaceComplex K) 1 (1 + 1) ⊤)) :
    ∃ (w : globalOneForms X)
      (c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1)),
        c.1 = (w.1, 0) ∧ ∀ U, cocycleForm K c U = res (spaceComplex K) le_top z.1 := by
  let w (U : X.left.affineOpens) := formEquiv K U (res (spaceComplex K) le_top z.1)
  have hw (U V : X.left.affineOpens) (h : V.1 ≤ U.1) : restrictKaehler X h (w U) = w V := by
    rw [← formEquiv_res, res_res]
  have hz (U : X.left.affineOpens) :
      diff (spaceComplex K) 1 2 U.1 (res (spaceComplex K) le_top z.1) = 0 := by
    rw [← res_diff]
    exact (congrArg _ (LinearMap.mem_ker.1 z.2)).trans (map_zero _)
  have hc : (w, 0) ∈ LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1) := by
    refine LinearMap.mem_ker.2 (Prod.ext (funext fun U => ?_) (Prod.ext (funext fun U =>
      funext fun V => ?_) (map_zero _)))
    · exact (diff_eq_zero_iff K _).1 (hz U)
    · have h : restrictKaehler X inf_le_right (w V) - restrictKaehler X inf_le_left (w U) = 0 :=
        sub_eq_zero.2 (restrictKaehler_globalOneForms ⟨w, hw⟩ U V).symm
      exact (congrArg₂ _ h (map_zero _)).trans (sub_zero 0)
  exact ⟨⟨w, hw⟩, ⟨(w, 0), hc⟩, rfl, fun U => (formEquiv K U).symm_apply_apply _⟩

omit [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} E))] in
/-- The one-forms of a cocycle without functions are the restrictions of a closed global section of
the de Rham complex. -/
theorem exists_eq_res [X.left.IsSeparated]
    {c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1)} (hc : c.1.2 = 0) :
    ∃ z : LinearMap.ker (diff (spaceComplex K) 1 (1 + 1) ⊤),
      ∀ U, cocycleForm K c U = res (spaceComplex K) le_top z.1 := by
  have hf (U V : X.left.affineOpens) : cocycleFunction K c U V = 0 := by
    rw [cocycleFunction, hc]
    exact map_zero _
  obtain ⟨z, hz⟩ := exists_glue (F := spaceComplex K) (i := 1)
    (fun U : X.left.affineOpens => le_top) top_le_iSup_affineOpens (cocycleForm K c) fun U V => by
      have h := diff_cocycleFunction (K := K) c U V
      rw [hf, map_zero] at h
      exact (sub_eq_zero.1 h.symm).symm
  refine ⟨⟨z, ?_⟩, fun U => (hz U).symm⟩
  refine eq_of_cover (fun U : X.left.affineOpens => le_top) top_le_iSup_affineOpens fun U => ?_
  rw [map_zero, res_diff, hz]
  exact diff_cocycleForm c U

/-- **The first Čech–de Rham cohomology of the affine opens is the first de Rham cohomology**, for a
separated quasi-compact scheme over a field, and the first step of the Hodge filtration consists of
the classes of closed global one-forms. -/
theorem exists_equiv_cohomology [X.left.IsSeparated] [CompactSpace X.left] :
    ∃ e : CohomologyOne X (fun U : X.left.affineOpens => U.1) ≃ₗ[E] K.cohomology 1,
      ∀ x, e x ∈ K.hodgeFiltration 1 1 ↔ ∃ (w : globalOneForms X)
        (c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1)),
          c.1 = (w.1, 0) ∧ CohomologyOne.mk X (fun U : X.left.affineOpens => U.1) c = x := by
  obtain ⟨e, he⟩ := exists_equiv_hom K
  refine ⟨e, fun x => (mem_hodgeFiltration_iff K (e x)).trans ⟨fun ⟨z, hz⟩ => ?_, ?_⟩⟩
  · obtain ⟨w, c, hc, h⟩ := exists_globalOneForms K z
    refine ⟨w, c, hc, e.injective ?_⟩
    exact (he c z (congrArg Prod.snd hc) h).trans hz
  · rintro ⟨w, c, hc, rfl⟩
    obtain ⟨z, hz⟩ := exists_eq_res K (congrArg Prod.snd hc)
    exact ⟨z, (he c z (congrArg Prod.snd hc) hz).symm⟩

end ComplementaryLemmas.Hypercohomology
