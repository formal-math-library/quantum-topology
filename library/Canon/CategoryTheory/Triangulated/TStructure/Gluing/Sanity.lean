import Canon.CategoryTheory.Triangulated.TStructure.Gluing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.CommSq

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace TStructure

variable (t : TStructure C)

/-- Agreement: `V^{[0,0]}` is the heart. -/
theorem interval_zero_zero : t.interval (0 : ℤ) (0 : ℤ) = t.heart := by
  funext X
  apply propext
  constructor
  · rintro ⟨m, n, hm, hn, hX, hX'⟩
    exact (t.mem_heart_iff X).2 ⟨⟨t.le_monotone (WithBotTop.coe_le_coe.1 hn) _ hX'⟩,
      ⟨t.ge_antitone (WithBotTop.coe_le_coe.1 hm) _ hX⟩⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff X).1 h
    exact ⟨0, 0, le_rfl, le_rfl, h₂.ge, h₁.le⟩

/-- Agreement: `V^{[-∞,+∞]}` is Mathlib's subcategory of bounded objects. -/
theorem interval_bot_top : t.interval ⊥ ⊤ = t.bounded := by
  funext X
  apply propext
  constructor
  · rintro ⟨m, n, -, -, hX, hX'⟩
    exact ⟨⟨m, ⟨hX⟩⟩, ⟨n, ⟨hX'⟩⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, bot_le, le_top, hm.ge, hn.le⟩

/-- Agreement of the two sources: cohomological dimension `≤ n` in the sense of AGKRRV makes
`n` an upper bound on the cohomological dimension in the sense of GLC III. -/
theorem HasCohomologicalDimensionLE.isCohomologicalDimensionUpperBound {t : TStructure C}
    {X : C} {n : ℤ} (h : t.HasCohomologicalDimensionLE X n) :
    t.IsCohomologicalDimensionUpperBound X n := by
  intro Y hY k' hk f
  exact h _ (t.le_monotone (show -k' ≤ -n - 1 by omega) _
    (t.le_shift 0 k' (-k') (by omega) Y ((t.mem_heart_iff Y).1 hY).1.le)) f

/-- An object of cohomological dimension `≤ n` has finite cohomological dimension. -/
theorem HasCohomologicalDimensionLE.hasFiniteCohomologicalDimension {t : TStructure C}
    {X : C} {n : ℤ} (h : t.HasCohomologicalDimensionLE X n) :
    t.HasFiniteCohomologicalDimension X :=
  ⟨n, h.isCohomologicalDimensionUpperBound⟩

/-- An object of `C^{<-n}` of cohomological dimension `≤ n` is zero. -/
theorem HasCohomologicalDimensionLE.isZero {t : TStructure C} {X : C} {n : ℤ}
    (h : t.HasCohomologicalDimensionLE X n) (hX : t.lt (-n) X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (h X hX (𝟙 X))

/-- Characterisation: upper bounds on the cohomological dimension are upward closed. -/
theorem IsCohomologicalDimensionUpperBound.mono {t : TStructure C} {X : C} {k k' : ℤ}
    (h : t.IsCohomologicalDimensionUpperBound X k) (hk : k ≤ k') :
    t.IsCohomologicalDimensionUpperBound X k' :=
  fun Y hY k'' hk'' f => h Y hY k'' (by omega) f

/-- Test (non-vacuity): a nonzero object of the heart does not have `-1` as an upper bound on
its cohomological dimension (take `Y = X` and `k' = 0`). -/
theorem not_isCohomologicalDimensionUpperBound_neg_one {t : TStructure C} {X : C}
    (hX : ¬ IsZero X) (hH : t.heart X) : ¬ t.IsCohomologicalDimensionUpperBound X (-1) := by
  intro h
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have h0 := h X hH 0 (by omega) ((shiftFunctorZero C ℤ).inv.app X)
  have : 𝟙 X = (shiftFunctorZero C ℤ).inv.app X ≫ (shiftFunctorZero C ℤ).hom.app X := by simp
  rw [this, h0, zero_comp]

/-- Degenerate case: for the t-structure `(C, 0)`, whose heart is zero, every integer bounds the
cohomological dimension of every object. -/
theorem isCohomologicalDimensionUpperBound_degenerateLE (X : C) (k : ℤ) :
    (degenerateLE C).IsCohomologicalDimensionUpperBound X k := fun Y hY k' _ f =>
  ((shiftFunctor C k').map_isZero (((degenerateLE C).mem_heart_iff Y).1 hY).2.ge).eq_of_tgt f 0

end TStructure

namespace Recollement

variable {DF DU : Type*} [Category* DF] [Category* DU] [Preadditive DF] [Preadditive DU]
  [HasZeroObject DF] [HasZeroObject DU] [HasShift DF ℤ] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated DU]
  (R : Recollement DF C DU) (tU : TStructure DU) (tF : TStructure DF) (n : ℤ)

/-- `i^* j_! = 0`. -/
lemma gluing_isZero_iUpperStar_jLowerShriek (Y : DU) :
    IsZero (R.iUpperStar.obj (R.jLowerShriek.obj Y)) := by
  rw [IsZero.iff_id_eq_zero]
  set Z := R.iUpperStar.obj (R.jLowerShriek.obj Y)
  have h : R.adjI.homEquiv _ _ (𝟙 Z) = 0 := by
    rw [← (R.adjJShriek.homEquiv Y _).symm_apply_apply (R.adjI.homEquiv _ _ (𝟙 Z)),
      (R.isZero_jUpperStar_iLowerStar Z).eq_of_tgt (R.adjJShriek.homEquiv Y _ _) 0,
      Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  rw [← (R.adjI.homEquiv _ _).symm_apply_apply (𝟙 Z), h, Adjunction.homEquiv_counit,
    Functor.map_zero, zero_comp]

/-- `i^! j_* = 0`. -/
lemma gluing_isZero_iUpperShriek_jLowerStar (Y : DU) :
    IsZero (R.iUpperShriek.obj (R.jLowerStar.obj Y)) := by
  rw [IsZero.iff_id_eq_zero]
  set Z := R.iUpperShriek.obj (R.jLowerStar.obj Y)
  have h : (R.adjIShriek.homEquiv _ _).symm (𝟙 Z) = 0 := by
    rw [← (R.adjJ.homEquiv _ Y).apply_symm_apply ((R.adjIShriek.homEquiv _ _).symm (𝟙 Z)),
      (R.isZero_jUpperStar_iLowerStar Z).eq_of_src ((R.adjJ.homEquiv _ Y).symm _) 0,
      Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [← (R.adjIShriek.homEquiv _ _).apply_symm_apply (𝟙 Z), h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- Degenerate case (zero closed part): `P^{≤n}` is the preimage of `P_U^{≤n}` under `j^*`. -/
theorem gluedLE_iff_of_isZero_closed (hF : ∀ A : DF, IsZero A) (K : C) :
    R.gluedLE tU tF n K ↔ tU.le n (R.jUpperStar.obj K) :=
  ⟨And.left, fun h => ⟨h, (tF.isLE_of_isZero (hF _) n).le⟩⟩

/-- Degenerate case (zero closed part): `P^{≥n}` is the preimage of `P_U^{≥n}` under `j^*`. -/
theorem gluedGE_iff_of_isZero_closed (hF : ∀ A : DF, IsZero A) (K : C) :
    R.gluedGE tU tF n K ↔ tU.ge n (R.jUpperStar.obj K) :=
  ⟨And.left, fun h => ⟨h, (tF.isGE_of_isZero (hF _) n).ge⟩⟩

/-- Test (zero open part): `P^{≤n} = i_* P_F^{≤n}` (up to isomorphism). -/
theorem gluedLE_iff_of_isZero_open (hU : ∀ Y : DU, IsZero Y) (K : C) :
    R.gluedLE tU tF n K ↔ (tF.le n).map R.iLowerStar K := by
  constructor
  · rintro ⟨-, hi⟩
    have hT : R.triangleJ K ∈ distTriang C := (R.exists_triangleJ K).choose_spec
    have : IsIso (R.triangleJ K).mor₂ :=
      ((R.triangleJ K).isZero₁_iff_isIso₂ hT).1 (R.jLowerShriek.map_isZero (hU _))
    exact ⟨R.iUpperStar.obj K, hi, ⟨(asIso (R.triangleJ K).mor₂).symm⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    exact ⟨(tU.isLE_of_isZero (hU _) n).le,
      (tF.le n).prop_of_iso ((asIso (R.adjI.counit.app A)).symm ≪≫ R.iUpperStar.mapIso e) hA⟩

/-- Test (zero open part): `P^{≥n} = i_* P_F^{≥n}` (up to isomorphism). -/
theorem gluedGE_iff_of_isZero_open (hU : ∀ Y : DU, IsZero Y) (K : C) :
    R.gluedGE tU tF n K ↔ (tF.ge n).map R.iLowerStar K := by
  constructor
  · rintro ⟨-, hi⟩
    have hT : R.triangleI K ∈ distTriang C := (R.exists_triangleI K).choose_spec
    have : IsIso (R.triangleI K).mor₁ :=
      ((R.triangleI K).isZero₃_iff_isIso₁ hT).1 (R.jLowerStar.map_isZero (hU _))
    exact ⟨R.iUpperShriek.obj K, hi, ⟨(asIso (R.triangleI K).mor₁).symm.symm⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    exact ⟨(tU.isGE_of_isZero (hU _) n).ge,
      (tF.ge n).prop_of_iso (asIso (R.adjIShriek.unit.app A) ≪≫ R.iUpperShriek.mapIso e) hA⟩

/-- Characterisation (BBD 1.4.12): `j_!` sends `P_U^{≤n}` into `P^{≤n}`. -/
theorem gluedLE_jLowerShriek {Y : DU} (hY : tU.le n Y) :
    R.gluedLE tU tF n (R.jLowerShriek.obj Y) :=
  ⟨(tU.le n).prop_of_iso (asIso (R.adjJShriek.unit.app Y)) hY,
    (tF.isLE_of_isZero (R.gluing_isZero_iUpperStar_jLowerShriek Y) n).le⟩

/-- Characterisation (BBD 1.4.12): `j_*` sends `P_U^{≥n}` into `P^{≥n}`. -/
theorem gluedGE_jLowerStar {Y : DU} (hY : tU.ge n Y) :
    R.gluedGE tU tF n (R.jLowerStar.obj Y) :=
  ⟨(tU.ge n).prop_of_iso (asIso (R.adjJ.counit.app Y)).symm hY,
    (tF.isGE_of_isZero (R.gluing_isZero_iUpperShriek_jLowerStar Y) n).ge⟩

end Recollement

end CategoryTheory.Triangulated

namespace CochainComplex.Filtered

variable {A : Type*} [Category* A] [Abelian A]

/-- Characterisation (BBD 3.1.7): `0 → Gr^{p+1} K → F^p K / F^{p+2} K → Gr^p K → 0` is short
exact, so `BeteEquivalence.d_eq` applies to it. -/
lemma grShortComplex_shortExact (X : Filtered A) (p : ℤ) : (grShortComplex X p).ShortExact := by
  have key : ∀ {P Q R : CochainComplex A ℤ} (a : P ⟶ Q) (b : Q ⟶ R) (c : P ⟶ R) [Mono a]
      [Mono b] (hab : a ≫ b = c) (w₁ : a ≫ b = 𝟙 P ≫ c) (w₂ : c ≫ 𝟙 R = a ≫ b) (hz),
      (ShortComplex.mk (cokernel.map a c (𝟙 P) b w₁) (cokernel.map c b a (𝟙 R) w₂)
        hz).ShortExact := by
    intro P Q R a b c _ _ hab w₁ w₂ hz
    subst hab
    have sq : IsPullback a (𝟙 P) b (a ≫ b) :=
      ⟨⟨by simp only [Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd)
        (fun s => by rw [← cancel_mono b, Category.assoc, s.condition])
        (fun s => Category.comp_id _) (fun s m _ h => by rw [← h, Category.comp_id])⟩⟩
    have hf : Mono (cokernel.map a (a ≫ b) (𝟙 P) b w₁) :=
      Abelian.mono_cokernel_map_of_isPullback sq
    have eg : cokernel.π (a ≫ b) ≫ cokernel.map (a ≫ b) b a (𝟙 R) w₂ = cokernel.π b := by
      simp only [cokernel.π_desc, Category.id_comp]
    have ef : b ≫ cokernel.π (a ≫ b) = cokernel.π a ≫ cokernel.map a (a ≫ b) (𝟙 P) b w₁ := by
      simp only [cokernel.π_desc]
    have hg : Epi (cokernel.map (a ≫ b) b a (𝟙 R) w₂) := epi_of_epi_fac eg
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) hf hg
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {W} h hh => cokernel.desc _ (cokernel.π _ ≫ h) ?_) ?_ ?_
    · rw [← Category.assoc, ef, Category.assoc]
      erw [hh]
      rw [comp_zero]
    · intro W h hh
      apply coequalizer.hom_ext
      erw [← Category.assoc, eg, cokernel.π_desc]
    · intro W h hh m hm
      apply coequalizer.hom_ext
      erw [cokernel.π_desc, ← hm, ← Category.assoc, eg]
  exact @key _ _ _ _ _ _ (X.2.1 _) (X.2.1 _) (by rw [← Functor.map_comp]; rfl) _ _ _

end CochainComplex.Filtered

namespace FilteredDerivedCategory

open CategoryTheory.Triangulated ZeroObject

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- `V_F` commutes with intersections: the condition is on every graded piece. -/
theorem grIn_inf (V W : ObjectProperty (DerivedCategory A)) :
    grIn (V ⊓ W) = grIn V ⊓ grIn W := by
  funext K
  apply propext
  exact ⟨fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩, fun h p => ⟨h.1 p, h.2 p⟩⟩

variable {V : ObjectProperty (DerivedCategory A)} [V.IsTriangulated]
  (tV : TStructure V.FullSubcategory)

/-- Characterisation (BBD 3.1.5): `K` is canonical (in `VF_can`, BBD 3.1.6) iff every
`Gr^T_i K = Gr_F^{-i} K` lies in `V^{[i,i]}`: `(Gr^T_i K)[i]` is in the heart iff `Gr^T_i K` is
in `V^{≥i} ∩ V^{≤i}`. -/
theorem isCanonical_iff_interval (K : FilteredDerivedCategory A) :
    IsCanonical tV K ↔ ∀ i : ℤ, ((tV.interval i i).map V.ι) ((gr (-i)).obj K) := by
  constructor
  · intro hK i
    obtain ⟨Y, hY, ⟨e⟩⟩ := hK i
    obtain ⟨h₁, h₂⟩ := (tV.mem_heart_iff Y).1 hY
    refine ⟨Y⟦-i⟧, ⟨i, i, le_rfl, le_rfl, tV.ge_shift 0 (-i) i (by omega) Y h₂.ge,
      tV.le_shift 0 (-i) i (by omega) Y h₁.le⟩, ⟨?_⟩⟩
    exact (V.ι.commShiftIso (-i)).app Y ≪≫ (shiftFunctor _ (-i)).mapIso e ≪≫
      (shiftFunctorCompIsoId (DerivedCategory A) i (-i) (add_neg_cancel i)).app _
  · intro hK i
    obtain ⟨Y, ⟨m, n, hm, hn, hYm, hYn⟩, ⟨e⟩⟩ := hK i
    have hge : tV.ge i Y := tV.ge_antitone (WithBotTop.coe_le_coe.1 hm) _ hYm
    have hle : tV.le i Y := tV.le_monotone (WithBotTop.coe_le_coe.1 hn) _ hYn
    refine ⟨Y⟦i⟧, (tV.mem_heart_iff _).2 ⟨⟨tV.le_shift i i 0 (by omega) Y hle⟩,
      ⟨tV.ge_shift i i 0 (by omega) Y hge⟩⟩, ⟨?_⟩⟩
    exact (V.ι.commShiftIso i).app Y ≪≫ (shiftFunctor _ i).mapIso e

/-- `V^{[a,b]}F ⊆ VF` when `V` is closed under isomorphisms. -/
theorem grInterval_le_grIn [V.IsClosedUnderIsomorphisms] (a b : EInt) :
    grInterval tV a b ≤ grIn V := by
  intro K hK p
  obtain ⟨Y, -, ⟨e⟩⟩ := hK p
  exact V.prop_of_iso e Y.2

/-- Characterisation: `V^{[a,b]}F ⊆ V^{[a',b']}F` for `[a,b] ⊆ [a',b']`. -/
theorem grInterval_mono {a a' b b' : EInt} (ha : a' ≤ a) (hb : b ≤ b') :
    grInterval tV a b ≤ grInterval tV a' b' := by
  intro K hK p
  obtain ⟨Y, ⟨m, n, hm, hn, hYm, hYn⟩, e⟩ := hK p
  exact ⟨Y, ⟨m, n, ha.trans hm, hn.trans hb, hYm, hYn⟩, e⟩

/-- Agreement: `V^{[0,0]}F` asks every graded piece `Gr_F^p K` to lie in the heart. -/
theorem grInterval_zero_zero (K : FilteredDerivedCategory A) :
    grInterval tV (0 : ℤ) (0 : ℤ) K ↔ ∀ p : ℤ, tV.heart.map V.ι ((gr p).obj K) := by
  unfold grInterval
  rw [TStructure.interval_zero_zero]

/-- A filtered object whose only nonzero graded piece is `Gr^0` (e.g. the trivial
filtration) is canonical iff `Gr^0 K = K` lies in the heart. -/
theorem isCanonical_iff_of_isZero_gr (K : FilteredDerivedCategory A)
    (hK : ∀ p : ℤ, p ≠ 0 → IsZero ((gr p).obj K)) :
    IsCanonical tV K ↔ tV.heart.map V.ι ((gr 0).obj K) := by
  constructor
  · intro h
    have h0 := h 0
    rw [neg_zero] at h0
    exact (tV.heart.map V.ι).prop_of_iso ((shiftFunctorZero _ ℤ).app _) h0
  · intro h i
    by_cases hi : i = 0
    · subst hi
      rw [neg_zero]
      exact (tV.heart.map V.ι).prop_of_iso ((shiftFunctorZero _ ℤ).app _).symm h
    · have hZ : IsZero (((gr (-i)).obj K)⟦i⟧) :=
        (shiftFunctor _ i).map_isZero (hK _ (by omega))
      exact ⟨0, (tV.mem_heart_iff 0).2 ⟨tV.isLE_of_isZero (isZero_zero _) 0,
        tV.isGE_of_isZero (isZero_zero _) 0⟩, ⟨(V.ι.map_isZero (isZero_zero _)).iso hZ⟩⟩

variable {tV} (G : BeteEquivalence tV)

/-- Characterisation: `real ∘ G ≅ ω` on bête filtered objects. -/
theorem BeteEquivalence.nonempty_realization_obj_functor_obj (K) :
    Nonempty (G.realization.obj (G.equivalence.functor.obj K) ≅ (forget A).obj K.obj) :=
  ⟨(forget A).mapIso ((ObjectProperty.ι _).mapIso (G.equivalence.unitIso.app K).symm)⟩

/-- Characterisation: for a bounded complex `K` of the heart, `(Gr^p G⁻¹K)[p] ≅ K^p`. -/
theorem BeteEquivalence.nonempty_gr_inverse_obj (X) (p : ℤ) :
    Nonempty (((gr p).obj (G.equivalence.inverse.obj X).obj)⟦p⟧ ≅ V.ι.obj (X.obj.X p).obj) :=
  ⟨((G.grIso p).app _).symm ≪≫ V.ι.mapIso (tV.heart.ι.mapIso ((HomologicalComplex.eval _ _ p).mapIso
    ((ObjectProperty.ι _).mapIso (G.equivalence.counitIso.app X))))⟩

section Degenerate

attribute [local instance] HasDerivedCategory.standard

/-- Two categories all of whose objects are zero are equivalent. -/
noncomputable def equivalenceOfIsZero {C D : Type*} [Category* C] [Category* D] (c : C) (d : D)
    (hC : ∀ X : C, IsZero X) (hD : ∀ Y : D, IsZero Y) : C ≌ D where
  functor := { obj _ := d, map _ := 𝟙 d }
  inverse := { obj _ := c, map _ := 𝟙 c }
  unitIso := NatIso.ofComponents (fun X => (hC X).iso (hC c)) (fun _ => (hC _).eq_of_src _ _)
  counitIso := NatIso.ofComponents (fun Y => (hD d).iso (hD Y)) (fun _ => (hD _).eq_of_src _ _)
  functor_unitIso_comp _ := (hD d).eq_of_src _ _

/-- The zero abelian category: modules over the zero ring. -/
abbrev ZeroCat := ModuleCat.{0} PUnit.{1}

lemma isZero_zeroCat (X : ZeroCat) : IsZero X := by
  have : Subsingleton X := Module.subsingleton PUnit X
  exact ModuleCat.isZero_of_subsingleton X

lemma isZero_cochainComplex {H : Type*} [Category* H] [HasZeroMorphisms H]
    (h : ∀ X : H, IsZero X) (K : CochainComplex H ℤ) : IsZero K :=
  (IsZero.iff_id_eq_zero K).2 (by ext i; exact (h _).eq_of_src _ _)

lemma isZero_derivedCategory (Y : DerivedCategory ZeroCat) : IsZero Y := by
  have := Localization.essSurj (DerivedCategory.Q (C := ZeroCat))
    (HomologicalComplex.quasiIso ZeroCat (ComplexShape.up ℤ))
  exact (DerivedCategory.Q.map_isZero
    (isZero_cochainComplex isZero_zeroCat _)).of_iso (DerivedCategory.Q.objObjPreimageIso Y).symm

lemma isZero_filtered (X : CochainComplex.Filtered ZeroCat) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X
    (Functor.isZero _ fun _ => isZero_cochainComplex isZero_zeroCat _)

/-- `DF(0)` is trivial: every morphism of filtered complexes over `0` is an isomorphism, so the
localization is an equivalence. -/
lemma isZero_filteredDerivedCategory (Y : FilteredDerivedCategory ZeroCat) : IsZero Y := by
  have : (𝟭 _).IsLocalization (CochainComplex.Filtered.quasiIso ZeroCat) :=
    Functor.IsLocalization.for_id _ fun X Y f _ =>
      ⟨(isZero_filtered Y).to_ X, (isZero_filtered X).eq_of_src _ _,
        (isZero_filtered Y).eq_of_src _ _⟩
  let E := Localization.uniq (𝟭 _) (CochainComplex.Filtered.quasiIso ZeroCat).Q
    (CochainComplex.Filtered.quasiIso ZeroCat)
  exact IsZero.of_full_of_faithful_of_isZero E.inverse Y (isZero_filtered _)

/-- The zero filtered complex. -/
noncomputable def zeroFiltered : CochainComplex.Filtered ZeroCat :=
  ⟨(Functor.const _).obj 0, fun _ _ _ => inferInstance, 0, 0, fun _ _ => inferInstance,
    fun _ _ => isZero_zero _⟩

instance : (⊤ : ObjectProperty (DerivedCategory ZeroCat)).IsTriangulatedClosed₂ :=
  ⟨fun _ _ _ _ => ObjectProperty.le_isoClosure _ _ trivial⟩

instance : (⊤ : ObjectProperty (DerivedCategory ZeroCat)).IsTriangulated where

/-- The degenerate t-structure `(V, 0)` on `V = D(0)`. -/
noncomputable abbrev zeroTStructure :
    TStructure (⊤ : ObjectProperty (DerivedCategory ZeroCat)).FullSubcategory :=
  TStructure.degenerateLE _

lemma isZero_top (X : (⊤ : ObjectProperty (DerivedCategory ZeroCat)).FullSubcategory) :
    IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X (isZero_derivedCategory _)

lemma isZero_heart (X : zeroTStructure.heart.FullSubcategory) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X (isZero_top _)

/-- Degenerate: the bête equivalence for the zero abelian category `ModuleCat PUnit`, where
`D(0)`, `DF(0)`, the heart and `Cᵇ` of the heart are all trivial. -/
noncomputable def BeteEquivalence.degenerate : BeteEquivalence zeroTStructure := by
  let zV : (⊤ : ObjectProperty (DerivedCategory ZeroCat)).FullSubcategory := ⟨0, trivial⟩
  have hzV : zeroTStructure.heart zV := (zeroTStructure.mem_heart_iff zV).2
    ⟨zeroTStructure.isLE_of_isZero (isZero_top zV) 0,
      zeroTStructure.isGE_of_isZero (isZero_top zV) 0⟩
  let zH : zeroTStructure.heart.FullSubcategory := ⟨zV, hzV⟩
  have : HasZeroObject zeroTStructure.heart.FullSubcategory := ⟨zH, isZero_heart zH⟩
  exact
  { equivalence := equivalenceOfIsZero
      ⟨(CochainComplex.Filtered.quasiIso ZeroCat).Q.obj zeroFiltered, fun _ =>
        ⟨zV, hzV, ⟨(isZero_derivedCategory _).iso (isZero_derivedCategory _)⟩⟩⟩
      ⟨(CochainComplex.singleFunctor _ 0).obj zH, 0, 0, inferInstance, inferInstance⟩
      (fun X => IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X
        (isZero_filteredDerivedCategory _))
      (fun X => IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X
        (isZero_cochainComplex isZero_heart _))
    grIso _ := NatIso.ofComponents
      (fun _ => (isZero_derivedCategory _).iso (isZero_derivedCategory _))
      (fun _ => (isZero_derivedCategory _).eq_of_src _ _)
    d_eq _ _ _ _ := (isZero_derivedCategory _).eq_of_src _ _ }

end Degenerate

end FilteredDerivedCategory
