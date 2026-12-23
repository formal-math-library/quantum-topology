import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Generating
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ModelCategory.Lifting

/-!
# Fibrant complexes

In an abelian category a cochain complex `I` has the right lifting property of `I ⟶ 0` against
monomorphic quasi-isomorphisms exactly if it is K-injective with injective terms. In a
Grothendieck abelian category there is therefore a functorial monomorphic quasi-isomorphism into
such a complex.
-/

open CategoryTheory Category Limits MorphismProperty ZeroObject

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

open HomComplex mappingCone in
/-- The cone of an identity is acyclic. -/
lemma acyclic_mappingCone_id (K : CochainComplex C ℤ) : (mappingCone (𝟙 K)).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, (homotopyToZeroOfId K).homologyMap_eq n,
    HomologicalComplex.homologyMap_zero]

/-- A map between acyclic complexes is a quasi-isomorphism. -/
lemma quasiIso_of_acyclic {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : K.Acyclic)
    (hL : L.Acyclic) : QuasiIso f := by
  rw [quasiIso_iff]
  exact fun n ↦ (quasiIsoAt_iff_exactAt f n (hK n)).2 (hL n)

open HomComplex mappingCone in
/-- A fibrant complex is K-injective. -/
lemma isKInjective_of_rlp {I : CochainComplex C ℤ}
    (h : (trivialCofibrations C).rlp (0 : I ⟶ 0)) : I.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    have hm : Mono (inr (𝟙 K)) := HomologicalComplex.mono_of_mono_f _ fun n ↦
      ⟨fun x y hxy ↦ by simpa using hxy =≫ (snd (𝟙 K)).v n n (add_zero n)⟩
    have hq : QuasiIso (inr (𝟙 K)) := quasiIso_of_acyclic _ hK (acyclic_mappingCone_id K)
    have := h (inr (𝟙 K)) ⟨hm, hq⟩
    have sq : CommSq f (inr (𝟙 K)) (0 : I ⟶ 0) (0 : mappingCone (𝟙 K) ⟶ 0) := ⟨by simp⟩
    refine ⟨(Homotopy.ofEq ?_).trans ((((homotopyToZeroOfId K).compLeft (inr (𝟙 K))).compRight
      sq.lift).trans (Homotopy.ofEq (by simp)))⟩
    simp

open HomComplex mappingCone in
/-- The terms of a fibrant complex are injective. -/
lemma injective_of_rlp {I : CochainComplex C ℤ}
    (h : (trivialCofibrations C).rlp (0 : I ⟶ 0)) (n : ℤ) : Injective (I.X n) where
  factors {A B} g a _ := by
    let S := fun X : C ↦ (singleFunctor C (n + 1)).obj X
    let α : Cochain (S A) I (-1) := Cochain.fromSingleMk g (by omega)
    let z : Cocycle (S A) I 0 := Cocycle.mk (δ (-1) 0 α) 1 (by simp) (δ_δ _ _ _ _)
    let t : mappingCone (𝟙 (S A)) ⟶ I := desc (𝟙 (S A)) α z.homOf
      (by rw [id_comp]; exact (Cocycle.cochain_ofHom_homOf_eq_coe z).symm)
    let sa : S A ⟶ S B := (singleFunctor C (n + 1)).map a
    let i : mappingCone (𝟙 (S A)) ⟶ mappingCone (𝟙 (S B)) :=
      mappingCone.map (𝟙 _) (𝟙 _) sa sa (by simp)
    have hm : Mono i := HomologicalComplex.mono_of_mono_f _ fun p ↦ by
      have hs : ∀ q, Mono (sa.f q) := fun q ↦ by
        by_cases hq : q = n + 1
        · subst hq
          refine ((monomorphisms C).arrow_mk_iso_iff (Arrow.isoMk
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (n + 1) A)
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (n + 1) B) ?_)).2
            (show Mono a by assumption)
          change _ = ((HomologicalComplex.single C (ComplexShape.up ℤ) (n + 1)).map a).f (n + 1) ≫ _
          rw [HomologicalComplex.single_map_f_self, assoc, assoc, Iso.inv_hom_id, comp_id]
          rfl
        · exact ⟨fun _ _ _ ↦
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (n + 1) A q hq).eq_of_tgt _ _⟩
      have h₁ : i.f p ≫ (fst (𝟙 (S B))).1.v p (p + 1) rfl =
          (fst (𝟙 (S A))).1.v p (p + 1) rfl ≫ sa.f (p + 1) := by
        simp [i, mappingCone.map, ext_from_iff _ (p + 1) p rfl]
      have h₂ : i.f p ≫ (snd (𝟙 (S B))).v p p (add_zero p) =
          (snd (𝟙 (S A))).v p p (add_zero p) ≫ sa.f p := by
        simp [i, mappingCone.map, ext_from_iff _ (p + 1) p rfl]
      refine ⟨fun x y hxy ↦ ext_to _ p (p + 1) rfl ?_ ?_⟩
      · rw [← cancel_mono (sa.f (p + 1)), assoc, assoc, ← h₁, reassoc_of% hxy]
      · rw [← cancel_mono (sa.f p), assoc, assoc, ← h₂, reassoc_of% hxy]
    have hq : QuasiIso i :=
      quasiIso_of_acyclic _ (acyclic_mappingCone_id _) (acyclic_mappingCone_id _)
    have := h i ⟨hm, hq⟩
    have sq : CommSq t i (0 : I ⟶ 0) (0 : mappingCone (𝟙 (S B)) ⟶ 0) := ⟨by simp⟩
    refine ⟨(HomologicalComplex.singleObjXSelf (.up ℤ) (n + 1) B).inv ≫
      (inl (𝟙 (S B))).v (n + 1) n (by omega) ≫ sq.lift.f n, ?_⟩
    have hi : (inl (𝟙 (S A))).v (n + 1) n (by omega) ≫ i.f n =
        sa.f (n + 1) ≫ (inl (𝟙 (S B))).v (n + 1) n (by omega) := by
      simp [i, mappingCone.map]
    have ht : (inl (𝟙 (S A))).v (n + 1) n (by omega) ≫ i.f n ≫ sq.lift.f n =
        α.v (n + 1) n (by omega) := by
      rw [← HomologicalComplex.comp_f, sq.fac_left]
      simp [t]
    rw [← cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) (n + 1) A).hom]
    refine Eq.trans ?_ ((Cochain.fromSingleMk_v g (by omega : (n + 1) + (-1) = n)))
    rw [← ht, reassoc_of% hi]
    simp [sa, S, singleFunctor, singleFunctors, HomologicalComplex.single_map_f_self]

/-- A K-injective complex of injective objects is fibrant. -/
lemma rlp_of_isKInjective (I : CochainComplex C ℤ) [I.IsKInjective]
    (hI : ∀ n, Injective (I.X n)) : (trivialCofibrations C).rlp (0 : I ⟶ 0) := by
  intro A B i hi
  have : Mono i := hi.1
  refine ⟨fun {t b} sq ↦ ?_⟩
  let hsq : ∀ n, (sq.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).LiftStruct := fun n ↦
    { l := @Injective.factorThru _ _ (I.X n) (A.X n) (B.X n) (hI n) (t.f n) (i.f n) inferInstance
      fac_left := @Injective.comp_factorThru _ _ (I.X n) (A.X n) (B.X n) (hI n) (t.f n) (i.f n) _
      fac_right := (IsZero.eq_of_tgt
        ((HomologicalComplex.eval C (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)) _ _) }
  have hK : IsLimit (KernelFork.ofι (𝟙 I) (comp_zero : 𝟙 I ≫ (0 : I ⟶ 0) = 0)) :=
    KernelFork.IsLimit.ofId _ rfl
  obtain ⟨α, hα⟩ := IsKInjective.eq_δ_of_cocycle
    (Lifting.cocycle₁ sq hsq (hπ := cokernel.condition i) (cokernelIsCokernel i) hK)
    ((quasiIso_iff_acyclic_cokernel i).1 hi.2) 0 (by simp)
  exact Lifting.hasLift sq hsq (hπ := cokernel.condition i) (cokernelIsCokernel i) hK α hα

/-- The fibrant complexes are the K-injective complexes of injective objects. -/
lemma rlp_zero_iff_isKInjective (I : CochainComplex C ℤ) :
    (trivialCofibrations C).rlp (0 : I ⟶ 0) ↔ I.IsKInjective ∧ ∀ n, Injective (I.X n) :=
  ⟨fun h ↦ ⟨isKInjective_of_rlp h, injective_of_rlp h⟩,
    fun h ↦ have := h.1; rlp_of_isKInjective I h.2⟩

variable (C) [IsGrothendieckAbelian.{w} C]

/-- In a Grothendieck abelian category every complex has a functorial monomorphic
quasi-isomorphism into a K-injective complex of injective objects. -/
theorem exists_functorial_kInjective_resolution :
    ∃ (R : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (η : 𝟭 _ ⟶ R), ∀ K,
      Mono (η.app K) ∧ QuasiIso (η.app K) ∧ (R.obj K).IsKInjective ∧
        ∀ n, Injective ((R.obj K).X n) := by
  let d := functorialFactorizationData (trivialCofibrations C) (trivialCofibrations C).rlp
  let toZero : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) :=
    { obj := fun K ↦ Arrow.mk (0 : K ⟶ 0)
      map := fun {K L} f ↦ Arrow.homMk f (𝟙 _) (by simp) }
  refine ⟨toZero ⋙ d.Z, { app := fun K ↦ d.i.app (toZero.obj K)
                          naturality := fun K L f ↦ d.i.naturality (toZero.map f) }, fun K ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := d.hi (toZero.obj K)
  have hp := d.hp (toZero.obj K)
  rw [(isZero_zero _).eq_of_tgt (d.p.app (toZero.obj K)) 0] at hp
  exact ⟨h₁, h₂, (rlp_zero_iff_isKInjective _).1 hp⟩

end CochainComplex
