import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed subschemes from ideals on affine points

If every morphism from an affine scheme `Spec A` to `X` carries an ideal of `A`, compatibly with
ring maps, then the points at which the ideal vanishes are the points of a closed subscheme of `X`.
-/

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The ring map corresponding to an affine open subscheme of an affine scheme. -/
noncomputable def affineOpenRingMap {A : CommRingCat.{u}} (V : (Spec A).affineOpens) :
    A ⟶ Γ(Spec A, V.1) :=
  (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op

lemma SpecMap_affineOpenRingMap {A : CommRingCat.{u}} (V : (Spec A).affineOpens) :
    Spec.map (affineOpenRingMap V) = V.2.fromSpec := by
  rw [affineOpenRingMap, Spec.map_comp, ← IsAffineOpen.fromSpec_toSpecΓ V.2, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

section

variable (I : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → Ideal A)
  (hI : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) (x : Spec A ⟶ X),
    I (Spec.map φ ≫ x) = (I x).map φ.hom)

/-- The ideal sheaf of a compatible family of ideals on affine points. -/
noncomputable def idealSheafOfPointIdeals : X.IdealSheafData where
  ideal U := I U.2.fromSpec
  map_ideal_basicOpen U f := by
    have h := U.2.map_fromSpec (X.affineBasicOpen f).2 (homOfLE (X.basicOpen_le f)).op
    exact (hI _ _).symm.trans (congrArg (fun x ↦ I x) h)

lemma map_ideal_eq_map {A : CommRingCat.{u}} (x : Spec A ⟶ X) (U : X.affineOpens)
    (V : (Spec A).affineOpens) (hV : V.1 ≤ x ⁻¹ᵁ U.1) :
    ((idealSheafOfPointIdeals I hI).ideal U).map (x.appLE U.1 V.1 hV).hom =
      (I x).map (affineOpenRingMap V).hom := by
  show (I U.2.fromSpec).map _ = _
  rw [← hI, ← hI, IsAffineOpen.SpecMap_appLE_fromSpec _ U.2 V.2, SpecMap_affineOpenRingMap]

include hI in
/-- A compatible family of ideals on affine points cuts out a closed subscheme. -/
theorem exists_isClosedImmersion_of_pointIdeals :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧
      ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ X),
        (∃ y : Spec A ⟶ Z, y ≫ i = x) ↔ I x = ⊥ := by
  let J := idealSheafOfPointIdeals I hI
  refine ⟨J.subscheme, J.subschemeι, inferInstance, fun A x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro ⟨y, rfl⟩
    have hle : J ≤ (y ≫ J.subschemeι).ker :=
      J.ker_subschemeι.ge.trans (y.le_ker_comp J.subschemeι)
    refine le_bot_iff.1 fun a ha ↦ ?_
    have hloc : ∀ V : (Spec A).affineOpens, ∀ U : X.affineOpens,
        V.1 ≤ (y ≫ J.subschemeι) ⁻¹ᵁ U.1 → affineOpenRingMap V a = 0 := by
      intro V U hV
      have hmem : (affineOpenRingMap V).hom a ∈ (I (y ≫ J.subschemeι)).map
          (affineOpenRingMap V).hom := Ideal.mem_map_of_mem _ ha
      rw [← map_ideal_eq_map I hI _ U V hV] at hmem
      refine Ideal.mem_bot.1 ((Ideal.map_le_iff_le_comap.2 fun s hs ↦ ?_) hmem)
      rw [Ideal.mem_comap, Ideal.mem_bot, Scheme.Hom.appLE, CommRingCat.comp_apply,
        Scheme.Hom.ideal_ker_le _ U (hle U hs), map_zero]
    choose U hU V hV hVU using fun p : Spec A ↦
      show ∃ U : X.affineOpens, (y ≫ J.subschemeι) p ∈ U.1 ∧
          ∃ V : (Spec A).affineOpens, p ∈ V.1 ∧ V.1 ≤ (y ≫ J.subschemeι) ⁻¹ᵁ U.1 by
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ ((y ≫ J.subschemeι) p)) isOpen_univ
        obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVU⟩ :=
          (Spec A).isBasis_affineOpens.exists_subset_of_mem_open
            (a := p) hxU ((y ≫ J.subschemeι) ⁻¹ᵁ U).isOpen
        exact ⟨⟨U, hU⟩, hxU, ⟨V, hV⟩, hpV, hVU⟩
    have hzero : (Scheme.ΓSpecIso A).inv a = 0 :=
      (Spec A).sheaf.eq_of_locally_eq' (fun p ↦ (V p).1) ⊤ (fun p ↦ homOfLE le_top)
        (fun p _ ↦ Opens.mem_iSup.2 ⟨p, hV p⟩) _ _ fun p ↦ by
          exact (hloc (V p) (U p) (hVU p)).trans (map_zero _).symm
    have := congrArg (Scheme.ΓSpecIso A).hom hzero
    rwa [map_zero, ← CommRingCat.comp_apply, Iso.inv_hom_id] at this
  · have hker : J ≤ x.ker := Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U s hs ↦ by
      rw [RingHom.mem_ker]
      choose V hV hVU using fun p : x ⁻¹ᵁ U.1 ↦
        show ∃ V : (Spec A).affineOpens, p.1 ∈ V.1 ∧ V.1 ≤ x ⁻¹ᵁ U.1 by
          obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVU⟩ :=
            (Spec A).isBasis_affineOpens.exists_subset_of_mem_open p.2 (x ⁻¹ᵁ U.1).isOpen
          exact ⟨⟨V, hV⟩, hpV, hVU⟩
      refine (Spec A).sheaf.eq_of_locally_eq' (fun p ↦ (V p).1) (x ⁻¹ᵁ U.1)
        (fun p ↦ homOfLE (hVU p)) (fun p hp ↦ Opens.mem_iSup.2 ⟨⟨p, hp⟩, hV _⟩) _ _ fun p ↦ ?_
      refine Eq.trans ?_ (map_zero _).symm
      have hmem := Ideal.mem_map_of_mem (x.appLE U.1 (V p).1 (hVU p)).hom hs
      rw [map_ideal_eq_map I hI x U (V p) (hVU p), hx, Ideal.map_bot, Ideal.mem_bot] at hmem
      exact hmem
    exact ⟨IsClosedImmersion.lift J.subschemeι x (J.ker_subschemeι.trans_le hker),
      IsClosedImmersion.lift_fac _ _ _⟩

end

end AlgebraicGeometry
