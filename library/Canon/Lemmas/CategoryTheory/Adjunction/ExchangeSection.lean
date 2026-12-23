import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Sections of counits by base change

Let `Q ⊣ Ru` have a left inverse `S` of `Q` up to isomorphism, let `Q` be `F ⊣ R` followed by a
fully faithful functor, and let a square from `Q` and `F` to `P' ⊣ R'` and `Q'` have invertible
exchange maps.  Then the counit of `Q ⊣ Ru` has a natural section, and an isomorphism of
`Ru ⋙ Q` with `P' ⋙ R'` carries it to the unit.  So, in a preadditive category, a natural
complement of the unit of `P' ⊣ R'` gives a natural kernel of the counit of `Q ⊣ Ru`.  For a
bundle with fibre `G` and a section this computes the comonad of the atlas.

See more: Lurie, *Higher algebra*, Section 4.7.4 (adjointable squares).

## Main results

* `CategoryTheory.Adjunction.exists_section_counit_exchange`: the section and the isomorphism;
* `CategoryTheory.Adjunction.exists_splitting_counit_of_section`: the kernel of the counit.
-/

namespace CategoryTheory.Adjunction

open Category

variable {A P Y Z : Type*} [Category* A] [Category* P] [Category* Y] [Category* Z]
  {F : A ⥤ P} {R : P ⥤ A} {Q : A ⥤ Y} {Ru : Y ⥤ A} {P' : Y ⥤ Z} {R' : Z ⥤ Y} {Q' : P ⥤ Z}
  (adjF : F ⊣ R) (adjQ : Q ⊣ Ru) (adjP : P' ⊣ R') (e : Q ⋙ P' ≅ F ⋙ Q')

/-- **The section of the counit and base change.** -/
theorem exists_section_counit_exchange {S : Y ⥤ A} (iS : S ⋙ Q ≅ 𝟭 Y) {I : P ⥤ Y} [I.Full]
    [I.Faithful] (j : F ⋙ I ≅ Q) (hβ : ∀ N, IsIso (exchangeMap adjF adjP e.hom N)) :
    ∃ (s : 𝟭 Y ⟶ Ru ⋙ Q) (Ψ : Ru ⋙ Q ≅ P' ⋙ R'),
      s ≫ adjQ.counit = 𝟙 _ ∧ s ≫ Ψ.hom = adjP.unit := by
  let c : ∀ M, I.obj (F.obj (S.obj M)) ⟶ M := fun M => j.hom.app (S.obj M) ≫ iS.hom.app M
  let t : ∀ M, Q.obj (R.obj (F.obj (S.obj M))) ⟶ M := fun M =>
    j.inv.app _ ≫ I.map (adjF.counit.app _) ≫ c M
  let κ : ∀ M, R.obj (F.obj (S.obj M)) ⟶ Ru.obj M := fun M => adjQ.homEquiv _ _ (t M)
  have hκ : ∀ M, IsIso (κ M) := fun M => by
    refine isIso_of_yoneda_map_bijective _ fun X => ?_
    have h : (fun x : X ⟶ R.obj (F.obj (S.obj M)) => x ≫ κ M) =
        ((((adjF.homEquiv _ _).symm.trans (Functor.FullyFaithful.ofFullyFaithful I).homEquiv).trans
          (Iso.homCongr (j.app X) (j.app _ ≪≫ iS.app M))).trans (adjQ.homEquiv X M)) := by
      funext x
      refine (adjQ.homEquiv_naturality_left x (t M)).symm.trans (congrArg (adjQ.homEquiv X M) ?_)
      have hj := j.inv.naturality x
      simp only [Functor.comp_map] at hj
      simp [t, c, Iso.homCongr, adjF.homEquiv_counit, reassoc_of% hj]
    rw [h]
    exact Equiv.bijective _
  let K : S ⋙ F ⋙ R ⟶ Ru :=
    { app := κ
      naturality := fun M M' f => by
        refine (adjQ.homEquiv_naturality_left _ _).symm.trans
          ((congrArg (adjQ.homEquiv _ _) ?_).trans (adjQ.homEquiv_naturality_right _ _))
        have h₁ := j.inv.naturality (R.map (F.map (S.map f)))
        simp only [Functor.comp_map] at h₁
        have h₂ := j.hom.naturality (S.map f)
        simp only [Functor.comp_map] at h₂
        have h₃ := iS.hom.naturality f
        simp only [Functor.comp_map, Functor.id_map] at h₃
        have h₄ := congrArg I.map (adjF.counit_naturality (F.map (S.map f)))
        simp only [I.map_comp] at h₄
        simp [t, c, reassoc_of% h₁, reassoc_of% h₄, reassoc_of% h₂, h₃] }
  have : ∀ M, IsIso (K.app M) := hκ
  have : IsIso K := NatIso.isIso_of_isIso_app K
  let β : R ⋙ Q ⟶ Q' ⋙ R' :=
    { app := exchangeMap adjF adjP e.hom
      naturality := fun _ _ f => exchangeMap_naturality adjF adjP e.hom f }
  have : ∀ N, IsIso (β.app N) := hβ
  have : IsIso β := NatIso.isIso_of_isIso_app β
  let iV : (S ⋙ F) ⋙ Q' ≅ P' := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft S e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight iS P' ≪≫ Functor.leftUnitor P'
  let Ψ : Ru ⋙ Q ≅ P' ⋙ R' := Functor.isoWhiskerRight (asIso K).symm Q ≪≫
    NatIso.ofComponents (fun M => asIso (β.app (F.obj (S.obj M))) ≪≫ R'.mapIso (iV.app M))
      (fun {M M'} f => by
        have h₁ := β.naturality (F.map (S.map f))
        have h₂ := iV.hom.naturality f
        simp only [Functor.comp_map] at h₁ h₂ ⊢
        simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.app_hom, reassoc_of% h₁,
          assoc, ← R'.map_comp, h₂])
  have hu : ∀ M, adjF.unit.app (S.obj M) ≫ κ M =
      adjQ.unit.app (S.obj M) ≫ Ru.map (iS.hom.app M) := fun M => by
    have h₁ := j.inv.naturality (adjF.unit.app (S.obj M))
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h₁
    refine (adjQ.homEquiv_naturality_left _ _).symm.trans ((congrArg _ ?_).trans
      (adjQ.homEquiv_unit _ _ _))
    simp only [t, c, reassoc_of% h₁, ← I.map_comp_assoc, adjF.left_triangle_components,
      I.map_id, id_comp, Iso.inv_hom_id_app_assoc]
  let s : 𝟭 Y ⟶ Ru ⋙ Q := iS.inv ≫ Functor.whiskerRight (Functor.whiskerLeft S adjF.unit ≫ K) Q
  refine ⟨s, Ψ, ?_, ?_⟩
  · ext M
    have h := congrArg Q.map (hu M)
    have hc := adjQ.counit.naturality (iS.hom.app M)
    simp only [Functor.map_comp, Functor.comp_map, Functor.id_map] at h hc
    simp only [Functor.id_obj, Functor.comp_obj] at hc
    have hK : K.app M = κ M := rfl
    simp [s, hK, reassoc_of% h, hc]
  · ext M
    have he := e.hom.naturality (adjF.unit.app (S.obj M))
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at he
    have hn := adjP.unit.naturality (Q.map (adjF.unit.app (S.obj M)))
    simp only [Functor.id_map, Functor.comp_map] at hn
    have hi := adjP.unit.naturality (iS.inv.app M)
    simp only [Functor.id_map, Functor.comp_map] at hi
    simp only [s, Ψ, iV, β, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp, assoc, Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      asIso_inv, NatIso.ofComponents_hom_app, asIso_hom, Functor.mapIso_hom, Iso.app_hom,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
      Functor.isoWhiskerLeft_hom, exchangeMap, adjP.homEquiv_unit, NatIso.isIso_inv_app,
      id_comp]
    have hK : Q.map (K.app M) ≫ Q.map (inv (K.app M)) = 𝟙 _ := by
      rw [← Q.map_comp, IsIso.hom_inv_id, Q.map_id]
    simp only [Functor.id_obj, Functor.comp_obj] at hn hi ⊢
    rw [reassoc_of% hK, reassoc_of% hn, reassoc_of% hi, ← R'.map_comp, ← R'.map_comp,
      ← R'.map_comp, ← R'.map_comp, ← R'.map_comp, ← R'.map_comp, reassoc_of% he,
      ← Q'.map_comp_assoc, adjF.left_triangle_components, Q'.map_id, id_comp,
      e.hom_inv_id_app_assoc, ← P'.map_comp_assoc, iS.inv_hom_id_app]
    simp

variable [Preadditive Y]

/-- **A natural kernel of a counit with a section**, from a complement of the unit it goes to. -/
theorem exists_splitting_counit_of_section {T T' M' : Y ⥤ Y} {ε : T ⟶ 𝟭 Y} {s : 𝟭 Y ⟶ T}
    (hs : s ≫ ε = 𝟙 _) (Ψ : T ≅ T') {η : 𝟭 Y ⟶ T'} (hη : s ≫ Ψ.hom = η) (ι₀ : M' ⟶ T')
    (h : ∀ x, ∃ (p : T'.obj x ⟶ x) (q : T'.obj x ⟶ M'.obj x),
      η.app x ≫ p = 𝟙 x ∧ ι₀.app x ≫ q = 𝟙 _ ∧ p ≫ η.app x + q ≫ ι₀.app x = 𝟙 _) :
    ∃ (ι : M' ⟶ T) (w : ∀ x, ι.app x ≫ ε.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  subst hη
  let a := ι₀ ≫ Ψ.inv
  have hsx : ∀ x, s.app x ≫ ε.app x = 𝟙 x := fun x => congr_app hs x
  refine ⟨a - a ≫ ε ≫ s, fun x => ?_, fun x => ?_⟩
  · simp [hsx]
  obtain ⟨p, q, hp, hq, hsum⟩ := h x
  simp only [NatTrans.comp_app, Category.assoc] at hp hsum
  have h₀ : s.app x ≫ Ψ.hom.app x ≫ q = 0 := by
    have h₁ := congrArg (fun f => s.app x ≫ Ψ.hom.app x ≫ f ≫ q) hsum
    simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, reassoc_of% hp, hq, comp_id,
      id_comp, add_eq_left] at h₁
    exact h₁
  refine ⟨⟨Ψ.hom.app x ≫ q, s.app x, ?_, hsx x, ?_⟩⟩
  · simp [a, Preadditive.sub_comp, h₀, hq]
  · have hs' : s.app x ≫ ε.app x ≫ s.app x = s.app x :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hsx x)).trans (id_comp _))
    have hq' : q ≫ ι₀.app x = 𝟙 _ - p ≫ s.app x ≫ Ψ.hom.app x := eq_sub_of_add_eq' hsum
    simp [a, Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% hq', hs']

end CategoryTheory.Adjunction
