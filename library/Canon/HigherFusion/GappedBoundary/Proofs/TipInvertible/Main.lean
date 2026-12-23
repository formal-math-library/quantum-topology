/-
Splittings of an exact idempotent are invertible when whiskering makes them regular.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionReflects
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitAdjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskerBijective

/-!
# Invertibility of a split arrow

Let `f : u ⟶ x` and `r : u ⟶ z` have sections, let `K ⊣ K'` and let a retract of the identity of
`K` and its mate split as `c` and `h`. If `f` followed by `K` contains `r` as the summand of that
retract and whiskering is bijective from the 2-morphisms into `f` to those into `r`, then `c` is
invertible and carries `f` to `r`.

* `HigherFusion.isIso_homMk_of_split`: the theorem.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x y z : X.Obj}

/-- Two classes whose composite is a retract of an identity and whose other composite is one are
adjoint pairs in both orders. -/
theorem isAdjointPair_of_retract {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj} {π : hoCat.mk a ⟶ hoCat.mk b}
    {ι : hoCat.mk b ⟶ hoCat.mk a} (hι : ι ≫ π = 𝟙 _)
    (hπ : ∃ e : (Y.homSpace a a).Obj, hoCat.homMk e = π ≫ ι ∧
      Nonempty (Retract (hoCat.mk e) (hoCat.mk (Y.idHom a)))) :
    IsAdjointPair hY π ι ∧ IsAdjointPair hY ι π := by
  obtain ⟨e, he, ⟨R⟩⟩ := hπ
  obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice π
  obtain ⟨s, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice ι
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso hY he.symm
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso hY (a := s) (b := p) (c := Y.idHom b)
    (by rw [hι, hoCat.homMk_idHom])
  obtain ⟨i'⟩ := nonempty_iso_id_markedHom_idHom hY a
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom hY b
  obtain ⟨A, A'⟩ := Bicategory.nonempty_adjunction_of_retract_id
    ((Retract.ofIso i).trans ((R.map (markedHom hY a a)).trans (Retract.ofIso i'))) (j ≪≫ j')
  exact ⟨⟨p, s, rfl, rfl, A⟩, ⟨s, p, rfl, rfl, A'⟩⟩

/-- The classes of two arrows compose to that of a third when their 1-morphisms do. -/
theorem homMk_comp_eq_of_arrowHom_iso (hX : IsCompleteNFoldSegal X)
    {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (i : (arrowHom hX x y).obj (hoCat.mk a) ≫ (arrowHom hX y z).obj (hoCat.mk b) ≅
      (arrowHom hX x z).obj (hoCat.mk c)) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c := by
  obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk a ≫ hoCat.homMk b)
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso (n := n + 1) hX hd.symm
  exact hd.symm.trans (homMk_eq_of_iso hX ((arrowHom hX x z).preimageIso (j.symm ≪≫ i)))

/-- **A split exact idempotent which whiskering makes regular is invertible.** -/
theorem isIso_homMk_of_split {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    {r : (X.homSpace u z).Obj} {r' : (X.homSpace z u).Obj}
    (adjf : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    (hf : HasSection hX f g) (hr : HasSection hX r r')
    {K c : (X.homSpace x z).Obj} {K' h : (X.homSpace z x).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX x z).obj (hoCat.mk K))
      ((arrowHom hX z x).obj (hoCat.mk K')))
    (hη : HasPartner hX adj.unit) (hε : HasPartner hX adj.counit)
    {π : hoCat.mk K ⟶ hoCat.mk c} {ι : hoCat.mk c ⟶ hoCat.mk K}
    {π' : hoCat.mk K' ⟶ hoCat.mk h} {ι' : hoCat.mk h ⟶ hoCat.mk K'}
    (hι : ι ≫ π = 𝟙 _) (hι' : ι' ≫ π' = 𝟙 _)
    (hm : Bicategory.conjugateEquiv adj adj ((arrowHom hX x z).map (π ≫ ι)) =
      (arrowHom hX z x).map (π' ≫ ι'))
    (hπ : ∃ e : ((X.homSpace x z).homSpace K K).Obj, hoCat.homMk e = π ≫ ι ∧
      Nonempty (Retract (hoCat.mk e) (hoCat.mk ((X.homSpace x z).idHom K))))
    (hπ' : ∃ e : ((X.homSpace z x).homSpace K' K').Obj, hoCat.homMk e = π' ≫ ι' ∧
      Nonempty (Retract (hoCat.mk e) (hoCat.mk ((X.homSpace z x).idHom K'))))
    (i : (arrowHom hX u z).obj (hoCat.mk r) ⟶
      (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K))
    (pr : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K) ⟶
      (arrowHom hX u z).obj (hoCat.mk r))
    (hi : i ≫ pr = 𝟙 _)
    (hpr : pr ≫ i = (arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x z).map (π ≫ ι))
    (hK : ∀ A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u,
      Function.Bijective fun t : A ≫ (arrowHom hX u x).obj (hoCat.mk f) ⟶
          (arrowHom hX u x).obj (hoCat.mk f) =>
        A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ (arrowHom hX x z).obj (hoCat.mk K) ≫ pr) :
    IsIso (hoCat.homMk c) ∧ hoCat.homMk f ≫ hoCat.homMk c = hoCat.homMk r := by
  obtain ⟨hπ₁, hι₁⟩ := isAdjointPair_of_retract (isCompleteNFoldSegal_homSpace hX x z) hι hπ
  obtain ⟨hπ₂, hι₂⟩ := isAdjointPair_of_retract (isCompleteNFoldSegal_homSpace hX z x) hι' hπ'
  let F := (arrowHom hX u x).obj (hoCat.mk f)
  let P := (arrowHom hX x z).map π
  let I := (arrowHom hX x z).map ι
  have hIP : I ≫ P = 𝟙 _ := by rw [← Functor.map_comp, hι, CategoryTheory.Functor.map_id]
  rw [Functor.map_comp] at hpr
  let adjc := adj.ofSplit P I ((arrowHom hX z x).map π') ((arrowHom hX z x).map ι') hIP
    (by rw [← Functor.map_comp, hι', CategoryTheory.Functor.map_id])
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact hm)
  have hηc : HasPartner hX adjc.unit :=
    hη.comp (((hasPartner_map hπ₁).whiskerRight _).comp ((hasPartner_map hπ₂).whiskerLeft _))
  have hεc : HasPartner hX adjc.counit :=
    ((hasPartner_map hι₂).whiskerRight _).comp (((hasPartner_map hι₁).whiskerLeft _).comp hε)
  -- the regular module is the whiskered splitting
  let E : (arrowHom hX u z).obj (hoCat.mk r) ≅ F ≫ (arrowHom hX x z).obj (hoCat.mk c) :=
    ⟨i ≫ F ◁ P, F ◁ I ≫ pr, by
      rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, ← hpr, Category.assoc, hi,
        Category.comp_id, hi], by
      rw [Category.assoc, reassoc_of% hpr, ← Bicategory.whiskerLeft_comp,
        ← Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% hIP, hIP,
        Bicategory.whiskerLeft_id]⟩
  have hc : ∀ A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u,
      Function.Bijective fun t : A ≫ F ⟶ F => t ▷ (arrowHom hX x z).obj (hoCat.mk c) := fun A => by
    have e : (fun t : A ≫ F ⟶ F => t ▷ (arrowHom hX x z).obj (hoCat.mk c)) =
        Iso.homCongr (Bicategory.whiskerLeftIso A E ≪≫ (α_ _ _ _).symm) E ∘
          fun t => A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ (arrowHom hX x z).obj (hoCat.mk K) ≫ pr := by
      funext t
      refine Eq.symm ?_
      calc _ = (α_ _ _ _).hom ≫ A ◁ (F ◁ I ≫ pr ≫ i) ≫ (α_ _ _ _).inv ≫
            t ▷ _ ≫ (pr ≫ i) ≫ F ◁ P := by
            simp [E, Iso.homCongr_apply]
        _ = (α_ _ _ _).hom ≫ A ◁ F ◁ ((I ≫ P) ≫ I) ≫ (α_ _ _ _).inv ≫
            t ▷ _ ≫ F ◁ (P ≫ I ≫ P) := by
            rw [hpr]; simp [F, P, I]
        _ = t ▷ _ ≫ F ◁ (I ≫ P) := by
            rw [hIP, Category.id_comp, Category.comp_id,
              ← reassoc_of% Bicategory.comp_whiskerLeft A F I,
              Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, hIP]
        _ = _ := by rw [hIP]; simp
    rw [e]
    exact (Iso.homCongr _ _).bijective.comp (hK A)
  have hv := adjf.isIso_whisker_unit_of_bijective adjc hc
  have hFη : IsIso (F ◁ adjc.unit) := by
    have := hf.isIso_of_whiskerRight ((hasPartner_of_isIso _).comp
      ((hηc.whiskerLeft _).comp (hasPartner_of_isIso _))) hv
    have := IsIso.of_isIso_comp_left (ρ_ F).inv (F ◁ adjc.unit ≫ (α_ _ _ _).inv)
    exact IsIso.of_isIso_comp_right (F ◁ adjc.unit) (α_ _ _ _).inv
  have := hf.isIso_of_whiskerLeft hηc hFη
  have hcε : IsIso ((arrowHom hX x z).obj (hoCat.mk c) ◁ adjc.counit) := by
    have e := adjc.left_triangle
    simp only [Bicategory.leftZigzag, bicategoricalComp] at e
    have : IsIso (adjc.unit ▷ (arrowHom hX x z).obj (hoCat.mk c)) := inferInstance
    rw [← IsIso.eq_inv_comp] at e
    simp at e
    rw [← IsIso.eq_inv_comp] at e
    rw [e]
    infer_instance
  have : IsIso ((F ≫ (arrowHom hX x z).obj (hoCat.mk c)) ◁ adjc.counit) := by
    rw [Bicategory.comp_whiskerLeft]
    infer_instance
  have := hr.isIso_of_whiskerLeft hεc (by
    have e : (arrowHom hX u z).obj (hoCat.mk r) ◁ adjc.counit = E.hom ▷ _ ≫
        (F ≫ (arrowHom hX x z).obj (hoCat.mk c)) ◁ adjc.counit ≫ E.inv ▷ _ := by
      rw [← Bicategory.whisker_exchange_assoc, Bicategory.hom_inv_whiskerRight, Category.comp_id]
    rw [e]
    exact IsIso.comp_isIso' (Bicategory.whiskerRightIso E _).isIso_hom
      (IsIso.comp_isIso' this (Bicategory.whiskerRightIso E.symm _).isIso_hom))
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX x
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX z
  refine ⟨⟨hoCat.homMk h, ?_, ?_⟩, homMk_comp_eq_of_arrowHom_iso hX E.symm⟩
  · rw [homMk_comp_eq_of_arrowHom_iso hX ((asIso adjc.unit).symm ≪≫ j.symm), hoCat.homMk_idHom]
  · rw [homMk_comp_eq_of_arrowHom_iso hX (asIso adjc.counit ≪≫ j'.symm), hoCat.homMk_idHom]

end HigherFusion

end
