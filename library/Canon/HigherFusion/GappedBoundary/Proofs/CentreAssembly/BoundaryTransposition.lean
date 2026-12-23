/-
Transposition at the triple of a boundary value.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryClasses
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetTranspose
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.CounitArrows
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.TransposeEquivalence

/-!
# Transposition at the triple of a boundary value

Whiskering by `f` followed by an inclusion of the transposed unit is an equivalence, and so is
including an arrow out of the identity followed by the whiskered counit.

* `HigherFusion.BoundaryTriple.isEquivalence_whisker_unit`
* `HigherFusion.BoundaryTriple.exists_inclusion_equivalence`
* `HigherFusion.BoundaryTriple.exists_transposeData`: the inclusion of the unit and the counit.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
  BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Conjugate

universe v

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c d : Y.Obj}

/-- An equivalence followed by composition with fixed arrows, the first one invertible. -/
theorem exists_conjugate_equivalence {C : Type*} [Category C]
    (W : C ⥤ hoCat (Y.homSpace b c)) (z : C → hoCat (Y.homSpace b c))
    (hz : ∀ s, Nonempty (W.obj s ≅ z s)) (k : hoCat (Y.homSpace a b))
    [IsIso (hoCat.homMk k.as)] (l : hoCat (Y.homSpace c d))
    (h : (W ⋙ compRight hY b l).IsEquivalence) :
    ∃ G : C ⥤ hoCat (Y.homSpace a d), G.IsEquivalence ∧
      ∀ s, Nonempty (G.obj s ≅
        (compFunctor hY a c d).obj ((compFunctor hY a b c).obj (k, z s), l)) :=
  ⟨(W ⋙ compRight hY b l) ⋙ compLeft hY d k,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h (isEquivalence_compLeft hY k.as), fun s =>
      ⟨(compLeft hY d k).mapIso ((compRight hY b l).mapIso (hz s).some) ≪≫
        (nonempty_compLeft_compRight hY k l).some.symm.app _⟩⟩

end Conjugate

namespace BoundaryTriple

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X} {a b : X.Obj}
  {f : (X.homSpace a b).Obj} (D : BoundaryTriple hX f)
  (i : (arrowHom hX a a).obj (hoCat.mk (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))) ≅
    𝟙 _)
  (s : hoCat ((X.homSpace a a).homSpace (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))
    D.q))

/-- **Whiskering by `f` followed by the inclusion of the unit is an equivalence.** -/
theorem isEquivalence_whisker_unit
    (hs : (arrowHom hX a a).map (hoCat.homMk s.as) =
      i.hom ≫ D.adj.unit ≫ ((arrowFrame hX a b a).iso D.τ₃).inv)
    {f' v : (X.homSpace a b).Obj} {o : (X.homSpace b b).Obj}
    (τ' : (arrowSpan hX a b b).Point f' o v) (l : hoCat ((X.homSpace a b).homSpace D.f₁ f'))
    [IsIso (hoCat.homMk l.as)] :
    ((arrowSpan hX a b b).whiskerFst D.τ₂ τ' l ⋙
      compLeft (isCompleteNFoldSegal_homSpace hX a b) v (D.inclusion s)).IsEquivalence := by
  have hA := isCompleteNFoldSegal_homSpace hX a b
  obtain ⟨L, hL⟩ := exists_map_homMk_eq (arrowHom hX a b) hA.1
    ((λ_ _).inv ≫ D.adj.unit ▷ (arrowHom hX a b).obj (hoCat.mk D.f₂) ≫ (α_ _ _ _).hom ≫
      (arrowHom hX a b).obj (hoCat.mk D.f₁) ◁ ((arrowFrame hX b a b).iso D.τ₀).inv ≫
        ((arrowFrame hX a b b).iso D.τ₂).inv)
  have hEq := isEquivalence_whiskerFst_unit_arrows hX D.τ₂ τ' l D.adj
    ((arrowFrame hX b a b).iso D.τ₀) L hL
  obtain ⟨m, hm⟩ := exists_map_homMk_eq (arrowHom hX a b) hA.1 (D.entryIso i).hom
  have : IsIso (hoCat.homMk m.as) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ (arrowHom hX a b) (hm ▸ inferInstance) _
  have hid : (arrowHom hX a b).map (hoCat.homMk (hoCat.mk ((X.homSpace a b).idHom D.f₂)).as) =
      𝟙 _ := (congrArg _ (hoCat.homMk_idHom D.f₂)).trans ((arrowHom hX a b).map_id _)
  have h : hoCat.homMk (D.inclusion s).as = hoCat.homMk m.as ≫ hoCat.homMk L.as := by
    apply (arrowHom hX a b).map_injective
    have h₁₂ := isFramed_tripleAssoc hX a b a b D.t D.τ₃ D.τ₂ D.τ₁ D.τ₀ D.face₃ D.face₂ D.face₁
      D.face₀
    have h₁ : ((arrowFrame hX a b a).iso D.τ₃).inv ▷ _ ≫ ((arrowFrame hX a a b).iso D.τ₁).inv =
        (α_ _ _ _).hom ≫ (arrowHom hX a b).obj (hoCat.mk D.f₁) ◁
          ((arrowFrame hX b a b).iso D.τ₀).inv ≫ ((arrowFrame hX a b b).iso D.τ₂).inv := by
      rw [← cancel_mono ((arrowFrame hX a b b).iso D.τ₂).hom,
        ← cancel_mono ((arrowHom hX a b).obj (hoCat.mk D.f₁) ◁
          ((arrowFrame hX b a b).iso D.τ₀).hom)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← h₁₂]
      simp
    simp only [inclusion, homMk_compFunctor_obj, Functor.map_comp,
      (arrowFrame hX a a b).map_comp, hid, Bicategory.whiskerLeft_id, Category.comp_id,
      hs, hm, hL, entryIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc, h₁,
      Iso.hom_inv_id_assoc]
  obtain ⟨e⟩ := nonempty_iso_of_homMk_eq hA (a := (D.inclusion s).as)
    (a' := ((compFunctor hA _ _ _).obj (m, L)).as)
    (h.trans (homMk_compFunctor_obj hA m L).symm)
  obtain ⟨c⟩ := nonempty_compLeft_comp hA (d := v) m L
  let e' : compLeft hA v (D.inclusion s) ≅ compLeft hA v ((compFunctor hA _ _ _).obj (m, L)) :=
    Functor.isoWhiskerRight (NatIso.ofComponents (fun k => e.prod (Iso.refl k)) fun h =>
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id h).trans (Category.id_comp h).symm)) _
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    ((Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ (c ≪≫ e'.symm))
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hEq (isEquivalence_compLeft hA m.as))

variable {o : (X.homSpace b b).Obj} (σx : (arrowSpan hX a b b).Point f o f)
  (io : (arrowHom hX b b).obj (hoCat.mk o) ≅ 𝟙 _)

/-- **Including an arrow and whiskering the counit is an equivalence.** -/
theorem exists_inclusion_equivalence (h : hoCat ((X.homSpace b b).homSpace D.p o))
    (hh : (arrowHom hX b b).map (hoCat.homMk h.as) = ((arrowFrame hX b a b).iso D.τ₀).hom ≫
      (arrowHom hX b a).obj (hoCat.mk D.g) ◁ ((D.entryIso i).inv ≫ (D.exitIso σx io).inv) ≫
        D.adj.counit ≫ io.inv) :
    ∃ G : hoCat ((X.homSpace a a).homSpace (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))
        D.q) ⥤ hoCat ((X.homSpace a b).homSpace f f),
      G.IsEquivalence ∧ ∀ s, Nonempty (G.obj s ≅ (compFunctor (isCompleteNFoldSegal_homSpace hX a b)
        f D.r f).obj (D.inclusion s, (D.whisker σx).obj h)) := by
  have hA := isCompleteNFoldSegal_homSpace hX a b
  let κ := D.exitIso σx io
  let θ := D.entryIso i
  let adj := D.adj.ofIsoLeft (κ ≪≫ θ)
  let F := (arrowHom hX a b)
  let l : hoCat ((X.homSpace a b).homSpace D.f₂ D.f₂) := hoCat.mk ((X.homSpace a b).idHom D.f₂)
  have hl : hoCat.homMk l.as = 𝟙 _ := hoCat.homMk_idHom D.f₂
  have : IsIso (hoCat.homMk l.as) := hl ▸ inferInstance
  let ψ := (arrowFrame hX a b a).iso D.τ₃ ≪≫ Bicategory.whiskerRightIso κ _
  have he : F.map (hoCat.homMk ((D.whisker σx).obj h).as) = ((arrowFrame hX a a b).iso D.τ₁).hom ≫
      (arrowHom hX a a).obj (hoCat.mk D.q) ◁ inv (F.map (hoCat.homMk l.as)) ≫
        ψ.hom ▷ F.obj (hoCat.mk D.f₂) ≫ (α_ _ _ _).hom ≫
          F.obj (hoCat.mk f) ◁ adj.counit ≫ (ρ_ _).hom := by
    have h₁₂ := isFramed_tripleAssoc hX a b a b D.t D.τ₃ D.τ₂ D.τ₁ D.τ₀ D.face₃ D.face₂ D.face₁
      D.face₀
    let e := ((arrowFrame hX b a b).iso D.τ₀).hom ≫
      (arrowHom hX b a).obj (hoCat.mk D.g) ◁ (θ.inv ≫ κ.inv) ≫ D.adj.counit
    have hκ : (F.map (hoCat.homMk D.k₁.as)) ▷ (arrowHom hX b b).obj (hoCat.mk D.p) ≫
        F.obj (hoCat.mk f) ◁ (e ≫ io.inv) ≫ ((arrowFrame hX a b b).iso σx).inv =
        F.obj (hoCat.mk D.f₁) ◁ e ≫ (ρ_ _).hom ≫ κ.hom := by
      rw [Bicategory.whiskerLeft_comp, Category.assoc, ← Bicategory.whisker_exchange_assoc]
      simp [κ, exitIso, F]
    simp only [CompSpan.whiskerFst, whisker, Functor.comp_obj, CategoryTheory.Prod.sectR_obj,
      (arrowFrame hX a b b).map_comp, F, hh, hl, (arrowHom hX a b).map_id, IsIso.inv_id,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc, adj,
      Bicategory.Adjunction.ofIsoLeft, Iso.trans_inv, ψ, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight]
    rw [Bicategory.associator_naturality_left_assoc, reassoc_of% h₁₂,
      ← Bicategory.whisker_exchange_assoc κ.hom (_ ≫ D.adj.counit),
      ← Bicategory.whiskerLeft_comp_assoc, Bicategory.rightUnitor_naturality]
    refine congrArg (_ ≫ ·) ?_
    simpa [e, F, κ, θ] using hκ
  have hEq := isEquivalence_whiskerSnd_arrows hX (leftUnitPoint hX a b D.f₂) D.τ₁ l adj ψ
    ((D.whisker σx).obj h) he
  have := D.isIso₂
  obtain ⟨sw⟩ := CompSpan.nonempty_comp_swap (arrowSpan hX a a b) (leftUnitPoint hX a b D.f₂) D.τ₁
  exact exists_conjugate_equivalence hA
    ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b D.f₂).swap D.τ₁.swap l)
    (fun s => ((arrowSpan hX a a b).comp (leftUnitPoint hX a b D.f₂) D.τ₁).obj (s, l))
    (fun s => ⟨sw.app (l, s)⟩) D.k₂ ((D.whisker σx).obj h) hEq

include io in
/-- An inclusion of the unit and a counit, with transposition an equivalence, the transpose of
the counit an identity, and every transposed arrow the transpose followed by one at the counit. -/
theorem exists_transposeData :
    ∃ (L : hoCat ((X.homSpace a b).homSpace f D.r))
      (e : hoCat ((X.homSpace b b).homSpace D.p o)),
      Nonempty ((D.transpose σx L).obj e ≅ hoCat.mk ((X.homSpace a b).idHom f)) ∧
      (D.transpose σx L).IsEquivalence ∧
      ((arrowSpan hX a b b).whiskerFst D.τ₂ D.τ₂ (hoCat.mk ((X.homSpace a b).idHom D.f₁)) ⋙
        compLeft (isCompleteNFoldSegal_homSpace hX a b) D.r L).IsEquivalence ∧
      (∀ s h, Nonempty ((compFunctor (isCompleteNFoldSegal_homSpace hX a b) f D.r f).obj
          (D.inclusion s, (D.whisker σx).obj h) ≅
        (compFunctor (isCompleteNFoldSegal_homSpace hX a b) f f f).obj ((D.transpose σx L).obj h,
          (compFunctor (isCompleteNFoldSegal_homSpace hX a b) f D.r f).obj
            (D.inclusion s, (D.whisker σx).obj e)))) ∧
      ∃ G : hoCat ((X.homSpace a a).homSpace
          (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂)) D.q) ⥤
          hoCat ((X.homSpace a b).homSpace f f),
        G.IsEquivalence ∧ ∀ s, Nonempty (G.obj s ≅
          (compFunctor (isCompleteNFoldSegal_homSpace hX a b) f D.r f).obj
            (D.inclusion s, (D.whisker σx).obj e)) := by
  let hA := isCompleteNFoldSegal_homSpace hX a b
  have := D.isIso₁
  obtain ⟨i⟩ := nonempty_pathArrow_iso_id hX a (objMap (startPath X a b) D.f₂)
  obtain ⟨sη, hη⟩ := exists_map_homMk_eq (arrowHom hX a a)
    (isCompleteNFoldSegal_homSpace hX a a).1
    (i.hom ≫ D.adj.unit ≫ ((arrowFrame hX a b a).iso D.τ₃).inv)
  obtain ⟨e, he⟩ := exists_map_homMk_eq (arrowHom hX b b) (isCompleteNFoldSegal_homSpace hX b b).1
    (((arrowFrame hX b a b).iso D.τ₀).hom ≫ (arrowHom hX b a).obj (hoCat.mk D.g) ◁
      ((D.entryIso i).inv ≫ (D.exitIso σx io).inv) ≫ D.adj.counit ≫ io.inv)
  have hid : IsIso (hoCat.homMk (hoCat.mk ((X.homSpace a b).idHom D.f₁)).as) := by
    change IsIso (hoCat.homMk ((X.homSpace a b).idHom D.f₁))
    rw [hoCat.homMk_idHom]
    infer_instance
  refine ⟨D.inclusion sη, e, nonempty_iso_of_homMk_eq hA (a := _) ?_,
    D.isEquivalence_whisker_unit i sη hη σx D.k₁, D.isEquivalence_whisker_unit i sη hη D.τ₂ _,
    fun s h => nonempty_iso_of_homMk_eq hA (a := _) ?_, D.exists_inclusion_equivalence i σx io e he⟩
  · apply (arrowHom hX a b).map_injective
    rw [hoCat.homMk_idHom, (arrowHom hX a b).map_id]
    refine (D.map_inclusion_whisker σx i io sη e).trans (Eq.trans ?_
      (transposedCell_unit_counit (θ := D.entryIso i) (κ := D.exitIso σx io) D.adj))
    simp [hη, he]
  · refine Eq.trans ?_ (homMk_compFunctor_obj hA _ _).symm
    apply (arrowHom hX a b).map_injective
    rw [(arrowHom hX a b).map_comp]
    refine (D.map_inclusion_whisker σx i io s h).trans ?_
    rw [transposedCell_comp D.adj]
    refine congrArg₂ (· ≫ ·) (Eq.symm ((D.map_inclusion_whisker σx i io sη h).trans ?_))
      (Eq.symm ((D.map_inclusion_whisker σx i io s e).trans ?_))
    · simp [hη]
    · simp [he]

end BoundaryTriple

end HigherFusion

end
