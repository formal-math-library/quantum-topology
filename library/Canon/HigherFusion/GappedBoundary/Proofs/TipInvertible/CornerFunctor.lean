/-
Whiskering by an arrow with a cornered unit, on the endomorphisms of an arrow before it.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TransposeClasses
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CornerTranspose

/-!
# Whiskering at a cornered unit

Let `f : u ⟶ x` and `k : x ⟶ s` have right adjoints and let a cut unit `η ≫ e ▷ k'` of `k` be an
exact inclusion of the identity. Through the transpositions of `f` and of the composite, whiskering
by `k` followed by `e` is composition with an exact inclusion, hence fully faithful on the
endomorphisms of `f`.

* `HigherFusion.exists_cornerFunctor`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x s : X.Obj}

/-- **The corner functor.** Conjugated by transpositions, composition with the whiskered cut unit
is fully faithful and acts on classes as whiskering by `k` followed by `e`. -/
theorem exists_cornerFunctor {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    {k : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX s}
    {k' : markedObj (n := n + 1) hX s ⟶ markedObj (n := n + 1) hX x}
    (adjk : Bicategory.Adjunction k k') (e : k ⟶ k) (σ' : k ≫ k' ⟶ 𝟙 _)
    (hσ : (adjk.unit ≫ e ▷ k') ≫ σ' = 𝟙 _)
    (hσ' : ReadsIdRetract hX (σ' ≫ adjk.unit ≫ e ▷ k'))
    {w : (X.homSpace u s).Obj} {w' : (X.homSpace s u).Obj}
    (J : (arrowHom hX u x).obj (hoCat.mk f) ≫ k ≅ (arrowHom hX u s).obj (hoCat.mk w))
    (J' : k' ≫ (arrowHom hX x u).obj (hoCat.mk g) ≅ (arrowHom hX s u).obj (hoCat.mk w'))
    {m m' : (X.homSpace u u).Obj}
    (i : (arrowHom hX u u).obj (hoCat.mk (X.idHom u)) ≅ 𝟙 _)
    (ψ : (arrowHom hX u u).obj (hoCat.mk m) ≅
      (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x u).obj (hoCat.mk g))
    (ψ' : (arrowHom hX u u).obj (hoCat.mk m') ≅
      (arrowHom hX u s).obj (hoCat.mk w) ≫ (arrowHom hX s u).obj (hoCat.mk w'))
    (Q : hoCat ((X.homSpace u u).homSpace (X.idHom u) m) ⥤
      hoCat ((X.homSpace u x).homSpace f f)) [Q.IsEquivalence]
    (hQ : IsTransposition hX adj i ψ Q)
    (Q' : hoCat ((X.homSpace u u).homSpace (X.idHom u) m') ⥤
      hoCat ((X.homSpace u s).homSpace w w)) [Q'.IsEquivalence]
    (hQ' : IsTransposition hX (Canon.BicatAdjunction.ofIsoRight
      (Canon.BicatAdjunction.ofIsoLeft (adj.comp adjk) J) J') i ψ' Q')
    (hfin : ∀ (v : hoCat ((X.homSpace u u).homSpace m m')) (p q : v ⟶ v),
      p ≫ q = 𝟙 v → q ≫ p = 𝟙 v) :
    ∃ l : hoCat ((X.homSpace u u).homSpace m m'),
      (Q.inv ⋙ compRight (isCompleteNFoldSegal_homSpace hX u u) _ l ⋙ Q').Full ∧
      (Q.inv ⋙ compRight (isCompleteNFoldSegal_homSpace hX u u) _ l ⋙ Q').Faithful ∧
      ∀ t, (arrowHom hX u s).map (hoCat.homMk
          ((Q.inv ⋙ compRight (isCompleteNFoldSegal_homSpace hX u u) _ l ⋙ Q').obj t).as) =
        J.inv ≫ ((arrowHom hX u x).map (hoCat.homMk t.as) ▷ k ≫ _ ◁ e) ≫ J.hom := by
  have hU := isCompleteNFoldSegal_homSpace hX u u
  let F := arrowHom hX u u
  let f₀ := (arrowHom hX u x).obj (hoCat.mk f)
  let σ := adjk.unit ≫ e ▷ k'
  let M := Bicategory.whiskerLeftIso f₀ (α_ k k' ((arrowHom hX x u).obj (hoCat.mk g))) ≪≫
    (α_ f₀ k _).symm ≪≫ Bicategory.whiskerRightIso J _ ≪≫ Bicategory.whiskerLeftIso _ J' ≪≫
      ψ'.symm
  let Λ := ψ.hom ≫ f₀ ◁ ((λ_ _).inv ≫ σ ▷ _) ≫ M.hom
  let Λ' := M.inv ≫ f₀ ◁ (σ' ▷ _ ≫ (λ_ _).hom) ≫ ψ.inv
  obtain ⟨l, hl⟩ := exists_map_homMk_eq F hU.1 Λ
  obtain ⟨l', hl'⟩ := exists_map_homMk_eq F hU.1 Λ'
  have hΛ : Λ ≫ Λ' = 𝟙 _ := by
    simp only [Λ, Λ', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, Category.assoc,
      ← Bicategory.comp_whiskerRight_assoc, hσ]
    simp
  have hr : IsIdRetractClass (hoCat.homMk l'.as ≫ hoCat.homMk l.as) := by
    obtain ⟨φ, hφ, h⟩ := ((hσ'.whiskerRight _).whiskerLeft f₀).conj M.symm
      |>.exists_class (Iso.refl _)
    have : hoCat.homMk l'.as ≫ hoCat.homMk l.as = φ := F.map_injective (by
      rw [Functor.map_comp, hl, hl']
      refine Eq.trans ?_ (h.trans (by simp [F]))
      simp [Λ, Λ', σ])
    exact this ▸ hφ
  obtain ⟨_, _⟩ := full_faithful_compRight_of_classes hU (a := X.idHom u) l
    (l := hoCat.homMk l'.as) (F.map_injective (by rw [Functor.map_comp, hl, hl', hΛ, F.map_id]))
    hr hfin
  refine ⟨l, inferInstance, inferInstance, fun t => ?_⟩
  let Y := Q.inv.obj t
  have ht : hoCat.homMk (Q.obj Y).as = hoCat.homMk t.as :=
    homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX u x) (Q.asEquivalence.counitIso.app t)
  have hY := hQ Y
  rw [ht] at hY
  let Y' := (compRight hU _ l).obj Y
  have hY' := hQ' Y'
  have e₁ : hoCat.homMk Y'.as = hoCat.homMk Y.as ≫ hoCat.homMk l.as :=
    homMk_compFunctor_obj hU Y l
  rw [e₁, Functor.map_comp, hl] at hY'
  refine hY'.trans ?_
  rw [hY, ← Bicategory.homEquiv₂_symm_cornered adj adjk _ e]
  let γ := i.inv ≫ F.map (hoCat.homMk Y.as) ≫ ψ.hom
  refine Eq.trans (congrArg (fun q => (λ_ _).inv ≫ q) ((congrArg _ ?_).trans
    (Bicategory.homEquiv₂_symm_ofIso (adj.comp adjk) J J'
      (γ ≫ f₀ ◁ ((λ_ _).inv ≫ σ ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)))) ?_
  · simp [γ, F, Λ, M, σ]
  · simp [γ, F, σ, f₀]

end HigherFusion

end
