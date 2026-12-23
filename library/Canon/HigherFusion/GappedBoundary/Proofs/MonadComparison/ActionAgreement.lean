/-
Actions at a unit whose whiskerings give equivalences agree up to an isomorphism of the letters.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.UnitRealisation
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ExactSplitting

/-!
# Agreement of two actions at a unit

Let two letters `t`, `t'` at a unit act on `l` and `l'` so that whiskering by the modules followed
by the actions gives equivalences from the 2-morphisms out of the identity to the endomorphisms of
the modules, and let an equivalence between these endomorphisms be conjugation by an isomorphism
after composing each module with an arrow. Then an isomorphism of the letters carries one composed
action to the other.

## Main results

* `CategoryTheory.Bicategory.whiskerRight_comp_action`: an action on a composite, at a 2-morphism
  out of the identity.
* `HigherFusion.FusEmbedding.exists_iso_conjugate_actions`: the isomorphism of the letters.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open TensorCat
open scoped Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c : B} {t : a ⟶ a} {l : a ⟶ b} {k : b ⟶ c} {w : a ⟶ c}

/-- An action on `l` followed by `k`, restricted along a 2-morphism out of the identity whose
restricted action on `l` is `x`, is `x` followed by `k`. -/
theorem whiskerRight_comp_action (j : w ≅ l ≫ k) {α : t ≫ l ⟶ l} {q : 𝟙 a ⟶ t} {x : l ⟶ l}
    (h : q ▷ l ≫ α = (λ_ l).hom ≫ x) :
    q ▷ w ≫ t ◁ j.hom ≫ (α_ t l k).inv ≫ α ▷ k ≫ j.inv =
      (λ_ w).hom ≫ j.hom ≫ x ▷ k ≫ j.inv := by
  rw [← whisker_exchange_assoc, id_whiskerLeft, Category.assoc, Category.assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

end CategoryTheory.Bicategory

namespace HigherFusion

/-- The equivalence that two equivalences into endomorphisms and one between these give. -/
theorem exists_equivalence_comp_inv {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] (F : A ⥤ B) [F.IsEquivalence] (Θ : B ⥤ D) [Θ.IsEquivalence] (F' : C ⥤ D)
    [F'.IsEquivalence] :
    ∃ (G : A ⥤ C) (_ : G.IsEquivalence), ∀ x, Nonempty (F'.obj (G.obj x) ≅ Θ.obj (F.obj x)) :=
  ⟨F ⋙ Θ ⋙ F'.inv, inferInstance, fun _ => ⟨F'.asEquivalence.counitIso.app _⟩⟩

/-- Where equivalences at the identity are realised and the identity generates, an isomorphism of
the letters carries one composed action to the other. -/
theorem exists_iso_conjugate_actions_of_realisation {n : ℕ}
    {P : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal P) {u z z' s : P.Obj}
    {t t' : (P.homSpace u u).Obj}
    {l : (P.homSpace u z).Obj} {l' : (P.homSpace u z').Obj}
    (j₀ : (readHom hX (𝟙 P) u u).obj (hoCat.mk (P.idHom u)) ≅ 𝟙 _)
    (a : (readHom hX (𝟙 P) u u).obj (hoCat.mk t) ≫
        (readHom hX (𝟙 P) u z).obj (hoCat.mk l) ⟶
      (readHom hX (𝟙 P) u z).obj (hoCat.mk l))
    (a' : (readHom hX (𝟙 P) u u).obj (hoCat.mk t') ≫
        (readHom hX (𝟙 P) u z').obj (hoCat.mk l') ⟶
      (readHom hX (𝟙 P) u z').obj (hoCat.mk l'))
    {K : markedObj (n := n + 1) hX (objMap (𝟙 P) z) ⟶ markedObj (n := n + 1) hX (objMap (𝟙 P) s)}
    {K' : markedObj (n := n + 1) hX (objMap (𝟙 P) z') ⟶ markedObj (n := n + 1) hX (objMap (𝟙 P) s)}
    {W W' : markedObj (n := n + 1) hX (objMap (𝟙 P) u) ⟶ markedObj (n := n + 1) hX (objMap (𝟙 P) s)}
    (j : W ≅ (readHom hX (𝟙 P) u z).obj (hoCat.mk l) ≫ K)
    (j' : W' ≅ (readHom hX (𝟙 P) u z').obj (hoCat.mk l') ≫ K') (Φ : W ≅ W')
    (F : hoCat ((P.homSpace u u).homSpace (P.idHom u) t) ⥤
      hoCat ((P.homSpace u z).homSpace l l)) [F.IsEquivalence]
    (hF : ∀ (q : ((P.homSpace u u).homSpace (P.idHom u) t).Obj)
        (φ : hoCat.mk (P.idHom u) ⟶ hoCat.mk t)
        (χ : hoCat.mk l ⟶ hoCat.mk l), φ = hoCat.homMk q →
        χ = hoCat.homMk (F.obj (hoCat.mk q)).as →
      (readHom hX (𝟙 P) u z).map χ =
        (λ_ _).inv ≫ (j₀.inv ≫ (readHom hX (𝟙 P) u u).map φ) ▷ _ ≫ a)
    (F' : hoCat ((P.homSpace u u).homSpace (P.idHom u) t') ⥤
      hoCat ((P.homSpace u z').homSpace l' l')) [F'.IsEquivalence]
    (hF' : ∀ (q : ((P.homSpace u u).homSpace (P.idHom u) t').Obj)
        (φ : hoCat.mk (P.idHom u) ⟶ hoCat.mk t')
        (χ : hoCat.mk l' ⟶ hoCat.mk l'), φ = hoCat.homMk q →
        χ = hoCat.homMk (F'.obj (hoCat.mk q)).as →
      (readHom hX (𝟙 P) u z').map χ =
        (λ_ _).inv ≫ (j₀.inv ≫ (readHom hX (𝟙 P) u u).map φ) ▷ _ ≫ a')
    (Θ : hoCat ((P.homSpace u z).homSpace l l) ⥤
      hoCat ((P.homSpace u z').homSpace l' l')) [Θ.IsEquivalence]
    (hΦ : ∀ (e : hoCat ((P.homSpace u z).homSpace l l))
        (χ : hoCat.mk l ⟶ hoCat.mk l) (χ' : hoCat.mk l' ⟶ hoCat.mk l'),
        χ = hoCat.homMk e.as → χ' = hoCat.homMk (Θ.obj e).as →
      (j.hom ≫ (readHom hX (𝟙 P) u z).map χ ▷ K ≫ j.inv) ≫ Φ.hom =
        Φ.hom ≫ j'.hom ≫ (readHom hX (𝟙 P) u z').map χ' ▷ K' ≫ j'.inv)
    (hψ : ∀ (G : hoCat ((P.homSpace u u).homSpace (P.idHom u) t) ⥤
        hoCat ((P.homSpace u u).homSpace (P.idHom u) t')) [G.IsEquivalence],
      ∃ ψ : hoCat.mk t ≅ hoCat.mk t', ∀ x, hoCat.homMk x.as ≫ ψ.hom = hoCat.homMk (G.obj x).as)
    (hgen : ∀ {A : markedObj (n := n + 1) hX (objMap (𝟙 P) u) ⟶
      markedObj (n := n + 1) hX (objMap (𝟙 P) u)}
      {f g : A ≫ W ⟶ W}, (∀ q : 𝟙 _ ⟶ A, q ▷ W ≫ f = q ▷ W ≫ g) → f = g) :
    ∃ ψ : hoCat.mk t ≅ hoCat.mk t',
      ((readHom hX (𝟙 P) u u).obj (hoCat.mk t) ◁ j.hom ≫ (α_ _ _ _).inv ≫
          a ▷ K ≫ j.inv) ≫ Φ.hom =
        ((readHom hX (𝟙 P) u u).map ψ.hom ▷ W ≫ _ ◁ Φ.hom) ≫
          (readHom hX (𝟙 P) u u).obj (hoCat.mk t') ◁ j'.hom ≫ (α_ _ _ _).inv ≫
            a' ▷ K' ≫ j'.inv := by
  obtain ⟨G, _, hG⟩ := exists_equivalence_comp_inv F Θ F'
  obtain ⟨ψ, hψ'⟩ := hψ G
  refine ⟨ψ, (cancel_mono Φ.inv).1 (hgen fun q => ?_)⟩
  have hU := isCompleteNFoldSegal_homSpace hX u u
  have : (hoCat.map (homSpaceMap (𝟙 P) u u)).Full := by
    rw [show hoCat.map (homSpaceMap (𝟙 P) u u) = 𝟭 _ from
      (congrArg hoCat.map (homSpaceMap_id P u u)).trans (hoCat.map_id _)]
    exact (inferInstance : (𝟭 (hoCat (P.homSpace u u))).Full)
  obtain ⟨φ, hφ⟩ := (readHom hX (𝟙 P) u u).map_surjective (j₀.hom ≫ q)
  obtain ⟨q₀, hq₀⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice φ
  obtain ⟨r, hr⟩ : ∃ r, hoCat.mk r = G.obj (hoCat.mk q₀) := ⟨_, rfl⟩
  have i : Nonempty (F'.obj (hoCat.mk r) ≅ Θ.obj (F.obj (hoCat.mk q₀))) := by
    rw [hr]
    exact hG _
  have hq : q = j₀.inv ≫ (readHom hX (𝟙 P) u u).map φ :=
    (Iso.inv_hom_id_assoc j₀ q).symm.trans (congrArg (j₀.inv ≫ ·) hφ.symm)
  have hq' : q ≫ (readHom hX (𝟙 P) u u).map ψ.hom =
      j₀.inv ≫ (readHom hX (𝟙 P) u u).map (φ ≫ ψ.hom) := by
    rw [hq, Functor.map_comp, Category.assoc]
  have hφψ : φ ≫ ψ.hom = hoCat.homMk r := by
    rw [← hq₀]
    exact (hψ' (hoCat.mk q₀)).trans (congrArg (fun y => hoCat.homMk y.as) hr.symm)
  have h₁ := hF q₀ φ _ hq₀.symm rfl
  have h₂ := hF' r _ (hoCat.homMk (Θ.obj (F.obj (hoCat.mk q₀))).as) hφψ
    (homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX u z') i.some.symm)
  rw [← hq, Iso.eq_inv_comp] at h₁
  rw [← hq', Iso.eq_inv_comp] at h₂
  have hs := hΦ (F.obj (hoCat.mk q₀)) _ _ rfl rfl
  calc
    _ = ((λ_ W).hom ≫ j.hom ≫
        (readHom hX (𝟙 P) u z).map
          (hoCat.homMk (F.obj (hoCat.mk q₀)).as) ▷ K ≫ j.inv) ≫ Φ.hom ≫ Φ.inv := by
      rw [← Bicategory.whiskerRight_comp_action j h₁.symm]
      simp
    _ = (λ_ W).hom ≫ (Φ.hom ≫ j'.hom ≫
        (readHom hX (𝟙 P) u z').map (hoCat.homMk (Θ.obj (F.obj (hoCat.mk q₀))).as) ▷ K' ≫
          j'.inv) ≫ Φ.inv := by
      rw [← hs]
      simp
    _ = (q ≫ (readHom hX (𝟙 P) u u).map ψ.hom) ▷ W ≫
        (_ ◁ Φ.hom) ≫ (_ ◁ j'.hom ≫ (α_ _ _ _).inv ≫ a' ▷ K' ≫ j'.inv) ≫ Φ.inv := by
      rw [← Bicategory.whisker_exchange_assoc, ← Category.assoc _ (_ ◁ j'.hom ≫ _) Φ.inv,
        Bicategory.whiskerRight_comp_action j' h₂.symm]
      simp
    _ = _ := by simp

end HigherFusion


namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

-- at the dimension `3` the types of the statement are compared with those at `0 + 3`
set_option maxHeartbeats 400000 in
/-- **An isomorphism of the letters carries one composed action to the other.** -/
theorem exists_iso_conjugate_actions (hX : IsCompleteNFoldSegal (E.part.obj (1 : ℕ)))
    {u z z' s : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {t t' : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    {l : ((E.part.obj (1 : ℕ)).homSpace u z).Obj} {l' : ((E.part.obj (1 : ℕ)).homSpace u z').Obj}
    (j₀ : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj
      (hoCat.mk ((E.part.obj (1 : ℕ)).idHom u)) ≅ 𝟙 _)
    (a : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj (hoCat.mk t) ≫
        (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).obj (hoCat.mk l) ⟶
      (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).obj (hoCat.mk l))
    (a' : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj (hoCat.mk t') ≫
        (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').obj (hoCat.mk l') ⟶
      (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').obj (hoCat.mk l'))
    {K : markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) z) ⟶
      markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) s)}
    {K' : markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) z') ⟶
      markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) s)}
    {W W' : markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) u) ⟶
      markedObj (n := 0 + 1) hX (objMap (𝟙 (E.part.obj (1 : ℕ))) s)}
    (j : W ≅ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).obj (hoCat.mk l) ≫ K)
    (j' : W' ≅ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').obj (hoCat.mk l') ≫ K') (Φ : W ≅ W')
    (F : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l)) [F.IsEquivalence]
    (hF : ∀ (q : (((E.part.obj (1 : ℕ)).homSpace u u).homSpace
          ((E.part.obj (1 : ℕ)).idHom u) t).Obj)
        (φ : hoCat.mk ((E.part.obj (1 : ℕ)).idHom u) ⟶ hoCat.mk t)
        (χ : hoCat.mk l ⟶ hoCat.mk l), φ = hoCat.homMk q →
        χ = hoCat.homMk (F.obj (hoCat.mk q)).as →
      (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).map χ =
        (λ_ _).inv ≫ (j₀.inv ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map φ) ▷ _ ≫ a)
    (F' : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t') ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z').homSpace l' l')) [F'.IsEquivalence]
    (hF' : ∀ (q : (((E.part.obj (1 : ℕ)).homSpace u u).homSpace
          ((E.part.obj (1 : ℕ)).idHom u) t').Obj)
        (φ : hoCat.mk ((E.part.obj (1 : ℕ)).idHom u) ⟶ hoCat.mk t')
        (χ : hoCat.mk l' ⟶ hoCat.mk l'), φ = hoCat.homMk q →
        χ = hoCat.homMk (F'.obj (hoCat.mk q)).as →
      (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').map χ =
        (λ_ _).inv ≫ (j₀.inv ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map φ) ▷ _ ≫ a')
    (Θ : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z').homSpace l' l')) [Θ.IsEquivalence]
    (hΦ : ∀ (e : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l))
        (χ : hoCat.mk l ⟶ hoCat.mk l) (χ' : hoCat.mk l' ⟶ hoCat.mk l'),
        χ = hoCat.homMk e.as → χ' = hoCat.homMk (Θ.obj e).as →
      (j.hom ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).map χ ▷ K ≫ j.inv) ≫ Φ.hom =
        Φ.hom ≫ j'.hom ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').map χ' ▷ K' ≫ j'.inv) :
    ∃ ψ : hoCat.mk t ≅ hoCat.mk t',
      ((readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj (hoCat.mk t) ◁ j.hom ≫ (α_ _ _ _).inv ≫
          a ▷ K ≫ j.inv) ≫ Φ.hom =
        ((readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map ψ.hom ▷ W ≫ _ ◁ Φ.hom) ≫
          (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj (hoCat.mk t') ◁ j'.hom ≫ (α_ _ _ _).inv ≫
            a' ▷ K' ≫ j'.inv := by
  with_reducible
    exact exists_iso_conjugate_actions_of_realisation (n := 0) hX j₀ a a' j j' Φ F hF F' hF' Θ hΦ
      (fun G _ => E.exists_iso_of_equivalence hu G) (E.eq_of_forall_unit_whiskerRight hu)

end HigherFusion.FusEmbedding

end
