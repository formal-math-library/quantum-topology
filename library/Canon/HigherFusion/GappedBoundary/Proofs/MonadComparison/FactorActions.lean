import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionAgreement
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingCells

/-!
# Actions of moved modules along a factor

Two modules are moved to modules with one target. If the endomorphisms of the first module arrow
correspond to those of the second by an equivalence that commutes with the two movings, an
isomorphism of the letters and one of the moved arrows conjugate the moved actions.

* `HigherFusion.FusEmbedding.exists_conjugate_movedActions`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open HigherFusion.SplitColimits (readIso₃)
open TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- An isomorphism in the homotopy bicategory between two arrows comes from one of them. -/
theorem exists_iso_readHom {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} {A B : (X.homSpace x y).Obj}
    (i : (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ≅ (readHom hX (𝟙 X) x y).obj (hoCat.mk B)) :
    ∃ j : hoCat.mk A ≅ hoCat.mk B, (readHom hX (𝟙 X) x y).map j.hom = i.hom := by
  have : (hoCat.map (homSpaceMap (𝟙 X) x y)).IsEquivalence := by
    rw [(congrArg hoCat.map (homSpaceMap_id X x y)).trans (hoCat.map_id _)]
    exact (inferInstance : (𝟭 (hoCat (X.homSpace x y))).IsEquivalence)
  exact ⟨(readHom hX (𝟙 X) x y).preimageIso i, Functor.map_preimage _ _⟩

/-- Two conjugations that agree, compared along the change of the middle object. -/
theorem conj_comp_eq {K : Type*} [Category K] {A B T T' : K} {j : A ≅ T} {J : A ≅ T'} {j' : B ≅ T'}
    {Φ : A ⟶ B} {P : T ⟶ T} {Q : T' ⟶ T'} (h : j.hom ≫ P ≫ j.inv = J.hom ≫ Q ≫ J.inv)
    (hΦ : Φ = J.hom ≫ j'.inv) :
    (j.hom ≫ P ≫ j.inv) ≫ Φ = Φ ≫ j'.hom ≫ Q ≫ j'.inv := by
  rw [h, hΦ]
  simp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

set_option maxHeartbeats 1600000 in
-- the types of the statement are compared at the dimension `3` with those at `0 + 3`
/-- **Moved actions along a factor are conjugate.** -/
theorem FusEmbedding.exists_conjugate_movedActions
    (hX : IsCompleteNFoldSegal (E.part.obj (1 : ℕ))) {u z z' s : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u)
    {p : ((E.part.obj (1 : ℕ)).compSpace u u z).Obj}
    {p' : ((E.part.obj (1 : ℕ)).compSpace u u z').Obj}
    {q q' : ((E.part.obj (1 : ℕ)).compSpace u u s).Obj}
    {t t' : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    {l tl : ((E.part.obj (1 : ℕ)).homSpace u z).Obj}
    {l' tl' : ((E.part.obj (1 : ℕ)).homSpace u z').Obj}
    {M A M' A' : ((E.part.obj (1 : ℕ)).homSpace u s).Obj}
    {pa : objMap ((E.part.obj (1 : ℕ)).compFirst u u z) p = t}
    {pb : objMap ((E.part.obj (1 : ℕ)).compSecond u u z) p = l}
    {pd : objMap ((E.part.obj (1 : ℕ)).compComposite u u z) p = tl}
    {pa' : objMap ((E.part.obj (1 : ℕ)).compFirst u u z') p' = t'}
    {pb' : objMap ((E.part.obj (1 : ℕ)).compSecond u u z') p' = l'}
    {pd' : objMap ((E.part.obj (1 : ℕ)).compComposite u u z') p' = tl'}
    {qa : objMap ((E.part.obj (1 : ℕ)).compFirst u u s) q = t}
    {qb : objMap ((E.part.obj (1 : ℕ)).compSecond u u s) q = M}
    {qd : objMap ((E.part.obj (1 : ℕ)).compComposite u u s) q = A}
    {qa' : objMap ((E.part.obj (1 : ℕ)).compFirst u u s) q' = t'}
    {qb' : objMap ((E.part.obj (1 : ℕ)).compSecond u u s) q' = M'}
    {qd' : objMap ((E.part.obj (1 : ℕ)).compComposite u u s) q' = A'}
    {θ : hoCat.mk tl ⟶ hoCat.mk l} {θ₁ : hoCat.mk A ⟶ hoCat.mk M}
    {θ' : hoCat.mk tl' ⟶ hoCat.mk l'} {θ₁' : hoCat.mk A' ⟶ hoCat.mk M'}
    {π : ((E.part.obj (1 : ℕ)).homSpace z s).Obj} {π' : ((E.part.obj (1 : ℕ)).homSpace z' s).Obj}
    {τ : ((E.part.obj (1 : ℕ)).compSpace u z s).Obj}
    {τa : objMap ((E.part.obj (1 : ℕ)).compFirst u z s) τ = l}
    {τb : objMap ((E.part.obj (1 : ℕ)).compSecond u z s) τ = π}
    {τd : objMap ((E.part.obj (1 : ℕ)).compComposite u z s) τ = M}
    {τ' : ((E.part.obj (1 : ℕ)).compSpace u z' s).Obj}
    {τa' : objMap ((E.part.obj (1 : ℕ)).compFirst u z' s) τ' = l'}
    {τb' : objMap ((E.part.obj (1 : ℕ)).compSecond u z' s) τ' = π'}
    {τd' : objMap ((E.part.obj (1 : ℕ)).compComposite u z' s) τ' = M'}
    (hmove : readAct hX qa qb qd θ₁ = _ ◁ (readIso₃ hX τ τa τb τd).hom ≫
      (Bicategory.associator _ _ _).inv ≫ readAct hX pa pb pd θ ▷ _ ≫
        (readIso₃ hX τ τa τb τd).inv)
    (hmove' : readAct hX qa' qb' qd' θ₁' = _ ◁ (readIso₃ hX τ' τa' τb' τd').hom ≫
      (Bicategory.associator _ _ _).inv ≫ readAct hX pa' pb' pd' θ' ▷ _ ≫
        (readIso₃ hX τ' τa' τb' τd').inv)
    (j₀ : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).obj (hoCat.mk ((E.part.obj (1 : ℕ)).idHom u)) ≅
      𝟙 _)
    (F : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l)) [F.IsEquivalence]
    (hF : ∀
      (e : (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t).Obj)
      (φ : hoCat.mk ((E.part.obj (1 : ℕ)).idHom u) ⟶ hoCat.mk t) (χ : hoCat.mk l ⟶ hoCat.mk l),
      φ = hoCat.homMk e → χ = hoCat.homMk (F.obj (hoCat.mk e)).as →
        (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).map χ = (λ_ _).inv ≫
          (j₀.inv ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map φ) ▷ _ ≫ readAct hX pa pb pd θ)
    (F' : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t') ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z').homSpace l' l')) [F'.IsEquivalence]
    (hF' : ∀
      (e : (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) t').Obj)
      (φ : hoCat.mk ((E.part.obj (1 : ℕ)).idHom u) ⟶ hoCat.mk t') (χ : hoCat.mk l' ⟶ hoCat.mk l'),
      φ = hoCat.homMk e → χ = hoCat.homMk (F'.obj (hoCat.mk e)).as →
        (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').map χ = (λ_ _).inv ≫
          (j₀.inv ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map φ) ▷ _ ≫
            readAct hX pa' pb' pd' θ')
    (J : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u s).obj (hoCat.mk M) ≅
      (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').obj (hoCat.mk l') ≫
        (readHom hX (𝟙 (E.part.obj (1 : ℕ))) z' s).obj (hoCat.mk π'))
    (Θ : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u z').homSpace l' l'))
    [Θ.IsEquivalence]
    (hJ : ∀ (e : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace l l))
      (χ : hoCat.mk l ⟶ hoCat.mk l) (χ' : hoCat.mk l' ⟶ hoCat.mk l'),
      χ = hoCat.homMk e.as → χ' = hoCat.homMk (Θ.obj e).as →
        (readIso₃ hX τ τa τb τd).hom ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z).map χ ▷ _ ≫
            (readIso₃ hX τ τa τb τd).inv =
          J.hom ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u z').map χ' ▷ _ ≫ J.inv) :
    ∃ (ψ : hoCat.mk t ≅ hoCat.mk t') (φ : hoCat.mk M ≅ hoCat.mk M'),
      readAct hX qa qb qd θ₁ ≫ (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u s).map φ.hom =
        ((readHom hX (𝟙 (E.part.obj (1 : ℕ))) u u).map ψ.hom ▷ _ ≫ _ ◁
          (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u s).map φ.hom) ≫
          readAct hX qa' qb' qd' θ₁' := by
  obtain ⟨φ, hφ⟩ := exists_iso_readHom hX (J ≪≫ (readIso₃ hX τ' τa' τb' τd').symm)
  refine exists_comm.1 ⟨φ, ?_⟩
  rw [hmove, hmove']
  generalize hΦ : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u s).mapIso φ = Φ
  have hΦ' : (readHom hX (𝟙 (E.part.obj (1 : ℕ))) u s).map φ.hom = Φ.hom := by rw [← hΦ]; rfl
  rw [hΦ', Iso.trans_hom, Iso.symm_hom] at hφ
  rw [hΦ']
  with_reducible
    exact E.exists_iso_conjugate_actions hX hu j₀ (readAct hX pa pb pd θ)
      (readAct hX pa' pb' pd' θ') (readIso₃ hX τ τa τb τd) (readIso₃ hX τ' τa' τb' τd')
      Φ F hF F' hF' Θ (fun e χ χ' hχ hχ' => conj_comp_eq (hJ e χ χ' hχ hχ') hφ)

end HigherFusion

end
