/-
A whiskered unit with a partner, read by an exact class.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.PartnerPairs
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerReading

/-!
# Exact whiskered units

Let `r : u ⟶ p` and `π : p ⟶ s`, whose unit `η` has a partner, and read `r ▷ η` as a class `k` of
arrows. When the adjoint class of `k` retracts it exactly, some 2-morphism `η'` retracts `η`
exactly after whiskering by `r`.

* `HigherFusion.exists_exact_whiskered_unit`
* `HigherFusion.exists_exact_whiskered_unit_of_transposition`: through a transposition.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u p s : X.Obj}

/-- **An exactly retracted whiskered unit**, from an exact class reading it. -/
theorem exists_exact_whiskered_unit {r : (X.homSpace u p).Obj} {π : (X.homSpace p s).Obj}
    {π' : (X.homSpace s p).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π))
      ((arrowHom hX s p).obj (hoCat.mk π'))) (hu : HasPartner hX adj.unit)
    {W : (X.homSpace u s).Obj}
    (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    {w : (X.homSpace u p).Obj}
    (ψ : (arrowHom hX u p).obj (hoCat.mk w) ≅
      (arrowHom hX u s).obj (hoCat.mk W) ≫ (arrowHom hX s p).obj (hoCat.mk π'))
    (hexact : ∀ (k : hoCat ((X.homSpace u p).homSpace r w)) (l : hoCat.mk w ⟶ hoCat.mk r),
      IsAdjointPair (isCompleteNFoldSegal_homSpace hX u p) (hoCat.homMk k.as) l →
      (arrowHom hX u p).map (hoCat.homMk k.as) = (ρ_ _).inv ≫ _ ◁ adj.unit ≫
        (α_ _ _ _).inv ≫ φ.hom ▷ _ ≫ ψ.inv →
      hoCat.homMk k.as ≫ l = 𝟙 _ ∧ IsIdRetractClass (l ≫ hoCat.homMk k.as)) :
    ∃ η' : (arrowHom hX p s).obj (hoCat.mk π) ≫ (arrowHom hX s p).obj (hoCat.mk π') ⟶ 𝟙 _,
      (arrowHom hX u p).obj (hoCat.mk r) ◁ adj.unit ≫ _ ◁ η' = 𝟙 _ ∧
        ReadsIdRetract hX
          ((arrowHom hX u p).obj (hoCat.mk r) ◁ η' ≫ _ ◁ adj.unit) := by
  obtain ⟨η', hη'⟩ := hu.exists_arePartners
  let R := (arrowHom hX u p).obj (hoCat.mk r)
  let i : R ≫ 𝟙 _ ≅ R := ρ_ R
  let j : R ≫ (arrowHom hX p s).obj (hoCat.mk π) ≫ (arrowHom hX s p).obj (hoCat.mk π') ≅
      (arrowHom hX u p).obj (hoCat.mk w) :=
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso φ _ ≪≫ ψ.symm
  obtain ⟨c, l, h₁, h₂, hcl⟩ := (hη'.whiskerLeft R).exists_classes i j
  obtain ⟨k, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX u p).1.isSegalSpace_zeroSlice c
  obtain ⟨hkl, hlk⟩ := hexact (hoCat.mk k) l hcl (by
    change (arrowHom hX u p).map (hoCat.homMk k) = _
    rw [h₁]
    simp [i, j, R])
  refine ⟨η', ?_, w, j, _, hlk, ?_⟩
  · change hoCat.homMk k ≫ l = 𝟙 _ at hkl
    rw [h₁, h₂]
    simp [← Functor.map_comp_assoc, hkl]
  · rw [h₁, h₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (j.hom ≫ ·)
      (Functor.map_comp_assoc (arrowHom hX u p) l (hoCat.homMk k) j.inv).symm

/-- The exactly retracted whiskered unit, with the class tested against a functor reading
whiskering through a transposition. -/
theorem exists_exact_whiskered_unit_of_transposition {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {u p s : X.Obj}
    {r : (X.homSpace u p).Obj} {π : (X.homSpace p s).Obj} {π' : (X.homSpace s p).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π))
      ((arrowHom hX s p).obj (hoCat.mk π'))) (hu : HasPartner hX adj.unit)
    {W : (X.homSpace u s).Obj}
    (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    {w : (X.homSpace u p).Obj}
    (ψ : (arrowHom hX u p).obj (hoCat.mk w) ≅
      (arrowHom hX u s).obj (hoCat.mk W) ≫ (arrowHom hX s p).obj (hoCat.mk π'))
    (Q : hoCat ((X.homSpace u p).homSpace r w) ⥤ hoCat ((X.homSpace u s).homSpace W W))
    (hQ : IsRightTransposition hX adj φ ψ Q)
    (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W))
    (hH : ReadsWhiskering hX φ H)
    (hexact : ∀ (k : hoCat ((X.homSpace u p).homSpace r w)) (l : hoCat.mk w ⟶ hoCat.mk r),
      IsAdjointPair (isCompleteNFoldSegal_homSpace hX u p) (hoCat.homMk k.as) l →
      (∀ Y, Nonempty (H.obj Y ≅
        (compRight (isCompleteNFoldSegal_homSpace hX u p) r k ⋙ Q).obj Y)) →
      hoCat.homMk k.as ≫ l = 𝟙 _ ∧ IsIdRetractClass (l ≫ hoCat.homMk k.as)) :
    ∃ η' : (arrowHom hX p s).obj (hoCat.mk π) ≫ (arrowHom hX s p).obj (hoCat.mk π') ⟶ 𝟙 _,
      (arrowHom hX u p).obj (hoCat.mk r) ◁ adj.unit ≫ _ ◁ η' = 𝟙 _ ∧
        ReadsIdRetract hX
          ((arrowHom hX u p).obj (hoCat.mk r) ◁ η' ≫ _ ◁ adj.unit) :=
  exists_exact_whiskered_unit hX adj hu φ ψ fun k l hkl hk => hexact k l hkl fun Y =>
    nonempty_iso_of_homMk_eq (isCompleteNFoldSegal_homSpace hX u s)
      ((arrowHom hX u s).map_injective
        ((hH Y).trans (readsWhiskering_transpose_unit adj φ ψ Q hQ k hk Y).symm))

end HigherFusion

end
