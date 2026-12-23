/-
The closed-up surface of a reversed pair of pants followed by a pair of pants is a torus.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.HandledCount
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Manifold.TorusPeriods

/-!
# The closed-up surface of the middle of a bubble

A connected surface of genus zero from one circle to two, glued to one from two circles to one and
closed up by two discs, is a connected closed surface of genus one, so it is homeomorphic to the
torus.

## Main results

* `BordismPresentation.SignatureLayer.nonempty_homeomorph_torus_of_genus_one`.
* `BordismPresentation.SignatureLayer.nonempty_homeomorph_torus_of_isClosedUpSurface`.
-/

open BordismB CategoryTheory

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A connected closed oriented surface of genus one is homeomorphic to the torus. -/
theorem nonempty_homeomorph_torus_of_genus_one
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace C.carrier] (c : ConnectedComponents C.carrier) (hg : genus C c = 1) :
    Nonempty (C.carrier ≃ₜ AlgebraicTopology.TorusCup.Torus) := by
  have h := isOfType_carrier_of_connectedSpace C c
  rw [hg, Fintype.card_eq_zero, add_zero] at h
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType h Surface.isOfType_torus
  exact ⟨e.trans ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm)⟩

/-- **The torus of a bubble.** -/
theorem nonempty_homeomorph_torus_of_isClosedUpSurface {Y Y₂ : ClosedOrientedManifold 1}
    (hY : Fintype.card (ConnectedComponents Y.carrier) = 1)
    (hY₂ : Fintype.card (ConnectedComponents Y₂.carrier) = 2)
    {R : BordismB Y Y₂} {P : BordismB Y₂ Y} {S : BordismB Y Y}
    [ConnectedSpace R.carrier] [ConnectedSpace P.carrier]
    (hR : ∀ c, genus R c = 0) (hP : ∀ c, genus P c = 0) {i₁ : R.carrier → S.carrier}
    {i₂ : P.carrier → S.carrier} (hS : IsGluing R P S i₁ i₂)
    {F F' : BordismB (ClosedOrientedManifold.empty 1) Y} [ConnectedSpace F.carrier]
    [ConnectedSpace F'.carrier] (hF : ∀ c, genus F c = 0) (hF' : ∀ c, genus F' c = 0)
    {C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    {iIn : F.carrier → C.carrier} {iS : S.carrier → C.carrier}
    {iOut : F'.reverse.carrier → C.carrier}
    (hC : CSig.IsClosedUpSurface F S F' C iIn iS iOut) :
    Nonempty (C.carrier ≃ₜ AlgebraicTopology.TorusCup.Torus) := by
  obtain ⟨G, a₁, a₂, c, hG, hGC, -, -⟩ := hC
  have : Nonempty Y₂.carrier := by
    obtain ⟨v⟩ : Nonempty (ConnectedComponents Y₂.carrier) :=
      Fintype.card_pos_iff.1 (by omega)
    exact ⟨(ConnectedComponents.surjective_coe v).choose⟩
  have : Nonempty Y.carrier := by
    obtain ⟨v⟩ : Nonempty (ConnectedComponents Y.carrier) := Fintype.card_pos_iff.1 (by omega)
    exact ⟨(ConnectedComponents.surjective_coe v).choose⟩
  have : ConnectedSpace F'.reverse.carrier := ‹ConnectedSpace F'.carrier›
  have one : ∀ {M N : ClosedOrientedManifold 1} (W : BordismB M N) [ConnectedSpace W.carrier],
      Fintype.card (ConnectedComponents W.carrier) = 1 := fun W _ =>
    Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk (Classical.arbitrary _),
      fun _ => Subsingleton.elim _ _⟩
  have hRin : Function.Surjective R.compIn := surjective_compIn_of_connectedSpace R
  have hSin : Function.Surjective S.compIn :=
    hS.surjective_compIn hRin (surjective_compIn_of_connectedSpace P)
  have hS1 := hS.card_connectedComponents_eq_one (one R) (surjective_compIn_of_connectedSpace P)
  have hG1 := hG.card_connectedComponents_eq_one (one F) hSin
  have hC1 := hGC.card_connectedComponents_eq_one hG1
    (surjective_compIn_of_connectedSpace F'.reverse)
  have gS := hS.sum_genus_add
  rw [hY₂, hS1, one R, one P, Finset.sum_eq_zero (f := genus R) fun c _ => hR c,
    Finset.sum_eq_zero (f := genus P) fun c _ => hP c] at gS
  have gG := hG.sum_genus_add
  rw [hY, hG1, hS1, one F, Finset.sum_eq_zero (f := genus F) fun c _ => hF c] at gG
  have gC := hGC.sum_genus_add
  rw [hY, hC1, hG1, one F'.reverse, Finset.sum_eq_zero (f := genus F'.reverse) fun c _ =>
    (genus_reverse F' c).trans (hF' c)] at gC
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hC1
  have : ConnectedSpace C.carrier := by
    rw [connectedSpace_iff_connectedComponent]
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    exact ⟨x, Set.eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.1 (hv _)⟩
  refine nonempty_homeomorph_torus_of_genus_one C v ?_
  rw [Finset.sum_eq_single v (fun b _ hb => absurd (hv b) hb)
    fun h => absurd (Finset.mem_univ v) h] at gC
  omega

end BordismPresentation.SignatureLayer
