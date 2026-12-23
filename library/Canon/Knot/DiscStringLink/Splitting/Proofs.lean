/-
The Habegger–Lin splitting: proof.
-/
import Canon.Knot.DiscStringLink.Splitting.Statements
import Canon.Lemmas.LinkHomotopy.Splitting.Iterated

/-!
# The Habegger–Lin splitting: proof

Proof of `DiscStringLink.habeggerLin_splitting`.
-/

open Set Function unitInterval
open DiscStringLink (openDisc puncturedDisc IsArcSystem IsMeridianHom IsLastStringClass
  IsEscapeArc HomotopyClass centres)

noncomputable section

-- the instance that the statement sees
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

open LinkHomotopy in
/-- The Habegger–Lin splitting.

Route: string links up to link-homotopy form a group, `LinkHomotopy.isUnit_homotopyClass`.  The
kernel of deleting the last string consists of the classes with straight other strings,
`LinkHomotopy.exists_isStraight_mk_eq`, whose last string runs in a punctured disc with free
fundamental group, `LinkHomotopy.Plane.bijective_of_isMeridianHom`.  A meridian commutes there with
its conjugates, so the last-string class factors through the reduced free group,
`LinkHomotopy.kernelHom_eq_of_mk_eq`.  That the class in the reduced free group does not change
under link homotopy is Milnor's theorem on the reduced group of the complement, here
`LinkHomotopy.mk_eq_of_linkHomotopic`, by colourings in the reduced free group; so the kernel is
that group, `LinkHomotopy.exists_kernelIso`.  Straight insertion off an escape arc is a homomorphic
section, `LinkHomotopy.exists_insertionHom`, which gives the semidirect product,
`LinkHomotopy.exists_splitting`, and the splitting is repeated string by string,
`LinkHomotopy.isIterated_homotopyClass`.
Departure: insertion is unique because configurations off a wall are homotopic there; no covering,
no pure braid and no Artin representation is used. -/
theorem DiscStringLink.habeggerLin_splitting_proved {n : ℕ} (_hn : 1 ≤ n)
    (p : Fin (n + 1) ↪ openDisc)
    (b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ))
    (hb : (b : ℂ) = p (Fin.last n)) (a : Fin n → C(I, ℂ))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a)
    (α : C(I, ℂ)) (hα : IsEscapeArc p (Fin.last n) α) :
    (∀ {m : ℕ} (q : Fin m ↪ openDisc) (x : HomotopyClass q), IsUnit x) ∧
    (∃ e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ, IsMeridianHom a e) ∧
    (∃ s : HomotopyClass ((Fin.last n).succAboveEmb.trans p) →* HomotopyClass p,
      (∀ τ u, HomotopyClass.IsStraightInsertion (Fin.last n) α τ u ↔ s τ = u) ∧
      (∀ τ, HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (s τ) = τ) ∧
      ∀ e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ, IsMeridianHom a e →
        Function.Bijective e ∧
        (∀ x : HomotopyClass p, HomotopyClass.sublinkHom (Fin.last n).succAboveEmb x = 1 →
          ∃ L : DiscStringLink p,
            (∀ j : Fin n, L.IsStraight j.castSucc) ∧ .mk L = x) ∧
        (∀ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) →
          HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (.mk L) = 1 ∧
          ∃ w, IsLastStringClass L (e w)) ∧
        (∀ (L L' : DiscStringLink p) (w w' w'' : FreeGroup (Fin n)),
          (∀ j : Fin n, L.IsStraight j.castSucc) →
          (∀ j : Fin n, L'.IsStraight j.castSucc) →
          IsLastStringClass L (e w) → IsLastStringClass L' (e w') →
          IsLastStringClass (L.stack L') (e w'') →
          ReducedFreeGroup.mk _ w'' = ReducedFreeGroup.mk _ w * ReducedFreeGroup.mk _ w') ∧
        ∃ Φ : MonoidHom.mker (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) ≃*
            ReducedFreeGroup (Fin n),
          (∀ (L : DiscStringLink p) (w : FreeGroup (Fin n)) h,
            (∀ j : Fin n, L.IsStraight j.castSucc) →
            IsLastStringClass L (e w) → Φ ⟨.mk L, h⟩ = ReducedFreeGroup.mk _ w) ∧
          (∃ (S : GroupExtension (ReducedFreeGroup (Fin n)) (HomotopyClass p)ˣ
              (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ) (T : S.Splitting),
            (∀ w, (S.inl w : HomotopyClass p) = (Φ.symm w).1) ∧
            S.rightHom =
              Units.map (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) ∧
            ∀ τ, (T τ : HomotopyClass p) = s τ) ∧
          ∃ (φ : (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ →*
              MulAut (ReducedFreeGroup (Fin n)))
            (Ψ : SemidirectProduct (ReducedFreeGroup (Fin n))
              (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ φ ≃* HomotopyClass p),
            (∀ w, Ψ (.inl w) = (Φ.symm w).1) ∧ ∀ τ, Ψ (.inr τ) = s τ) ∧
    (∀ q : Fin 1 ↪ openDisc, Subsingleton (HomotopyClass q)) ∧
    IsIteratedReducedFreeSemidirect (n + 1) (HomotopyClass p) ∧
    Nonempty (ReducedFreeGroup (Fin 1) ≃* Multiplicative ℤ) := by
  refine ⟨fun q x => isUnit_homotopyClass x, Plane.exists_isMeridianHom ha, ?_,
    fun q => subsingleton_of_isIterated_one (isIterated_homotopyClass q),
    isIterated_homotopyClass p, nonempty_reducedFreeGroup_one_equiv⟩
  obtain ⟨s, hs1, hs⟩ := exists_insertionHom hα
  refine ⟨s, hs1, hs, fun e he => ?_⟩
  have hbij := Plane.bijective_of_isMeridianHom ha he
  refine ⟨hbij, fun x hx => exists_isStraight_mk_eq hx,
    fun L hL => ⟨sublinkHom_mk_of_isStraight hL, ?_⟩, fun L L' w w' w'' hL hL' h h' h'' => ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := existsUnique_isLastStringClass (b := b) hb hL
    obtain ⟨w, rfl⟩ := hbij.2 c
    exact ⟨w, hc⟩
  · obtain ⟨c, -, huniq⟩ := existsUnique_isLastStringClass (b := b) hb
      (L := L.stack L') fun j => isStraight_stack (hL j) (hL' j)
    have := (huniq _ h'').trans (huniq _ (isLastStringClass_stack h h')).symm
    rw [← map_mul] at this
    rw [← map_mul, hbij.1 this]
  · obtain ⟨Φ, hΦ⟩ := exists_kernelIso hb ha he fun L L' hL hL' w w' hw hw' h =>
      mk_eq_of_reducedFree_eq hb ha he hL hL' hw hw' h
    let δ := HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb
    let f := ((MonoidHom.mker δ).subtype.comp Φ.symm.toMonoidHom).toHomUnits
    refine ⟨Φ, hΦ, ⟨⟨f, Units.map δ, fun w w' h => ?_, ?_, fun τ => ?_⟩,
      ⟨Units.map s, fun τ => ?_⟩, fun w => rfl, rfl, fun τ => rfl⟩, exists_splitting s hs Φ⟩
    · exact Φ.symm.injective (Subtype.ext (congrArg Units.val h))
    · ext x
      refine ⟨?_, fun hx => ⟨Φ ⟨x, congrArg Units.val hx⟩, Units.ext ?_⟩⟩
      · rintro ⟨w, rfl⟩
        exact Units.ext (Φ.symm w).2
      · exact congrArg Subtype.val (Φ.symm_apply_apply _)
    · exact ⟨Units.map s τ, Units.ext (hs τ)⟩
    · exact Units.ext (hs τ)

end
