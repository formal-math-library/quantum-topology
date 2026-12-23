/-
The universal property of the free category on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.CategoryTheory.PROB.Universal

/-!
# The universal property of the free category on a BP Hopf algebra

The structure morphisms of a BP Hopf algebra interpret the generating words, and its axioms are
the relations of the free category.  So a braided monoidal functor carries the generating BP Hopf
algebra to it, and any two such functors are monoidally isomorphic.

## Main results

* `CategoryTheory.BPHopfObj.interp_relation`: the relations hold in every BP Hopf algebra.
* `CategoryTheory.FreeBPHopfCat.exists_isMappedTo`: the functor.
* `CategoryTheory.FreeBPHopfCat.exists_iso_of_isMappedTo`: its uniqueness.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

open PROB FreeBPHopfCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

namespace BPHopfObj

/-- The generating words as morphisms between tensor powers. -/
def opInterp (H : BPHopfObj X) : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b) :=
  letI := H.hopf
  fun _ _ g => match g with
  | .mul => (λ_ X).hom ▷ X ≫ μ[X] ≫ (λ_ X).inv
  | .unit => η[X] ≫ (λ_ X).inv
  | .comul => (λ_ X).hom ≫ Δ[X] ≫ (λ_ X).inv ▷ X
  | .counit => (λ_ X).hom ≫ ε[X]
  | .antipode => (λ_ X).hom ≫ HopfObj.antipode ≫ (λ_ X).inv
  | .antipodeInv => (λ_ X).hom ≫ H.antipodeInv ≫ (λ_ X).inv
  | .integral => (λ_ X).hom ≫ H.integral
  | .cointegral => H.cointegral ≫ (λ_ X).inv
  | .ribbon => (λ_ X).hom ≫ H.ribbon.hom ≫ (λ_ X).inv
  | .ribbonInv => (λ_ X).hom ≫ H.ribbon.inv ≫ (λ_ X).inv
  | .copairing => H.copairing ≫ (λ_ X).inv ▷ X

/-- The crossing of two factors is the braiding. -/
theorem interp_braid_one (J : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    Word.interp X J (.braid 1 1) = (λ_ X).hom ▷ X ≫ (β_ X X).hom ≫ (λ_ X).inv ▷ X := by
  have h : (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ (β_ X X).hom ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  simp only [Word.interp, tpowAdd, tpow, h, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  monoidal

/-- The inverse crossing of two factors is the inverse braiding. -/
theorem interp_braidInv_one (J : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    Word.interp X J (.braidInv 1 1) = (λ_ X).hom ▷ X ≫ (β_ X X).inv ≫ (λ_ X).inv ▷ X := by
  have h : (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).inv =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ (β_ X X).inv ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
    rw [← cancel_epi (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom, Iso.hom_inv_id,
      ← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id, id_tensorHom_id]
  simp only [Word.interp, tpowAdd, tpow, h, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  monoidal

omit [MonoidalCategory C] [BraidedCategory C] in
/-- An equation between morphisms holds between any rebracketings of their ends. -/
private theorem comp_congr_coherence {A A' B B' : C} [MonoidalCoherence A A']
    [MonoidalCoherence B' B]
    {L R : A' ⟶ B'} (h : L = R) : 𝟙 A ⊗≫ L ⊗≫ 𝟙 B = 𝟙 A ⊗≫ R ⊗≫ 𝟙 B := by
  rw [h]

/-- The structure morphisms satisfy the relations of the free category. -/
theorem interp_relation (H : BPHopfObj X) (a b : ℕ) (f g : Word Op a b)
    (h : Relation a b f g) : Word.interp X H.opInterp f = Word.interp X H.opInterp g := by
  let := H.hopf
  cases h
  case' mul_assoc =>
    refine (?_ : _ = 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X) ⊗≫
      (μ[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (MonObj.mul_assoc X)).trans ?_)
  case' one_mul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((λ_ X).inv ≫ η[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' mul_one =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((ρ_ X).inv ≫ X ◁ η[X] ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' comul_assoc =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (ComonObj.comul_assoc X)).trans ?_)
  case' counit_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ ε[X] ▷ X ≫ (λ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' comul_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' mul_comul =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (μ[X] ≫ Δ[X]) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (BimonObj.mul_comul (M := X))).trans ?_) <;>
      (try simp only [tensorμ])
  case' one_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (η[X] ≫ Δ[X]) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (BimonObj.one_comul (M := X))).trans ?_) <;>
      (try simp only [MonObj.tensorObj.one_def])
  case' mul_counit =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (μ[X] ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence (BimonObj.mul_counit (M := X))).trans ?_) <;>
      (try simp only [Comon.tensorObj_counit])
  case' one_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (η[X] ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence (BimonObj.one_counit (M := X))).trans ?_)
  case' antipode_left =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ HopfObj.antipode ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (HopfObj.antipode_left X)).trans ?_)
  case' antipode_right =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ HopfObj.antipode ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (HopfObj.antipode_right X)).trans ?_)
  case' antipode_antipodeInv =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (HopfObj.antipode ≫ H.antipodeInv) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.antipode_antipodeInv).trans ?_)
  case' antipodeInv_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.antipodeInv ≫ HopfObj.antipode) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.antipodeInv_antipode).trans ?_)
  case' ribbon_ribbonInv =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.ribbon.hom ≫ H.ribbon.inv) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon.hom_inv_id).trans ?_)
  case' ribbonInv_ribbon =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.ribbon.inv ≫ H.ribbon.hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon.inv_hom_id).trans ?_)
  case' comul_integral =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ H.integral ≫ (ρ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.comul_integral).trans ?_)
  case' cointegral_mul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((λ_ X).inv ≫ H.cointegral ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.cointegral_mul).trans ?_)
  case' cointegral_integral =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (H.cointegral ≫ H.integral) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence H.cointegral_integral).trans ?_)
  case' cointegral_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (H.cointegral ≫ HopfObj.antipode) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.cointegral_antipode).trans ?_)
  case' antipode_integral =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (HopfObj.antipode ≫ H.integral) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence H.antipode_integral).trans ?_)
  case' ribbon_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.ribbon.hom ≫ HopfObj.antipode) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon_antipode).trans ?_)
  case' ribbon_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.ribbon.hom ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence H.ribbon_counit).trans ?_)
  case' ribbon_mul =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (H.ribbon.hom ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon_mul).trans ?_)
  case' copairing_eq =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (H.copairing) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.copairing_eq).trans ?_)
  case' copairing_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (H.copairing ≫ X ◁ Δ[X]) ⊗≫ 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.copairing_comul).trans ?_) <;>
      (try simp only [insertCopairing])
  case' ribbonInv_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.ribbon.inv ≫ Δ[X]) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.ribbonInv_comul).trans ?_) <;>
      (try simp only [monodromy, insertCopairing])
  case' braiding_eq =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (braidingComposite HopfObj.antipode H.copairing) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.braiding_eq).trans ?_) <;>
      (try simp only [braidingComposite, leftCoaction, rightCoaction, monodromy,
        insertCopairing]) <;>
      simp only [↓interp_braid_one, ↓interp_braidInv_one, Word.interp, opInterp, tpowAdd, tpow,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
        whiskerRightIso_inv, tensorHom_def]
  all_goals try simp only [↓interp_braid_one, ↓interp_braidInv_one, Word.interp, opInterp,
    tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  all_goals monoidal

/-- The functor interpreting the generating words carries the generating BP Hopf algebra to the
given one. -/
theorem isMappedTo_liftOfInterp (H : BPHopfObj X) :
    BPHopfObj.IsMappedTo (Presented.liftOfInterp H.interp_relation) FreeBPHopfCat.bpHopfObj H := by
  let := H.hopf
  refine ⟨λ_ X, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case' refine_1 =>
    change (tpowAdd X 1 1).hom ≫ Word.interp X H.opInterp μw ≫ (λ_ X).hom =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ μ[X]
  case' refine_2 =>
    change 𝟙 (𝟙_ C) ≫ Word.interp X H.opInterp ηw ≫ (λ_ X).hom = η[X]
  case' refine_3 =>
    change Word.interp X H.opInterp Δw ≫ (tpowAdd X 1 1).inv ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
      (λ_ X).hom ≫ Δ[X]
  case' refine_4 =>
    change Word.interp X H.opInterp εw ≫ 𝟙 (𝟙_ C) = (λ_ X).hom ≫ ε[X]
  case' refine_5 =>
    change Word.interp X H.opInterp Sw ≫ (λ_ X).hom = (λ_ X).hom ≫ HopfObj.antipode
  case' refine_6 =>
    change Word.interp X H.opInterp vw ≫ (λ_ X).hom = (λ_ X).hom ≫ H.ribbon.hom
  case' refine_7 =>
    change Word.interp X H.opInterp lamw ≫ 𝟙 (𝟙_ C) = (λ_ X).hom ≫ H.integral
  case' refine_8 =>
    change 𝟙 (𝟙_ C) ≫ Word.interp X H.opInterp Lamw ≫ (λ_ X).hom = H.cointegral
  case' refine_9 =>
    change 𝟙 (𝟙_ C) ≫ Word.interp X H.opInterp ww ≫ (tpowAdd X 1 1).inv ≫
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) = H.copairing
  all_goals simp only [Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  all_goals monoidal

/-- **The universal property, existence.**  Every BP Hopf algebra is the image of the generating
one under a braided monoidal functor from the free category. -/
theorem _root_.CategoryTheory.FreeBPHopfCat.exists_isMappedTo (H : BPHopfObj X) :
    ∃ (Φ : FreeBPHopfCat ⥤ C) (_ : Φ.Braided),
      BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H :=
  ⟨Presented.liftOfInterp H.interp_relation, inferInstance, H.isMappedTo_liftOfInterp⟩

end BPHopfObj

namespace FreeBPHopfCat

open PROB.Presented

section Unique

variable (Φ : FreeBPHopfCat ⥤ C) [Φ.Braided] (e : X ≅ Φ.obj gen)

theorem tpowCompare_one : (tpowCompare Φ e 1).hom = (λ_ X).hom ≫ e.hom := by
  change (Functor.LaxMonoidal.ε Φ ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ Φ (⟨0⟩ : FreeBPHopfCat) ⟨1⟩ = _
  rw [← leftUnitor_naturality, Functor.LaxMonoidal.left_unitality Φ (⟨1⟩ : FreeBPHopfCat),
    tensorHom_def']
  simp only [Category.assoc]
  exact congrArg (fun t => 𝟙_ C ◁ e.hom ≫ Functor.LaxMonoidal.ε Φ ▷ _ ≫ t)
    ((congrArg (Functor.LaxMonoidal.μ Φ (⟨0⟩ : FreeBPHopfCat) ⟨1⟩ ≫ ·) (Φ.map_id _)).trans
      (Category.comp_id _)).symm

theorem tpowCompare_two : (tpowCompare Φ e 2).hom =
    (λ_ X).hom ▷ X ≫ (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ Φ gen gen := by
  change ((tpowCompare Φ e 1).hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ Φ gen gen = _
  rw [tpowCompare_one, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end Unique

/-- **The universal property, uniqueness.**  Two braided monoidal functors from the free category
that carry the generating BP Hopf algebra to the same one are monoidally isomorphic. -/
theorem exists_iso_of_isMappedTo (H : BPHopfObj X) (Φ Ψ : FreeBPHopfCat ⥤ C) [Φ.Braided]
    [Ψ.Braided] (hΦ : BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H)
    (hΨ : BPHopfObj.IsMappedTo Ψ FreeBPHopfCat.bpHopfObj H) :
    ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom := by
  have key : ∀ (F : FreeBPHopfCat ⥤ C) [F.Braided],
      BPHopfObj.IsMappedTo F FreeBPHopfCat.bpHopfObj H →
        ∃ φ : liftOfInterp H.interp_relation ≅ F, NatTrans.IsMonoidal φ.hom := by
    intro F _ hF
    obtain ⟨e, hm, hu, hc, hco, hS, hv, hl, hL, hw⟩ := hF
    let := H.hopf
    refine exists_iso_liftOfInterp _ F e.symm fun a b g => ?_
    replace hm : Functor.LaxMonoidal.μ F gen gen ≫ F.map (homMk μw) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ[X] := hm
    replace hu : Functor.LaxMonoidal.ε F ≫ F.map (homMk ηw) ≫ e.hom = η[X] := hu
    replace hc : F.map (homMk Δw) ≫ Functor.OplaxMonoidal.δ F gen gen ≫ (e.hom ⊗ₘ e.hom) =
      e.hom ≫ Δ[X] := hc
    replace hco : F.map (homMk εw) ≫ Functor.OplaxMonoidal.η F = e.hom ≫ ε[X] := hco
    replace hS : F.map (homMk Sw) ≫ e.hom = e.hom ≫ HopfObj.antipode := hS
    replace hv : F.map (homMk vw) ≫ e.hom = e.hom ≫ H.ribbon.hom := hv
    replace hl : F.map (homMk lamw) ≫ Functor.OplaxMonoidal.η F = e.hom ≫ H.integral := hl
    replace hL : Functor.LaxMonoidal.ε F ≫ F.map (homMk Lamw) ≫ e.hom = H.cointegral := hL
    replace hw : Functor.LaxMonoidal.ε F ≫ F.map (homMk ww) ≫
      Functor.OplaxMonoidal.δ F gen gen ≫ (e.hom ⊗ₘ e.hom) = H.copairing := hw
    have hS' : F.map (homMk Sw) ≫ F.map (homMk S'w) = 𝟙 (F.obj gen) := by
      rw [← F.map_comp, ← homMk_comp, homMk_sound (.rel .antipode_antipodeInv)]
      exact F.map_id _
    have hv' : F.map (homMk vw) ≫ F.map (homMk v'w) = 𝟙 (F.obj gen) := by
      rw [← F.map_comp, ← homMk_comp, homMk_sound (.rel .ribbon_ribbonInv)]
      exact F.map_id _
    have h0 : (tpowCompare F e.symm 0).hom = Functor.LaxMonoidal.ε F := rfl
    cases g <;> simp only [BPHopfObj.opInterp, tpowCompare_one, tpowCompare_two, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc, h0]
    case mul =>
      rw [← cancel_mono e.hom]
      simp [hm]
    case unit =>
      rw [← cancel_mono e.hom]
      simp [hu]
    case comul =>
      rw [← cancel_mono (Functor.OplaxMonoidal.δ F gen gen ≫ (e.hom ⊗ₘ e.hom))]
      simp [hc]
    case counit =>
      rw [← cancel_mono (Functor.OplaxMonoidal.η F)]
      simp [hco]
    case antipode =>
      rw [← cancel_mono e.hom]
      simp [hS]
    case antipodeInv =>
      refine congrArg (_ ≫ ·) ?_
      have : IsIso (HopfObj.antipode (X := X)) :=
        ⟨H.antipodeInv, H.antipode_antipodeInv, H.antipodeInv_antipode⟩
      rw [← cancel_epi (HopfObj.antipode (X := X)), reassoc_of% H.antipode_antipodeInv,
        ← Iso.inv_hom_id_assoc e HopfObj.antipode, ← hS]
      simp [hS']
    case integral =>
      rw [← cancel_mono (Functor.OplaxMonoidal.η F)]
      simp [hl]
    case cointegral =>
      rw [← cancel_mono e.hom]
      simp [hL]
    case ribbon =>
      rw [← cancel_mono e.hom]
      simp [hv]
    case ribbonInv =>
      refine congrArg (_ ≫ ·) ?_
      rw [← cancel_epi H.ribbon.hom, Iso.hom_inv_id_assoc,
        ← Iso.inv_hom_id_assoc e H.ribbon.hom, ← hv]
      simp [hv']
    case copairing =>
      rw [← cancel_mono (Functor.OplaxMonoidal.δ F gen gen ≫ (e.hom ⊗ₘ e.hom))]
      simp [hw]
  obtain ⟨φ, hφ⟩ := key Φ hΦ
  obtain ⟨ψ, hψ⟩ := key Ψ hΨ
  exact ⟨φ.symm ≪≫ ψ, inferInstanceAs (NatTrans.IsMonoidal (φ.inv ≫ ψ.hom))⟩

end FreeBPHopfCat

end CategoryTheory
