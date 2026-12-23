/-
Braids of a depth under cabling and under further bands, for all lists of bands at once.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair

/-!
# Braids with a variable band under transport

A braid on a variable band and further bands gives one of the same depth when the variable band
is doubled, when bands are put after the others, and when the variable band is carried past bands
put before the others.  In each case the braid is the same for all choices of the variable.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_cableBraid`, `exists_appendBraid`, `exists_skipBraid`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {k : ℕ}

/-- A word which carries bands, undone. -/
theorem crossTo_undo_of {w : List (ℕ × Bool)} {L N : List C} (g : prodList L ≅ prodList N)
    (h : crossTo w L = ⟨N, g.hom⟩) :
    crossTo (w.reverse.map fun c => (c.1, !c.2)) N = ⟨L, g.inv⟩ := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  subst h₁
  have hg : crossWord w L = g.hom := eq_of_heq h₂
  have e := (crossTo_append w (w.reverse.map fun c => (c.1, !c.2)) L).symm.trans (crossTo_undo w L)
  rw [hg] at e
  obtain ⟨M, f, hf⟩ : ∃ M f, crossTo (w.reverse.map fun c => (c.1, !c.2)) (permuteBy w L) =
      ⟨M, f⟩ := ⟨_, _, rfl⟩
  rw [hf] at e ⊢
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj e
  obtain rfl : M = L := h₁
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (Iso.eq_inv_comp g).2 (eq_of_heq h₂) |>.trans (Category.comp_id _)

/-- The variable band doubled. -/
theorem exists_cableBraid (Z : C) (M : List C) {c : ↥(PureBraidGroup (M.length + 1))}
    (hc : c ∈ pureLCS (M.length + 1) k) :
    ∃ c' ∈ pureLCS (M.length + 2) k, ∀ a : C,
      braidMap (a :: Z :: M) rfl c' = (α_ a Z (prodList M)).inv ≫
        braidMap ((a ⊗ Z) :: M) rfl c ≫ (α_ a Z (prodList M)).hom := by
  refine Exists.imp (fun y => And.imp_right fun h a => (h a).symm) (bandsHom_transport
    (fun a : C => (a ⊗ Z) :: M) (fun a => a :: Z :: M)
    (n := M.length + 1) (n' := M.length + 2) (fun _ => rfl) (fun _ => rfl)
    (fun a => (α_ a Z (prodList M)).conj.toMonoidHom) (fun w hw => ?_) hc)
  refine ⟨cableWord 0 2 M.length w, ?_, fun a => ?_⟩
  · have h := permuteBy_cableWord (l := 0) (b := 2) (r := M.length) (w := w) (by simpa using hw)
    rwa [show 0 + (2 + M.length) = M.length + 2 by omega] at h
  · have hφ : intoBlock [] [a, Z] M (a ◁ (ρ_ Z).inv) = (α_ a Z (prodList M)).hom := by
      show (λ_ ((a ⊗ Z) ⊗ prodList M)).inv ≫ 𝟙_ C ◁ ((a ◁ (ρ_ Z).inv) ▷ prodList M ≫
        ((α_ a (Z ⊗ 𝟙_ C) (prodList M)).hom ≫
          a ◁ ((α_ Z (𝟙_ C) (prodList M)).hom ≫ Z ◁ (λ_ (prodList M)).hom))) ≫
            (λ_ (a ⊗ (Z ⊗ prodList M))).hom = _
      monoidal
    have hn := wordMap_intoBlock [] [a, Z] M (a ◁ (ρ_ Z).inv) (w := w) (by simpa using hw)
    rw [hφ] at hn
    show (α_ a Z (prodList M)).inv ≫ wordMap w ((a ⊗ Z) :: M) ≫ (α_ a Z (prodList M)).hom = _
    exact ((Iso.inv_comp_eq _).2 hn).trans rfl

/-- Bands after the others. -/
theorem exists_appendBraid (M O : List C) {c : ↥(PureBraidGroup (M.length + 1))}
    (hc : c ∈ pureLCS (M.length + 1) k) :
    ∃ c' ∈ pureLCS ((M ++ O).length + 1) k, ∀ a : C,
      braidMap (a :: (M ++ O)) rfl c' = (appendIso (a :: M) O).inv ≫
        braidMap (a :: M) rfl c ▷ prodList O ≫ (appendIso (a :: M) O).hom := by
  refine Exists.imp (fun y => And.imp_right fun h a => (h a).symm) (bandsHom_transport
    (fun a : C => a :: M) (fun a => a :: (M ++ O))
    (n := M.length + 1) (n' := (M ++ O).length + 1) (fun _ => rfl) (fun _ => rfl)
    (fun a => (appendIso (a :: M) O).conj.toMonoidHom.comp
      ((tensorRight (prodList O)).mapEnd (prodList (a :: M)))) (fun w hw => ?_) hc)
  obtain ⟨u, hu, e⟩ := exists_appendWord O hw
  refine ⟨u, ?_, fun a => (e (a :: M) rfl).symm⟩
  rwa [List.length_append, show M.length + O.length + 1 = M.length + 1 + O.length by omega]

/-- The variable band beside bands which are put before the others. -/
def skipIso (q : Bool) (O M : List C) (a : C) :
    prodList O ⊗ prodList (a :: M) ≅ prodList (a :: (O ++ M)) :=
  (α_ (prodList O) a (prodList M)).symm ≪≫
    whiskerRightIso (asIso (crossPair q a (prodList O))).symm (prodList M) ≪≫
      α_ a (prodList O) (prodList M) ≪≫ whiskerLeftIso a (appendIso O M)

/-- Towards the bands before: the crossing of the sign `q`. -/
theorem skipIso_inv (q : Bool) (O M : List C) (a : C) :
    (skipIso q O M a).inv = a ◁ (appendIso O M).inv ≫ (α_ a (prodList O) (prodList M)).inv ≫
      crossPair q a (prodList O) ▷ prodList M ≫ (α_ (prodList O) a (prodList M)).hom := by
  show ((a ◁ (appendIso O M).inv ≫ (α_ a (prodList O) (prodList M)).inv) ≫
    crossPair q a (prodList O) ▷ prodList M) ≫ (α_ (prodList O) a (prodList M)).hom = _
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- Back from the bands before: the crossing of the other sign. -/
theorem skipIso_hom (q : Bool) (O M : List C) (a : C) :
    (skipIso q O M a).hom = (α_ (prodList O) a (prodList M)).inv ≫
      crossPair (!q) (prodList O) a ▷ prodList M ≫ (α_ a (prodList O) (prodList M)).hom ≫
        a ◁ (appendIso O M).hom := by
  have h : inv (crossPair q a (prodList O)) = crossPair (!q) (prodList O) a :=
    IsIso.inv_eq_of_hom_inv_id (by cases q <;> simp [crossPair])
  show (α_ (prodList O) a (prodList M)).inv ≫ inv (crossPair q a (prodList O)) ▷ prodList M ≫
    (α_ a (prodList O) (prodList M)).hom ≫ a ◁ (appendIso O M).hom = _
  rw [h]

/-- The variable band carried past bands before the others. -/
theorem exists_skipBraid (q : Bool) (O M : List C) {c : ↥(PureBraidGroup (M.length + 1))}
    (hc : c ∈ pureLCS (M.length + 1) k) :
    ∃ c' ∈ pureLCS ((O ++ M).length + 1) k, ∀ a : C,
      braidMap (a :: (O ++ M)) rfl c' = (skipIso q O M a).inv ≫
        prodList O ◁ braidMap (a :: M) rfl c ≫ (skipIso q O M a).hom := by
  refine Exists.imp (fun y => And.imp_right fun h a => (h a).symm) (bandsHom_transport
    (fun a : C => a :: M) (fun a => a :: (O ++ M))
    (n := M.length + 1) (n' := (O ++ M).length + 1) (fun _ => rfl) (fun _ => rfl)
    (fun a => (skipIso q O M a).conj.toMonoidHom.comp
      ((tensorLeft (prodList O)).mapEnd (prodList (a :: M)))) (fun w hw => ?_) hc)
  let bw := blockWord q 1 O.length
  refine ⟨bw ++ (shiftBy O.length w ++ bw.reverse.map fun c => (c.1, !c.2)), ?_, fun a => ?_⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : List ℕ, A.length = O.length ∧ B.length = M.length ∧
        List.range ((O ++ M).length + 1) = 0 :: (A ++ B) := by
      refine ⟨((List.range ((O ++ M).length + 1)).tail).take O.length,
        ((List.range ((O ++ M).length + 1)).tail).drop O.length, by simp, by simp, ?_⟩
      rw [List.take_append_drop, List.range_succ_eq_map]
      rfl
    rw [hAB, permuteBy_append, permuteBy_append]
    have h₁ : permuteBy bw (0 :: (A ++ B)) = A ++ 0 :: B := by
      simpa [bw, hA] using permuteBy_blockWord q [0] A B
    have h₂ : permuteBy (shiftBy O.length w) (A ++ 0 :: B) = A ++ 0 :: B := by
      rw [← hA, permuteBy_shiftBy, permuteBy_eq_self hw (by simp [hB])]
    rw [h₁, h₂, ← h₁]
    have h₃ := permuteBy_undo (bw.reverse.map fun c => (c.1, !c.2)) (0 :: (A ++ B))
    simpa [List.map_reverse, Function.comp_def] using h₃
  refine (wordMap_eq ?_).symm
  let g : prodList (a :: (O ++ M)) ≅ prodList (O ++ a :: M) :=
    (skipIso q O M a).symm ≪≫ appendIso O (a :: M)
  have hbw : crossTo bw (a :: (O ++ M)) = ⟨O ++ a :: M, g.hom⟩ := by
    refine (crossTo_blockWord q [a] O M).trans (Sigma.ext rfl (heq_of_eq ?_))
    have hx : crossPair q (a ⊗ 𝟙_ C) (prodList O) = (ρ_ a).hom ▷ prodList O ≫
        crossPair q a (prodList O) ≫ prodList O ◁ (ρ_ a).inv := by
      cases q
      · simp only [crossPair, Bool.false_eq_true, if_false,
          BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right]
        monoidal
      · simp only [crossPair, if_true, BraidedCategory.braiding_tensor_left_hom,
          braiding_tensorUnit_left]
        monoidal
    show (a ◁ (λ_ (prodList (O ++ M))).inv ≫ (α_ a (𝟙_ C) (prodList (O ++ M))).inv) ≫
        (a ⊗ 𝟙_ C) ◁ (appendIso O M).inv ≫ (α_ _ _ _).inv ≫
          crossPair q (a ⊗ 𝟙_ C) (prodList O) ▷ prodList M ≫ (α_ _ _ _).hom ≫
          prodList O ◁ ((α_ a (𝟙_ C) (prodList M)).hom ≫ a ◁ (λ_ (prodList M)).hom) ≫
            (appendIso O (a :: M)).hom =
      (((a ◁ (appendIso O M).inv ≫ (α_ a (prodList O) (prodList M)).inv) ≫
        crossPair q a (prodList O) ▷ prodList M) ≫ (α_ (prodList O) a _).hom) ≫
          (appendIso O (a :: M)).hom
    rw [hx]
    monoidal
  have hsh : crossTo (shiftBy O.length w) (O ++ a :: M) =
      ⟨O ++ a :: M, (appendIso O (a :: M)).inv ≫ prodList O ◁ wordMap w (a :: M) ≫
        (appendIso O (a :: M)).hom⟩ := by
    refine (crossTo_shiftBy O w _).trans ?_
    rw [crossTo_eq_wordMap (permuteBy_eq_self hw rfl)]
    rfl
  have k₁ := congrArg (fun y : Σ N : List C, prodList (O ++ a :: M) ⟶ prodList N =>
    afterTo y.2 (crossTo (bw.reverse.map fun c => (c.1, !c.2)) y.1)) hsh
  simp only [crossTo] at k₁
  have k₂ : crossTo (shiftBy O.length w ++ bw.reverse.map fun c => (c.1, !c.2)) (O ++ a :: M) =
      afterTo ((appendIso O (a :: M)).inv ≫ prodList O ◁ wordMap w (a :: M) ≫
        (appendIso O (a :: M)).hom) ⟨a :: (O ++ M), g.inv⟩ := by
    rw [crossTo_append, ← crossTo_undo_of g hbw]
    exact k₁
  rw [crossTo_append]
  have k₃ := congrArg (fun y : Σ N : List C, prodList (a :: (O ++ M)) ⟶ prodList N =>
    afterTo y.2 (crossTo (shiftBy O.length w ++ bw.reverse.map fun c => (c.1, !c.2)) y.1)) hbw
  refine k₃.trans ((congrArg (afterTo g.hom) k₂).trans (Sigma.ext rfl (heq_of_eq ?_)))
  show g.hom ≫ ((appendIso O (a :: M)).inv ≫ prodList O ◁ wordMap w (a :: M) ≫
    (appendIso O (a :: M)).hom) ≫ g.inv = (skipIso q O M a).inv ≫
      prodList O ◁ wordMap w (a :: M) ≫ (skipIso q O M a).hom
  simp [g]

end FiniteTypeFoundations.LinkedRings

end
