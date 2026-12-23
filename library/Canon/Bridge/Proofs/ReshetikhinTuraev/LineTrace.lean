import Canon.Bridge.Proofs.SpinModular.LineTensor
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Pivotal.Ribbon
import Canon.ReshetikhinTuraev.Invariant

/-!
# The action of a braid word on a line of colours and the tensor power

A line of copies of an object `X` is the tensor power of `X`, and the letters of a braid word act on
it as the generators of the braid group do.  If every colour of a line is a retract of `X`, then the
trace of the action of a word on that line is the trace of the representation on the tensor power
of `X`, cut down to the colours.

## Main results

* `ReshetikhinTuraev.act_powIso`: the action of a word on a line of copies of `X`.
* `ReshetikhinTuraev.ribbonTrace_act_upEnds`: the trace on a line of retracts of `X`.
-/

noncomputable section

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open Canon (tensorList endObject TangleEnd)
open Canon.BraidLine (act cross top lineMap)
open Canon.SlicedTangle (swapAt)
open Canon.CableFormula (natLetters)
open Canon.BraidWord (upEnds)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a line of copies of `X` is the tensor power of `X` of the length of the
line. -/
def powIso (X : C) {α : Type*} : ∀ (L : List α) (m : ℕ), L.length = m →
    (tensorList (fun _ : α => X) L ≅ BraidRep.tensorPow X m)
  | [], 0, _ => Iso.refl _
  | _ :: L, m + 1, h => whiskerLeftIso X (powIso X L m (Nat.succ.inj h))

/-- Lines that are equal are identified with the same tensor power. -/
theorem eqToHom_powIso (X : C) {α : Type*} {L L' : List α} (e : L = L') {m : ℕ}
    (h : L.length = m) (h' : L'.length = m) :
    eqToHom (congrArg (tensorList fun _ : α => X) e) ≫ (powIso X L' m h').hom =
      (powIso X L m h).hom := by
  subst e; simp

/-- The length of a line of upward ends. -/
theorem length_upEnds {κ : Type*} {n : ℕ} (c : Fin n → κ) : (upEnds c).length = n := by
  rw [Canon.BraidWord.upEnds_eq_ofFn, List.length_ofFn]

/-- Endomorphisms at the places of an upward line, read in the tensor power. -/
theorem lineMap_powIso (X : C) {κ : Type*} (g : κ → (X ⟶ X)) :
    ∀ {n : ℕ} (c : Fin n → κ),
      lineMap (upEnds c) (fun _ a => g a.1) ≫ (powIso X (upEnds c) n (length_upEnds c)).hom =
        (powIso X (upEnds c) n (length_upEnds c)).hom ≫
          braidClosureValue.tensorPowMap n fun j => g (c j)
  | 0, _ => rfl
  | n + 1, c => by
    show (g (c 0) ⊗ₘ lineMap (upEnds (Fin.tail c)) fun _ a => g a.1) ≫
        X ◁ (powIso X (upEnds (Fin.tail c)) n _).hom =
      X ◁ (powIso X (upEnds (Fin.tail c)) n _).hom ≫
        (g (c 0) ⊗ₘ braidClosureValue.tensorPowMap n fun j => g (c j.succ))
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      lineMap_powIso X g (Fin.tail c), Category.comp_id, Category.id_comp]
    rfl

variable [BraidedCategory C]

/-- A crossing on a line of copies of `X` is the generator at its place. -/
theorem cross_powIso (X : C) {α : Type*} : ∀ (m : ℕ) (i : Fin m) (o : Bool) (L : List α)
    (h : L.length = m + 1) (h' : (swapAt L i).length = m + 1),
    cross (fun _ : α => X) L i o ≫ (powIso X (swapAt L i) (m + 1) h').hom =
      (powIso X L (m + 1) h).hom ≫
        bif o then (BraidRep.gen X m i).hom else (BraidRep.gen X m i).inv
  | 0, i, _, _, _, _ => i.elim0
  | m + 1, i, o, L, h, h' => by
    induction i using Fin.cases with
    | zero =>
      match L, h with
      | a :: b :: L, h =>
        have key : ∀ {A B : C} (e : A ≅ B) (p : X ⊗ X ⟶ X ⊗ X),
            ((α_ X X A).inv ≫ p ▷ A ≫ (α_ X X A).hom) ≫ X ◁ X ◁ e.hom =
              X ◁ X ◁ e.hom ≫ (α_ X X B).inv ≫ p ▷ B ≫ (α_ X X B).hom := by
          intro A B e p
          simp only [Category.assoc]
          rw [← associator_naturality_right, ← whisker_exchange_assoc,
            associator_inv_naturality_right_assoc]
        refine (key (powIso X L m (by simpa using h)) _).trans ?_
        cases o
        · simp only [BraidRep.gen_zero, BraidRep.braidFirst, Iso.trans_inv,
            Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
          rfl
        · rfl
    | succ j =>
      match L, h with
      | a :: L, h =>
        show X ◁ cross (fun _ => X) L j o ≫ X ◁ (powIso X (swapAt L j) (m + 1) _).hom =
          X ◁ (powIso X L (m + 1) _).hom ≫ _
        rw [← MonoidalCategory.whiskerLeft_comp, cross_powIso X m j o L (by simpa using h),
          MonoidalCategory.whiskerLeft_comp]
        cases o <;> rfl

/-- The action of numbered letters on a line of copies of `X` is the representation of the word
read from its other end. -/
theorem act_powIso (X : C) {α : Type*} {m : ℕ} :
    ∀ (u : List (Fin (m + 1 - 1) × Bool)) (L : List α) (h : L.length = m + 1)
      (h' : (top L (natLetters u)).length = m + 1),
      act (fun _ : α => X) L (natLetters u) ≫
          (powIso X (top L (natLetters u)) (m + 1) h').hom =
        (powIso X L (m + 1) h).hom ≫
          (BraidRep.rep X (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk u.reverse))).hom
  | [], L, h, h' => by
    have h1 : FreeGroup.mk ([] : List (Fin (m + 1 - 1) × Bool)) = 1 := rfl
    rw [List.reverse_nil, h1, map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | (i, o) :: u, L, h, h' => by
    have hs : (swapAt L i).length = m + 1 := by rw [Canon.SlicedTangle.length_swapAt, h]
    have hm : FreeGroup.mk ((i, o) :: u).reverse =
        FreeGroup.mk u.reverse * FreeGroup.mk [(i, o)] := by
      rw [List.reverse_cons, FreeGroup.mul_mk]
    rw [hm, map_mul, map_mul]
    show (cross (fun _ : α => X) L i o ≫ act _ (swapAt L i) (natLetters u)) ≫ _ =
      _ ≫ (BraidRep.rep X (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [(i, o)]))).hom ≫
        (BraidRep.rep X (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk u.reverse))).hom
    refine (Category.assoc _ _ _).trans ?_
    erw [act_powIso X u (swapAt L i) hs, ← Category.assoc, cross_powIso X m i o L h hs]
    rw [Category.assoc]
    congr 2
    cases o
    · have e : Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [(i, false)]) =
          (Braid.BraidGroup.σ (n := m + 1) i)⁻¹ :=
        map_inv (Braid.BraidGroup.mk (m + 1)) (FreeGroup.of i)
      rw [e, map_inv, BraidRep.rep_σ]
      rfl
    · have e : Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [(i, true)]) =
          Braid.BraidGroup.σ (n := m + 1) i := rfl
      rw [e, BraidRep.rep_σ]
      rfl

/-- Turning words by a half turn in their plane gives a homomorphism of the braid group into the
opposite of the automorphisms of the tensor power. -/
theorem exists_turnedRep (X : C) (n : ℕ) :
    ∃ ψ : Canon.BraidGroup (n + 1) →* (Aut (BraidRep.tensorPow X (n + 1)))ᵐᵒᵖ,
      ∀ u : Canon.BraidWord (n + 1), ψ (Canon.BraidGroup.ofWord u) =
        MulOpposite.op (BraidRep.rep X (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk
          (u.map (Prod.map Fin.rev _root_.id) : List (Fin (n + 1 - 1) × Bool)).reverse))) := by
  let ψ : Canon.BraidGroup (n + 1) →* (Aut (BraidRep.tensorPow X (n + 1)))ᵐᵒᵖ :=
    Canon.BraidGroup.lift (fun i => MulOpposite.op (BraidRep.gen X n (Fin.rev i)))
      (fun i j h => MulOpposite.unop_injective (BraidRep.gen_comm X n (Fin.rev j) (Fin.rev i)
        (by have := i.isLt; have := j.isLt; simp [Fin.val_rev]; omega)))
      (fun i j h => MulOpposite.unop_injective (by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc]
        exact (BraidRep.gen_braid X n (Fin.rev j) (Fin.rev i)
          (by have := i.isLt; have := j.isLt; simp [Fin.val_rev]; omega)).symm))
  have hσ : ∀ i : Fin (n + 1 - 1), ψ (Canon.BraidGroup.σ i) =
      MulOpposite.op (BraidRep.gen X n (Fin.rev i)) := fun i => Canon.BraidGroup.lift_σ _ _ _ i
  refine ⟨ψ, fun u => ?_⟩
  induction u with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n + 1 - 1) × Bool)) = 1 := rfl
    rw [List.map_nil, List.reverse_nil, h1, map_one, map_one, Canon.BraidGroup.ofWord_nil,
      map_one]
    rfl
  | cons a u ih =>
    obtain ⟨i, o⟩ := a
    rw [Canon.BraidGroup.ofWord_cons, map_mul, ih, List.map_cons, List.reverse_cons,
      ← FreeGroup.mul_mk, map_mul, map_mul, MulOpposite.op_mul]
    congr 1
    cases o
    · have e : Braid.BraidGroup.mk (n + 1) (FreeGroup.mk [(Fin.rev i, false)]) =
          (Braid.BraidGroup.σ (n := n + 1) (Fin.rev i))⁻¹ :=
        map_inv (Braid.BraidGroup.mk (n + 1)) (FreeGroup.of (Fin.rev i))
      show ψ (Canon.BraidGroup.σ i)⁻¹ = _
      rw [map_inv, hσ]
      erw [e, map_inv, BraidRep.rep_σ]
      rfl
    · show ψ (Canon.BraidGroup.σ i) = _
      rw [hσ]
      exact congrArg MulOpposite.op (BraidRep.rep_σ X n (Fin.rev i)).symm

variable [RightRigidCategory C] [Preadditive C]

/-- The trace of the action of a word on a line of colours, the colours sitting in `X` as
retracts, is the trace of the representation on the tensor power of `X` cut down to these
colours. -/
theorem ribbonTrace_act_upEnds (θ : 𝟭 C ≅ 𝟭 C) {κ : Type*} (F : κ → C) (X : C)
    (ι : ∀ a, F a ⟶ X) (π : ∀ a, X ⟶ F a) (hιπ : ∀ a, ι a ≫ π a = 𝟙 (F a)) {m : ℕ}
    (c : Fin (m + 1) → κ) (u : List (Fin (m + 1 - 1) × Bool))
    (h : top (upEnds c) (natLetters u) = upEnds c) :
    TensorCat.ribbonTrace θ (act (endObject F) (upEnds c) (natLetters u) ≫
        eqToHom (congrArg (tensorList (endObject F)) h)) =
      TensorCat.ribbonTrace θ
        (braidClosureValue.tensorPowMap (m + 1) (fun j => π (c j) ≫ ι (c j)) ≫
          (BraidRep.rep X (m + 1)
            (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk u.reverse))).hom) := by
  let ι' : ∀ a : TangleEnd κ, endObject F a ⟶ X := fun a => match a with
    | (a, true) => ι a
    | (_, false) => 0
  let π' : ∀ a : TangleEnd κ, X ⟶ endObject F a := fun a => match a with
    | (a, true) => π a
    | (_, false) => 0
  set L := upEnds c with hL
  have hup : ∀ (i : ℕ) a, L[i]? = some a → a.2 = true := fun i a ha => by
    have := List.mem_of_getElem? ha
    rw [hL, Canon.BraidWord.upEnds_eq_ofFn, List.mem_ofFn] at this
    obtain ⟨j, rfl⟩ := this
    rfl
  have hone : lineMap L (fun _ => ι') ≫ lineMap L (fun _ => π') = 𝟙 _ := by
    rw [Canon.BraidLine.lineMap_comp,
      Canon.BraidLine.lineMap_congr L (e' := fun _ a => 𝟙 _) fun i a ha => ?_,
      Canon.BraidLine.lineMap_id]
    obtain ⟨a, b⟩ := a
    obtain rfl : b = true := hup i _ ha
    exact hιπ a
  have hv : ∀ x ∈ natLetters u, x.1 + 1 < L.length := fun x hx => by
    have := Canon.CableFormula.add_two_le_of_mem_natLetters hx
    rw [hL, length_upEnds]
    omega
  set A := act (fun _ : TangleEnd κ => X) L (natLetters u) ≫
    eqToHom (congrArg (tensorList fun _ : TangleEnd κ => X) h) with hA
  have hnat : act (endObject F) L (natLetters u) ≫ eqToHom (congrArg (tensorList _) h) ≫
      lineMap L (fun _ => ι') = lineMap L (fun _ => ι') ≫ A := by
    have key : ∀ {L₁ L₂ : List (TangleEnd κ)} (e : L₁ = L₂),
        eqToHom (congrArg (tensorList (endObject F)) e) ≫ lineMap L₂ (fun _ => ι') =
          lineMap L₁ (fun _ => ι') ≫ eqToHom (congrArg (tensorList fun _ => X) e) := by
      intro L₁ L₂ e; subst e; simp
    have hact : lineMap L (fun _ => ι') ≫ act (fun _ : TangleEnd κ => X) L (natLetters u) =
        act (endObject F) L (natLetters u) ≫ lineMap (top L (natLetters u)) (fun _ => ι') :=
      Canon.BraidLine.lineMap_act L _ hv _
    rw [key h, hA, reassoc_of% hact]
  have hcut : TensorCat.ribbonTrace θ (act (endObject F) L (natLetters u) ≫
      eqToHom (congrArg (tensorList _) h)) =
      TensorCat.ribbonTrace θ ((lineMap L (fun _ => π') ≫ lineMap L (fun _ => ι')) ≫ A) := by
    rw [Category.assoc, ← hnat,
      TensorCat.ribbonTrace_comm θ (lineMap L fun _ => π'), Category.assoc, Category.assoc, hone,
      Category.comp_id]
  refine hcut.trans ?_
  set Φ := powIso X L (m + 1) (length_upEnds c)
  have hP : (lineMap L (fun _ => π') ≫ lineMap L (fun _ => ι')) ≫ Φ.hom =
      Φ.hom ≫ braidClosureValue.tensorPowMap (m + 1) (fun j => π (c j) ≫ ι (c j)) := by
    rw [← lineMap_powIso X (fun a => π a ≫ ι a) c, Canon.BraidLine.lineMap_comp]
    refine congrArg (· ≫ _) (Canon.BraidLine.lineMap_congr L fun i a ha => ?_)
    obtain ⟨a, b⟩ := a
    obtain rfl : b = true := hup i _ ha
    rfl
  have hR : A ≫ Φ.hom = Φ.hom ≫ (BraidRep.rep X (m + 1)
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk u.reverse))).hom := by
    rw [hA, Category.assoc, eqToHom_powIso X h ((congrArg List.length h).trans (length_upEnds c))]
    exact act_powIso X u L _ _
  rw [← TensorCat.ribbonTrace_conj θ Φ]
  congr 1
  simp only [Category.assoc, hR]
  rw [reassoc_of% hP, Iso.inv_hom_id_assoc]

end ReshetikhinTuraev
