/-
Strict symmetric monoidal homomorphisms: tensor products of words and values of sentences.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.ComplementaryLemmas.StrictMaps.IdentityCells
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Blocks

/-!
# Strict homomorphisms on words and sentences

* `ComplementaryLemmas.StrictUnbiased.obj_tensorPow`, `map_tensorPowHom`: a strict homomorphism preserves
  tensor products of words.
* `ComplementaryLemmas.StrictUnbiased.map_evalSentence`: a strict homomorphism of Gray monoids that
  preserves the inverse of the braiding carries the values of binary sentences to their values.
-/

universe w v u w'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open ComplementaryLemmas.UnbiasedStrings ComplementaryLemmas.IdentityCells
open RefinedNotions.StringDiagram (comp_heq)

namespace ComplementaryLemmas.StrictUnbiased

section Transport

variable {C D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {a b a' b' : C}

/-- A homomorphism carries 1-cells that agree up to their ends to such 1-cells. -/
theorem map_heq {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : f ≍ g) :
    F.map f ≍ F.map g := by
  subst ha hb; cases h; rfl

/-- A homomorphism carries 2-cells that agree up to their boundaries to such 2-cells. -/
theorem map₂_heq {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {θ : f' ⟶ g'} (ha : a = a')
    (hb : b = b') (hf : f ≍ f') (hg : g ≍ g') (h : η ≍ θ) : F.map₂ η ≍ F.map₂ θ := by
  subst ha hb; cases hf; cases hg; cases h; rfl

/-- Identities of equal objects. -/
theorem id_heq (ha : a = a') : 𝟙 a ≍ 𝟙 a' := by
  subst ha; rfl

/-- A 1-cell has a copy between equal objects. -/
theorem exists_heq_hom (ha : a = a') (hb : b = b') (f : a ⟶ b) : ∃ g : a' ⟶ b', g ≍ f := by
  subst ha hb; exact ⟨f, HEq.rfl⟩

/-- An invertible 2-cell has an invertible copy between copies of its boundaries. -/
theorem exists_heq_iso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (ha : a = a') (hb : b = b') (hf : f ≍ f')
    (hg : g ≍ g') (e : f ≅ g) : ∃ e' : f' ≅ g', e'.hom ≍ e.hom := by
  subst ha hb; cases hf; cases hg; exact ⟨e, HEq.rfl⟩

/-- An invertible 2-cell is determined by its inverse. -/
theorem hom_heq {f g f' g' : a ⟶ b} {e : f ≅ g} {e' : f' ≅ g'} (hf : f = f') (hg : g = g')
    (h : e.inv ≍ e'.inv) : e.hom ≍ e'.hom := by
  subst hf hg
  exact heq_of_eq (congrArg Iso.inv (Iso.ext (eq_of_heq h) : e.symm = e'.symm))

/-- An invertible 2-cell can be cancelled on the right of composites that agree. -/
theorem cancel_heq {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'} {θ : g ⟶ h}
    {θ' : g' ⟶ h'} [Mono θ] [IsIso θ'] (ha : a = a') (hb : b = b') (hf : f ≍ f') (hg : g ≍ g')
    (hh : h ≍ h') (hθ : θ ≍ θ') (e : η ≫ θ ≍ η' ≫ θ') : η ≍ η' := by
  subst ha hb; cases hf; cases hg; cases hh; cases hθ
  exact heq_of_eq ((cancel_mono θ).1 (eq_of_heq e))

end Transport

section Blocks

variable {M : Type u} {n : ℕ} {m : Fin n → ℕ}

/-- The tensor product of a concatenation of words is the tensor product of their products. -/
theorem tensorPow_concatWord [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
    {U : TensorUnit S} {π : Pentagonator S} {ν : TwoUnitors U} (hM : IsGrayMonoid S π ν)
    (xs : ∀ i, Fin (m i) → M) :
    tensorPow S U (fun i => tensorPow S U (xs i)) = tensorPow S U (concatWord xs) := by
  refine Eq.trans (congrArg _ (funext fun j => congrArg _ (funext fun t => ?_)))
    (tensorPow_blockWord hM m (concatWord xs))
  exact congrArg (fun p : Σ i, Fin (m i) => xs p.1 p.2)
    (finSigmaFinEquiv.symm_apply_apply ⟨j, t⟩).symm

/-- A concatenation of permuted words is a permuted concatenation. -/
theorem concatWord_comp (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    concatWord (fun i => xs i ∘ τ i) = concatWord xs ∘ Equiv.Perm.blockSlotMap m 1 τ := by
  refine funext fun p => ?_
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  refine Eq.trans ?_ (congrArg (concatWord xs) (blockSlotMap_apply m 1 τ j t)).symm
  exact (congrArg (fun p : Σ i, Fin (m i) => xs p.1 (τ p.1 p.2))
    (finSigmaFinEquiv.symm_apply_apply ⟨j, t⟩)).trans
    (congrArg (fun p : Σ i, Fin (m i) => xs p.1 p.2)
      (finSigmaFinEquiv.symm_apply_apply ⟨j, τ j t⟩)).symm

end Blocks

variable {M N : SymMonBicat.{w, v, u}}
  {H : SymmetricMonoidalHomomorphismData M.symmetric N.symmetric} (hH : H.IsStrict)
include hH

/-- A strict homomorphism preserves tensor products of words. -/
theorem obj_tensorPow : ∀ {n : ℕ} (x : Fin n → M.carrier),
    H.obj (tensorPow M.monoidal.toTensorAssociator M.monoidal.tensorUnit x) =
      tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit (H.obj ∘ x)
  | 0, _ => hH.unit_obj.symm
  | _ + 1, x => (hH.tensor_obj _ _).symm.trans
    (congrArg (N.monoidal.tensorObj _) (obj_tensorPow (Fin.tail x)))

/-- A strict homomorphism preserves tensor products of 1-cells. -/
theorem map_tensorHom {a b a' b' : M.carrier} (f : a ⟶ b) (g : a' ⟶ b') :
    H.map (M.monoidal.tensorHom f g) ≍ N.monoidal.tensorHom (H.map f) (H.map g) :=
  (hH.χ_naturality f g).heq

/-- A strict homomorphism preserves identities. -/
theorem map_id (a : M.carrier) : H.map (𝟙 a) = 𝟙 (H.obj a) :=
  (hH.mapId_eq a).choose

/-- A strict homomorphism preserves composites. -/
theorem map_comp {a b c : M.carrier} (f : a ⟶ b) (g : b ⟶ c) :
    H.map (f ≫ g) = H.map f ≫ H.map g :=
  (hH.mapComp_eq f g).choose

/-- A strict homomorphism preserves tensor products of words of 1-cells. -/
theorem map_tensorPowHom : ∀ {n : ℕ} {x y : Fin n → M.carrier} (f : ∀ i, x i ⟶ y i),
    H.map (tensorPowHom M.monoidal.toTensorAssociator M.monoidal.tensorUnit f) ≍
      tensorPowHom N.monoidal.toTensorAssociator N.monoidal.tensorUnit (x := H.obj ∘ x)
        (y := H.obj ∘ y) fun i => H.map (f i)
  | 0, _, _, _ => (heq_of_eq (map_id hH _)).trans (id_heq hH.unit_obj.symm)
  | _ + 1, _, _, f => (map_tensorHom hH _ _).trans (GrayTensorLaws.tensorHom_heq rfl rfl
    (obj_tensorPow hH _) (obj_tensorPow hH _) HEq.rfl (map_tensorPowHom fun i => f i.succ))

/-- A strict homomorphism carries identifications of objects to identifications. -/
theorem map_eqToHom_heq {a b : M.carrier} {a' b' : N.carrier} (ha : H.obj a = a')
    (hb : H.obj b = b') {f : a ⟶ b} {g : a' ⟶ b'} {p : a = b} {q : a' = b'} (hf : f = eqToHom p)
    (hg : g = eqToHom q) : H.map f ≍ g := by
  subst ha hb p hf hg
  exact heq_of_eq (map_id hH a)

section Sentences

variable {G₀ : Type w'} {o : G₀ → M.carrier} {o' : G₀ → N.carrier} (h₀ : ∀ x, H.obj (o x) = o' x)
include h₀

/-- A strict homomorphism carries the value of a binary word to its value. -/
theorem obj_evalWord : ∀ a : FreeMonoidalCategory G₀, H.obj (M.evalWord o a) = N.evalWord o' a
  | .of x => h₀ x
  | .unit => hH.unit_obj.symm
  | .tensor a b => (hH.tensor_obj _ _).symm.trans
    (congrArg₂ N.monoidal.tensorObj (obj_evalWord a) (obj_evalWord b))

variable [Bicategory.Strict M.carrier] [Bicategory.Strict N.carrier]
  (hM : IsGrayMonoid M.monoidal.toTensorAssociator M.monoidal.pentagonator M.monoidal.twoUnitors)
  (hN : IsGrayMonoid N.monoidal.toTensorAssociator N.monoidal.pentagonator N.monoidal.twoUnitors)
include hM hN

/-- A strict homomorphism carries the value of a structure symbol to its value. -/
theorem map_evalSymbolHom {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    H.map (M.evalSymbolHom o x) ≍ N.evalSymbolHom o' x := by
  have hw := obj_evalWord hH h₀
  cases x with
  | id a => exact (heq_of_eq (map_id hH _)).trans (id_heq (hw a))
  | assoc a b c => exact map_eqToHom_heq hH (hw _) (hw _) (hM.assocApp _ _ _) (hN.assocApp _ _ _)
  | leftUnitor a => exact map_eqToHom_heq hH (hw _) (hw _) (hM.lApp _) (hN.lApp _)
  | rightUnitor a => exact map_eqToHom_heq hH (hw _) (hw _) (hM.rInvApp _) (hN.rInvApp _)
  | braid a b =>
    refine (hH.u_eq _ _).heq.trans ?_
    rw [hw a, hw b]
    rfl

variable (hb : ∀ x y : M.carrier, H.map (M.symmetric.braiding.bInvApp x y) ≍
  N.symmetric.braiding.bInvApp (H.obj x) (H.obj y))
include hb

/-- A strict homomorphism carries the value of the inverse of a structure symbol to its value. -/
theorem map_evalSymbolInv {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    H.map (M.evalSymbolInv o (fun _ => 𝟙 _) x) ≍ N.evalSymbolInv o' (fun _ => 𝟙 _) x := by
  have hw := obj_evalWord hH h₀
  cases x with
  | id a => exact (heq_of_eq (map_id hH _)).trans (id_heq (hw a))
  | assoc a b c =>
    exact map_eqToHom_heq hH (hw _) (hw _) (hM.assocInvApp _ _ _) (hN.assocInvApp _ _ _)
  | leftUnitor a => exact map_eqToHom_heq hH (hw _) (hw _) (hM.lInvApp _) (hN.lInvApp _)
  | rightUnitor a => exact map_eqToHom_heq hH (hw _) (hw _) (hM.rApp _) (hN.rApp _)
  | braid a b =>
    refine (hb _ _).trans ?_
    rw [hw a, hw b]
    rfl

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type w'}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord o a ⟶ M.evalWord o b)}
  {m' : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o' a ⟶ N.evalWord o' b)}
  (h₁ : ∀ {a b : FreeMonoidalCategory G₀} (f : G₁ a b), H.map (m f) ≍ m' f)
include h₁

/-- A strict homomorphism carries the value of a binary sentence to its value. -/
theorem map_evalSentence : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    H.map (M.evalSentence o m f) ≍ N.evalSentence o' m' f
  | _, _, .word (.gen f) => h₁ f
  | _, _, .word (.sym x) => map_evalSymbolHom hH h₀ hM hN x
  | _, _, .word (.symInv x) => map_evalSymbolInv hH h₀ hM hN hb x
  | _, _, .comp f g => (heq_of_eq (map_comp hH _ _)).trans (RefinedNotions.StringDiagram.comp_heq
    (obj_evalWord hH h₀ _) (obj_evalWord hH h₀ _) (obj_evalWord hH h₀ _) (map_evalSentence g)
    (map_evalSentence f))
  | _, _, .tensor f g => (map_tensorHom hH _ _).trans (GrayTensorLaws.tensorHom_heq
    (obj_evalWord hH h₀ _) (obj_evalWord hH h₀ _) (obj_evalWord hH h₀ _) (obj_evalWord hH h₀ _)
    (map_evalSentence f)
    (map_evalSentence g))

end Sentences

end ComplementaryLemmas.StrictUnbiased
