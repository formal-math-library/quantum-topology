/-
The numbers at the leaves as surgery sums of weighted traces on the pipes of a book.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.DualPipes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.LeafSide
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowsLinear

/-!
# Numbers at leaves and traces on a book

A book of `m` components has vertices of weight `φ⁴` to `m + 3`, its regions have constants of
their own, and its trace with operators at windows is `φ⁻⁸` times the weighted trace on the pipes
of the duals of the colours.  So when the operators on the pipes of the colours are conjugate to
the constants times those of the book, and compress to the operators of the leaves, the book's
surgery sum times these weights is the number at the leaves.

## Main results

* `FieldTheoryResults.Orbifold.bookSum_eq_leafNumber`: **the numbers agree**.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open ReshetikhinTuraev (surgeryFactor anomalyFactor Component)
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The surgery sum of a book with the weights of its system is the number at the leaves.** -/
theorem bookSum_eq_leafNumber (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (e : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C))
    {T : TensorCat.SimpleClass C → TensorCat.SimpleClass D.CrossingObject → Type*}
    [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → ((x.outᘁ : D.CrossingObject) ⟶ pipeObject D a.out))
    (p : ∀ a x, T a x → (pipeObject D a.out ⟶ (x.outᘁ : D.CrossingObject)))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (pipeObject D a.out))
    {r : ℕ} (a b g m m' : Fin r → ℕ) (hab : ∀ i, a i = 1 + b i) {n : ℕ}
    (h : ∀ i, m i + g i + a i = n) (h' : ∀ i, m' i + (g i + 2) + b i = n)
    (hsep : ∀ i i', i < i' → b i + (g i + 2) ≤ b i' ∨ b i' + (g i' + 2) ≤ b i)
    (K : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D (col j).out) ⟶ slotsObj fun j => pipeObject D (col j).out)
    (K' : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D ((col j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((col j).outᘁ : C))
    (band : Fin r → k)
    (hK : ∀ i col, K i col ≫ slotsMap (fun j => (pipeMapIso D (e (col j))).hom) =
      slotsMap (fun j => (pipeMapIso D (e (col j))).hom) ≫
        (band i • K' i fun j => SimpleClass.dual k (col j)))
    (F : ∀ i (x : Fin (g i) → TensorCat.SimpleClass D.CrossingObject),
      slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
        slotsObj fun j => ((x j).outᘁ : D.CrossingObject))
    (hF : ∀ i (x : Fin (g i + 2) → TensorCat.SimpleClass D.CrossingObject),
      compressedFamily (C := D.CrossingObject)
          (fun a : TensorCat.SimpleClass C => pipeObject D a.out)
          (fun a : TensorCat.SimpleClass C => weightEndo (pipeHomEquiv D a.out))
          (fun a : TensorCat.SimpleClass C => ribbonScalarDim k θ a.out)
          (fun x => (x.outᘁ : D.CrossingObject)) ι p
          (fun x => endScalar k (ribbonTrace θ
              (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
            ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject)) (K i) x =
        windowOp 1 (g i) 1 (by omega) (fun s => ((x s).outᘁ : D.CrossingObject))
          (F i fun j => x ⟨j + 1, by omega⟩))
    (w : List (Fin (n - 1) × Bool)) {M : ℕ} (ec : Fin M ≃ Component w) (base : Fin M → Fin n)
    (hec : ∀ s, (strandPerm w).SameCycle (base (ec.symm (Component.mk w s))) s)
    (hinj : Function.Injective fun z : Σ i, Fin (g i + 2) =>
      Component.mk w ⟨z.2 + b z.1, by have := h' z.1; omega⟩)
    {sys : k} (hsys : sys = ((D.phi ^ 4 : kˣ) : k) ^ (M + 3) * ∏ i, band i)
    (B : (Fin M → TensorCat.SimpleClass C) → k)
    (hB : ∀ col : Fin M → TensorCat.SimpleClass C, ((D.phi ^ 4 : kˣ) : k) ^ 2 * B col =
      endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm
          (fun s => ec.symm (Component.mk w s)) base
          (fun s => congrArg ec.symm (mk_strandPerm_symm w s))
          fun j => ⟨pipeObject D ((col j).outᘁ : C),
            weightEndo (pipeHomEquiv D ((col j).outᘁ : C))⟩) ≫
        slotBraid w (fun s => pipeObject D ((col (ec.symm (Component.mk w s))).outᘁ : C)) ≫
          windowsOp b (fun i => g i + 2) m' h'
            (fun s => pipeObject D ((col (ec.symm (Component.mk w s))).outᘁ : C)) fun i =>
            K' i fun j => col (ec.symm (Component.mk w
              ⟨j + b i, by have := h' i; omega⟩))).1 ≫
        (slotsObj fun s =>
          pipeObject D ((col (ec.symm (Component.mk w s))).outᘁ : C)).weightSq)))
    (wt κ : ℤ) :
    sys * (anomalyFactor k θ ρ wt * (surgeryFactor k θ ρ κ M *
      ∑ col : Fin M → TensorCat.SimpleClass C,
        (∏ j, ribbonScalarDim k θ (col j).out) * B col)) =
      anomalyFactor k (orbifoldTwist D) (D.sqrtDim ρ) wt *
        (surgeryFactor k (orbifoldTwist D) (D.sqrtDim ρ) κ M *
          ∑ col : Fin M → TensorCat.SimpleClass D.CrossingObject,
            (∏ s, ribbonScalarDim k (orbifoldTwist D) (col s).out) *
              endScalar k (ribbonTrace (orbifoldTwist D)
                (eqToHom (congrArg slotsObj
                    (slotColours_symm ec fun s => (col s).out)).symm ≫
                  slotBraid w (slotColours ec fun s => (col s).out) ≫
                  windowsOp a g m h (slotColours ec fun s => (col s).out)
                    fun i => F i fun j => col (ec.symm (Component.mk w
                      ⟨j + a i, by have := h i; omega⟩))))) := by
  classical
  have hlin : ∀ W : Fin n → D.CrossingObject, ∀ f : ∀ i,
      slotsObj (fun j : Fin (g i + 2) => W ⟨j + b i, by have := h' i; omega⟩) ⟶
        slotsObj fun j : Fin (g i + 2) => W ⟨j + b i, by have := h' i; omega⟩,
      windowsOp b (fun i => g i + 2) m' h' W (fun i => band i • f i) =
        (∏ i, band i) • windowsOp b (fun i => g i + 2) m' h' W f := fun W f =>
    ((isSlotPlacement_windowsOp (k := k) b (fun i => g i + 2) m' h' hsep).multilinearMap
      W).map_smul_univ band f
  rw [anomalyFactor_mul_middleWindows hC hD hg (fun a => pipeObject D a.out)
    (fun a => pipeHomEquiv D a.out) (fun a _ _ u f => pipeHomEquiv_naturality u f) ι p htot
    a b g m m' hab h h' hsep K F hF w ec base hec hinj wt κ,
    sum_dualPipes hC.1.2 e w (fun s => ec.symm (Component.mk w s)) base
      (fun s => congrArg ec.symm (mk_strandPerm_symm w s)) b (fun i => g i + 2) m' h' K
      (fun i col => band i • K' i col) hK]
  simp only [hlin, Linear.comp_smul, CrossingObject.smul_fst,
    Linear.smul_comp, TensorCat.ribbonTrace_smul,
    endScalar_smul TensorCat.IsFusion.unit_end, hsys, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [← hB col]
  ring

end FieldTheoryResults.Orbifold

end
