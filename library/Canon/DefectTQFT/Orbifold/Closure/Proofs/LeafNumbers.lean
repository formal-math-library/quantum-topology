/-
The numbers of the systems of lenses from the operators of the regions of books.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LensSystems
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.RegionsTrace

/-!
# The numbers at the leaves of lens systems

The factor of the system of lenses in a book is that of the book times the constants of the
collars.  When the number of the book with the figures of the leaves is the surgery sum of the
book with operators on its regions, and these pass the closed row to windows of pipes, it is the
number at the leaves, for the operators whose compressions are those of the windows.

## Main results

* `FieldTheoryResults.Orbifold.leafNumber_of_regions`: the numbers of one book.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem TensorCat
open Set Function BraidedCategory Autonomous
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)
open ReshetikhinTuraev (Component anomalyFactor)
open TangleB.RibbonCat (signedObj)
open scoped Manifold

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The number at the leaves of one book** from the surgery sum of the book with operators on
its regions. -/
theorem leafNumber_of_regions (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (ed : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C))
    {T : TensorCat.SimpleClass C → TensorCat.SimpleClass D.CrossingObject → Type*}
    [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → ((x.outᘁ : D.CrossingObject) ⟶ pipeObject D a.out))
    (p : ∀ a x, T a x → (pipeObject D a.out ⟶ (x.outᘁ : D.CrossingObject)))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (pipeObject D a.out))
    {n : ℕ} (hn : 2 ≤ n) (w : List (Fin (n - 1) × Bool)) {M : ℕ} (ec : Fin M ≃ Component w)
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ Braid.BraidGroup.adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2
          (a := fun i => pipeObject D ((sl i)ᘁ : C))
          (b := fun i => pipeObject D ((sl (Braid.BraidGroup.adjSwap n a.1 i))ᘁ : C))
          fun _ => rfl))
    (habs : ∀ (sl : Fin n → C) (hj : (Stages.excursion (Stages.allLetters n)).length ≤
        (Stages.bookWord w).length),
      rowClose D (stageSlots w sl (Stages.excursion (Stages.allLetters n)).length) ≫
          rowOpen D _ ≫ lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    {L : Type} [Fintype L] {g : L → ℕ} {a : L → ℕ} (hL : IsRegionLayout w g a) {s : ℕ}
    (ha : ∀ i, s < a i ∧ a i + max (g i) 1 < n)
    (hsep : ∀ i i', i ≠ i' → a i + max (g i) 1 + 1 < a i' ∨ a i' + max (g i') 1 + 1 < a i)
    (hinj : InjOn (fun j : Fin n => Component.mk w j)
      {j | (j : ℕ) = s ∨ ∃ i, (j : ℕ) ∈ Icc (a i - 1) (a i + max (g i) 1)})
    {q : ℕ} (e : Fin q ≃ L)
    (K' : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D ((col j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((col j).outᘁ : C))
    (band : L → k)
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
            ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject))
          (fun col => slotsMap (fun j => (pipeMapIso D (ed (col j))).hom) ≫
            (band i • K' i fun j => SimpleClass.dual k (col j)) ≫
              slotsMap fun j => (pipeMapIso D (ed (col j))).inv) x =
        windowOp 1 (g i) 1 (by omega) (fun s => ((x s).outᘁ : D.CrossingObject))
          (F i fun j => x ⟨j + 1, by omega⟩))
    {sys : k} (hsys : sys = ((D.phi ^ 4 : kˣ) : k) ^ (M + 3) * ∏ i, band i)
    {closed : k} (wt κ : ℤ)
    (V : ∀ col : Fin M → TensorCat.SimpleClass C,
      listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out) ⟶
        listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out))
    (hV : ∀ col : Fin M → TensorCat.SimpleClass C,
      V col ≫ rowClose D (fun s => (col (ec.symm (Component.mk w s))).out) =
        rowClose D _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
          (windowsOp (fun t => a (e t) - 1) (fun t => g (e t) + 2)
            (fun t => n - (g (e t) + 2) - (a (e t) - 1))
            (fun t => by
              have := ha (e t)
              omega)
            (fun s => pipeObject D ((col (ec.symm (Component.mk w s))).outᘁ : C)) fun t =>
            K' (e t) fun j => col (ec.symm (Component.mk w
              ⟨j + (a (e t) - 1), by
                have := ha (e t)
                omega⟩))).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)))
    (hclosed : closed = anomalyFactor k θ ρ wt * (ReshetikhinTuraev.surgeryFactor k θ ρ κ M *
      ∑ col : Fin M → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        endScalar k (ribbonTrace θ
          (bookOp θ D.T (fun s => (col (ec.symm (Component.mk w s))).out)
              (fun s => congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w s))
              (fun l => datumCoupon D (bookFlips w)[l.1].positive
                (bookExponent w (bindingExponent w (classEdge w)) l)) ≫ V col)))) :
    sys * closed =
      anomalyFactor k (orbifoldTwist D) (D.sqrtDim ρ) wt *
        (ReshetikhinTuraev.surgeryFactor k (orbifoldTwist D) (D.sqrtDim ρ) κ M *
          ∑ col : Fin M → TensorCat.SimpleClass D.CrossingObject,
            (∏ s, ribbonScalarDim k (orbifoldTwist D) (col s).out) *
              endScalar k (ribbonTrace (orbifoldTwist D)
                (eqToHom (congrArg slotsObj
                    (slotColours_symm ec fun s => (col s).out)).symm ≫
                  slotBraid w (slotColours ec fun s => (col s).out) ≫
                  windowsOp (a ∘ e) (fun t => g (e t)) (fun t => n - g (e t) - a (e t))
                    (fun t => by
                      have := hL.lt (e t)
                      simp only [Function.comp_apply]
                      omega)
                    (slotColours ec fun s => (col s).out)
                    fun t => F (e t) fun i => col (ec.symm (Component.mk w
                      ⟨i + a (e t), by
                        have := hL.lt (e t)
                        have := i.isLt
                        omega⟩))))) := by
  rw [hclosed]
  refine regionsSum_eq_leafNumber hC hD hg ed ι p htot (a ∘ e) (fun t => a (e t) - 1)
    (fun t => g (e t)) _ _ (fun t => ?_) hn _ _ (fun t t' htt' => ?_) (fun t => K' (e t))
    (fun t => band (e t)) (fun t => F (e t)) (fun t => hF (e t)) w ec ?_ ?_ V hV
    (isRibbon_orbifoldTwist D hD) hletter habs wt κ
  · show a (e t) = 1 + (a (e t) - 1)
    have := ha (e t)
    omega
  · have h₁ := (ha (e t)).1
    have h₂ := (ha (e t')).1
    show a (e t) - 1 + (g (e t) + 2) ≤ a (e t') - 1 ∨
      a (e t') - 1 + (g (e t') + 2) ≤ a (e t) - 1
    rcases hsep (e t) (e t') (e.injective.ne htt'.ne) with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro ⟨t, j⟩ ⟨t', j'⟩ h
    have hj := j.isLt
    have hj' := j'.isLt
    have h₁ := ha (e t)
    have h₂ := ha (e t')
    have hv : (j : ℕ) + (a (e t) - 1) = j' + (a (e t') - 1) :=
      congrArg Fin.val (hinj (Or.inr ⟨e t, by simp only [mem_Icc]; omega⟩)
        (Or.inr ⟨e t', by simp only [mem_Icc]; omega⟩) h)
    obtain rfl : t = t' := e.injective (by
      by_contra hne
      rcases hsep _ _ hne with h | h <;> omega)
    exact congrArg (Sigma.mk t) (Fin.ext (by omega))
  · rw [hsys, e.prod_comp band]

end FieldTheoryResults.Orbifold

end
