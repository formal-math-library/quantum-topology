/-
The numbers of the second theory at placed members as surgery sums of the first category.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.LeafWindows
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The side of the leaves

The numbers of a book with combinations of graphs in its members are, in the theory of `C_A`, the
anomaly factor times the surgery sum of the operators of the members on their windows.  When
these operators are the middles of the compressions of operators on two more pipes, that is the
anomaly factor of `C` times `φ⁴` to the number of components plus one times the surgery sum of
`C` of the pipe operators on the wider windows.

## Main results

* `FieldTheoryResults.Orbifold.anomalyFactor_mul_middleWindows`: **the numbers at the leaves on pipes**.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open ReshetikhinTuraev (surgeryFactor anomalyFactor Component)
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **The numbers at the leaves on pipes.**  The anomaly factor and surgery sum of `C_A` of
operators `F i` at windows, in the form of the numbers of a book with members, is that of `C` of
operators `K i` on pipes at the windows with one slot more on each side, when the `F i` are the
middles of their compressions. -/
theorem anomalyFactor_mul_middleWindows (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (P : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {T : TensorCat.SimpleClass C → TensorCat.SimpleClass D.CrossingObject → Type*}
    [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → ((x.outᘁ : D.CrossingObject) ⟶ P a))
    (p : ∀ a x, T a x → (P a ⟶ (x.outᘁ : D.CrossingObject)))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (P a))
    {r : ℕ} (a b g m m' : Fin r → ℕ) (hab : ∀ i, a i = 1 + b i) {n : ℕ}
    (h : ∀ i, m i + g i + a i = n) (h' : ∀ i, m' i + (g i + 2) + b i = n)
    (hsep : ∀ i i', i < i' → b i + (g i + 2) ≤ b i' ∨ b i' + (g i' + 2) ≤ b i)
    (K : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => P (col j)) ⟶ slotsObj fun j => P (col j))
    (F : ∀ i (x : Fin (g i) → TensorCat.SimpleClass D.CrossingObject),
      slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
        slotsObj fun j => ((x j).outᘁ : D.CrossingObject))
    (hF : ∀ i (x : Fin (g i + 2) → TensorCat.SimpleClass D.CrossingObject),
      compressedFamily P (fun a => weightEndo (φ a)) (fun a => ribbonScalarDim k θ a.out)
          (fun x => (x.outᘁ : D.CrossingObject)) ι p
          (fun x => endScalar k (ribbonTrace θ
              (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
            ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject)) (K i) x =
        windowOp 1 (g i) 1 (by omega) (fun s => ((x s).outᘁ : D.CrossingObject))
          (F i fun j => x ⟨j + 1, by omega⟩))
    (w : List (Fin (n - 1) × Bool)) {M : ℕ} (ec : Fin M ≃ Component w) (base : Fin M → Fin n)
    (hec : ∀ s, (strandPerm w).SameCycle (base (ec.symm (Component.mk w s))) s)
    (hinj : Function.Injective fun z : Σ i, Fin (g i + 2) =>
      Component.mk w ⟨z.2 + b z.1, by have := h' z.1; omega⟩) (wt κ : ℤ) :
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
                      ⟨j + a i, by have := h i; omega⟩))))) =
      anomalyFactor k θ ρ wt * (((D.phi ^ 4 : kˣ) : k) ^ (M + 1) * (surgeryFactor k θ ρ κ M *
        ∑ col : Fin M → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm
              (fun s => ec.symm (Component.mk w s)) base
              (fun s => congrArg ec.symm (mk_strandPerm_symm w s))
              fun j => ⟨P (col j), weightEndo (φ (col j))⟩) ≫
            slotBraid w (fun s => P (col (ec.symm (Component.mk w s)))) ≫
              windowsOp b (fun i => g i + 2) m' h'
                (fun s => P (col (ec.symm (Component.mk w s)))) fun i =>
                K i fun j => col (ec.symm (Component.mk w
                  ⟨j + b i, by have := h' i; omega⟩))).1 ≫
            (slotsObj fun s => P (col (ec.symm (Component.mk w s)))).weightSq)))) := by
  obtain rfl : a = fun i => 1 + b i := funext hab
  obtain rfl : m = fun i => m' i + 1 := funext fun i => by
    have : m i + g i + (1 + b i) = n := h i
    have := h' i
    omega
  have := isFusion_crossingObject D hD
  let σ : TensorCat.SimpleClass D.CrossingObject ≃ TensorCat.SimpleClass D.CrossingObject :=
    (TensorCat.SimpleClass.dual_involutive k (C := D.CrossingObject)).toPerm
  let e (x : TensorCat.SimpleClass D.CrossingObject) : (x.outᘁ : D.CrossingObject) ≅ (σ x).out :=
    (TensorCat.SimpleClass.nonempty_dual_out_iso k x (x.outᘁ : D.CrossingObject)).some.symm
  have hd : ∀ x : TensorCat.SimpleClass D.CrossingObject,
      ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject) =
        ribbonScalarDim k (orbifoldTwist D) x.out := fun x => by
    rw [ribbonScalarDim_eq_of_iso k _ (e x)]
    exact congrArg (endScalar k) ((isRibbon_orbifoldTwist D hD).ribbonDim_dual_out k x)
  have hbase : ∀ j, ec.symm (Component.mk w (base j)) = j := fun j => by
    obtain ⟨s, hs⟩ := Component.mk_surjective w (ec j)
    have := (Component.mk_eq_mk_iff w _ _).2 (hec s)
    rwa [hs, Equiv.symm_apply_apply, ← Equiv.symm_apply_eq] at this
  have key := surgerySum_middleWindows hC hD (ρ := ρ) hg P φ hφ σ
    (fun x => (x.outᘁ : D.CrossingObject)) e ι p htot b g m' K F hF h' hsep w
    (fun s => ec.symm (Component.mk w s)) base
    (fun s => congrArg ec.symm (mk_strandPerm_symm w s)) hbase
    (fun s => Equiv.Perm.sameCycle_inv.2 (hec s))
    (fun z z' hz => hinj (ec.symm.injective hz)) κ
  simp only [hd] at key
  rw [anomalyFactor_sqrtDim hg wt, ← key]
  rfl

end FieldTheoryResults.Orbifold

end
