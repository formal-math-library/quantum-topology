/-
Compressed families that act on the middle of their windows.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SimpleFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowNested

/-!
# The middle of the windows of the leaves

Operators on windows of `g + 2` slots that leave the two outer slots alone are operators on the
windows of the `g` slots between.  So when the compressions of operators on `g + 2` pipes are
operators on the middle objects, the surgery sum of `C` of the pipe operators is that of `C_A`
of the operators on the middle windows.

## Main results

* `FieldTheoryResults.Orbifold.windowsOp_windowOp`: windows inside separate windows.
* `FieldTheoryResults.Orbifold.surgerySum_middleWindows`: the surgery sums.
-/

open CategoryTheory MonoidalCategory
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Windows inside several windows** are the inner windows. -/
theorem windowsOp_windowOp : ∀ {r : ℕ} (a b g c m N : Fin r → ℕ) {n : ℕ}
    (hN : ∀ i, c i + g i + b i = N i) (h : ∀ i, m i + N i + a i = n) (W : Fin n → C)
    (f : ∀ i, slotsObj (fun j : Fin (g i) => W ⟨j + (b i + a i), by
        have := h i; have := hN i; omega⟩) ⟶
      slotsObj (fun j : Fin (g i) => W ⟨j + (b i + a i), by have := h i; have := hN i; omega⟩)),
    windowsOp a N m h W (fun i => windowOp (b i) (g i) (c i) (hN i)
        (fun j : Fin (N i) => W ⟨j + a i, by have := h i; omega⟩)
        (eqToHom (congrArg slotsObj (funext fun j => congrArg W (Fin.ext (by simp; omega)))) ≫
          f i ≫ eqToHom (congrArg slotsObj (funext fun j =>
            congrArg W (Fin.ext (by simp; omega)))))) =
      windowsOp (fun i => b i + a i) g (fun i => m i + c i)
        (fun i => by have := h i; have := hN i; omega) W f
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, a, b, g, c, m, N, _, hN, h, W, f =>
    congrArg₂ (· ≫ ·) (windowOp_windowOp (a 0) (b 0) (g 0) (c 0) (m 0) (hN 0) (h 0) W (f 0))
      (windowsOp_windowOp (fun i => a i.succ) (fun i => b i.succ) (fun i => g i.succ)
        (fun i => c i.succ) (fun i => m i.succ) (fun i => N i.succ) (fun i => hN i.succ)
        (fun i => h i.succ) W fun i => f i.succ)

section Leaves

open DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open ReshetikhinTuraev (surgeryFactor)

universe w₀ v₀ u₀

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w₀} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **The surgery sums of windows acting on their middle**: when the compressions of operators
`K i` on `g i + 2` pipes are the operators `F i` on the middle `g i` objects, the surgery sum of
`C` of the `K i` at separated windows in different components is that of `C_A` of the `F i` at
the middle windows. -/
theorem surgerySum_middleWindows (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (P : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {I : Type*} [Fintype I] (σ : I ≃ TensorCat.SimpleClass D.CrossingObject)
    (R : I → D.CrossingObject) (e : ∀ x, R x ≅ (σ x).out)
    {T : TensorCat.SimpleClass C → I → Type*} [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → (R x ⟶ P a)) (p : ∀ a x, T a x → (P a ⟶ R x))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (P a))
    {r : ℕ} (a g m' : Fin r → ℕ)
    (K : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => P (col j)) ⟶ slotsObj fun j => P (col j))
    (F : ∀ i (x : Fin (g i) → I), slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j))
    (hF : ∀ i (x : Fin (g i + 2) → I),
      compressedFamily P (fun a => weightEndo (φ a)) (fun a => ribbonScalarDim k θ a.out) R ι p
          (fun x => endScalar k (ribbonTrace θ
              (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
            ribbonScalarDim k (orbifoldTwist D) (R x)) (K i) x =
        windowOp 1 (g i) 1 (by omega) (fun s => R (x s)) (F i fun j => x ⟨j + 1, by omega⟩))
    {n m : ℕ} (h : ∀ i, m' i + (g i + 2) + a i = n)
    (hsep : ∀ i i', i < i' → a i + (g i + 2) ≤ a i' ∨ a i' + (g i' + 2) ≤ a i)
    (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s) (hbase : ∀ j, comp (base j) = j)
    (hcycle : ∀ s, Equiv.Perm.SameCycle (strandPerm w).symm (base (comp s)) s)
    (hinj : Function.Injective fun z : Σ i, Fin (g i + 2) =>
      comp ⟨z.2 + a z.1, by have := h z.1; omega⟩) (κ : ℤ) :
    surgeryFactor k (orbifoldTwist D) (D.sqrtDim ρ) κ m *
        ∑ x : Fin m → I, (∏ j, ribbonScalarDim k (orbifoldTwist D) (R (x j))) *
          endScalar k (ribbonTrace (orbifoldTwist D)
            (eqToHom (congrArg slotsObj (funext fun s =>
                congrArg (fun j => R (x j)) (hπ s).symm)) ≫
              slotBraid w (fun s => R (x (comp s))) ≫
                windowsOp (fun i => 1 + a i) g (fun i => m' i + 1)
                  (fun i => by have := h i; omega) (fun s => R (x (comp s)))
                  fun i => F i fun j => x (comp ⟨j + (1 + a i), by have := h i; omega⟩))) =
      ((D.phi ^ 4 : kˣ) : k) ^ (m + 1) * (surgeryFactor k θ ρ κ m *
        ∑ col : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
              fun j => ⟨P (col j), weightEndo (φ (col j))⟩) ≫
            slotBraid w (fun s => P (col (comp s))) ≫
              windowsOp a (fun i => g i + 2) m' h (fun s => P (col (comp s))) fun i =>
                K i fun j => col (comp ⟨j + a i, by have := h i; omega⟩)).1 ≫
            (slotsObj fun s => P (col (comp s))).weightSq))) := by
  classical
  have key := sum_weightEndo_eq_sum_compressedFamily hC.1 hD P φ hφ σ R e ι p htot K w comp base
    hπ hbase hcycle (fun i j => ⟨j + a i, by have := h i; omega⟩) hinj
    (windowsOp a (fun i => g i + 2) m' h)
    (isSlotPlacement_windowsOp a (fun i => g i + 2) m' h hsep)
  have hmid : ∀ (x : Fin m → I) i,
      (fun j : Fin (g i) => x (comp ⟨j.val + 1 + a i, by have := h i; omega⟩)) =
        fun j : Fin (g i) => x (comp ⟨j.val + (1 + a i), by have := h i; omega⟩) :=
    fun x i => funext fun j => congrArg (fun s => x (comp s)) (Fin.ext (Nat.add_assoc _ _ _))
  have hcast : ∀ i {y y' : Fin (g i) → I} (q : y = y'), F i y =
      eqToHom (congrArg (fun y => slotsObj fun j => R (y j)) q) ≫ F i y' ≫
        eqToHom (congrArg (fun y => slotsObj fun j => R (y j)) q.symm) := by
    rintro i y _ rfl
    simp
  have hsum : ∀ x : Fin m → I,
      windowsOp a (fun i => g i + 2) m' h (fun s => R (x (comp s))) (fun i =>
        compressedFamily P (fun a => weightEndo (φ a)) (fun a => ribbonScalarDim k θ a.out) R ι p
          (fun x => endScalar k (ribbonTrace θ
              (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
            ribbonScalarDim k (orbifoldTwist D) (R x)) (K i)
          fun j => x (comp ⟨j + a i, by have := h i; omega⟩)) =
      windowsOp (fun i => 1 + a i) g (fun i => m' i + 1) (fun i => by have := h i; omega)
        (fun s => R (x (comp s)))
        fun i => F i fun j => x (comp ⟨j + (1 + a i), by have := h i; omega⟩) := fun x => by
    refine Eq.trans ?_ (windowsOp_windowOp a (fun _ => 1) g (fun _ => 1) m' (fun i => g i + 2)
      (fun i => by omega) h (fun s => R (x (comp s)))
      fun i => F i fun j => x (comp ⟨j + (1 + a i), by have := h i; omega⟩))
    exact congrArg _ (funext fun i => (hF i _).trans (congrArg
      (windowOp 1 (g i) 1 (by omega) _) (hcast i (hmid x i))))
  have hgne : gaussSum k θ (-1) ≠ 0 := fun h => by
    have := hC.gaussSum_mul_gaussSum k
    rw [h, mul_zero] at this
    exact (hC.isUnit_premodularDim k).ne_zero this.symm
  rw [sqrtDim, surgeryFactor_div (mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero) hgne hg
    κ m, mul_pow, key]
  simp only [hsum]
  ring

end Leaves

end FieldTheoryResults.Orbifold

end
