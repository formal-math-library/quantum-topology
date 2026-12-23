/-
Lifting homotopies of cones along right fibrations.
-/
import Canon.Bridge.Proofs.InfinityCat.RightFibrationCylinders

/-!
# Lifting homotopies of cones along right fibrations

Let two cones with one vertex have images under a right fibration that are joined by a homotopy of
cones, fixed at the vertex.  Then the homotopy lifts to one of the two cones.

## Main results

* `Checks.CollarAlgebra.exists_cone_homotopy`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

universe u

noncomputable section

namespace Checks.CollarAlgebra

/-- A simplex of the boundary of the interval is constant. -/
theorem eq_const_of_mem_boundary {m : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj m}
    (h : s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m) :
    s = stdSimplex.const 1 (stdSimplex.asOrderHom s 0) m := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  show stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s 0
  by_contra hne
  refine h fun a => ?_
  have h₀ : stdSimplex.asOrderHom s i = a ∨ stdSimplex.asOrderHom s 0 = a := by
    revert hne
    generalize stdSimplex.asOrderHom s i = b
    generalize stdSimplex.asOrderHom s 0 = b'
    revert a b b'
    decide
  exact h₀.elim (fun e => ⟨i, e⟩) fun e => ⟨0, e⟩

variable {K U S : SSet.{u}} {π : U ⟶ S}

/-- A homotopy of the images of two cones under a right fibration, fixed at the vertex, lifts to
one of the cones. -/
theorem exists_cone_homotopy (hπ : InfinityCat.IsRightFibration π) {c c' : K ⊗ Δ[1] ⟶ U}
    (H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = c ≫ π) (h₁ : ι₁ ≫ H = c' ≫ π) {x : U _⦋0⦌}
    (hc : ι₁ ≫ c = SSet.const x) (hc' : ι₁ ≫ c' = SSet.const x)
    (hH : ι₁ ▷ Δ[1] ≫ H = SSet.const (π.app _ x)) :
    ∃ W : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ U, W ≫ π = H ∧ ι₀ ≫ W = c ∧ ι₁ ≫ W = c' ∧
      ι₁ ▷ Δ[1] ≫ W = SSet.const x := by
  let P := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1]) : (K ⊗ Δ[1]).Subcomplex)
  let τ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hττ : τ ≫ τ = 𝟙 _ := rfl
  have hτ : (ι₁ : K ⊗ Δ[1] ⟶ _) ≫ τ = ι₁ ▷ Δ[1] := rfl
  have hτ' : ι₁ ▷ Δ[1] ≫ τ = (ι₁ : K ⊗ Δ[1] ⟶ _) := rfl
  have e₁ : InfinityCat.glueEnds c c' ≫ π = P.ι ▷ Δ[1] ≫ τ ≫ H := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun (z : ((P : SSet.{u}) ⊗ Δ[1]).obj m) => ?_
    have hz : z.1.1.2 = stdSimplex.const 1 (stdSimplex.asOrderHom z.1.1.2 0) m :=
      eq_const_of_mem_boundary z.1.2
    change π.app m (if stdSimplex.asOrderHom z.1.1.2 0 = 0
      then c.app m ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)
      else c'.app m ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)) =
        H.app m (((z.1.1.1, z.2), z.1.1.2) : ((K ⊗ Δ[1]) ⊗ Δ[1]).obj m)
    split_ifs with h
    · rw [h] at hz
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m)
        ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)).symm.trans (congrArg (fun s => H.app m
          (((z.1.1.1, z.2), s) : ((K ⊗ Δ[1]) ⊗ Δ[1]).obj m)) hz.symm)
    · rw [(Fin.eq_one_of_ne_zero _ h :)] at hz
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m)
        ((z.1.1.1, z.2) : (K ⊗ Δ[1]).obj m)).symm.trans (congrArg (fun s => H.app m
          (((z.1.1.1, z.2), s) : ((K ⊗ Δ[1]) ⊗ Δ[1]).obj m)) hz.symm)
  have e₂ : P.ι ≫ SSet.const x = ι₁ ≫ InfinityCat.glueEnds c c' := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun (z : (P : SSet.{u}).obj m) => ?_
    change (SSet.const x : K ⟶ U).app m z.1.1 =
      if stdSimplex.asOrderHom z.1.2 0 = 0 then (ι₁ ≫ c).app m z.1.1 else (ι₁ ≫ c').app m z.1.1
    rw [hc, hc', ite_self]
  have mem : ∀ (j : Fin 2) (m) (y : K.obj m),
      ((y, (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⟶ Δ[1]).app m y) :
        (K ⊗ Δ[1]).obj m) ∈ P.obj m := by
    intro j m y hsurj
    obtain ⟨a, ha⟩ := hsurj (if j = 0 then 1 else 0)
    replace ha : j = if j = 0 then 1 else 0 := ha
    fin_cases j <;> simp at ha
  obtain ⟨T, hT, hTP, hT₁⟩ := InfinityCat.exists_homotopy_lift hπ P.ι
    (τ ≫ H) (InfinityCat.glueEnds c c') (SSet.const x) e₁ (by
      rw [SSet.const_comp, ← Category.assoc, hτ, hH]) e₂
  have hW : ∀ (j : Fin 2) (m) (y : (K ⊗ Δ[1]).obj m),
      (τ ≫ T).app m (y, (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⊗ Δ[1] ⟶ Δ[1]).app m y) =
        if j = 0 then c.app m y else c'.app m y := fun j m y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hTP m)
      ((⟨_, mem j m y.1⟩, y.2) : ((P : SSet.{u}) ⊗ Δ[1]).obj m)
  refine ⟨τ ≫ T, by rw [Category.assoc, hT, ← Category.assoc, hττ, Category.id_comp], ?_, ?_, ?_⟩
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => (hW 0 m y).trans (if_pos rfl)
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y =>
      (hW 1 m y).trans (if_neg (by decide))
  · rw [← Category.assoc, hτ', hT₁]

end Checks.CollarAlgebra
