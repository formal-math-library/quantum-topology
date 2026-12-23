/-
The forms of the braidings of the representations of the quantum group of a reductive group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicTensor
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.QuantumGroup.BraidingForm
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedUnique

/-!
# The forms of the braidings of `Rep_ħ^fd(G)`

Let `G` be a connected reductive group and `B` a symmetric form on its weights with the values
`α_i · α_j` of the symmetrised Cartan matrix on the simple roots.  If the centre of `G` has positive
dimension, there need not be a braiding of `Rep_ħ^fd(G)` with the values of `q ^ B`.  If there is
one, this braided category is that of the weight representations of the h-adic quantum group for
the form `B` and the weights and simple roots of `G`.

## Main results

* `Checks.QuantumGroupReps.exists_braiding_iff_isRootForm`: the braiding exists exactly if
  `B (α_i, x) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` for every weight `x`.
* `Checks.QuantumGroupReps.exists_braided_isEquivalence`: the equivalence of braided categories.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))}

/-- The morphism `c : X ⊗ Y ⟶ Y ⊗ X` sends `v ⊗ w` to `q ^ B (x, y) • w ⊗ v` for every highest
weight vector `v` of weight `x` and every vector `w` of weight `y`. -/
def IsBraidingOf (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))) {X Y : FormalLusztigRep G}
    (c : X ⊗ Y ⟶ Y ⊗ X) : Prop :=
  ∀ (x y : Λ) (v : X.obj.V) (w : Y.obj.V), v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
    (∀ (i : I) (n : ℕ), n ≠ 0 → X.obj.ρ (RestrictedUq.E _ _ _ i n) v = 0) →
      c.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) =
        (hadicPow (B (weightForm x) (weightForm y)) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)

/-- The values of a braiding of `Rep_ħ^fd(G)` on weight representations. -/
theorem IsBraidingOf.apply_tmul {B₀ : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))}
    [IsRootForm G B₀] {M N : HadicWeightRep (weightForm (Λ := Λ)).range B₀ (simpleRoot G)}
    {c : (toFormal G B₀).obj M ⊗ (toFormal G B₀).obj N ⟶
      (toFormal G B₀).obj N ⊗ (toFormal G B₀).obj M} (hc : IsBraidingOf B c)
    {f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M} (hf : f = c.hom.1)
    {l m : Module.Dual ℂ (Λ →+ ℂ)} {v : M.M} {w : N.M} (hv : v ∈ weightSpace M.H l)
    (hE : ∀ i, M.E i v = 0) (hw : w ∈ weightSpace N.H m) :
    f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  by_cases hl : weightSpace M.H l = ⊥
  · rw [hl, Submodule.mem_bot] at hv
    rw [hv, zero_tmul, tmul_zero, smul_zero, map_zero]
  by_cases hm : weightSpace N.H m = ⊥
  · rw [hm, Submodule.mem_bot] at hw
    rw [hw, zero_tmul, tmul_zero, smul_zero, map_zero]
  obtain ⟨x, rfl⟩ := M.mem_of_weightSpace_ne_bot l hl
  obtain ⟨y, rfl⟩ := N.mem_of_weightSpace_ne_bot m hm
  rw [hf]
  refine hc x y v w hv hw fun i n hn => ?_
  refine (isUnit_qFactorial (G := G) i n).smul_eq_zero.mp ?_
  refine (LinearMap.congr_fun (smul_action_E M i n) v).trans ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, hE]
  exact map_zero _

/-- A form with a braiding gives the simple roots the coroots of the group. -/
theorem isRootForm_of_isBraidingOf (hB : B.IsSymm)
    (hroot : ∀ i j, B (simpleRoot G i) (simpleRoot G j) = G.cartan.pairing i j)
    (h : ∀ X Y : FormalLusztigRep G, ∃ c : X ⊗ Y ⟶ Y ⊗ X, IsBraidingOf B c) : IsRootForm G B := by
  obtain ⟨B₀, hB₀⟩ := exists_isRootForm_of_isFiniteType (G := G)
  have hval : ∀ i j, B₀ (simpleRoot G i) (simpleRoot G j) = G.cartan.pairing i j := fun i j => by
    rw [hB₀.root_apply, G.rootPairing_root]
    rfl
  have ha : ∀ i j, 2 * B₀ (simpleRoot G i) (simpleRoot G j) =
      B₀ (simpleRoot G i) (simpleRoot G i) * G.cartan.cartan i j := fun i j => by
    rw [apply_simpleRoot_self, hval, CartanDatum.pairing]
    push_cast
    ring
  refine ⟨hB, fun i x => ?_⟩
  have key := apply_root_eq_of_braiding G.isFiniteType ha (fun i j => (hroot i j).trans
    (hval i j).symm) (fun M N => by
      obtain ⟨c₀, hc₀⟩ := h ((toFormal G B₀).obj M) ((toFormal G B₀).obj N)
      obtain ⟨c, hc⟩ := (toFormal G B₀).map_surjective
        ((tensorIso M N).inv ≫ c₀ ≫ (tensorIso N M).hom)
      exact ⟨c, fun l m v w hv hE hw =>
        hc₀.apply_tmul (congrArg (fun f => f.hom.1) hc) hv hE hw⟩)
    (AddMonoidHom.mem_range.2 ⟨x, rfl⟩) (fun i => ⟨G.coroot i x, by
      rw [hB₀.root_apply, apply_simpleRoot_self, ReductiveDatum.rootPairing]
      simp
      ring⟩) i
  rw [hB.eq, key, hB₀.isSymm.eq, hB₀.root_apply]

/-- **The braiding of a form exists exactly if its coroots are those of the group.** -/
theorem exists_braiding_iff_isRootForm (hB : B.IsSymm)
    (hroot : ∀ i j, B (simpleRoot G i) (simpleRoot G j) = G.cartan.pairing i j) :
    (∃ b : BraidedCategory (FormalLusztigRep G), ∀ X Y, IsBraidingOf B (b.braiding X Y).hom) ↔
      IsRootForm G B := by
  refine ⟨fun ⟨b, hb⟩ => isRootForm_of_isBraidingOf hB hroot fun X Y => ⟨_, hb X Y⟩, fun h => ?_⟩
  have hχ : Uq.IsBraidingForm G formalParameter
      fun x y => hadicPow (B (weightForm x) (weightForm y)) := {
    add_left x x' y := by rw [map_add, map_add, LinearMap.add_apply, hadicPow_add]
    add_right x y y' := by rw [map_add, map_add, hadicPow_add]
    root_left i y := by
      rw [h.root_apply, hadicPow_intCast]
      rfl
    root_right i x := by
      rw [hB.eq, h.root_apply, hadicPow_intCast]
      rfl }
  obtain ⟨b, hb, -⟩ :=
    FreeLusztigRep.existsUnique_braidedCategory two_ne_zero_formal formalParameter_pow_ne_one hχ
  exact ⟨b, fun X Y x y v w => hb X Y x y v w⟩

/-- **The weight representations for the source's data are the source's braided category.** Let `B`
be a symmetric form on the weights of `G` with values in `(1/d) ℤ`, given by its multiple
`form = d B`, and with the values `α_i · α_j` of the symmetrised Cartan matrix on the simple roots.
If the category `Rep_ħ^fd(G)` has the braiding of `q ^ B`, then the weight representations for the
weights, the simple roots and the form `B` are this braided category.  The functor keeps the module,
the weights and the operators `E i` and `F i`. -/
theorem exists_braided_isEquivalence {d : ℤ} (hd : d ≠ 0) {form : Λ →+ Λ →+ ℤ}
    (hsymm : ∀ x y, form x y = form y x)
    (hroot : ∀ i j, form (G.root i) (G.root j) = d * G.cartan.pairing i j)
    [BraidedCategory (FormalLusztigRep G)]
    (hb : ∀ (M N : FormalLusztigRep G) (x y : Λ) (v : M.obj.V) (w : N.obj.V),
      v ∈ M.obj.weight x → w ∈ N.obj.weight y →
        (∀ (i : I) (n : ℕ), n ≠ 0 → M.obj.ρ (RestrictedUq.E _ _ _ i n) v = 0) →
          (β_ M N).hom.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) =
            ((formalRoot d ^ form x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)),
      (∀ x y, (d : ℂ) * B (weightForm x) (weightForm y) = form x y) ∧
      ∃ (_ : IsCartanForm B (simpleRoot G))
        (_ : BraidedCategory (HadicWeightRep (@weightForm Λ _).range B (simpleRoot G)))
        (F : HadicWeightRep (@weightForm Λ _).range B (simpleRoot G) ⥤ FormalLusztigRep G)
        (_ : F.Braided), F.IsEquivalence ∧
          (∀ M N : HadicWeightRep (@weightForm Λ _).range B (simpleRoot G),
            IsRMatrixBraiding (β_ M N).hom) ∧
          ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (F.obj M).obj.V,
            (∀ x, (weightSpace M.H (weightForm x)).map e.toLinearMap = (F.obj M).obj.weight x) ∧
            (∀ i v, e (M.E i v) = (F.obj M).obj.ρ (RestrictedUq.E _ _ _ i 1) (e v)) ∧
            ∀ i v, e (M.F i v) = (F.obj M).obj.ρ (RestrictedUq.F _ _ _ i 1) (e v) := by
  obtain ⟨B, hB, hval⟩ := exists_isSymm_apply_weightForm hd form hsymm
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb' (M N : FormalLusztigRep G) : IsBraidingOf B (β_ M N).hom := fun x y v w hv hw hE => by
    have h1 : B (weightForm x) (weightForm y) = form x y * (d : ℂ)⁻¹ := by
      rw [← hval, mul_comm, inv_mul_cancel_left₀ hd']
    rw [hb M N x y v w hv hw hE, h1, hadicPow_int_mul]
    rfl
  have hr : ∀ i j, B (simpleRoot G i) (simpleRoot G j) = G.cartan.pairing i j := fun i j =>
    mul_left_cancel₀ hd' ((hval _ _).trans (by rw [hroot, Int.cast_mul]))
  have := isRootForm_of_isBraidingOf hB hr fun M N => ⟨_, hb' M N⟩
  obtain ⟨b, h, -⟩ := FurtherTheory.FockRosly.existsUnique_braidedCategory
    (weightForm (Λ := Λ)).range B (simpleRoot G)
  have key (M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)) :
      (β_ M N).hom.hom = (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom.hom.1 := by
    obtain ⟨c, hc⟩ := (toFormal G B).map_surjective ((tensorIso M N).inv ≫
      (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom ≫ (tensorIso N M).hom)
    have h1 : c.hom = (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom.hom.1 :=
      congrArg (fun f => f.hom.1) hc
    rw [← h1]
    refine congrArg Hom.hom (hom_ext_of_singular fun l m v w hv hE hw => ?_)
    rw [(h M N).1 l m v w hv hE hw, pairing, hB.eq m l, add_self_div_two]
    exact ((hb' _ _).apply_tmul h1 hv hE hw).symm
  exact ⟨B, hval, inferInstance, b, toFormal G B,
    { braided := fun M N => hom_ext_formal (key M N) }, inferInstance, h,
    fun M => ⟨LinearEquiv.refl _ _, fun x => Submodule.map_id _,
      fun i v => (LinearMap.congr_fun (action_E M i) v).symm,
      fun i v => (LinearMap.congr_fun (action_F M i) v).symm⟩⟩

end Checks.QuantumGroupReps

end
