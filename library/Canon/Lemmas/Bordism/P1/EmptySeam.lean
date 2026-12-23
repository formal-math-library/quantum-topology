/-
Gluings along a surface without points.
-/
import Canon.Bordism.P1.Category
import Canon.Lemmas.Bordism.P1.Exponents

/-!
# Gluings along a surface without points

A gluing of two bordisms along a surface without points is their disjoint union, and its weight is
zero.  So the exchange rule along such a surface holds for every additive invariant.

## Main results

* `BordismB.P1Cobordism.IsGluing.equiv_sum`: the gluing is the disjoint union.
* `BordismB.P1Cobordism.exchange_of_isEmpty`: the exchange rule.
-/

open CategoryTheory MonoidalCategory Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

variable {M N S : P1Surface}

/-- Two surfaces without points are diffeomorphic, with all structures. -/
def P1Surface.Diffeo.ofIsEmpty (M N : P1Surface) [IsEmpty M.manifold.carrier]
    [IsEmpty N.manifold.carrier] : M.Diffeo N :=
  ⟨{  toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- A morphism that factors through the unit is a tensor product, up to the unit isomorphisms. -/
theorem comp_eq_tensorHom {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C} (f : X ⟶ 𝟙_ C)
    (g : 𝟙_ C ⟶ Y) : f ≫ g = (ρ_ X).inv ≫ (f ⊗ₘ g) ≫ (λ_ Y).hom := by
  rw [MonoidalCategory.tensorHom_def]
  simp [unitors_equal]

namespace P1Cobordism

variable {A : P1Cobordism M S} {Y : P1Cobordism S N} {X : P1Cobordism M N}

/-- The weight of a gluing along a surface without points is zero. -/
theorem Glues.eq_zero_of_isEmpty [IsEmpty S.manifold.carrier] {L₀ L L₁} {n : ℤ}
    (h : A.Glues Y X L₀ L L₁ n) : n = 0 := by
  obtain ⟨j₁, j₂, -, -, β, -, hw⟩ := h
  have := subsingleton_cohomology_of_isEmpty S.manifold
  have h₀ : β.maslovIndexB (A.bordism.pushLagrangian L₀.1) L.1
      (Y.bordism.pullLagrangian L₁.1) = 0 :=
    (congrArg (fun K => β.maslovIndexB K L.1 (Y.bordism.pullLagrangian L₁.1))
      (Subsingleton.elim _ L.1)).trans <| β.maslovIndexB_self_left_of_isotropic _ fun x _ y _ => by
        rw [show x = 0 from Subsingleton.elim _ _, map_zero, LinearMap.zero_apply]
  exact hw.trans (congrArg (0 + 0 - ·) h₀)

/-- A gluing along a surface without points is the disjoint union of its two parts, with the unit
isomorphisms at the ends. -/
theorem IsGluing.equiv_sum [IsEmpty S.manifold.carrier] {j₁ j₂} (h : A.IsGluing Y X j₁ j₂)
    (e : S.Diffeo P1Surface.empty) :
    X.Equiv ((((A.relabelOut e.1 e.2).sum (Y.relabelIn e.symm.1 e.symm.2)).relabelOut _
      (P1Surface.preserves_emptySum N)).relabelIn _ (P1Surface.preserves_sumEmpty M).symm) := by
  let f : M ⟶ 𝟙_ P1Surface := P1CobordismClass.mk (A.relabelOut e.1 e.2)
  let g : 𝟙_ P1Surface ⟶ N := P1CobordismClass.mk (Y.relabelIn e.symm.1 e.symm.2)
  have hf : f = P1CobordismClass.mk A ≫ (P1CobordismClass.isoOfDiffeo e).hom :=
    (P1CobordismClass.mk_comp_ofDiffeo A e).symm
  have hg : g = (P1CobordismClass.isoOfDiffeo e).inv ≫ P1CobordismClass.mk Y :=
    (P1CobordismClass.ofDiffeo_comp_mk Y e.symm).symm
  have hX : P1CobordismClass.mk X = f ≫ g := by
    rw [hf, hg, Category.assoc, Iso.hom_inv_id_assoc]
    exact (P1CobordismClass.mk_comp_mk h).symm
  rw [comp_eq_tensorHom] at hX
  exact P1CobordismClass.mk_eq_mk_iff.1 <| hX.trans <|
    (congrArg ((ρ_ M).inv ≫ ·) (P1CobordismClass.mk_comp_ofDiffeo _ (.emptySum N))).trans
      (P1CobordismClass.ofDiffeo_comp_mk _ (P1Surface.Diffeo.sumEmpty M).symm)

/-- **The exchange rule along a surface without points** holds for every additive invariant of
closed three-manifolds with `p₁`-structure. -/
theorem exchange_of_isEmpty {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ}
    (hc : ∀ {M N : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
      {W W' : P1Cobordism M N}, W.Equiv W' → F W = F W')
    (hi : ∀ {M N P : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
      [IsEmpty P.manifold.carrier] (W : P1Cobordism M N)
      (f : P.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : P.Preserves M f),
      F (W.relabelIn f hf) = F W)
    (ho : ∀ {M N P : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
      [IsEmpty P.manifold.carrier] (W : P1Cobordism M N)
      (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.manifold.carrier) (hg : N.Preserves P g),
      F (W.relabelOut g hg) = F W)
    (hs : ∀ {M N M' N' : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
      [IsEmpty M'.manifold.carrier] [IsEmpty N'.manifold.carrier] (W : P1Cobordism M N)
      (W' : P1Cobordism M' N'), F (W.sum W') = F W + F W')
    [IsEmpty S.manifold.carrier] {M' N' : P1Surface} [IsEmpty M.manifold.carrier]
    [IsEmpty N.manifold.carrier] [IsEmpty M'.manifold.carrier] [IsEmpty N'.manifold.carrier]
    {A' : P1Cobordism M' S} {Y' : P1Cobordism S N'} {X₁₂ X₂₁ X₂₂} {L₀ L₀' L L₁ L₁'}
    {n₁₁ n₁₂ n₂₁ n₂₂ : ℤ} (h₁₁ : A.Glues Y X L₀ L L₁ n₁₁) (h₁₂ : A.Glues Y' X₁₂ L₀ L L₁' n₁₂)
    (h₂₁ : A'.Glues Y X₂₁ L₀' L L₁ n₂₁) (h₂₂ : A'.Glues Y' X₂₂ L₀' L L₁' n₂₂) :
    F X - n₁₁ + (F X₂₂ - n₂₂) = F X₁₂ - n₁₂ + (F X₂₁ - n₂₁) := by
  have key : ∀ {M N : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
      {A : P1Cobordism M S} {Y : P1Cobordism S N} {X : P1Cobordism M N} {L₀ L L₁} {n : ℤ},
      A.Glues Y X L₀ L L₁ n → F X - n = F A + F Y := by
    intro M N _ _ A Y X L₀ L L₁ n h
    obtain rfl := h.eq_zero_of_isEmpty
    obtain ⟨j₁, j₂, h, -⟩ := h
    rw [Int.cast_zero, sub_zero]
    exact (hc (h.equiv_sum (.ofIsEmpty S P1Surface.empty))).trans <| (hi _ _ _).trans <|
      (ho _ _ _).trans <| (hs _ _).trans <| congrArg₂ (· + ·) (ho _ _ _) (hi _ _ _)
  rw [key h₁₁, key h₁₂, key h₂₁, key h₂₂]
  ring

end P1Cobordism

end BordismB
