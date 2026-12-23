import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Coherent transformations into unions of path components

When the values at vertices of all coherent transformations lie in given unions of path
components of the target, these transformations are those into the union.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isIso_postcomp`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

variable {D : Type} [SmallCategory D] {F G' G : D ⥤ SSet.{u}} {β : G' ⟶ G}

/-- A coherent family takes its values in a union of components as soon as its values at
vertices do. -/
theorem mem_range_of_values (hβ : ∀ d, IsComponentInclusion (β.app d))
    (h : ∀ (Z : (coherentNat F G) _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈ Set.range ((β.app d).app (op ⦋0⦌)))
    {q : SimplexCategory} (φ : (coherentNat F G).obj (op q)) (n : ℕ) (σ : ComposableArrows D n)
    (z : (F.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj q) _⦋0⦌) :
    (φ.1 n σ).app (op ⦋0⦌) z ∈ Set.range ((β.app σ.right).app (op ⦋0⦌)) := by
  obtain ⟨a, t, s⟩ := z
  let t' : ⦋0⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv t
  let s' : ⦋0⦌ ⟶ q := SSet.stdSimplex.objEquiv s
  let c : (F.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj q) _⦋1⦌ :=
    ⟨(F.obj σ.left).map (SimplexCategory.σ 0).op a,
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 (t'.toOrderHom 0) (Fin.zero_le _)),
      SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLe (n := q.len) 0 (s'.toOrderHom 0) (Fin.zero_le _))⟩
  have face : ∀ r : Fin 2, (G.obj σ.right).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op
      ((φ.1 n σ).app (op ⦋1⦌) c) = (φ.1 n σ).app (op ⦋0⦌)
        ⟨a, SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ (![0, t'.toOrderHom 0] r)),
          SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.const ⦋0⦌ q (![0, s'.toOrderHom 0] r))⟩ := fun r => by
    rw [← NatTrans.naturality_apply]
    refine congrArg ((φ.1 n σ).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show (F.obj σ.left).map _ ((F.obj σ.left).map _ a) = a
      rw [← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ SimplexCategory.σ 0 = 𝟙 _ from
          Subsingleton.elim _ _, op_id, Functor.map_id_apply]
    · show (Δ[n]).map _ (SSet.stdSimplex.objEquiv.symm _) = _
      rw [SSet.stdSimplex.map_objEquiv_symm]
      exact congrArg SSet.stdSimplex.objEquiv.symm ((SimplexCategory.const_comp _ _ _).trans
        (congrArg (SimplexCategory.const ⦋0⦌ ⦋n⦌) (by fin_cases r <;> rfl)))
    · show (SSet.stdSimplex.obj q).map _ (SSet.stdSimplex.objEquiv.symm _) = _
      rw [SSet.stdSimplex.map_objEquiv_symm]
      exact congrArg SSet.stdSimplex.objEquiv.symm ((SimplexCategory.const_comp _ _ _).trans
        (congrArg (SimplexCategory.const ⦋0⦌ q) (by fin_cases r <;> rfl)))
  have base : (G.obj σ.right).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      ((φ.1 n σ).app (op ⦋1⦌) c) ∈ Set.range ((β.app σ.right).app (op ⦋0⦌)) := by
    rw [face 0]
    let θ : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
    let τ : ComposableArrows D 0 := (nerve D).map θ.op σ
    let a' := (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋0⦌) a
    have key : ∀ (τ : ComposableArrows D 0) (x : F.obj τ.left _⦋0⦌),
        (φ.1 0 τ).app (op ⦋0⦌) ⟨x, SSet.stdSimplex.objEquiv.symm (𝟙 _),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ q 0)⟩ ∈
          Set.range ((β.app τ.right).app (op ⦋0⦌)) := by
      intro τ x
      obtain ⟨d, rfl⟩ : ∃ d, τ = ComposableArrows.mk₀ d :=
        ⟨τ.left, ComposableArrows.ext₀ rfl⟩
      obtain ⟨y, hy⟩ := h ((coherentNat F G).map (SimplexCategory.const ⦋0⦌ q 0).op φ) d x
      refine ⟨y, hy.trans ?_⟩
      refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌)) ?_
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · refine (congrArg (fun u => (F.obj d).map u x) (show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op =
          𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _)))).trans ?_
        simp only [CategoryTheory.Functor.map_id]
        rfl
      · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      · exact congrArg SSet.stdSimplex.objEquiv.symm
          (Category.id_comp (SimplexCategory.const ⦋0⦌ q 0))
    obtain ⟨y, hy⟩ := key τ a'
    let g := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last 0))))
    refine ⟨(G'.map g).app (op ⦋0⦌) y, ?_⟩
    refine (congrArg (fun k => k.app (op ⦋0⦌) y) (β.naturality g)).trans ?_
    refine (congrArg ((G.map g).app (op ⦋0⦌)) hy).trans ?_
    refine (congrArg (fun k => k.app (op ⦋0⦌)
      (⟨a, SSet.stdSimplex.objEquiv.symm (𝟙 _),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ q 0)⟩ :
          (F.obj σ.left ⊗ Δ[0] ⊗ SSet.stdSimplex.obj q) _⦋0⦌)) (φ.2 0 n θ σ)).trans ?_
    refine congrArg ((φ.1 n σ).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext ?_ rfl))
    exact congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp θ)
  obtain ⟨y, hy⟩ := (hβ σ.right).mem_range _ _ base
  refine ⟨(G'.obj σ.right).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op y, ?_⟩
  rw [NatTrans.naturality_apply, hy, face 1]
  refine congrArg ((φ.1 n σ).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext ?_ ?_))
  · refine SSet.stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact (SimplexCategory.eq_const_of_zero t').symm
  · refine SSet.stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact (SimplexCategory.eq_const_of_zero s').symm

/-- If the values at vertices of all coherent transformations lie in the image of a levelwise
component inclusion, postcomposition with it is an isomorphism. -/
theorem isIso_postcomp (hβ : ∀ d, IsComponentInclusion (β.app d))
    (h : ∀ (Z : (coherentNat F G) _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈ Set.range ((β.app d).app (op ⦋0⦌))) :
    IsIso (coherentNat.postcomp F β) := by
  have : ∀ Δ, IsIso ((coherentNat.postcomp F β).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ e => Subtype.ext (funext fun n => funext fun σ => ?_), fun φ => ?_⟩
    · have := (hβ σ.right).mono
      exact (cancel_mono (β.app σ.right)).1 (congrFun (congrFun (congrArg Subtype.val e) n) σ)
    · obtain ⟨q⟩ := Δ
      have hlift := fun n σ => (hβ σ.right).exists_lift (φ.1 n σ)
        (mem_range_of_values hβ h φ n σ)
      choose k hk using hlift
      refine ⟨⟨k, fun l n θ σ => ?_⟩, Subtype.ext (funext fun n => funext fun σ => hk n σ)⟩
      have := (hβ σ.right).mono
      let τ : ComposableArrows D l := (nerve D).map θ.op σ
      let g : τ.right ⟶ σ.right :=
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l))))
      let f := F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷
        (Δ[l] ⊗ SSet.stdSimplex.obj q)
      have e : (k l τ ≫ G'.map g) ≫ β.app σ.right = φ.1 l τ ≫ G.map g := by
        rw [Category.assoc, β.naturality, reassoc_of% hk l τ]
      apply (cancel_mono (β.app σ.right)).1
      show (f ≫ (k l τ ≫ G'.map g)) ≫ β.app σ.right =
        (F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ SSet.stdSimplex.obj q) ≫ k n σ) ≫ β.app σ.right
      exact (Category.assoc f (k l τ ≫ G'.map g) (β.app σ.right)).trans
        ((congrArg (f ≫ ·) e).trans ((φ.2 l n θ σ).trans
          ((congrArg (F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ SSet.stdSimplex.obj q) ≫ ·)
            (hk n σ)).symm.trans (Category.assoc _ (k n σ) (β.app σ.right)).symm)))
  exact NatIso.isIso_of_isIso_app _

end CobordismLow.DimensionTwo.DualPart
