/-
The left fibration of cones under a vertex.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianCones
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# The projection of the cones under a vertex is a left fibration

For a vertex `z` of a quasicategory `X` the simplices of dimension one more with first vertex `z`
form a simplicial set over `X`, by forgetting that vertex.  A horn of index other than the last one
in it, with a filler of its projection, is an inner horn of one dimension more, so the projection
is an inner fibration, all of its edges are coCartesian and they lift from every source.

## Main results

* `InfinityCat.exists_lift_conesFrom`: the horns are filled.
* `InfinityCat.isCoCartesianFibration_conesTail`, `InfinityCat.isCoCartesianEdge_conesTail`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The projection of the cones under a vertex: the face opposite to the cone point. -/
abbrev conesTail (z : X _⦋0⦌) : (conesFrom z : SSet.{u}) ⟶ X :=
  (conesFrom z).ι ≫ decalageTail X

/-- In a quasicategory a horn of index other than the last one in the cones under a vertex, with a
filler of its projection, has a filler. -/
theorem exists_lift_conesFrom [Quasicategory X] (z : X _⦋0⦌) (n : ℕ) (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1))
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ (conesFrom z : SSet.{u})) (b : Δ[n + 1] ⟶ X)
    (w : f ≫ conesTail z = Λ[n + 1, i].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ (conesFrom z : SSet.{u}), Λ[n + 1, i].ι ≫ l = f ∧ l ≫ conesTail z = b := by
  let g : ∀ (j : Fin (n + 2)) (_ : j ≠ i), X _⦋n + 1⦌ := fun j hj =>
    (SSet.yonedaEquiv (horn.ι i j hj ≫ f)).1
  have hg₀ : ∀ j hj, X.δ 0 (g j hj) = X.δ j (SSet.yonedaEquiv b) := fun j hj => by
    refine Eq.trans (b := (conesTail z).app _ (SSet.yonedaEquiv (horn.ι i j hj ≫ f))) rfl ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, w, horn.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
  -- the faces of the inner horn
  let F : ∀ j : Fin (n + 3), j ≠ i.succ → (Δ[n + 1] ⟶ X) := fun j hj =>
    if h : j = 0 then b
    else SSet.yonedaEquiv.symm (g (j.pred h) fun e => hj (by rw [← e, Fin.succ_pred]))
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt hjk
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk₀
    have hk' : k ≠ i := fun e => hk (congrArg Fin.succ e)
    simp only [F, dif_neg hk₀, Fin.pred_succ, Equiv.apply_symm_apply]
    by_cases hj₀ : j = 0
    · subst hj₀
      rw [dif_pos rfl]
      exact (hg₀ k hk').symm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj₀
    have hj' : j ≠ i := fun e => hj (congrArg Fin.succ e)
    simp only [dif_neg hj₀, Equiv.apply_symm_apply]
    have hjk' : j < k := Fin.succ_lt_succ_iff.1 hjk
    obtain _ | n := n
    · exfalso
      have h₀ : (j : ℕ) ≠ i := fun e => hj' (Fin.ext e)
      have h₁ : (k : ℕ) ≠ i := fun e => hk' (Fin.ext e)
      have : (j : ℕ) < k := hjk'
      omega
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk')
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk')
    have key : stdSimplex.δ k ≫ horn.ι.{u} i j.castSucc hj' =
        stdSimplex.δ j ≫ horn.ι i k.succ hk' := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
      exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hjk')).symm
    have hd : ∀ (a : Fin (n + 2)) (c : Fin (n + 3)) (hc : c ≠ i),
        X.δ a.succ (g c hc) = (SSet.yonedaEquiv (stdSimplex.δ a ≫ horn.ι i c hc ≫ f)).1 :=
      fun a c hc => ((congrArg Subtype.val (stdSimplex.yonedaEquiv_δ_comp _ a)).trans
        (decalage_δ a _)).symm
    refine (hd k j.castSucc hj').trans (Eq.trans ?_ (hd j k.succ hk').symm)
    rw [← Category.assoc, key, Category.assoc]
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (i := i.succ) (Fin.succ_pos i)
    ((Fin.succ_lt_succ_iff.2 hi).trans_eq (Fin.succ_last _)) hF.desc
  let s := SSet.yonedaEquiv σ
  have hs : ∀ j hj, X.δ j s = SSet.yonedaEquiv (F j hj) := fun j hj => by
    rw [← hF.ι_desc j hj, hσ, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  have hs' : ∀ j hj, X.δ j.succ s = g j hj := fun j hj => by
    rw [hs j.succ fun e => hj (Fin.succ_injective _ e)]
    simp only [F, dif_neg (Fin.succ_ne_zero j), Fin.pred_succ, Equiv.apply_symm_apply]
  let y : (decalage X) _⦋n + 1⦌ := s
  have hy : y ∈ (conesFrom z).obj _ := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine Eq.trans ?_ (SSet.yonedaEquiv (horn.ι i j hj ≫ f)).2
    show X.map (apexHom (n + 1)).op s = X.map (apexHom n).op (g j hj)
    rw [← hs' j hj]
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ _)
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n + 2⦌ => X.map φ.op s) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => (Fin.succ_succAbove_zero j).symm)))
  refine ⟨SSet.yonedaEquiv.symm ⟨y, hy⟩, ?_, ?_⟩
  · refine horn.hom_ext' fun j hj => ?_
    rw [horn.ι_ι_assoc]
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    exact (decalage_δ j y).trans (hs' j hj)
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg (fun w => (conesTail z).app _ w) (Equiv.apply_symm_apply _ _)).trans ?_
    refine (hs 0 (Fin.succ_ne_zero i).symm).trans ?_
    simp only [F, dif_pos]

variable [Quasicategory X] (z : X _⦋0⦌)

/-- The projection of the cones under a vertex of a quasicategory is an inner fibration. -/
instance innerFibration_conesTail : InnerFibration (conesTail z) :=
  ⟨fun _ _ _ ⟨i, _, hn⟩ => ⟨fun {f b} sq => by
    obtain ⟨l, h₁, h₂⟩ := exists_lift_conesFrom z _ i hn f b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩⟩

/-- Every edge of the cones under a vertex of a quasicategory is coCartesian over the
quasicategory. -/
theorem isCoCartesianEdge_conesTail (e : (conesFrom z : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (conesTail z) e := fun n σ₀ τ h _ =>
  exists_lift_conesFrom z (n + 1) 0 (Fin.last_pos) σ₀ τ h

/-- The projection of the cones under a vertex of a quasicategory is a coCartesian fibration. -/
theorem isCoCartesianFibration_conesTail : IsCoCartesianFibration (conesTail z) := by
  refine ⟨inferInstance, fun x g hg => ?_⟩
  let f : (Λ[1, 0] : SSet.{u}) ⟶ (conesFrom z : SSet.{u}) := SSet.const x
  obtain ⟨l, h₁, h₂⟩ := exists_lift_conesFrom z 0 0 (Fin.last_pos) f (SSet.yonedaEquiv.symm g) (by
    refine horn.hom_ext' fun j hj => ?_
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc]
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ hg.symm
    exact congrArg (fun y => (conesTail z).app _ y) (const_app_zero x _))
  refine ⟨SSet.yonedaEquiv l, ?_, ?_, isCoCartesianEdge_conesTail z _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc, h₁]
    refine (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans ?_
    exact const_app_zero (X := Δ[0]) x (stdSimplex.objEquiv.symm (𝟙 _))
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]

end InfinityCat
