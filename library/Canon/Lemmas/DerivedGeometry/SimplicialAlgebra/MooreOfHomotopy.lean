import Canon.InfinityCat.Cofinal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# Additive homotopy equivalences are bijective on homotopy classes

A homotopy of simplicial sets between maps into a simplicial abelian group, corrected by its
values at zero and at the bottom, gives on a simplex without faces a prism whose alternating sum
bounds the difference of the two values.  So a map of simplicial abelian groups that is a homotopy
equivalence of the underlying simplicial sets is a Moore equivalence.

## Main results

* `DerivedGeometry.isMooreNull_of_homotopy`
* `DerivedGeometry.IsMooreEquivalence.of_isHomotopyEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The corrected value of a homotopy at a simplex and an interval simplex. -/
private def correctedValue
    (H : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) ⟶
      (B ⋙ forget AddCommGrpCat : SSet.{u}))
    {m : ℕ} (z : A _⦋m⦌) (t : (Δ[1] : SSet.{u}) _⦋m⦌) : B _⦋m⦌ :=
  let v (w : A _⦋m⦌) (s : (Δ[1] : SSet.{u}) _⦋m⦌) : B _⦋m⦌ :=
    H.app (op ⦋m⦌) ((w, s) : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋m⦌)
  (v z t - v 0 t) - (v z (stdSimplex.objMk₁ (Fin.last (m + 1))) -
    v 0 (stdSimplex.objMk₁ (Fin.last (m + 1))))

private theorem δ_correctedValue
    (H : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) ⟶
      (B ⋙ forget AddCommGrpCat : SSet.{u}))
    {m : ℕ} (z : A _⦋m + 1⦌) (t : (Δ[1] : SSet.{u}) _⦋m + 1⦌) (j : Fin (m + 2)) :
    B.δ j (correctedValue H z t) =
      correctedValue H (A.δ j z) ((Δ[1] : SSet.{u}).δ j t) := by
  have h : ∀ (w : A _⦋m + 1⦌) (s : (Δ[1] : SSet.{u}) _⦋m + 1⦌),
      B.δ j (show B _⦋m + 1⦌ from H.app (op ⦋m + 1⦌)
          ((w, s) : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋m + 1⦌)) =
        (show B _⦋m⦌ from H.app (op ⦋m⦌) ((A.δ j w, (Δ[1] : SSet.{u}).δ j s) :
          ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋m⦌)) := fun w s =>
    (NatTrans.naturality_apply H (SimplexCategory.δ j).op
      ((w, s) : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋m + 1⦌)).symm
  have hlast : (Δ[1] : SSet.{u}).δ j (stdSimplex.objMk₁ (Fin.last (m + 2))) =
      stdSimplex.objMk₁ (Fin.last (m + 1)) := by
    rw [stdSimplex.δ_objMk₁_of_lt _ _ (Fin.castSucc_lt_last _)]
    rfl
  simp only [correctedValue, map_sub, h, hlast, map_zero]

/-- **A homotopy bounds, on a simplex without faces, the difference of its ends**, each corrected
by its value at zero. -/
theorem isMooreNull_of_homotopy
    (H : ((A ⋙ forget AddCommGrpCat : SSet.{u}) ⊗ Δ[1] : SSet.{u}) ⟶
      (B ⋙ forget AddCommGrpCat : SSet.{u}))
    {n : ℕ} {z : A _⦋n⦌} (hz : HasNoFaces z) :
    IsMooreNull (((show B _⦋n⦌ from (ι₁ ≫ H).app _ z) -
        (show B _⦋n⦌ from (ι₁ ≫ H).app _ (0 : A _⦋n⦌))) -
      ((show B _⦋n⦌ from (ι₀ ≫ H).app _ z) -
        (show B _⦋n⦌ from (ι₀ ≫ H).app _ (0 : A _⦋n⦌)))) := by
  let g : Fin (n + 2) → B _⦋n⦌ := fun l => correctedValue H z (stdSimplex.objMk₁ l)
  have hlast : g (Fin.last (n + 1)) = 0 := sub_self _
  have hzero : ∀ t : (Δ[1] : SSet.{u}) _⦋n⦌, correctedValue H (0 : A _⦋n⦌) t = 0 := fun t => by
    simp [correctedValue]
  let y : B _⦋n + 1⦌ := ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    correctedValue H (A.σ i z) (stdSimplex.objMk₁ i.succ.castSucc)
  have hterm : ∀ (j : Fin (n + 2)) (i : Fin (n + 1)),
      B.δ j (correctedValue H (A.σ i z) (stdSimplex.objMk₁ i.succ.castSucc)) =
        (if j = i.castSucc then g j else 0) + if j = i.succ then g j else 0 := fun j i => by
    rw [δ_correctedValue]
    by_cases h₁ : j = i.castSucc
    · subst h₁
      rw [if_pos rfl, if_neg i.castSucc_lt_succ.ne, add_zero, δ_σ_castSucc,
        stdSimplex.δ_objMk₁_of_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 i.castSucc_lt_succ)]
      exact congrArg (fun l => correctedValue H z (stdSimplex.objMk₁ l)) (Fin.ext (by simp))
    by_cases h₂ : j = i.succ
    · subst h₂
      rw [if_neg h₁, if_pos rfl, zero_add, δ_σ_succ,
        stdSimplex.δ_objMk₁_of_le _ _ le_rfl]
      exact congrArg (fun l => correctedValue H z (stdSimplex.objMk₁ l)) (Fin.ext (by simp))
    rw [hz.δ_σ i j h₁ h₂, hzero, if_neg h₁, if_neg h₂, add_zero]
  have hy : ∀ j : Fin (n + 2), B.δ j y = ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      ((if j = i.castSucc then g j else 0) + if j = i.succ then g j else 0) := fun j => by
    simp only [y, map_sum, map_zsmul, hterm]
  have hg : g 0 = ((show B _⦋n⦌ from (ι₁ ≫ H).app _ z) -
        (show B _⦋n⦌ from (ι₁ ≫ H).app _ (0 : A _⦋n⦌))) -
      ((show B _⦋n⦌ from (ι₀ ≫ H).app _ z) -
        (show B _⦋n⦌ from (ι₀ ≫ H).app _ (0 : A _⦋n⦌))) := by
    have h₀ : ∀ w : A _⦋n⦌, (ι₀ ≫ H).app (op ⦋n⦌) w =
        H.app (op ⦋n⦌) (w, stdSimplex.objMk₁ (Fin.last (n + 1))) := fun w =>
      congrArg (fun s => H.app (op ⦋n⦌) (w, s)) (stdSimplex.ext _ _ fun l =>
        (stdSimplex.objMk₁_of_castSucc_lt.{u} _ _ (Fin.castSucc_lt_last l)).symm)
    have h₁ : ∀ w : A _⦋n⦌, (ι₁ ≫ H).app (op ⦋n⦌) w =
        H.app (op ⦋n⦌) (w, stdSimplex.objMk₁ 0) := fun w =>
      congrArg (fun s => H.app (op ⦋n⦌) (w, s)) (stdSimplex.ext _ _ fun l =>
        (stdSimplex.objMk₁_of_le_castSucc.{u} _ _ (Fin.zero_le _)).symm)
    rw [h₀, h₀, h₁, h₁]
    rfl
  refine ⟨y, ?_, fun j hj => ?_⟩
  · rw [hy, ← hg, Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · simp
    · rw [if_neg fun h => hi (Fin.castSucc_eq_zero_iff.1 h.symm),
        if_neg (Fin.succ_ne_zero i).symm, add_zero, zsmul_zero]
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [hy]
    simp only [Fin.succ_inj, zsmul_add, smul_ite, zsmul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hl : l = Fin.last n
    · subst hl
      rw [Fin.succ_last, hlast, zsmul_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ => if_neg i.castSucc_lt_last.ne'
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, by rcases n with _ | n; exact absurd (Subsingleton.elim (α := Fin 1) _ _) hl; rfl⟩
      obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.2 hl
      rw [← Fin.castSucc_succ, Finset.sum_eq_single p.succ (fun i _ hi => if_neg fun h =>
          hi (Fin.castSucc_injective _ h).symm) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
        Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg, mul_one, neg_zsmul, neg_add_cancel]

/-- **A map of simplicial abelian groups that is a homotopy equivalence of the underlying
simplicial sets is a Moore equivalence.** -/
theorem IsMooreEquivalence.of_isHomotopyEquivalence {f : A ⟶ B}
    (hf : InfinityCat.IsHomotopyEquivalence
      (Functor.whiskerRight f (forget AddCommGrpCat) :
        (A ⋙ forget AddCommGrpCat : SSet.{u}) ⟶ (B ⋙ forget AddCommGrpCat : SSet.{u}))) :
    IsMooreEquivalence f := by
  obtain ⟨g, ⟨K⟩, ⟨H⟩⟩ := hf
  let g' (m : ℕ) (b : B _⦋m⦌) : A _⦋m⦌ := g.app (op ⦋m⦌) b
  have hg : ∀ (m : ℕ) (j : Fin (m + 2)) (b : B _⦋m + 1⦌), A.δ j (g' (m + 1) b) = g' m (B.δ j b) :=
    fun m j b => (NatTrans.naturality_apply g (SimplexCategory.δ j).op b).symm
  have hg₀ : ∀ {m : ℕ} (b : B _⦋m + 1⦌) (j : Fin (m + 2)),
      A.δ j (g' (m + 1) b - g' (m + 1) 0) = g' m (B.δ j b) - g' m 0 := fun b j => by
    rw [map_sub, hg, hg, map_zero]
  have hfaces : ∀ {m : ℕ} {b : B _⦋m⦌}, HasNoFaces b → HasNoFaces (g' m b - g' m 0)
    | 0, _, _ => trivial
    | _ + 1, _, hb => fun l => by rw [hg₀, hb l, sub_self]
  refine ⟨fun n a ha ⟨y, hy₀, hy⟩ => ?_, fun n b hb => ⟨g' n b - g' n 0, hfaces hb, ?_⟩⟩
  · have h := isMooreNull_of_homotopy K.h ha
    rw [K.h₀, K.h₁] at h
    have h' : IsMooreNull (g' n (f.app _ a) - g' n 0) :=
      ⟨g' (n + 1) y - g' (n + 1) 0, by rw [hg₀, hy₀], fun j hj => by rw [hg₀, hy j hj, sub_self]⟩
    have e : a = ((a - (0 : A _⦋n⦌)) - (g' n (f.app _ a) - g' n (f.app _ (0 : A _⦋n⦌)))) +
        (g' n (f.app _ a) - g' n 0) := by
      rw [map_zero]
      simp
    rw [e]
    exact h.add h'
  · have h := isMooreNull_of_homotopy H.h hb
    rw [H.h₀, H.h₁] at h
    refine (congrArg IsMooreNull ?_).mp h
    change (b - (0 : B _⦋n⦌)) - (f.app _ (g' n b) - f.app _ (g' n 0)) = _
    rw [sub_zero, map_sub]

end DerivedGeometry
