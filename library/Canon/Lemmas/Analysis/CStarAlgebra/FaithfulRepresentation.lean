/-
Gelfand and Naimark: a C*-algebra acts isometrically on a Hilbert space.
-/
import Canon.Analysis.CStarAlgebra.CStarSeminorm
import Canon.Lemmas.Analysis.CStarAlgebra.NormingRepresentation
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# The operator norms of representations

The sum of the representations that norm the single elements of a C*-algebra is an isometric
representation on a Hilbert space.  So the C*-seminorms of a `*`-algebra are the operator norms of
its representations.

## Main results

* `CStarAlgebra.exists_norm_representation_eq`: the theorem of Gelfand and Naimark.
* `CStarSeminorm.exists_iff_exists_representation`: C*-seminorms are operator norms.
-/

noncomputable section

open scoped InnerProductSpace

universe u

/-- **Gelfand and Naimark:** every C*-algebra has an isometric representation on a Hilbert space. -/
theorem CStarAlgebra.exists_norm_representation_eq (A : Type u) [CStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), ∀ a, ‖π a‖ = ‖a‖ := by
  classical
  obtain h | h := subsingleton_or_nontrivial A
  · let H := EuclideanSpace ℂ PEmpty.{u + 1}
    have hH : Subsingleton (H →L[ℂ] H) := ⟨fun f g => ContinuousLinearMap.ext fun x =>
      Subsingleton.elim _ _⟩
    exact ⟨H, inferInstance, inferInstance, inferInstance,
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _
        map_star' := fun _ => Subsingleton.elim _ _ }, fun a => by
      rw [Subsingleton.elim a 0, norm_zero]
      exact norm_zero⟩
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  choose H i₁ i₂ i₃ π hπ using exists_representation_norm_eq (A := A)
  have hle (a b : A) : ‖π b a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le (π b) a
  let T (a : A) : lp H 2 →L[ℂ] lp H 2 := lp.mapCLM 2 (fun b => π b a) (norm_nonneg a) (hle a)
  have hT (a x b) : T a x b = π b a (x b) := rfl
  refine ⟨lp H 2, inferInstance, inferInstance, inferInstance,
    { toFun := T
      map_one' := by ext; simp [hT]
      map_mul' := fun a a' => by ext; simp [hT]
      map_zero' := by ext; simp [hT]
      map_add' := fun a a' => by ext; simp [hT]
      commutes' := fun c => by
        ext x b
        rw [hT, AlgHomClass.commutes]
        rfl
      map_star' := fun a => ?_ }, fun a =>
        le_antisymm (lp.norm_mapCLM_le 2 _ (norm_nonneg a) (hle a)) ?_⟩
  · refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun b => ?_
    rw [hT, hT, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  · refine (hπ a).ge.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
    have h := (T a).le_opNorm (lp.single 2 a v)
    rw [lp.norm_single (by norm_num)] at h
    refine le_trans ?_ h
    have h' := lp.norm_apply_le_norm (by norm_num) (T a (lp.single 2 a v)) a
    rwa [hT, lp.single_apply_self] at h'

/-- **The C*-seminorms of a `*`-algebra are the operator norms of its representations** on Hilbert
spaces. -/
theorem CStarSeminorm.exists_iff_exists_representation {S : Type u} [Ring S] [Algebra ℂ S]
    [StarRing S] [StarModule ℂ S] (f : S → ℝ) :
    (∃ p : CStarSeminorm S, ∀ x, p x = f x) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : S →⋆ₐ[ℂ] (H →L[ℂ] H)), ∀ x, ‖π x‖ = f x := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun ⟨_, _, _, _, π, hπ⟩ => ⟨.ofHom π, hπ⟩⟩
  obtain ⟨H, i₁, i₂, i₃, π, hπ⟩ := CStarAlgebra.exists_norm_representation_eq p.Completion
  exact ⟨H, i₁, i₂, i₃, π.comp p.toCompletion, fun x =>
    (hπ _).trans ((p.norm_toCompletion x).trans (hp x))⟩

end
