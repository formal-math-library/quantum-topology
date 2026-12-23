/-
Endomorphisms of sheaves with a generator on every open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies

/-!
# Endomorphisms of sheaves with a generator on every open

Let a sheaf have on every open a generator killed exactly by a system of ideals, as a line bundle
on a closed subscheme has.  An endomorphism multiplies each generator by a function of weight zero,
and these functions agree modulo the ideals.  So if such families are constants modulo the ideals,
the endomorphisms are numbers.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_eq_smul_id_of_generators`
* `AlgebraicGeometry.GradedRingDiagram.isIso_of_forall_eq_smul_id`
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- **If compatible families are numbers modulo the ideals, the endomorphisms of a sheaf with
generators killed by these ideals are numbers.** -/
theorem exists_eq_smul_id_of_generators (M : X.Modules) (I : ∀ U, Ideal (X.ring U))
    (hgen : ∀ U, ∃ (m : ℤ) (x : M.obj.obj (⟨U, m⟩ : X.Site)), ∀ A : X.Site, U ≤ A.pos →
      Function.Surjective (fun f : (⟨U, m⟩ : X.Site) ⟶ A => M.obj.map f x) ∧
        ∀ f : (⟨U, m⟩ : X.Site) ⟶ A, M.obj.map f x = 0 ↔ f.1 ∈ I A.pos)
    (H : ∀ x : ∀ U, X.ring U, (∀ U, x U ∈ X.piece U 0) →
      (∀ U V (h : U ≤ V), X.res h (x U) - x V ∈ I V) → ∃ c : ℂ, ∀ U, x U - c • 1 ∈ I U)
    (φ : M ⟶ M) : ∃ c : ℂ, φ = c • 𝟙 M := by
  choose m x hx using hgen
  choose f hf using fun U => (hx U (⟨U, m U⟩ : X.Site) le_rfl).1 (φ.hom.app _ (x U))
  have hdiff : ∀ (U : P) (A : X.Site), U ≤ A.pos → ∀ g g' : (⟨U, m U⟩ : X.Site) ⟶ A,
      M.obj.map g (x U) = M.obj.map g' (x U) → g.1 - g'.1 ∈ I A.pos := by
    intro U A hA g g' h
    have h0 : ((-1 : ℂ) • g' + g).1 ∈ I A.pos := ((hx U A hA).2 _).1 <| by
      rw [M.property (-1 : ℂ) g' g]
      show (-1 : ℂ) • M.obj.map g' (x U) + M.obj.map g (x U) = 0
      rw [h, neg_one_smul, neg_add_cancel]
    change (-1 : ℂ) • g'.1 + g.1 ∈ I A.pos at h0
    rwa [neg_one_smul, neg_add_eq_sub] at h0
  obtain ⟨c, hc⟩ := H (fun U => (f U).1) (fun U => by simpa using (f U).2.1) fun U V h => by
    obtain ⟨g, hg⟩ := (hx U (⟨V, m V⟩ : X.Site) h).1 (x V)
    let ρ : (⟨U, m U⟩ : X.Site) ⟶ ⟨V, m U⟩ :=
      Site.homMk h (a := 1) (by rw [show (⟨V, m U⟩ : X.Site).wt - m U = 0 from sub_self _]
                                exact one_mem_piece V)
    obtain ⟨k, hk⟩ := (hx V (⟨V, m U⟩ : X.Site) le_rfl).1 (M.obj.map ρ (x U))
    dsimp only at hg hk
    have h1 : g.1 * k.1 - 1 ∈ I V := by
      have := hdiff U _ h (g ≫ k) ρ (by rw [← map_comp_elem, hg, hk])
      rwa [Site.comp_coe_eq g k le_rfl, X.res_self] at this
    have h2 : g.1 * (X.res h (f U).1 - (f V).1) ∈ I V := by
      have := hdiff U _ h (f U ≫ g) (g ≫ f V) (by
        rw [← map_comp_elem, ← map_comp_elem, hg]
        exact ((congrArg (M.obj.map g) (hf U)).trans (app_map φ g (x U)).symm).trans
          ((congrArg (φ.hom.app _) hg).trans (hf V).symm))
      rw [Site.comp_coe_eq (f U) g h, Site.comp_coe_eq g (f V) le_rfl, X.res_self] at this
      rwa [mul_sub, mul_comm g.1]
    rw [show X.res h (f U).1 - (f V).1 =
      k.1 * (g.1 * (X.res h (f U).1 - (f V).1)) -
        (g.1 * k.1 - 1) * (X.res h (f U).1 - (f V).1) by ring]
    exact sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_right _ _ h1)
  refine ⟨c, ?_⟩
  ext A y
  obtain ⟨g, rfl⟩ := (hx A.pos A le_rfl).1 y
  show φ.hom.app A (M.obj.map g (x A.pos)) = c • M.obj.map g (x A.pos)
  rw [app_map, ← hf, map_comp_elem]
  have h0 := ((hx A.pos A le_rfl).2 ((-c) • g + f A.pos ≫ g)).2 ?_
  · rw [M.property (-c) g (f A.pos ≫ g)] at h0
    change (-c) • M.obj.map g (x A.pos) + M.obj.map (f A.pos ≫ g) (x A.pos) = 0 at h0
    rwa [neg_smul, neg_add_eq_zero, eq_comm] at h0
  · show (-c) • g.1 + (f A.pos ≫ g).1 ∈ I A.pos
    rw [Site.comp_coe_eq (f A.pos) g le_rfl, X.res_self, show (-c) • g.1 + (f A.pos).1 * g.1 =
      ((f A.pos).1 - c • 1) * g.1 by rw [sub_mul, smul_one_mul, neg_smul, neg_add_eq_sub]]
    exact Ideal.mul_mem_right _ _ (hc A.pos)

/-- If every endomorphism is a number, the nonzero ones are invertible. -/
theorem isIso_of_forall_eq_smul_id {M : X.Modules} (hM : ∀ φ : M ⟶ M, ∃ c : ℂ, φ = c • 𝟙 M)
    (φ : M ⟶ M) (hφ : φ ≠ 0) : IsIso φ := by
  obtain ⟨c, rfl⟩ := hM φ
  rcases eq_or_ne c 0 with rfl | h0
  · exact absurd (zero_smul ℂ _) hφ
  · exact ⟨c⁻¹ • 𝟙 M, by simp [smul_smul, h0], by simp [smul_smul, h0]⟩

end AlgebraicGeometry.GradedRingDiagram

end
