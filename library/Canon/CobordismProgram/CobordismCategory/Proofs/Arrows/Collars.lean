import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Families
import Canon.CobordismProgram.CobordismCategory.Proofs.StringData
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SquashLifts

/-!
# Collars of strings of cobordisms

A string of composable morphisms of the cobordism category is a product near the times of its
objects, as a manifold with tangent planes.

## Main results

* `ComparisonTheorems.CobordismCategory.isProductNear_planeGraph`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open FurtherTheorems.TangentialFibration Manifold CategoryTheory ComparisonTheorems.StringFamilies
open TopCat hiding carrier
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N p : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y : Obj θ}

/-- In its collars a morphism of the cobordism category is a product, with its planes. -/
theorem Hom.exists_of_hasCollars (f : Hom x y) {ε t t' : ℝ} {w : ℕ →₀ ℝ} {b : B}
    (hε : x.time < y.time → HasCollars x.time y.time ε (Prod.fst '' Hom.graph f))
    (ht : t' ∈ Icc x.time y.time)
    (h : t < x.time + ε ∧ t' < x.time + ε ∨ y.time - ε < t ∧ y.time - ε < t')
    (hb : (atTime t w, b) ∈ Hom.graph f) : ∃ b', (atTime t' w, b') ∈ Hom.graph f ∧ θ b' = θ b := by
  have h₀ := Hom.time_mem f hb
  rw [show (atTime t w, b).1 0 = t from atTime_zero t w] at h₀
  cases f with
  | id =>
    obtain rfl : t' = t := by linarith [ht.1, ht.2, h₀.1, h₀.2]
    exact ⟨b, hb, rfl⟩
  | cobordism f =>
    replace hε := hε f.time_lt
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨b₀, hb₀⟩ := mem_image_fst_iff.1 (((hε w).1 t ⟨h₀.1, h₁⟩).1
        (mem_image_fst_iff.2 ⟨b, hb⟩))
      obtain ⟨b', hb'⟩ := mem_image_fst_iff.1 (((hε w).1 t' ⟨ht.1, h₂⟩).2
        (mem_image_fst_iff.2 ⟨b₀, hb₀⟩))
      exact ⟨b', hb', (f.plane_eq_source hε h₂ hb' hb₀).trans (f.plane_eq_source hε h₁ hb hb₀).symm⟩
    · obtain ⟨b₀, hb₀⟩ := mem_image_fst_iff.1 (((hε w).2 t ⟨h₁, h₀.2⟩).1
        (mem_image_fst_iff.2 ⟨b, hb⟩))
      obtain ⟨b', hb'⟩ := mem_image_fst_iff.1 (((hε w).2 t' ⟨h₂, ht.2⟩).2
        (mem_image_fst_iff.2 ⟨b₀, hb₀⟩))
      exact ⟨b', hb', (f.plane_eq_target hε h₂ hb' hb₀).trans (f.plane_eq_target hε h₁ hb hb₀).symm⟩

/-- **A string of cobordisms is a product near its cuts**, with its planes. -/
theorem isProductNear_planeGraph (σ : ComposableArrows (Obj θ) p) {ε : ℝ}
    (hε : ∀ {i j} (h : i ⟶ j), (σ.obj i).time < (σ.obj j).time →
      HasCollars (σ.obj i).time (σ.obj j).time ε (Prod.fst '' Hom.graph (σ.map h))) :
    IsProductNear ε ((stringData σ).1, planeGraph θ (stringData σ).2) := by
  rintro i ⟨v, y⟩ hz c h₁ h₂ h₃
  obtain ⟨b, hb, rfl⟩ := mem_planeGraph_iff.1 hz
  obtain ⟨w, hw⟩ := exists_atTime v
  set t := v 0
  change |t - (σ.obj i).time| < ε at h₁
  change |t + c - (σ.obj i).time| < ε at h₂
  change t + c ∈ Icc (σ.obj 0).time (σ.obj (Fin.last p)).time at h₃
  have ht : t ∈ Icc (σ.obj 0).time (σ.obj (Fin.last p)).time := Hom.time_mem _ hb
  have hi₀ := Hom.time_le (σ.map (homOfLE (Fin.zero_le i)))
  have hi₁ := Hom.time_le (σ.map (homOfLE (Fin.le_last i)))
  have key : ∀ {t t' : ℝ} {b}, t ∈ Icc (σ.obj 0).time (σ.obj (Fin.last p)).time →
      t' ∈ Icc (σ.obj 0).time (σ.obj (Fin.last p)).time → |t - (σ.obj i).time| < ε →
      |t' - (σ.obj i).time| < ε → (t ≤ (σ.obj i).time ∧ t' ≤ (σ.obj i).time ∨
        (σ.obj i).time ≤ t ∧ (σ.obj i).time ≤ t') → (atTime t w, b) ∈ (stringData σ).2 →
          ∃ b', (atTime t' w, b') ∈ (stringData σ).2 ∧ θ b' = θ b := by
    intro t t' b ht ht' h h' hs hb
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hg := graph_map_eq_restrict σ (homOfLE (Fin.zero_le i))
      obtain ⟨b', hb', e⟩ := Hom.exists_of_hasCollars (σ.map (homOfLE (Fin.zero_le i))) (b := b)
        (w := w) (t := t) (hε _) ⟨ht'.1, h₂⟩ (.inr ⟨by linarith [(abs_lt.1 h).1],
          by linarith [(abs_lt.1 h').1]⟩) (hg ▸ ⟨hb, by
            show atTime t w 0 ∈ Icc (σ.obj 0).time (σ.obj i).time
            rw [atTime_zero]
            exact ⟨ht.1, h₁⟩⟩)
      rw [hg] at hb'
      exact ⟨b', hb'.1, e⟩
    · have hg := graph_map_eq_restrict σ (homOfLE (Fin.le_last i))
      obtain ⟨b', hb', e⟩ := Hom.exists_of_hasCollars (σ.map (homOfLE (Fin.le_last i))) (b := b)
        (w := w) (t := t) (hε _) ⟨h₂, ht'.2⟩ (.inl ⟨by linarith [(abs_lt.1 h).2],
          by linarith [(abs_lt.1 h').2]⟩) (hg ▸ ⟨hb, by
            show atTime t w 0 ∈ Icc (σ.obj i).time (σ.obj (Fin.last p)).time
            rw [atTime_zero]
            exact ⟨h₁, ht.2⟩⟩)
      rw [hg] at hb'
      exact ⟨b', hb'.1, e⟩
  have hi : |(σ.obj i).time - (σ.obj i).time| < ε := by
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans_lt h₁
  obtain ⟨b₁, hb₁, e₁⟩ := key ht ⟨hi₀, hi₁⟩ h₁ hi
    ((le_total t (σ.obj i).time).imp (fun h ↦ ⟨h, le_rfl⟩) fun h ↦ ⟨h, le_rfl⟩) (hw.symm ▸ hb)
  obtain ⟨b₂, hb₂, e₂⟩ := key ⟨hi₀, hi₁⟩ h₃ hi h₂
    ((le_total (t + c) (σ.obj i).time).imp (fun h ↦ ⟨le_rfl, h⟩) fun h ↦ ⟨le_rfl, h⟩) hb₁
  refine mem_planeGraph_iff.2 ⟨b₂, ?_, congrArg _ (e₂.trans e₁)⟩
  rw [← hw, atTime_add_single]
  exact hb₂

end ComparisonTheorems.CobordismCategory
