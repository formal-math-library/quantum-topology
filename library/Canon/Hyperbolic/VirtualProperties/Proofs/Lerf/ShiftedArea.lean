/-
Area bounds for the shifted subgroups of a fibred group.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.SurfaceFreeSubgroup
import Canon.Lemmas.LowDimensionalTopology.Lerf.BoundaryBound

/-!
# Polyhedral area bounds for shifted subgroups

In a group of isometries of hyperbolic 3-space with a map whose kernel is a surface group, the
shifted subgroups of infinite index in the kernel are free on linearly many generators and, when
quasiconvex, have segments near their orbits.  So a bound on the area of polyhedra near hulls of
orbits of finite sets under free groups bounds the area for shifted subgroups linearly.

## Main results

* `LowDimensionalTopology.exists_area_shifted`
-/

open Set Metric Metric.FourPoint MeasureTheory Hyperbolic Hyperbolic.UpperHalfSpace
open scoped NNReal ENNReal

noncomputable section

namespace LowDimensionalTopology

variable {G Q : Type*} [Group G] [Group Q] {φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Points between two points of the orbit of a quasiconvex subgroup are near the orbit. -/
theorem exists_between_near_orbit {o : UpperHalfSpace} {D₀ : ℝ}
    (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) {S : Set G} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) {A : Subgroup G} (hA : A.IsQuasiconvex S) :
    ∃ R : ℝ, ∀ a ∈ A, ∀ b ∈ A, ∀ x, dist (φ a o) x + dist x (φ b o) = dist (φ a o) (φ b o) →
      ∃ c ∈ A, dist x (φ c o) ≤ R := by
  have hseg : ∀ p q : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = p ∧ f (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ u ∈ Icc 0 (dist p q), dist (f s) (f u) = |s - u| := fun p q =>
    let ⟨f, h0, h1, h⟩ := exists_segment p q
    ⟨f, h0, h1, fun s _ u _ => h s u⟩
  obtain ⟨R, hR⟩ := exists_segment_near_orbit (o := o) dist_add_dist_le_max (by norm_num) hseg
    hD₀ hfin hS hgen hA
  refine ⟨6 + R, fun a ha b hb x hx => ?_⟩
  obtain ⟨f, h0, h1, hf⟩ := hseg (φ a o) (φ b o)
  obtain ⟨u, hu, hux⟩ := exists_dist_le_product dist_add_dist_le_max x (φ a o) (φ b o) h0 h1 hf
  obtain ⟨c, hc, hcd⟩ := hR a ha b hb f h0 h1 hf u hu
  refine ⟨c, hc, ?_⟩
  have hp : product x (φ a o) (φ b o) = 0 := by
    simp only [product]
    linarith [dist_comm x (φ a o)]
  linarith [dist_triangle x (f u) (φ c o)]

/-- **Linear area bounds for the shifted subgroups.**  If free groups with segments near their
orbits have invariant convex sets near the hulls of orbits of finite sets with frontier area
linear in the rank and the number of points, the shifted subgroups have ones with frontier area
linear in the index. -/
theorem exists_area_shifted
    {D₀ : ℝ} (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g basePoint) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist basePoint (φ g basePoint) ≤ r}.Finite) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (χ : G →* Q) {g : ℕ}
    (e : χ.ker ≃* PresentedGroup {Canon.SurfaceWord.orientableWord g}) {t : G} {B : Finset G}
    (hB : (B : Set G) ⊆ χ.ker)
    (hqc : ∀ n, (shifted (B : Set G) t n).IsQuasiconvex (S : Set G))
    (hrel : ∀ n, (shifted (B : Set G) t n).relIndex χ.ker = 0) {C : ℝ≥0}
    (hfree : ∀ (k : ℕ) (ρ : FreeGroup (Fin k) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (R : ℝ)
        (V : Finset UpperHalfSpace),
      (∀ r : ℝ, {u | dist basePoint (ρ u basePoint) ≤ r}.Finite) →
      (∀ u v x, dist (ρ u basePoint) x + dist x (ρ v basePoint) =
        dist (ρ u basePoint) (ρ v basePoint) → ∃ w, dist x (ρ w basePoint) ≤ R) →
      basePoint ∈ V →
      ∃ P F : Set UpperHalfSpace, IsClosed P ∧
        (∀ p ∈ P, ∀ q ∈ P, ∀ u, dist p u + dist u q = dist p q → u ∈ P) ∧
        (∀ u, ρ u '' P = P) ∧ (∀ v ∈ V, v ∈ P) ∧
        (∀ x ∈ P, ∃ y, dist x y ≤ 1 / 6 ∧ klein y ∈ closure (convexHull ℝ (klein ''
          {p | ∃ u, ∃ v ∈ V, ρ u v = p}))) ∧
        (∀ p ∈ frontier P, ∃ u, ρ u p ∈ F) ∧ μH[2] F ≤ C * (k + V.card + 1 : ℕ)) :
    ∃ Λ : ℝ≥0, ∀ n, ∃ P F : Set UpperHalfSpace, IsClosed P ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ u, dist p u + dist u q = dist p q → u ∈ P) ∧
      (∀ g ∈ shifted (B : Set G) t n, φ g '' P = P) ∧
      (∀ g ∈ shifted (B : Set G) t n, ∀ i ≤ n, φ (g * t ^ i) basePoint ∈ P) ∧
      (∀ x ∈ P, ∃ y, dist x y ≤ 1 / 6 ∧ klein y ∈ closure (convexHull ℝ (klein ''
        ((fun g => φ g basePoint) ''
          {g | ∃ b ∈ shifted (B : Set G) t n, ∃ i ≤ n, g = b * t ^ i})))) ∧
      (∀ p ∈ frontier P, ∃ g ∈ shifted (B : Set G) t n, φ g p ∈ F) ∧
      μH[2] F ≤ Λ * (n + 1 : ℕ) := by
  classical
  refine ⟨C * (B.card + 2 : ℕ), fun n => ?_⟩
  set A := shifted (B : Set G) t n with hA
  have hle : A ≤ χ.ker :=
    (shifted_le (H := ⊤) χ (fun b hb => ⟨Subgroup.mem_top b, hB hb⟩) (Subgroup.mem_top t) n).trans
      inf_le_right
  obtain ⟨F₀, hF₀, hF₀A⟩ := exists_closure_eq_shifted B t n
  have hmem : ∀ x ∈ F₀, x ∈ A := fun x hx => by
    rw [hA, ← hF₀A]; exact Subgroup.subset_closure hx
  have hv : Subgroup.closure
      (range fun i => (⟨(F₀.equivFin.symm i : G), hle (hmem _ (F₀.equivFin.symm i).2)⟩ : χ.ker)) =
      A.subgroupOf χ.ker := by
    apply Subgroup.map_injective χ.ker.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hle, hA, ← hF₀A]
    congr 1
    ext x
    simp only [mem_image, mem_range, exists_exists_eq_and, Subgroup.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (F₀.equivFin.symm i).2,
      fun hx => ⟨F₀.equivFin ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨k, hk, ⟨ψ⟩⟩ := exists_mulEquiv_freeGroup_of_not_finiteIndex e
    (B := A.subgroupOf χ.ker) (fun hfi => hfi.index_ne_zero (hrel n)) _ hv
  set ι : FreeGroup (Fin k) →* G :=
    χ.ker.subtype.comp ((A.subgroupOf χ.ker).subtype.comp ψ.symm.toMonoidHom) with hι
  have hιA : ∀ u, ι u ∈ A := fun u => (ψ.symm u).2
  have hιsurj : ∀ b ∈ A, ∃ u, ι u = b := fun b hb =>
    ⟨ψ ⟨⟨b, hle hb⟩, hb⟩, by simp [hι]⟩
  have hιinj : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp ψ.symm.injective)
  obtain ⟨R, hR⟩ := exists_between_near_orbit hD₀ hfin S.finite_toSet hgen (hqc n)
  set V := (Finset.range (n + 1)).image fun i => φ (t ^ i) basePoint with hV
  obtain ⟨P, F, hc, hconv, hinv, hVP, hhull, hfr, hμ⟩ := hfree k (φ.comp ι) R V
    (fun r => (hfin r).preimage hιinj.injOn) (fun u v x hx => by
      obtain ⟨c, hc, hcd⟩ := hR _ (hιA u) _ (hιA v) x hx
      obtain ⟨w, rfl⟩ := hιsurj c hc
      exact ⟨w, hcd⟩)
    (Finset.mem_image.2 ⟨0, by simp, by simp⟩)
  refine ⟨P, F, hc, hconv, fun b hb => ?_, fun b hb i hi => ?_, fun x hx => ?_,
    fun p hp => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hιsurj b hb
    exact hinv u
  · obtain ⟨u, rfl⟩ := hιsurj b hb
    rw [map_mul, IsometryEquiv.mul_apply]
    exact (hinv u).subset (mem_image_of_mem _
      (hVP _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)))
  · obtain ⟨y, hxy, hy⟩ := hhull x hx
    refine ⟨y, hxy, closure_mono (convexHull_mono (image_mono ?_)) hy⟩
    rintro _ ⟨u, v, hv', rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv'
    refine ⟨ι u * t ^ i, ⟨_, hιA u, i, by rw [Finset.mem_range] at hi; omega, rfl⟩, ?_⟩
    simp [map_mul, IsometryEquiv.mul_apply]
  · obtain ⟨u, hu⟩ := hfr p hp
    exact ⟨ι u, hιA u, hu⟩
  · refine hμ.trans ?_
    have hV' : V.card ≤ n + 1 := Finset.card_image_le.trans (by simp)
    have hnat : k + V.card + 1 ≤ (B.card + 2) * (n + 1) := by nlinarith [hk.trans hF₀]
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    rw [ENNReal.coe_natCast, ← Nat.cast_mul]
    exact_mod_cast hnat

end LowDimensionalTopology
