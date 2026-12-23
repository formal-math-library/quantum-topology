/-
Two standard positions of the punctures of a decorated sphere are homotopic.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ChartHomotopy
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.MovesThrough
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PunctureVectors

/-!
# Homotopies between standard positions

Two isomorphisms that bring the surface of a decorated sphere in the standard position are
homotopic.  The homotopy keeps the punctures, and the tangent vectors there do not turn round.

## Main results

* `DefectTQFT.RTDefect.IsStandardPosition.exists_homotopy`.
-/

open ComplementaryLemmas.RTDefect BordismB CategoryTheory DGGPR FurtherTheory.RTDefect TensorCat
open scoped OnePoint Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier} {F F' : SurfaceIso d.surface (punctureSphere d)}

variable (τ F) in
/-- The decorated sphere in the plane with infinity, in the position `F`. -/
def positionChart : C(d.sphere.Space, OnePoint ℂ) :=
  ⟨fun x => (rowChart (size d.marks)).symm (F.toDiffeomorph (τ x)),
    (rowChart _).symm.continuous.comp (F.toDiffeomorph.continuous.comp τ.continuous)⟩

/-- The homotopies that turn the tangent vectors at the punctures to the front. -/
def TurnsVectors {f g : C(d.sphere.Space, OnePoint ℂ)} (K : f.Homotopy g) : Prop :=
  ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
    ∀ᶠ x in 𝓝 x₀, d.sphere.support x.1 = {(d.marks q.1)[q.2], d.tangent q.1 q.2} →
      MovesThrough (size d.marks) (if q.1 then place q + 1 else place q) K x

/-- The chart of a standard position is homotopic to it. -/
theorem IsStandardPosition.exists_chart (hF : IsStandardPosition h τ F) (hN : 0 < size d.marks) :
    ∃ c, IsEquatorChart h c ∧
      ∃ K : (c : C(d.sphere.Space, OnePoint ℂ)).Homotopy (positionChart τ F),
        KeepsPlaces (size d.marks) K ∧ TurnsVectors K := by
  obtain ⟨c, H, hc, hbij, h0, h1, hq⟩ := hF hN
  let K : (c : C(d.sphere.Space, OnePoint ℂ)).Homotopy (positionChart τ F) :=
    ⟨H, h0, fun x => ((rowChart _).symm_apply_eq.2 (h1 x).symm).symm⟩
  have hK : ∀ s x (q : Puncture d.marks), K (s, x) = (((place q : ℕ) : ℂ) : OnePoint ℂ) ↔
      d.sphere.support x.1 = {(d.marks q.1)[q.2]} := fun s x q => by
    obtain ⟨x₀, hx₀⟩ := exists_support_eq_mark d q
    refine ⟨fun h => ?_, fun h => (hq q x h).1 s⟩
    exact (hbij s).injective (h.trans ((hq q x₀ hx₀).1 s).symm) ▸ hx₀
  refine ⟨c, hc, K, fun s x j => ?_, fun q x₀ hx₀ => ((hq q x₀ hx₀).2).mono fun x hx hxq => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_place j
    rw [hK, ← hK 0, K.apply_zero]
  · have hne (s) (j : Fin (size d.marks)) : K (s, x) ≠ ((j : ℂ) : OnePoint ℂ) := by
      obtain ⟨q', rfl⟩ := surjective_place j
      rw [Ne, hK, hxq]
      intro h
      have h₁ := Finset.mem_singleton.1 (h ▸ Finset.mem_insert_self _ _)
      have h₂ := Finset.mem_singleton.1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact (pair_mem_faces_tangent q).1 (h₁.trans h₂.symm)
    let γ : Path (⟨K (0, x), hne 0⟩ : Unmarked (size d.marks)) ⟨K (1, x), hne 1⟩ :=
      { toFun := fun s => ⟨K (s, x), hne s⟩
        continuous_toFun := by fun_prop
        source' := rfl
        target' := rfl }
    exact ⟨_, _, γ, fun _ => rfl, hx hxq _ _ γ fun _ => rfl⟩

/-- **Two standard positions are homotopic.**  The homotopy keeps the places of the punctures, and
the tangent vectors there do not turn round. -/
theorem IsStandardPosition.exists_homotopy (hN : 2 ≤ size d.marks) (hF : IsStandardPosition h τ F)
    (hF' : IsStandardPosition h τ F') :
    ∃ K : (positionChart τ F).Homotopy (positionChart τ F'),
      KeepsPlaces (size d.marks) K ∧ TurnsVectors K := by
  obtain ⟨c, hc, K, hK, hKv⟩ := hF.exists_chart (by omega)
  obtain ⟨c', hc', K', hK', hKv'⟩ := hF'.exists_chart (by omega)
  obtain ⟨A, hA, hA'⟩ := (hc.keepsMarks hc' (by omega)).exists_homotopy hN
  let B : (c : C(d.sphere.Space, OnePoint ℂ)).Homotopy c' :=
    (A.compContinuousMap (c : C(d.sphere.Space, OnePoint ℂ))).cast rfl
      (ContinuousMap.ext fun x => congrArg c' (c.symm_apply_apply x))
  have hB : KeepsPlaces (size d.marks) B := fun s x j => hA s (c x) j
  refine ⟨(K.symm.trans B).trans K', (hK.symm.trans hB).trans hK', fun q x₀ hx₀ => ?_⟩
  filter_upwards [hKv q x₀ hx₀, hKv' q x₀ hx₀] with x hx hx' hxq
  refine ((hx hxq).symm.trans (movesThrough_of_slit fun s =>
    hA' _ s (c x) (hx hxq).mem_slit ?_)).trans (hx' hxq)
  exact (congrArg (· ∈ slit _) (congrArg c' (c.symm_apply_apply x))).mpr (hx' hxq).mem_slit

end DefectTQFT.RTDefect

end
