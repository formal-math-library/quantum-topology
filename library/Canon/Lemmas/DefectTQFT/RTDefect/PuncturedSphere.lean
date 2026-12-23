/-
The surface with punctures of a decorated sphere.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# The surface of a decorated sphere

The surface `R(S, τ)` of a decorated sphere `S` with points `τ` on its walls is the sphere itself,
with its orientation, and its punctures are the points of the lines and the chosen points.

See more: Carqueville, Müller, Romaidis, Runkel, Schweigert, Szegedy, *Reshetikhin–Turaev TQFTs
close under generalised orbifolds*, Section 3.

## Main result

* `DefectTQFT.RTDefect.SphereDrawing.exists_realise`
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open CategoryTheory TensorCat
open scoped Manifold

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- **The surface `R(S, τ)`.**  The surface of a decorated sphere is triangulated by the sphere,
with the orientation of the sphere.  Its marked points are the points of the lines and the points
chosen on the walls, with their signs and with the objects of their lines and walls; the tangent
vector at such a point is the velocity of the edge to the next vertex. -/
theorem SphereDrawing.exists_realise (d : SphereDrawing P E) :
    ∃ (T : TriangulationB d.surface.surface.carrier) (v : Fin T.numVertices → ℕ)
      (h : IsRealisation d.sphere T v d.surface.surface.orientation 2)
      (e : (Σ b, Fin (d.marks b).length) ≃ d.surface.marks), ∀ q,
      (e q).1.colour = (d.strand q.1 q.2).obj ∧ (e q).1.positive = q.1 ∧
        ∀ c : ℝ → d.sphere.Space, (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (c t).1 = Pi.single (d.marks q.1)[q.2] (1 - t) + Pi.single (d.tangent q.1 q.2) t) →
            FieldTheoryResults.RTDefect.realise h (c 0) = (e q).1.pt ∧
              HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (FieldTheoryResults.RTDefect.realise h ∘ c) (Set.Icc 0 1) 0
                (ContinuousLinearMap.toSpanSingleton ℝ (e q).1.vec) := by
  obtain ⟨T, v, h, e, he⟩ := d.isPunctured.exists_equiv
    (Supplements.injective_getElem d.nodup_marks) fun ⟨b, i⟩ => by
      obtain ⟨-, star, hl, -, hs, -⟩ := (d.isPuncture b i).isAround
      exact ⟨fun h => ((hs _).1 (hl.subset List.mem_cons_self)).1 h.symm,
        ((hs _).1 (hl.subset List.mem_cons_self)).2⟩
  refine ⟨T, v, h, e, fun q => ?_⟩
  obtain ⟨h₁, h₂, a, b, ha, hb, f, hf, hab, hd⟩ := he q
  refine ⟨h₁, h₂, fun c hc => ?_⟩
  have key (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : FieldTheoryResults.RTDefect.realise h (c t) = f t := by
    obtain ⟨y, hy, hm⟩ := hab t ht
    refine (FieldTheoryResults.RTDefect.realise_eq h (c t) y fun i => ?_).trans hm
    rw [hy, hc t ht]
    simp only [← show v a = (d.marks q.1)[q.2] from ha, ← show v b = d.tangent q.1 q.2 from hb,
      Pi.add_apply, Pi.single_apply, h.2.1.eq_iff]
  have h0 := (key 0 (by simp)).trans hf
  exact ⟨h0, hd.congr_mono key (key 0 (by simp)) subset_rfl⟩

end DefectTQFT.RTDefect

end
