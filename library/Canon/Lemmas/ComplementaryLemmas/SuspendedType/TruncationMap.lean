/-
The map from a space to its Postnikov truncation.
-/
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Truncation
import Canon.Lemmas.HomotopyGroup.SphereSelfMap

/-!
# The map from a space to its Postnikov truncation

The map from a simplicial set to its `(m + 1)`-coskeleton is bijective on the simplices up to
dimension `m + 1`. For a Kan complex this makes its realisation bijective on the homotopy groups up
to the degree `m`.

## Main results

* `ComplementaryLemmas.bijective_piMap_toTop`: maps of simplicial sets that are bijective on simplices of
  low dimension.
* `ComplementaryLemmas.bijective_piMap_postnikovTruncation`: the homotopy groups of the truncation.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite FurtherTheory DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas

variable {X Y : SSet.{u}}

/-- A sphere that bounds has trivial class. -/
theorem sphereClass_eq_one {v : X _⦋0⦌} {n : ℕ} (s : {s : X _⦋n + 1⦌ // SSet.IsSphere v s})
    (h : ∃ y : X _⦋n + 2⦌, X.δ (Fin.last (n + 2)) y = s ∧
      ∀ i, i ≠ Fin.last (n + 2) → X.δ i y = SSet.constSimplex v (n + 1)) :
    SSet.sphereClass s = 1 := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨y, rfl, hy⟩ := h
  have hk : ∀ k : Fin 3, k ≠ 2 →
      X.δ (Fin.natAdd n k : Fin (n + 3)) y = SSet.constSimplex v (n + 1) := fun k hk =>
    hy _ fun h => hk (by simpa [Fin.ext_iff] using h)
  have hone : ∀ (s : X _⦋n + 1⦌) (hs : SSet.IsSphere v s), s = SSet.constSimplex v (n + 1) →
      SSet.sphereClass ⟨s, hs⟩ = 1 := by
    rintro _ hs rfl
    exact SSet.sphereClass_constSimplex n
  have hc := SSet.isSphere_constSimplex v n
  have h := SSet.sphereClass_mul (y := y) (fun i hi => hy i (by simp [Fin.ext_iff]; omega))
    (Fin.forall_fin_succ.2 ⟨hk 0 (by decide) ▸ hc, Fin.forall_fin_succ.2
        ⟨hk 1 (by decide) ▸ hc, Fin.forall_fin_succ.2 ⟨hs, fun i => i.elim0⟩⟩⟩)
  rwa [hone _ _ (hk 0 (by decide)), hone _ _ (hk 1 (by decide)), one_mul] at h

/-- A map of Kan complexes that is bijective on simplices up to dimension `n + 2` is bijective on
the homotopy groups of degree `n + 1`. -/
theorem bijective_piMap_toTop [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y} {n : ℕ}
    (hf : ∀ k ≤ n + 2, Function.Bijective (f.app (op ⦋k⦌))) (v : X _⦋0⦌) :
    Function.Bijective (piMap (SSet.toTop.map f).hom (SSet.toTop_map_realizationPoint f v)
      (n + 1)) := by
  let φ := MonoidHom.mk' _
    (piMap_mul (SSet.toTop.map f).hom (SSet.toTop_map_realizationPoint f v) n)
  have hs : ∀ s : X _⦋n + 1⦌, SSet.IsSphere v s ↔
      SSet.IsSphere (f.app (op ⦋0⦌) v) (f.app (op ⦋n + 1⦌) s) := fun s =>
    forall_congr' fun i => by
      rw [← SSet.δ_naturality_apply, ← app_constSimplex, (hf n (by omega)).1.eq_iff]
  have hφ : ∀ s : {s : X _⦋n + 1⦌ // SSet.IsSphere v s},
      φ (SSet.sphereClass s) = SSet.sphereClass ⟨_, (hs s.1).1 s.2⟩ := fun s =>
    congrArg (Quotient.mk _) (GenLoop.ext _ _ fun c => SSet.toTop_map_simplexMap f s.1 _)
  refine ⟨(injective_iff_map_eq_one φ).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨s, rfl⟩ := SSet.exists_sphereClass_eq a
    rw [hφ] at ha
    obtain ⟨y, hy, hy'⟩ := SSet.exists_of_sphereClass_eq_one ha
    obtain ⟨y, rfl⟩ := (hf (n + 2) le_rfl).2 y
    refine sphereClass_eq_one s ⟨y, (hf (n + 1) (by omega)).1 ?_, fun i hi =>
      (hf (n + 1) (by omega)).1 ?_⟩
    · rw [SSet.δ_naturality_apply, hy]
    · rw [SSet.δ_naturality_apply, hy' i hi, app_constSimplex]
  · obtain ⟨⟨s, hs'⟩, rfl⟩ := SSet.exists_sphereClass_eq b
    obtain ⟨s, rfl⟩ := (hf (n + 1) (by omega)).2 s
    exact ⟨SSet.sphereClass ⟨s, (hs s).2 hs'⟩, hφ _⟩

/-- **The homotopy groups of the truncation up to the degree `m`** are those of the realisation of
the singular set: the map to the coskeleton is bijective on them. -/
theorem bijective_piMap_postnikovTruncation {m n : ℕ} (hn : n < m) (X : PointedTopCat.{u}) :
    Function.Bijective (piMap (SSet.toTop.map (coskUnit (m + 1) (TopCat.toSSet.obj X.right))).hom
      (SSet.toTop_map_realizationPoint _ (singularVertex X)) (n + 1)) := by
  have := kanComplex_cosk (N := m + 1) (X := TopCat.toSSet.obj X.right)
  exact bijective_piMap_toTop (fun k hk => bijective_coskUnit _ _ (by omega)) _

/-- The homotopy groups of the truncation up to the degree `m` are isomorphic to those of the
space. -/
theorem nonempty_pi_postnikovTruncation_mulEquiv {m n : ℕ} (hn : n < m) (X : PointedTopCat.{u}) :
    Nonempty (π_ (n + 1) ((postnikovTruncation m).obj X).right ((postnikovTruncation m).obj X).pt ≃*
      π_ (n + 1) X.right X.pt) :=
  ⟨(MulEquiv.ofBijective (MonoidHom.mk' _ (piMap_mul _ _ n))
      (bijective_piMap_postnikovTruncation hn X)).symm.trans
    (MulEquiv.ofBijective (MonoidHom.mk' _ (piMap_mul _ _ n))
      (CobordismProgram.Realization.bijective_piMap_counit X.pt n))⟩

end ComplementaryLemmas

end
