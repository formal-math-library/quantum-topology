import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Restriction along the inclusion of a homotopy retract

Let `i : M₀ ⟶ M` be a map of semifree modules with a retraction `r` such that `id - i ∘ r` is
the differential of a map of degree one. Then restriction along `i` is a Moore equivalence of
the groups of maps.

* `DerivedGeometry.DGModule.isMooreEquivalence_precompMap`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M M₀ N : SemifreeModule R.obj}

/-- The values of a composite with a constant simplex. -/
theorem levelValues_levelHom_comp {d : SimplexCategoryᵒᵖ} (φ : M₀.toDGModule ⟶ M.toDGModule)
    (a : LevelHom M N d) (x : M₀.toDGModule.carrier) :
    levelValues (levelHom φ d ≫ a) x = levelValues a (φ.toLinearMap x) :=
  congrArg a.toLinearMap (levelHom_toLevel φ x)

/-- The values of a simplex without faces have no faces. -/
theorem levelValues_mem_faceless {n : ℕ} (a : LevelHom M N (op ⦋n⦌))
    (ha : HasNoFaces (A := mapSpace M N) (n := n) a) (x : M.toDGModule.carrier) :
    levelValues a x ∈ facelessSubmodule N n := by
  cases n with
  | zero => exact trivial
  | succ n =>
    intro j
    refine (levelHomCycle_pullbackMap (SimplexCategory.δ j).op a x).symm.trans ?_
    rw [show pullbackMap (SimplexCategory.δ j).op a = 0 from ha j]
    rfl

/-- A simplex without faces that is null after restriction along the inclusion of a homotopy
retract is null. -/
theorem isMooreNull_of_homotopy {i : M₀.toDGModule ⟶ M.toDGModule}
    (r : M.toDGModule ⟶ M₀.toDGModule)
    {H : M.toDGModule.carrier →+ M.toDGModule.carrier}
    (hH : H ∈ gradedHom M.toDGModule M.toDGModule 1)
    (hd : ∀ x, homD M.toDGModule M.toDGModule 1 H x = x - i.toLinearMap (r.toLinearMap x))
    {n : ℕ} (a : LevelHom M N (op ⦋n⦌)) (ha : HasNoFaces (A := mapSpace M N) (n := n) a)
    (ha' : IsMooreNull (A := mapSpace M₀ N) (n := n) (levelHom i _ ≫ a)) :
    IsMooreNull (A := mapSpace M N) (n := n) a := by
  let a₀ : LevelHom M N (op ⦋n⦌) := levelHom r _ ≫ levelHom i _ ≫ a
  have h₀ : IsMooreNull (A := mapSpace M N) (n := n) a₀ := ha'.map (precompMap r N)
  have hF : (levelValues a).comp H ∈ gradedHom M.toDGModule (levelModule N (op ⦋n⦌)) 1 :=
    ⟨fun hx => by simpa using (levelValues_mem a).1 (hH.1 hx), fun he x => by
      show levelValues a (H _) = _
      rw [hH.2 he, map_zsmul, (levelValues_mem a).2 he, zero_mul, Int.negOnePow_zero,
        Units.val_one, one_smul]
      rfl⟩
  have hz : homD M.toDGModule (levelModule N (op ⦋n⦌)) 1 ((levelValues a).comp H) =
      (levelHomCycle (a - a₀)).1 := by
    refine AddMonoidHom.ext fun x => ?_
    have hda : ∀ y, (levelModule N (op ⦋n⦌)).d (levelValues a y) =
        levelValues a (M.toDGModule.d y) := fun y => by
      have h := DFunLike.congr_fun (homD_levelValues a) y
      rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact sub_eq_zero.1 h
    rw [homD_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hda, ← map_zsmul,
      ← map_sub, ← homD_apply, hd, map_sub]
    refine congrArg (levelValues a x - ·) ?_
    exact ((levelValues_levelHom_comp i a _).symm.trans
      (levelValues_levelHom_comp r (levelHom i _ ≫ a) x).symm)
  obtain ⟨y, hy₀, hy⟩ := exists_faceZero_eq_of_homD (a - a₀) hF
    (fun _ => levelValues_mem_faceless a ha _) hz
  have h₁ : IsMooreNull (A := mapSpace M N) (n := n) (a - a₀) := ⟨y, hy₀, hy⟩
  have e : (a - a₀) + a₀ = a := sub_add_cancel a a₀
  exact e ▸ h₁.add h₀

/-- Restriction along the inclusion of a homotopy retract is a Moore equivalence. -/
theorem isMooreEquivalence_precompMap (i : M₀.toDGModule ⟶ M.toDGModule)
    (r : M.toDGModule ⟶ M₀.toDGModule) (hir : i ≫ r = 𝟙 _)
    {H : M.toDGModule.carrier →+ M.toDGModule.carrier}
    (hH : H ∈ gradedHom M.toDGModule M.toDGModule 1)
    (hd : ∀ x, homD M.toDGModule M.toDGModule 1 H x =
      x - i.toLinearMap (r.toLinearMap x)) :
    IsMooreEquivalence (precompMap i N) where
  injective n a ha ha' := isMooreNull_of_homotopy r hH hd (show LevelHom M N (op ⦋n⦌) from a) ha ha'
  surjective n b hb := by
    let b' : LevelHom M₀ N (op ⦋n⦌) := b
    let a : mapSpace M N _⦋n⦌ := levelHom r _ ≫ b'
    refine ⟨a, hb.map (precompMap r N), ?_⟩
    have e : levelHom i _ ≫ levelHom r _ ≫ b' = b' := by
      rw [← Category.assoc, ← levelHom_comp, hir, levelHom_id, Category.id_comp]
    have e' : (precompMap i N).app _ a = b := e
    rw [e', sub_self]
    exact IsMooreNull.zero

end DerivedGeometry.DGModule
