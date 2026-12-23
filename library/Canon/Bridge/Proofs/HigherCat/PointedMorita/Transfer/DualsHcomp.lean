import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Horizontal composites of cells off a simplex

In a pinned bisimplicial space a cell between a triangle of a simplex and an arbitrary point of
the level `2` gives, after invertible cells on its short sides, a horizontal composite that is
its long side up to an invertible cell. The morphism of a point of the space of arrows in the
component of a degenerate one is invertible.

## Main results

* `HigherCat.Bridge.IsPinned.exists_hcomp_eq_comp_face`
* `HigherCat.Bridge.IsPinned.exists_hcomp_eq_face_comp`
* `HigherCat.Bridge.IsPinned.isIso_edgeHom_of_π₀_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)

include hW in
/-- The morphism of a point in the component of a degenerate one is invertible. -/
theorem isIso_edgeHom_of_π₀_eq {a : ℕ} {p q : HoPoint (hW.segal a)}
    (e : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) (hp : edgeSource (W _⦋a⦌) e = p.point)
    (hq : edgeTarget (W _⦋a⦌) e = q.point) (z : ((W _⦋a⦌) _⦋0⦌) _⦋0⦌)
    (h : SSet.π₀.mk e = SSet.π₀.mk (((W _⦋a⦌).σ 0).app (op ⦋0⦌) z)) :
    IsIso (HoPoint.edgeHom e hp hq) := by
  rw [HoPoint.isIso_iff, HoPoint.arrow_edgeHom, HoArrow.isIso_ofEdge_iff,
    isInvertible_congr_of_π₀_mk_eq (hW.segal a).1 h]
  exact isInvertible_degenerate _ z

/-- The image of the morphism of a point is the morphism of the image. -/
theorem face_edgeHom {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (e : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌)
    (hp : edgeSource (W _⦋a⦌) e = x) (hq : edgeTarget (W _⦋a⦌) e = y)
    {e' : ((W _⦋c⦌) _⦋1⦌) _⦋0⦌} (he : ((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) e = e')
    (hp' : edgeSource (W _⦋c⦌) e' = x') (hq' : edgeTarget (W _⦋c⦌) e' = y') :
    hW.face θ hx hy (HoPoint.edgeHom e hp hq : hW.Cell x y) =
      (HoPoint.edgeHom e' hp' hq' : hW.Cell x' y') := by
  subst he
  refine HoPoint.arrow_injective ?_
  rw [arrow_face, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom]
  exact HoArrow.map_ofEdge _ _

/-- A cell between triangles with invertible short sides is invertible. -/
theorem isIso_of_isIso_sides {s t : levelPoint W 2} {x y x' y' : levelPoint W 1}
    (hx : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 3)) s = y)
    (hx' : levelMap (SimplexCategory.δ (2 : Fin 3)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y') (w : hW.Cell s t)
    (h₂ : IsIso (hW.face _ hx hx' w)) (h₀ : IsIso (hW.face _ hy hy' w)) : IsIso w := by
  obtain ⟨v, ⟨v₂, v₀⟩, -⟩ := hW.existsUnique_two hx' hy' hx hy (inv (hW.face _ hx hx' w))
    (inv (hW.face _ hy hy' w))
  refine ⟨v, (hW.existsUnique_two hx hy hx hy (𝟙 _) (𝟙 _)).unique ⟨?_, ?_⟩
      ⟨hW.face_id _ _, hW.face_id _ _⟩,
    (hW.existsUnique_two hx' hy' hx' hy' (𝟙 _) (𝟙 _)).unique ⟨?_, ?_⟩
      ⟨hW.face_id _ _, hW.face_id _ _⟩⟩
  · rw [hW.face_comp _ hx hx', v₂, IsIso.hom_inv_id]
  · rw [hW.face_comp _ hy hy', v₀, IsIso.hom_inv_id]
  · rw [hW.face_comp _ hx' hx, v₂, IsIso.inv_hom_id]
  · rw [hW.face_comp _ hy' hy, v₀, IsIso.inv_hom_id]

variable {N : ℕ} {ω : levelPoint W N} {i j k i' j' k' : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
  (hij' : i' ≤ j') (hjk' : j' ≤ k') {P : levelPoint W 2} {x y z : levelPoint W 1}
  (hP₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) P = x)
  (hP₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) P = y)
  (hP₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) P = z)

/-- A cell into a triangle of a simplex, after invertible cells on its short sides, has as
horizontal composite of those sides its long side after an invertible cell. -/
theorem exists_hcomp_eq_comp_face (w : hW.Cell P (triangleOf W ω i' j' k'))
    (a : hW.Cell (edgeOf W ω i j) x) (b : hW.Cell (edgeOf W ω j k) y) [IsIso a] [IsIso b] :
    ∃ γ : hW.Cell (edgeOf W ω i k) z, IsIso γ ∧
      hW.hcomp hij hjk hij' hjk' (a ≫ hW.face _ hP₂ (levelMap_δ_two ω i' j' k') w)
          (b ≫ hW.face _ hP₀ (levelMap_δ_zero ω hij' hjk') w) =
        γ ≫ hW.face _ hP₁ (levelMap_δ_one ω hij' hjk') w := by
  obtain ⟨q, ⟨q₂, q₀⟩, -⟩ := hW.existsUnique_two (levelMap_δ_two ω i j k)
    (levelMap_δ_zero ω hij hjk) hP₂ hP₀ a b
  have : IsIso q := hW.isIso_of_isIso_sides _ _ _ _ q (by rw [q₂]; infer_instance)
    (by rw [q₀]; infer_instance)
  refine ⟨hW.face _ (levelMap_δ_one ω hij hjk) hP₁ q, hW.isIso_face _ _ _ q, ?_⟩
  rw [← hW.face_comp, ← q₂, ← q₀, ← hW.face_comp, ← hW.face_comp]
  exact hW.hcomp_eq_face _ rfl rfl

/-- A cell out of a triangle of a simplex, before invertible cells on its short sides, has as
horizontal composite of those sides its long side before an invertible cell. -/
theorem exists_hcomp_eq_face_comp (w : hW.Cell (triangleOf W ω i j k) P)
    (a : hW.Cell x (edgeOf W ω i' j')) (b : hW.Cell y (edgeOf W ω j' k')) [IsIso a] [IsIso b] :
    ∃ γ : hW.Cell z (edgeOf W ω i' k'), IsIso γ ∧
      hW.hcomp hij hjk hij' hjk' (hW.face _ (levelMap_δ_two ω i j k) hP₂ w ≫ a)
          (hW.face _ (levelMap_δ_zero ω hij hjk) hP₀ w ≫ b) =
        hW.face _ (levelMap_δ_one ω hij hjk) hP₁ w ≫ γ := by
  obtain ⟨q, ⟨q₂, q₀⟩, -⟩ := hW.existsUnique_two hP₂ hP₀ (levelMap_δ_two ω i' j' k')
    (levelMap_δ_zero ω hij' hjk') a b
  have : IsIso q := hW.isIso_of_isIso_sides _ _ _ _ q (by rw [q₂]; infer_instance)
    (by rw [q₀]; infer_instance)
  refine ⟨hW.face _ hP₁ (levelMap_δ_one ω hij' hjk') q, hW.isIso_face _ _ _ q, ?_⟩
  rw [← hW.face_comp, ← q₂, ← q₀, ← hW.face_comp, ← hW.face_comp]
  exact hW.hcomp_eq_face _ rfl rfl

end HigherCat.Bridge.IsPinned
