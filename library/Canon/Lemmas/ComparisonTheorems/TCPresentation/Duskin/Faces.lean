/-
Maps from horns and boundaries in terms of their faces.
-/
import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Faces of horns and boundaries

* `ComparisonTheorems.TCPresentation.hornFace`, `boundaryFace`: the faces of maps from horns and from
  boundaries.
* `ComparisonTheorems.TCPresentation.exists_boundary_of_horn`: a map from the last horn and the missing
  face glue to a map from the boundary.
-/

open CategoryTheory Simplicial SSet Opposite InfinityCat

universe u

namespace ComparisonTheorems.TCPresentation

variable {X : SSet.{u}} {m : ℕ}

/-- A face of a map from a horn. -/
def hornFace {q : Fin (m + 2)} (σ : (Λ[m + 1, q] : SSet.{u}) ⟶ X) (j : Fin (m + 2)) (hj : j ≠ q) :
    X _⦋m⦌ :=
  SSet.yonedaEquiv (horn.ι q j hj ≫ σ)

/-- A face of a map from a boundary. -/
def boundaryFace (ω : (∂Δ[m + 1] : SSet.{u}) ⟶ X) (j : Fin (m + 2)) : X _⦋m⦌ :=
  SSet.yonedaEquiv (boundary.ι j ≫ ω)

/-- The faces of a simplex that extends a map from a horn. -/
theorem δ_eq_hornFace {q : Fin (m + 2)} {σ : (Λ[m + 1, q] : SSet.{u}) ⟶ X} {s : Δ[m + 1] ⟶ X}
    (h : (Λ[m + 1, q]).ι ≫ s = σ) (j : Fin (m + 2)) (hj : j ≠ q) :
    X.δ j (SSet.yonedaEquiv s) = hornFace σ j hj := by
  subst h
  rw [← yonedaEquiv_δ_comp, hornFace, horn.ι_ι_assoc]

/-- A simplex with the faces of a map from a horn extends it. -/
theorem horn_ι_comp_eq {q : Fin (m + 2)} {σ : (Λ[m + 1, q] : SSet.{u}) ⟶ X} {s : X _⦋m + 1⦌}
    (h : ∀ (j : Fin (m + 2)) (hj : j ≠ q), X.δ j s = hornFace σ j hj) :
    (Λ[m + 1, q]).ι ≫ SSet.yonedaEquiv.symm s = σ := by
  refine horn.hom_ext' fun j hj => SSet.yonedaEquiv.injective ?_
  rw [horn.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact h j hj

/-- A simplex with the faces of a map from a boundary extends it. -/
theorem boundary_ι_comp_eq {ω : (∂Δ[m + 1] : SSet.{u}) ⟶ X} {s : X _⦋m + 1⦌}
    (h : ∀ j : Fin (m + 2), X.δ j s = boundaryFace ω j) :
    ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm s = ω :=
  (boundary_ι_comp_eq_iff ω _).2 fun j => by
    rw [Equiv.apply_symm_apply]
    exact h j

/-- Two faces of a horn meet. -/
theorem δ_hornFace {q : Fin (m + 3)} (σ : (Λ[m + 2, q] : SSet.{u}) ⟶ X) {a b : Fin (m + 2)}
    (hab : a ≤ b) (ha : a.castSucc ≠ q) (hb : b.succ ≠ q) :
    X.δ a (hornFace σ b.succ hb) = X.δ b (hornFace σ a.castSucc ha) := by
  have h : stdSimplex.δ a ≫ horn.ι.{u} q b.succ hb = stdSimplex.δ b ≫ horn.ι q a.castSucc ha := by
    rw [← cancel_mono (Λ[m + 2, q]).ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    exact stdSimplex.δ_comp_δ hab
  rw [hornFace, hornFace, ← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, ← Category.assoc, h,
    Category.assoc]

/-- Two faces of a boundary meet. -/
theorem δ_boundaryFace (ω : (∂Δ[m + 2] : SSet.{u}) ⟶ X) {a b : Fin (m + 2)} (hab : a ≤ b) :
    X.δ a (boundaryFace ω b.succ) = X.δ b (boundaryFace ω a.castSucc) := by
  have h : stdSimplex.δ a ≫ boundary.ι.{u} b.succ = stdSimplex.δ b ≫ boundary.ι a.castSucc := by
    rw [← cancel_mono ∂Δ[m + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    exact stdSimplex.δ_comp_δ hab
  rw [boundaryFace, boundaryFace, ← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, ← Category.assoc, h,
    Category.assoc]

/-- Faces that meet are those of a map from the boundary. -/
theorem exists_boundaryFace_eq (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ a b : Fin (m + 2), a ≤ b → X.δ a (g b.succ) = X.δ b (g a.castSucc)) :
    ∃ φ : (∂Δ[m + 2] : SSet.{u}) ⟶ X, ∀ j, boundaryFace φ j = g j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc (fun j => SSet.yonedaEquiv.symm (g j)) fun j k hjk => by
    obtain ⟨a, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨b, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    simp only [Fin.pred_succ, Fin.castPred_castSucc]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm (hg a b (Fin.castSucc_lt_succ_iff.1 hjk)).symm
  exact ⟨φ, fun j => (congrArg SSet.yonedaEquiv (hφ j)).trans (Equiv.apply_symm_apply _ _)⟩

section Last

variable {ω : (∂Δ[m + 1] : SSet.{u}) ⟶ X} {σ : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶ X}

/-- The faces of the last horn meet the last face in its boundary. -/
theorem δ_last_hornFace
    (h : ∀ d (s : (∂Δ[m + 1] : SSet.{u}).obj d) (t : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}).obj d),
      t.1 = (stdSimplex.δ (Fin.last (m + 2))).app d s.1 → σ.app d t = ω.app d s) (a : Fin (m + 2)) :
    X.δ (Fin.last (m + 1)) (hornFace σ a.castSucc (Fin.castSucc_lt_last a).ne) =
      boundaryFace ω a := by
  rw [hornFace, boundaryFace, ← yonedaEquiv_δ_comp]
  refine congrArg SSet.yonedaEquiv ?_
  ext d s
  refine h d ((boundary.ι a).app d s) _ ?_
  have := stdSimplex.δ_comp_δ (Fin.le_last a)
  exact congrArg (fun φ : Δ[m] ⟶ Δ[m + 2] => φ.app d s) this.symm

/-- A map from the last horn and a simplex on the missing face are the faces of a map from the
boundary. -/
theorem exists_boundary_of_horn
    (h : ∀ d (s : (∂Δ[m + 1] : SSet.{u}).obj d) (t : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}).obj d),
      t.1 = (stdSimplex.δ (Fin.last (m + 2))).app d s.1 → σ.app d t = ω.app d s)
    (w : X _⦋m + 1⦌) (hw : ∀ j, X.δ j w = boundaryFace ω j) :
    ∃ φ : (∂Δ[m + 2] : SSet.{u}) ⟶ X, (∀ j hj, boundaryFace φ j = hornFace σ j hj) ∧
      boundaryFace φ (Fin.last (m + 2)) = w := by
  obtain ⟨φ, hφ⟩ := exists_boundaryFace_eq
    (fun j => if hj : j = Fin.last (m + 2) then w else hornFace σ j hj) fun a b hab => by
      dsimp only
      rw [dif_neg (Fin.castSucc_lt_last a).ne]
      by_cases hb : b = Fin.last (m + 1)
      · subst hb
        rw [dif_pos (Fin.succ_last _), hw, δ_last_hornFace h]
      · rw [dif_neg fun e => hb (Fin.succ_injective _ (e.trans (Fin.succ_last _).symm))]
        exact δ_hornFace σ hab _ _
  exact ⟨φ, fun j hj => (hφ j).trans (dif_neg hj), (hφ _).trans (dif_pos rfl)⟩

end Last

section Nerve

variable {D : Type u} [Category.{0} D]

/-- The arrows on the edges of a triangle of the nerve compose. -/
theorem comp_eq_of_faces {t : (nerve D) _⦋2⦌} {X Y Z : D} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h₂ : (nerve D).δ 2 t = ComposableArrows.mk₁ a) (h₀ : (nerve D).δ 0 t = ComposableArrows.mk₁ b)
    (h₁ : (nerve D).δ 1 t = ComposableArrows.mk₁ c) : a ≫ b = c :=
  (nerve.nonempty_compStruct_iff _ _ _).1 ⟨.mk t h₂ h₀ h₁⟩

/-- Simplices of the nerve of a category of dimension at least two with the same faces are equal. -/
theorem nerve_ext_of_faces {s t : (nerve D) _⦋m + 2⦌} (h : ∀ j, (nerve D).δ j s = (nerve D).δ j t) :
    s = t := by
  have H : ∂Δ[m + 2].ι ≫ SSet.yonedaEquiv.symm s = ∂Δ[m + 2].ι ≫ SSet.yonedaEquiv.symm t :=
    (boundary_ι_comp_eq_iff _ _).2 fun j => by
      rw [Equiv.apply_symm_apply, h, boundary.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have key : ∀ {d : ℕ} (_ : d < m + 2) (x : (Δ[m + 2] : SSet.{u}) _⦋d⦌),
      (SSet.yonedaEquiv.symm s).app _ x = (SSet.yonedaEquiv.symm t).app _ x := fun {d} hd x => by
    have hx : x ∈ (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
      rw [boundary_obj_eq_univ d (m + 2) hd]
      trivial
    exact congrArg (fun φ : (∂Δ[m + 2] : SSet.{u}) ⟶ nerve D => φ.app (op ⦋d⦌) ⟨x, hx⟩) H
  exact SSet.yonedaEquiv.symm.injective (nerve.hom_ext_of_edges (key (by omega)) (key (by omega)))

end Nerve

end ComparisonTheorems.TCPresentation
