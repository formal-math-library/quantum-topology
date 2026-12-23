/-
Highly connected Kan complexes have small models.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Truncation

/-!
# Small models of highly connected Kan complexes

A Kan complex deforms onto a minimal Kan complex, in which simplices that are homotopic relative to
their boundaries are equal. If the Kan complex is connected and its spheres up to dimension `k`
bound, then the minimal complex has just one simplex in each dimension up to `k`.

## Main results

* `ComplementaryLemmas.homotopicRel_constSimplex`: a simplex with degenerate boundary that bounds is
  homotopic to the degenerate simplex.
* `ComplementaryLemmas.exists_homotopyEquiv_of_spheresBound`: the small model.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The map of the cylinder on a simplex to the cone on it. -/
def cylinderToCone (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app m := TypeCat.ofHom fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if (SSet.stdSimplex.objEquiv x.2).toOrderHom k = 1 then Fin.last (n + 1)
        else ((SSet.stdSimplex.objEquiv x.1).toOrderHom k).castSucc, fun a b hab => by
      have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hab
      dsimp only
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (le_antisymm (Fin.le_last _) (le_of_eq_of_le h₁.symm h2)) h₂
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.2
          ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab)⟩)
  naturality _ _ _ := rfl

section Cone

variable {v : X _⦋0⦌} {n : ℕ} {y : X _⦋n + 1⦌}

/-- The faces of a cone that omit a vertex of the base are degenerate. -/
theorem map_eq_constSimplex_of_cone
    (hy : ∀ i, i ≠ Fin.last (n + 1) → X.δ i y = SSet.constSimplex v n) {m : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n + 1⦌) {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1))
    (hf : ∀ k, f.toOrderHom k ≠ i) : X.map f.op y = SSet.constSimplex v m := by
  obtain ⟨g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f i hf
  rw [op_comp, Functor.map_comp_apply, show X.map (SimplexCategory.δ i).op y =
    SSet.constSimplex v n from hy i hi, SSet.map_constSimplex]

/-- A simplex with degenerate boundary that bounds is homotopic to the degenerate simplex. -/
theorem homotopicRel_constSimplex {B : SSet.{u}} (p : X ⟶ B)
    (hp : ∀ {Z : SSet.{u}} (f g : Z ⟶ B), f = g)
    (hs : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Surjective f →
      X.map f.op (X.δ (Fin.last (n + 1)) y) = SSet.constSimplex v m)
    (hy : ∀ i, i ≠ Fin.last (n + 1) → X.δ i y = SSet.constSimplex v n) :
    SSet.HomotopicRel p ∂Δ[n] (SSet.yonedaEquiv.symm (X.δ (Fin.last (n + 1)) y))
      (SSet.yonedaEquiv.symm (SSet.constSimplex v n)) := by
  have hι : (SSet.ι₀ : (Δ[n] : SSet.{u}) ⟶ _) ≫ cylinderToCone n =
      SSet.stdSimplex.δ (Fin.last (n + 1)) := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun θ =>
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun k => ?_))))
    exact (Fin.succAbove_last_apply _).symm
  refine ⟨cylinderToCone n ≫ SSet.yonedaEquiv.symm y, ?_, ?_, ?_, hp _ _⟩
  · rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc, hι]
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun θ => ?_)
    refine (map_eq_constSimplex_of_cone hy (SSet.stdSimplex.objEquiv
      ((cylinderToCone n).app m (SSet.ι₁.app m θ))) (i := 0) (Fin.last_pos).ne fun k => ?_).trans
      (SSet.map_constSimplex v (SSet.stdSimplex.objEquiv θ)).symm
    exact (Fin.last_pos).ne'
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun θ => ?_)
    obtain ⟨⟨θ, hθ⟩, τ⟩ := θ
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range θ).1 hθ
    refine (map_eq_constSimplex_of_cone hy (SSet.stdSimplex.objEquiv
      ((cylinderToCone n).app m (θ, τ))) (i := j.castSucc) (Fin.castSucc_ne_last j)
      fun k => ?_).trans (hs (SSet.stdSimplex.objEquiv θ) hθ).symm
    change (if _ then _ else _ : Fin (n + 2)) ≠ _
    split_ifs
    · exact (Fin.castSucc_ne_last j).symm
    · exact fun h => hj ⟨k, Fin.castSucc_injective _ h⟩

end Cone

/-- A connected minimal Kan complex in which the spheres up to dimension `k` bound has one simplex
in each dimension up to `k`. -/
theorem eq_constSimplex_of_isMinimalKanFibration {B : SSet.{u}} {p : X ⟶ B}
    (hp : SSet.IsMinimalKanFibration p) (hB : ∀ {Z : SSet.{u}} (f g : Z ⟶ B), f = g) {v : X _⦋0⦌}
    (h₀ : ∀ w : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = w ∧ X.δ 0 e = v) {k : ℕ}
    (h : ∀ n < k, SpheresBound v n) {n : ℕ} (hn : n ≤ k) (s : X _⦋n⦌) :
    s = SSet.constSimplex v n := by
  induction n with
  | zero =>
    obtain ⟨e, rfl, he⟩ := h₀ s
    refine SSet.yonedaEquiv.symm.injective (hp.eq_of_homotopicRel
      (homotopicRel_constSimplex p hB (fun f hf => ?_) fun i hi => ?_))
    · exact absurd (fun a => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hf
    · obtain rfl : i = 0 := by decide +revert
      exact he.trans (by simp [SSet.constSimplex])
  | succ n ih =>
    have hs : SSet.IsSphere v s := fun i => ih (by omega) _
    obtain ⟨y, rfl, hy⟩ := h n (by omega) s hs
    exact SSet.yonedaEquiv.symm.injective (hp.eq_of_homotopicRel
      (homotopicRel_constSimplex p hB (fun f hf => hs.map_eq f hf) hy))

/-- A connected Kan complex in which the spheres up to dimension `k` bound is homotopy equivalent to
a simplicial set with one simplex in each dimension up to `k`. -/
theorem exists_homotopyEquiv_of_spheresBound [SSet.KanComplex X] [Nonempty (X _⦋0⦌)]
    (h₀ : ∀ v w : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = w ∧ X.δ 0 e = v) {k : ℕ}
    (h : ∀ (v : X _⦋0⦌), ∀ n < k, SpheresBound v n) :
    ∃ (M : SSet.{u}) (v : M _⦋0⦌), (∀ n ≤ k, ∀ s : M _⦋n⦌, s = SSet.constSimplex v n) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SSet.toTop.obj X) (SSet.toTop.obj M)) := by
  obtain ⟨M, r, G, hMr, -, hmin, hG₀, hG₁, hG, -⟩ :=
    SSet.exists_minimal_retract (Limits.terminal.from X)
  have hr : ∀ {n : ℕ} (s : (M : SSet.{u}) _⦋n⦌), r.app _ (M.ι.app _ s) = s := fun s =>
    ConcreteCategory.congr_hom (congr_app hMr _) s
  obtain ⟨x⟩ := ‹Nonempty (X _⦋0⦌)›
  refine ⟨M, r.app _ x, fun n hn s => ?_, ?_⟩
  · refine eq_constSimplex_of_isMinimalKanFibration hmin (fun _ _ => Subsingleton.elim _ _)
      (fun w => ?_) (fun n hn s hs => ?_) hn s
    · obtain ⟨e, he₁, he₀⟩ := h₀ x (M.ι.app _ w)
      exact ⟨r.app _ e, by rw [← SSet.δ_naturality_apply, he₁, hr],
        by rw [← SSet.δ_naturality_apply, he₀]⟩
    · obtain ⟨y, hy₁, hy⟩ := h (M.ι.app _ (r.app _ x)) n hn (M.ι.app _ s) fun i => by
        rw [← SSet.δ_naturality_apply, hs i, app_constSimplex]
      exact ⟨r.app _ y, by rw [← SSet.δ_naturality_apply, hy₁, hr], fun i hi => by
        rw [← SSet.δ_naturality_apply, hy i hi, app_constSimplex, hr]⟩
  · obtain ⟨H⟩ := (SSet.homotopicRel_toTop_map_iff M (𝟙 X) (r ≫ M.ι)).2
      ⟨G, hG₀, hG₁, hG.trans (by rw [Category.comp_id])⟩
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at H
    refine ⟨⟨(SSet.toTop.map r).hom, (SSet.toTop.map M.ι).hom, ⟨H.toHomotopy.symm⟩, ?_⟩⟩
    rw [← TopCat.hom_comp, ← Functor.map_comp, hMr, CategoryTheory.Functor.map_id]
    exact .refl _

end ComplementaryLemmas

end
