/-
Stages at sides have analytic diagrams over them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy

/-!
# Analytic diagrams over stages

A stage at a side is a smooth diagram on the middle surface of the side, carried to the surface of
the stage.  So it has a diagram with analytic data over it.  When the stage is admissible and
strongly admissible for a class, so is this diagram.

## Main results

* `FloerAnalysis.MOV.Stage.exists_isSmoothDiagram`: the smooth diagram.
* `FloerAnalysis.MOV.Stage.exists_analyticDiagram_stronglyAdmissible`: the analytic diagram.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV.Stage

variable {M : Canon.ClosedOrientedManifold 3}

/-- The number of circles of a stage. -/
theorem d_eq_genus_add_one_sub_one (A : Stage M) : A.diagram.d = A.diagram.genus + 1 - 1 := by
  rw [← A.diagram.genus_add_k_sub_one, A.k_eq_one]

/-- A pointed diagram with one basepoint is one over `Fin 1`. -/
private theorem isPointed_one {X : Type} [TopologicalSpace X] [T2Space X] {H H' : Set X} {g k : ℕ}
    (hk : k = 1) {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    (h : Manifold3.IsPointedHeegaardDiagram g k H H' a b w) :
    Manifold3.IsPointedHeegaardDiagram g 1 H H' (fun i => a (Fin.cast (by rw [hk]) i))
      (fun i => b (Fin.cast (by rw [hk]) i)) (fun m => w (Fin.cast hk.symm m)) := by
  subst hk
  exact h

/-- **A stage at a side is a smooth diagram** with the closure of the side as lower handlebody. -/
theorem exists_isSmoothDiagram (A : Stage M) (hA : IsSide A.side) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : _root_.Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M.carrier)
      (d : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X),
      (∀ x, C (d x, 0) = A.map x) ∧
      Diag.IsSmoothDiagram (_root_.Manifold.Orientation.ofOther M.orientation) A.diagram.genus 1 oX C
        (closure A.side) A.sideᶜ
        (fun i => d ∘ A.diagram.lower (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))
        (fun i => d ∘ A.diagram.upper (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))
        (fun _ => d (A.diagram.w (Fin.cast A.k_eq_one.symm 0))) := by
  have hc := A.isComplexHeegaardDiagram hA
  obtain ⟨N, hN⟩ := hA
  obtain ⟨d, C, hC, hinj, hlow, hclosed, hlev⟩ := A.placed.exists_sideCollar hN
  have : ConnectedSpace N.middle.surface.carrier := N.middle.connectedSpace
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar
    (_root_.Manifold.Orientation.ofOther N.middle.surface.orientation)
    (_root_.Manifold.Orientation.ofOther M.orientation) hC
  have hle : ∀ γ : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ γ)) = A.map ∘ γ :=
    fun γ => funext fun u => hlev _
  refine ⟨N.middle.surface.carrier, inferInstance, inferInstance, inferInstance, oX, C, d, hlev,
    { isOfType := _root_.Surface.IsOfType.of_homeomorph A.diagram.isOfType d.toHomeomorph
      isLocalDiffeomorph := hC
      injective := hinj
      preserves := hoX
      mem_fst_iff := hclosed
      mem_snd_iff := fun p t => (not_congr (hlow p t)).trans not_lt
      range_eq := ?_
      lower_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (A.diagram.lower_isSmoothEmbedding _)
      upper_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (A.diagram.upper_isSmoothEmbedding _)
      exists_chart := fun i j s t hst => ?_
      isPointed := ?_ }⟩
  · rw [show Diag.level C = (A.map ∘ d.symm) from funext fun p =>
        (congrArg (Diag.level C) (d.apply_symm_apply p).symm).trans (hlev _),
      range_comp, (show Surjective d.symm from d.symm.surjective).range_eq, image_univ, A.placed.range_eq,
      A.isOpen_side.frontier_eq]
    rfl
  · have hback : ∀ γ : Circle → A.diagram.Surface, d.symm ∘ d ∘ γ = γ := fun γ =>
      funext fun u => d.symm_apply_apply _
    exact Surgery.exists_axesChart_of_velocity d
      (Surgery.isSmoothEmbedding_symm_comp d (A.diagram.lower_isSmoothEmbedding _))
      (Surgery.isSmoothEmbedding_symm_comp d (A.diagram.upper_isSmoothEmbedding _)) hst
      (by rw [hback, hback]; exact A.diagram.crosses _ _ _ _ (d.injective hst))
  · have h := isPointed_one A.k_eq_one hc.isPointed
    simp only [hle]
    have hw : (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w (Fin.cast A.k_eq_one.symm 0))) =
        fun m => (A.map ∘ A.diagram.w) (Fin.cast A.k_eq_one.symm m) := funext fun m => by
      rw [Subsingleton.elim m 0]
      exact hlev _
    rw [hw]
    exact h

/-- Strong admissibility does not depend on the numbering of the index. -/
private theorem isStronglyAdmissible_cast {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    {H H' : Set M.carrier} {n n' : ℕ} (e : n' = n) {a b : Fin n → Circle → M.carrier}
    {z : M.carrier} {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
    (h : IsStronglyAdmissible o H H' a b z s) :
    IsStronglyAdmissible o H H' (fun i => a (Fin.cast e i)) (fun i => b (Fin.cast e i)) z s := by
  subst e
  exact h

/-- Admissibility does not depend on the numbering of the index. -/
private theorem isAdmissibleDiagram_cast {S B : Set M.carrier} {n n' : ℕ} (e : n' = n)
    {a b : Fin n → Circle → M.carrier} (h : Manifold3.IsAdmissibleDiagram S a b B) :
    Manifold3.IsAdmissibleDiagram S (fun i => a (Fin.cast e i)) (fun i => b (Fin.cast e i)) B := by
  subst e
  exact h

/-- **An analytic diagram over a stage which is strongly admissible for a class.** -/
theorem exists_analyticDiagram_stronglyAdmissible
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A : Stage M}
    (h : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s) :
    ∃ D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation),
      D.genus = A.diagram.genus ∧ D.IsAdmissible ∧
        IsStronglyAdmissible (_root_.Manifold.Orientation.ofOther M.orientation) D.lowerBody
          D.upperBody (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (D.inclusion D.basepoint) s := by
  obtain ⟨hside, hadm, hstrong⟩ := h
  obtain ⟨X, _, _, _, oX, C, d, hlev, hsm⟩ := A.exists_isSmoothDiagram hside
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hle : ∀ γ : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ γ)) = A.map ∘ γ :=
    fun γ => funext fun u => hlev _
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  have hw : range A.diagram.w = {A.diagram.w m₀} :=
    Subset.antisymm (range_subset_iff.2 fun m => congrArg A.diagram.w (hs.elim m _))
      (singleton_subset_iff.2 (mem_range_self _))
  have hA : Manifold3.IsAdmissibleDiagram (closure A.side ∩ A.sideᶜ)
      (fun i => Diag.level C ∘ (d ∘ A.diagram.lower (Fin.cast A.d_eq_genus_add_one_sub_one.symm i)))
      (fun i => Diag.level C ∘ (d ∘ A.diagram.upper (Fin.cast A.d_eq_genus_add_one_sub_one.symm i)))
      (range (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w m₀))) := by
    have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
      (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 hadm
    rw [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq, hw, image_singleton] at key
    simp only [hle]
    rw [show range (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w m₀)) =
        {A.map (A.diagram.w m₀)} from by simp [Set.range_comp, hlev, Set.range_const]]
    exact isAdmissibleDiagram_cast A.d_eq_genus_add_one_sub_one.symm key
  obtain ⟨D, hg, hD, hQ, -⟩ := hsm.exists_analyticDiagram hA
  refine ⟨D, hg, hD, hQ (fun n H H' a b z => IsStronglyAdmissible
    (_root_.Manifold.Orientation.ofOther M.orientation) H H' a b z s) ?_⟩
  simp only [hle, show Diag.level C (d (A.diagram.w m₀)) = A.map (A.diagram.w m₀) from hlev _]
  exact isStronglyAdmissible_cast A.d_eq_genus_add_one_sub_one.symm (hstrong m₀)

end FloerAnalysis.MOV.Stage

end
