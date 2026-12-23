/-
The class of a filling cut along a sphere that contains all its balls.
-/
import Canon.Lasagna.SkeinModule
import Canon.Models.LasagnaBall.Insertion
import Canon.Lemmas.Lasagna.Cutting.Insertion
import Canon.Lemmas.Lasagna.Decomposition.FillingEuler

/-!
# Evaluation along a crossed sphere

If a ball holds all input balls of a labelled filling in its interior and the surface crosses its
sphere along a link, evaluation turns the filling into one with this single ball.  The surface
outside has a share in the Euler characteristic, which is the change of bidegree of the label.

## Main results

* `Lasagna.SkeinModule.exists_mk_eq_of_crosses`: the class with one ball, and its bidegree.
-/

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology

noncomputable section

namespace Lasagna.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {bd : OrientedFramedLink I W} {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **Evaluation along a crossed sphere.**  A labelled filling with all balls inside a ball whose
sphere its surface crosses has the class of a filling with this one ball; the bidegree of the new
label and the Euler characteristic of the surface outside make up that of the filling. -/
theorem exists_mk_eq_of_crosses (F : LabelledFilling A o bd) (b : Ball o) (K : SphereLink)
    (hcl : IsClosed bd.carrier) (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.filling.ball j).image ⊆ b.toFun '' Metric.ball 0 1)
    (hK : F.filling.surface.Crosses b K) :
    ∃ (G : Filling o bd fun _ : Fin 1 => K) (d : ℤ × ℤ) (v : A.space K d),
      G.surface.carrier = F.filling.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
      d + (0, (1 - (N : ℤ)) * eulerCharacteristic G.surface.carrier) = F.degree ∧
      mk ⟨1, fun _ => K, G, fun _ => d, fun _ => v⟩ = mk F := by
  obtain ⟨n, L, Φ, dl, vl⟩ := F
  let _ := sumOrder (Fin n) (Fin 0)
  let _ := optionOrder (Fin 0)
  obtain ⟨F', hFb, hFS⟩ := Φ.exists_reindex (L' := Sum.elim L (Fin.elim0 : Fin 0 → SphereLink))
    (Equiv.sumEmpty (Fin n) (Fin 0)) fun i => by
      rcases i with i | i
      · rfl
      · exact i.elim0
  obtain ⟨D, F₂, hins, hb, -, hc, -⟩ := F'.exists_insertion_of_crosses b K hbd
    (fun j => by rw [hFb]; exact hin j) (fun j => j.elim0) (hFS ▸ hK)
  set e := Equiv.ofUnique (Option (Fin 0)) (Fin 1)
  obtain ⟨G, hGb, hGS⟩ := F₂.exists_reindex (L' := fun _ : Fin 1 => K) e.symm fun i => by
    rw [show e.symm i = none from Subsingleton.elim _ _]
    rfl
  have hrel : mk (LabelledFilling.ofFilling F' (Sum.elim dl Fin.elim0) fun i => match i with
        | .inl j => vl j
        | .inr j => j.elim0) =
      mk (LabelledFilling.ofFilling (A := A) F₂
        (fun i : Option (Fin 0) => i.elim (D.surface.degree N dl) Fin.elim0) fun i => match i with
          | none => A.evaluate D dl vl
          | some j => j.elim0) :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr
      ⟨n, 0, L, Fin.elim0, K, D, F₂, F', dl, Fin.elim0, vl, fun j => j.elim0, hins, by
        congr 4 <;> funext i <;> rcases i with i | i <;> rfl⟩))
  have hχ := eulerCharacteristic_of_isInsertion D F₂ F' hcl hins
    (disjoint_left.2 fun x hx => hb ▸ hbd x hx)
  rw [hFS] at hχ hc
  refine ⟨G, D.surface.degree N dl, A.evaluate D dl vl, hGS ▸ hc, ?_, ?_⟩
  · have hG : eulerCharacteristic G.surface.carrier = eulerCharacteristic F₂.surface.carrier := by
      rw [hGS]
    simp only [LabelledFilling.degree, Surface.degree, hχ, hG]
    ext <;> simp [mul_add, add_comm, add_left_comm]
  · refine ((mk_eq_mk_ofFilling ⟨n, L, Φ, dl, vl⟩ F' (Equiv.sumEmpty (Fin n) (Fin 0)).symm
      (fun a b hab => Sum.Lex.inl_lt_inl_iff.2 hab) (fun _ => rfl) (fun i p _ => by rw [hFb]; rfl) hFS _ _ (fun _ => rfl)
      fun _ => HEq.rfl).trans (hrel.trans (mk_eq_mk_ofFilling ⟨1, fun _ => K, G,
        fun _ => D.surface.degree N dl, fun _ => A.evaluate D dl vl⟩ F₂ e.symm
        (fun a b hab => absurd (Subsingleton.elim a b) hab.ne) (fun i => ?_) (fun i p _ => by rw [hGb]) hGS.symm _ _ (fun i => ?_) fun i => ?_).symm)).symm
    · rw [show e.symm i = none from Subsingleton.elim _ _]
      rfl
    · rw [show e.symm i = none from Subsingleton.elim _ _]
      rfl
    · rw [show e.symm i = none from Subsingleton.elim _ _]
      exact HEq.rfl

end Lasagna.SkeinModule

end
