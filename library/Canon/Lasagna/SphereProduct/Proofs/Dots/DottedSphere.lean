/-
A small dotted sphere does not change a class.
-/
import Canon.Lasagna.CabledHomology
import Canon.Models.LasagnaBall.Evaluate
import Canon.Lasagna.SphereProduct.Proofs.Dots.AddDiagramClass

/-!
# Dotted spheres

The top class of the round unknot gives a cap the value of the empty diagram, so a cap with this
label in a ball away from a filling leaves the class of the filling unchanged.

## Main results

* `Lasagna.Theory.of_evaluate_cap_of_isDot`: the value of a dotted cap.
* `Lasagna.SkeinModule.mk_addCap`: a dotted sphere keeps the class.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Function

noncomputable section

namespace Lasagna

/-- A cap with the class of `N - 1` dots has the value of the diagram without balls. -/
theorem Theory.of_evaluate_cap_of_isDot {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {x : A.space roundUnknot (0, (N : ℤ) - 1)} (hx : A.IsDot x)
    (E : Diagram (fun _ : Fin 1 => roundUnknot) SphereLink.empty)
    (hE : (E.reindex (Equiv.ofUnique Unit (Fin 1))).IsCap) :
    DirectSum.of (fun p => A.space SphereLink.empty p)
        (E.surface.degree N fun _ => (0, (N : ℤ) - 1))
        (A.evaluate E (fun _ => (0, (N : ℤ) - 1)) fun _ => x) =
      DirectSum.of (fun p => A.space SphereLink.empty p)
        (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ))
        (A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0) := by
  let Z : Diagram (fun e : Empty => (e.elim : SphereLink)) SphereLink.empty :=
    { ball := fun e => e.elim
      surface := Surface.empty
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := empty_subset _
      crosses_standard' := Diagram.empty.crosses_standard'
      boundary_eq' := by simp [Surface.empty] }
  have h₁ := hx (E.reindex (Equiv.ofUnique Unit (Fin 1))) hE Z rfl
  have hrefl : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) :=
    Manifold.Orientation.preserves_diffeomorph_refl _
  have hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
    Manifold.Orientation.preserves_diffeomorph_refl _
  have h₂ := A.of_evaluate_eq_of_isCarriedTo (E.reindex (Equiv.ofUnique Unit (Fin 1))) E
    (f := Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
    (e := Equiv.ofUnique Unit (Fin 1)) (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [Diagram.reindex], by simp [Diagram.reindex, tangentMap_id, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, tangentMap_id, Diffeomorph.coe_refl],
      fun _ => by simp [Diagram.reindex], fun _ _ => rfl, fun _ => hg,
      fun _ => SphereLink.isMappedTo_refl _⟩
    hrefl (by simp) (fun _ _ => rfl) (d := fun _ => (0, (N : ℤ) - 1))
    (d' := fun _ => (0, (N : ℤ) - 1)) (v := fun _ => x) (v' := fun _ => x)
    (fun _ => congrArg _ (A.transport_refl' _ _ _ _ _).symm)
  have h₃ := A.of_evaluate_eq_of_isCarriedTo Z Diagram.empty
    (f := Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
    (e := Equiv.equivOfIsEmpty Empty (Fin 0)) (g := fun e => e.elim)
    ⟨by simp [Z, Diagram.empty], by simp [Z, Diagram.empty, Surface.empty],
      by simp [Z, Diagram.empty, Surface.empty], fun e => e.elim, fun e => e.elim, fun e => e.elim,
      fun e => e.elim⟩
    hrefl (by simp) (fun _ _ => rfl) (d := fun e => e.elim) (d' := Fin.elim0)
    (v := fun e => e.elim) (v' := fun i => i.elim0) (fun e => e.elim)
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at h₂ h₃
  exact h₂.trans (h₁.trans h₃.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- A dotted cap in a ball away from a filling keeps the class. -/
theorem SkeinModule.mk_addCap {x : A.space roundUnknot (0, (N : ℤ) - 1)} (hx : A.IsDot x)
    (D : Diagram (fun _ : Fin 1 => roundUnknot) SphereLink.empty)
    (hD : (D.reindex (Equiv.ofUnique Unit (Fin 1))).IsCap) {n : ℕ} {L : Fin n → SphereLink}
    (F₀ : Filling o bd L) (F₂ : Filling o bd fun i : Option (Fin n) => i.elim SphereLink.empty L)
    (hF₂ : ∀ i, F₂.ball (some i) = F₀.ball i) (hS : F₂.surface = F₀.surface)
    (F : Filling o bd (Sum.elim (fun _ : Fin 1 => roundUnknot) L))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    letI := sumOrder (Fin 1) (Fin n)
    SkeinModule.mk (LabelledFilling.ofFilling (A := A) F
        (Sum.elim (fun _ : Fin 1 => (0, (N : ℤ) - 1)) d) fun i => match i with
          | .inl _ => x
          | .inr j => v j) = SkeinModule.mk ⟨n, L, F₀, d, v⟩ := by
  let _ := sumOrder (Fin 1) (Fin n)
  refine (congrArg (fun l => SkeinModule.mk (LabelledFilling.ofFilling F _ l))
    (funext fun i => by cases i <;> rfl)).trans ((SkeinModule.mk_addDiagram F₀ D F₂ hF₂ hS F h
      (fun _ => (0, (N : ℤ) - 1)) (fun _ => x) d v 1 ?_).trans (one_smul R _))
  exact (A.of_evaluate_cap_of_isDot hx D hD).trans (one_smul R _).symm

end Lasagna

end
