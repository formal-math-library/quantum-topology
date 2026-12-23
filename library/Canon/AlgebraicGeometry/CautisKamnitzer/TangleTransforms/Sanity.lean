/-
Tests for composites of the transforms of the pieces of a tangle diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleTransforms
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels.Sanity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ElementaryRelations
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TangleKernelInvariance
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TransformCalculus
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ZeroKernel

/-!
# Tests for composites of transforms along tangle diagrams

Straight strands give the identity, a crossing the transform of the kernel of its type, the circle
the transform of the cap followed by that of the cup, and crossings with zero kernels give zero.
On the bounded derived categories of coherent sheaves the functor `Ψ` of a diagram, with the kernels
`crossingKernel` of the four types of crossings, is the transform of the kernel of the diagram;
isotopic diagrams have isomorphic functors, and a stack of diagrams has the composite.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open ZeroObject

namespace CautisKamnitzer.TangleTransformsSanity

variable {N : ℕ} (w : Fin 2 → ℤ)
  (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules)

/-- **Straight strands give the identity**, whatever the crossings get. -/
theorem composedTransform_nil (u : List Bool) (h : u.length ≤ N) :
    composedTransform w T (u := u) (v := u) ⟨[], rfl⟩ h h = 𝟭 _ := rfl

/-- **A crossing gives the transform of the kernel of its type**: two upward strands, the one from
the lower left over, give that of the first type. -/
theorem composedTransform_cross (hN : 2 ≤ N) :
    composedTransform w T (u := [true, true]) (v := [true, true])
        ⟨[([], .inr (.inr (.inr (true, true, true))), [])], by exact ⟨rfl, rfl⟩⟩ hN hN =
      letI := wordOrder 2
      𝟭 _ ⋙ (fourierMukai (chartDiagram hN 2 w) (chartDiagram hN 2 w)).obj (T 0 0 hN 0) := by
  exact dif_pos hN

/-- **The other crossing of two upward strands gives that of the second type.** -/
theorem composedTransform_cross_under (hN : 2 ≤ N) :
    composedTransform w T (u := [true, true]) (v := [true, true])
        ⟨[([], .inr (.inr (.inr (true, true, false))), [])], by exact ⟨rfl, rfl⟩⟩ hN hN =
      letI := wordOrder 2
      𝟭 _ ⋙ (fourierMukai (chartDiagram hN 2 w) (chartDiagram hN 2 w)).obj (T 1 0 hN 0) := by
  exact dif_pos hN

/-- A crossing whose kernel is zero gives zero. -/
theorem isZero_composedTransform_cross (hN : 2 ≤ N) :
    IsZero (composedTransform w (fun _ _ _ _ => 0) (u := [true, true]) (v := [true, true])
      ⟨[([], .inr (.inr (.inr (true, true, true))), [])], by exact ⟨rfl, rfl⟩⟩ hN hN) := by
  rw [composedTransform_cross]
  let := wordOrder 2
  exact Functor.isZero _ fun A => (isZero_fourierMukai_obj _ _ (isZero_zero _)).obj A

/-- **The circle is the cap followed by the cup.** -/
theorem composedTransform_circle (h : 2 ≤ N) :
    composedTransform w T TangleSanity.circle (Nat.zero_le N) (Nat.zero_le N) =
      letI := wordOrder 0
      letI := wordOrder 2
      (𝟭 _ ⋙ (fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram h 2 w)).obj
          (capKernel w (a := 0) (Nat.zero_le N) h 0)) ⋙
        (fourierMukai (chartDiagram h 2 w) (chartDiagram (Nat.zero_le N) 2 w)).obj
          (cupKernel w (a := 0) h (Nat.zero_le N) 0) := by
  show (if hb : 2 ≤ N then
      (if hb' : 0 ≤ N then
        𝟭 (DerivedCategory (chartDiagram hb' 2 w).Modules) ⋙ (letI := wordOrder 0;
          (fourierMukai (chartDiagram hb' 2 w) (chartDiagram hb 2 w)).obj
            (capKernel w (a := 0) hb' hb 0))
      else (Functor.const (DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules)).obj 0) ⋙
        (letI := wordOrder 2;
        (fourierMukai (chartDiagram hb 2 w) (chartDiagram (Nat.zero_le N) 2 w)).obj
          (cupKernel w (a := 0) hb (Nat.zero_le N) 0))
    else (Functor.const (DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules)).obj 0) = _
  rw [dif_pos h, dif_pos (Nat.zero_le N)]

/-! ### The functor of a diagram -/

/-- **When no kernels are given a crossing gets that of its type**, here of the first type. -/
theorem composedTransform_crossing (hN : 2 ≤ N) :
    composedTransform w (D := TangleSanity.crossing true) (hv := hN) (hu := hN) =
      letI := wordOrder 2
      𝟭 _ ⋙ (fourierMukai (chartDiagram hN 2 w) (chartDiagram hN 2 w)).obj
        (crossingKernel w (a := 0) hN 0 0) :=
  composedTransform_cross w _ hN

/-- **The functor of a diagram is the transform of its kernel**, on the bounded derived category of
coherent sheaves. -/
theorem nonempty_transform_tangleKernel_iso {u v : List Bool} (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : D.width ≤ N) :
    letI := wordOrder v.length
    Nonempty ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        (fourierMukai (chartDiagram hv 2 w) (chartDiagram hu 2 w)).obj (tangleKernel w D N hv hu) ≅
      (isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        composedTransform w (D := D) (hv := hv) (hu := hu)) :=
  nonempty_transform_composedKernel_iso_composedTransform w
    (fun l _ ha₂ i => isBoundedCoherent_crossingKernel w ha₂ l i) D hv hu hD

/-- **Isotopic diagrams have isomorphic functors.** -/
theorem nonempty_composedTransform_iso_of_isotopic {u v : List Bool} {D D' : TangleDiagram u v}
    (h : D.Isotopic D') (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : D.width ≤ N)
    (hD' : D'.width ≤ N) :
    Nonempty ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        composedTransform w (D := D) (hv := hv) (hu := hu) ≅
      (isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        composedTransform w (D := D') (hv := hv) (hu := hu)) := by
  let := wordOrder v.length
  obtain ⟨a⟩ := nonempty_transform_tangleKernel_iso w D hv hu hD
  obtain ⟨b⟩ := nonempty_transform_tangleKernel_iso w D' hv hu hD'
  obtain ⟨e⟩ := nonempty_tangleKernel_iso_of_isotopic eventualKernelRelations h hD hD' hv hu
  exact ⟨a.symm ≪≫ Functor.isoWhiskerLeft _ ((fourierMukai _ _).mapIso e) ≪≫ b⟩

/-- **It keeps the bounded derived category of coherent sheaves.** -/
theorem isBoundedCoherent_composedTransform {u v : List Bool} (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : D.width ≤ N)
    {A : DerivedCategory (chartDiagram hv 2 w).Modules}
    (hA : isBoundedCoherent (chartDiagram hv 2 w) A) :
    isBoundedCoherent (chartDiagram hu 2 w)
      ((composedTransform w (D := D) (hv := hv) (hu := hu)).obj A) := by
  let := wordOrder v.length
  obtain ⟨a⟩ := nonempty_transform_tangleKernel_iso w D hv hu hD
  exact (isBoundedCoherent (chartDiagram hu 2 w)).prop_of_iso (a.app ⟨A, hA⟩)
    (isBoundedCoherent_fourierMukai hv 2 w (isPolynomialLocalization_chartDiagram hu 2 w)
      (isBoundedCoherent_composedKernel w
        (fun l _ ha₂ i => isBoundedCoherent_crossingKernel w ha₂ l i) D hv hu) hA)

/-- **A stack of diagrams has the composite functor.** -/
theorem nonempty_composedTransform_stack_iso {u m v : List Bool} (D : TangleDiagram u m)
    (D' : TangleDiagram m v) (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N)
    (hD : D.width ≤ N) (hD' : D'.width ≤ N) :
    Nonempty ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        composedTransform w (D := D.stack D') (hv := hv) (hu := hu) ≅
      (isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        composedTransform w (D := D') (hv := hv) (hu := hm) ⋙
          composedTransform w (D := D) (hv := hm) (hu := hu)) := by
  let := wordOrder v.length
  let := wordOrder m.length
  obtain ⟨a⟩ := nonempty_transform_tangleKernel_iso w D hm hu hD
  obtain ⟨a'⟩ := nonempty_transform_tangleKernel_iso w D' hv hm hD'
  obtain ⟨b⟩ := nonempty_transform_tangleKernel_iso w (D.stack D') hv hu (width_stack_le hD hD')
  obtain ⟨e⟩ := nonempty_tangleKernel_stack_iso eventualKernelRelations D D' hD hD' hv hm hu
  obtain ⟨c⟩ := nonempty_transform_convolution_iso w hv hm hu (tangleKernel w D' N hv hm)
    (tangleKernel w D N hm hu)
  let F := (isBoundedCoherent (chartDiagram hm 2 w)).lift
    ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
      composedTransform w (D := D') (hv := hv) (hu := hm))
    fun A => isBoundedCoherent_composedTransform w D' hv hm hD' A.2
  exact ⟨b.symm ≪≫ Functor.isoWhiskerLeft _ ((fourierMukai _ _).mapIso e) ≪≫ c ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a' _ ≪≫ Functor.isoWhiskerLeft F a⟩

end CautisKamnitzer.TangleTransformsSanity

end
