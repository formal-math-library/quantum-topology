/-
The kernels of elementary tangles and their convolution: the proof.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Composition.Statements
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.UnitCone
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.PathKernels

/-!
# Kernels of tangle diagrams and their convolution: the proof

## Main results

* `CautisKamnitzer.kernels_boundedCoherent_and_composition_proved`
-/

open CategoryTheory AlgebraicGeometry FurtherTheory EquivariantSheaf Diagram.Layered

open FurtherNotions.CautisKamnitzer

noncomputable section

namespace CautisKamnitzer

variable {N : ℕ} {w : Fin 2 → ℤ}

/-- The four kernels of crossings made from the cones of the unit and of the counit at a cap. -/
def coneCrossing (l : Fin 4) {a b : {n // n ≤ N}} {k : ℕ} (ha : a.1 = k + 2) (hb : b.1 = k + 2)
    (i : Fin (k + 1)) : BoundedDerived ((chartDiagram a.2 (-2 * -1) w).prod
      (chartDiagram b.2 (-2 * -1) w)) :=
  match a, b, ha, hb with
  | ⟨_, h⟩, ⟨_, _⟩, rfl, rfl =>
    let T₁ := (twist (-1 * -1)).obj ((twist (-1 * 1)).obj
      (TangleKernel.crossingKernel (-1) w h h rfl rfl 0 i))
    let T₂ := (twist (-1 * 1)).obj (((twist (-1 * -1)).obj
      ((TangleKernel.crossingKernel (-1) w h h rfl rfl 1 i)⟦(1 : ℤ)⟧))⟦(-1 : ℤ)⟧)
    match l with
    | 0 => T₁
    | 1 => T₂
    | 2 => (twist (-1 * 3)).obj (T₁⟦(-2 : ℤ)⟧)
    | 3 => (twist (-1 * -3)).obj (T₂⟦(2 : ℤ)⟧)

/-- The kernels of layers with the kernels `T` for the crossings. -/
def layerKernels {s : ℤ} (T : Fin 4 → ∀ {a b : {n // n ≤ N}} {k : ℕ}, a.1 = k + 2 → b.1 = k + 2 →
      Fin (k + 1) → BoundedDerived ((chartDiagram a.2 (-2 * s) w).prod
        (chartDiagram b.2 (-2 * s) w))) : LayerKernels N s w
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl x), q), hc, hd => TangleKernel.layerKernel s w (p, .inr (.inl x), q) hc hd
  | (p, .inr (.inr (.inl x)), q), hc, hd =>
    TangleKernel.layerKernel s w (p, .inr (.inr (.inl x)), q) hc hd
  | (p, .inr (.inr (.inr (x, y, o))), q), hc, hd =>
    T (crossingType x y o) (a := ⟨_, hc⟩) (b := ⟨_, hd⟩) (k := p.length + q.length)
      (by simp [Layer.cod, Piece.cod]; omega) (by simp [Layer.dom, Piece.dom]; omega)
      ⟨p.length, by omega⟩

/-- A diagram with one generator has one layer. -/
theorem exists_eq_singleton_of_scan {u v : List Bool} {D : TangleDiagram u v}
    {g : (Bool ⊕ Fin 4) × ℕ × ℕ} (h : D.scan = [g]) : ∃ l, D.1 = [l] ∧ layerGenerator l = g :=
  List.map_eq_singleton_iff.1 (List.reverse_eq_iff.1 h)

attribute [local instance] wordOrder

/-- **Theorem (Cautis–Kamnitzer): the kernels of tangle diagrams and their convolution.**

Route: shifts and twists of the cup give the two adjoints of a cap
(`exists_adjunction_capKernel_convolution`, `exists_adjunction_convolution_capKernel`), as the cup
composed with the cap has two degrees of cohomology, and the two sheaves of a crossing, from the
extensions of the diagonal and its component over the cap, are cones of unit and counit
(`isUnitCone_capKernel`, `isCounitCone_capKernel`); convolution is associative
(`FurtherTheory.EquivariantSheaf.convolveAssocIso`), and its transform is the composite, by base
change and the projection formula (`FurtherTheory.EquivariantSheaf.transformConvolveIso`); a diagram
gets the convolution of the kernels of its layers (`FurtherNotions.CautisKamnitzer.diagramKernel`).
Departure: the unit and the counit are built from the extensions
(`CautisKamnitzer.exists_distTriang_leftUnit`, `CautisKamnitzer.exists_distTriang_counitCone`) and
not by duality with the canonical bundles. -/
theorem kernels_boundedCoherent_and_composition_proved (N : ℕ) :
    let s : ℤ := -1
    let w : Fin 2 → ℤ := ![2, 0]
    let Y (a : {n // n ≤ N}) := chartDiagram a.2 (-2 * s) w
    let Kernel (a b : {n // n ≤ N}) : Type 1 := BoundedDerived ((Y a).prod (Y b))
    let Φ {a b : {n // n ≤ N}} (P : Kernel a b) : BoundedDerived (Y a) ⥤ BoundedDerived (Y b) :=
      transform P
    let τ (k : ℤ) {a b : {n // n ≤ N}} : Kernel a b ⥤ Kernel a b := twist (s * k)
    let AreCrossings (T : Fin 4 → ∀ {a b : {n // n ≤ N}} {k : ℕ},
        a.1 = k + 2 → b.1 = k + 2 → Fin (k + 1) → Kernel a b) : Prop :=
      ∀ (k : ℕ) (hk : k ≤ N) (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)),
        let G := TangleKernel.capKernel s w hk hk₂ rfl i
        let T (l : Fin 4) : Kernel ⟨k + 2, hk₂⟩ ⟨k + 2, hk₂⟩ := T l rfl rfl i
        (∃ C, IsUnitCone G C ∧ Nonempty (T 0 ≅ (τ (-1)).obj C)) ∧
        (∃ C, IsCounitCone G C ∧ Nonempty (T 1 ≅ (τ 1).obj (C⟦(-1 : ℤ)⟧))) ∧
        Nonempty (T 2 ≅ (τ 3).obj ((T 0)⟦(-2 : ℤ)⟧)) ∧
        Nonempty (T 3 ≅ (τ (-3)).obj ((T 1)⟦(2 : ℤ)⟧))
    (∀ x y o : Bool, crossingType (!x) (!y) o = crossingType x y o) ∧
    (∀ (a b c e : {n // n ≤ N}) (P : Kernel a b) (Q : Kernel b c) (R : Kernel c e),
      Nonempty (R * (Q * P) ≅ R * Q * P)) ∧
    (∃ T, AreCrossings T) ∧
    ∀ T, AreCrossings T →
      ∃ K : ∀ {u v : List Bool}, TangleDiagram u v → ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
          Kernel ⟨v.length, hv⟩ ⟨u.length, hu⟩,
        (∀ (u v : List Bool) (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N),
          (∀ h i, D.scan = [(.inl true, u.length, i.1)] →
            Nonempty (K D hv hu ≅ TangleKernel.capKernel s w hv hu h i)) ∧
          (∀ h i, D.scan = [(.inl false, v.length, i.1)] →
            Nonempty (K D hv hu ≅ TangleKernel.cupKernel s w hv hu h i)) ∧
          (∀ l k h h' (i : Fin (k + 1)), D.scan = [(.inr l, k + 2, i.1)] →
            Nonempty (K D hv hu ≅ T l h h' i)) ∧
          ∃ _ : (Φ (K D hv hu)).CommShift ℤ, (Φ (K D hv hu)).IsTriangulated) ∧
        (∀ (u : List Bool) (D : TangleDiagram u u) (hu : u.length ≤ N), D.scan = [] →
          Nonempty (K D hu hu ≅ TangleKernel.diagonalKernel s w hu)) ∧
        ∀ (u m v : List Bool) (D : TangleDiagram u m) (D' : TangleDiagram m v) (hv : v.length ≤ N)
            (hm : m.length ≤ N) (hu : u.length ≤ N), (D.stack D').width ≤ N →
          Nonempty (K (D.stack D') hv hu ≅ K D hm hu * K D' hv hm) ∧
          Nonempty (Φ (K (D.stack D') hv hu) ≅ Φ (K D' hv hm) ⋙ Φ (K D hm hu)) := by
  intro s w Y Kernel Φ τ AreCrossings
  refine ⟨by decide, fun a b c e P Q R => ⟨convolveAssocIso P Q R⟩,
    ⟨fun l _ _ _ ha hb i => coneCrossing l ha hb i, fun k hk hk₂ i => ⟨⟨_, isUnitCone_capKernel,
      ⟨Iso.refl _⟩⟩, ⟨_, isCounitCone_capKernel, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩,
    fun T _ => ⟨fun D hv hu => diagramKernel (layerKernels T) D hv hu, ?_, ?_,
      fun u m v D D' hv hm hu h => ?_⟩⟩
  · rintro u v ⟨ls, hls⟩ hv hu
    refine ⟨fun h ⟨i, hi⟩ hD => ?_, fun h ⟨i, hi⟩ hD => ?_, fun l k h h' ⟨i, hi⟩ hD => ?_,
      exists_isTriangulated_transform _⟩
    all_goals
      obtain ⟨⟨p, f | x | x | ⟨x, y, o⟩, q⟩, rfl : ls = _, hg⟩ := exists_eq_singleton_of_scan hD
      · exact f.elim
      all_goals cases congrArg Prod.fst hg
      cases congrArg (fun g => g.2.2) hg
      obtain ⟨rfl, rfl⟩ := hls
    · exact nonempty_diagramKernel_singleton_iso (layerKernels T) _ _ hv hu
    · exact nonempty_diagramKernel_singleton_iso (layerKernels T) _ _ hv hu
    · obtain rfl : k = p.length + q.length := by simp [Layer.cod, Piece.cod] at h; omega
      exact nonempty_diagramKernel_singleton_iso (layerKernels T) _ _ hv hu
  · rintro u ⟨ls, hls⟩ hu hD
    obtain rfl : ls = [] := List.map_eq_nil_iff.1 (List.reverse_eq_nil_iff.1 hD)
    exact nonempty_diagramKernel_nil_iso _ hu
  · obtain ⟨e⟩ := nonempty_diagramKernel_stack_iso (layerKernels T) D D' hv hm hu h
    exact ⟨⟨e⟩, ⟨transformCongr e ≪≫ transformConvolveIso _ _⟩⟩

end CautisKamnitzer

end
