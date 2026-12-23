/-
Cobordisms in the cylinder over a disc.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Cobordisms in the cylinder over a disc

Let `D` be the closed unit disc of the complex plane and `B` a finite set of points of its
boundary circle.  A smoothing with boundary `B` is a compact curve in `D`, made of arcs and of
closed loops without crossings, which meets the boundary circle exactly in `B`.  A cobordism
between two such smoothings `T₀` and `T₁`, placed in the solid cylinder `D × [0, 1]`, is a compact
surface in the cylinder whose boundary consists of `T₀` in the bottom disc, of `T₁` in the top
disc and of the vertical segments over the points of `B` in the side wall.  Two cobordisms are
the same when an isotopy of the cylinder that fixes its boundary carries one to the other.  These
are the morphisms of Bar-Natan's category `Cob³(B)`, the "cans" with vertical lines on their
sides.

## Main definitions

* `BarNatan.CylinderCobordism B T₀ T₁`: the cobordisms from `T₀` to `T₁` in the cylinder over the
  disc, up to isotopy fixing the boundary of the cylinder.
* `BarNatan.CylinderCobordism.IsSmoothing B T`: the curve `T` is a smoothing with boundary `B`.
* `BarNatan.CylinderCobordism.IsCobordism B T₀ T₁ C`: the surface `C` is a cobordism from `T₀`
  to `T₁`.
* `BarNatan.CylinderCobordism.Isotopic C C'`: an isotopy of the cylinder that fixes its boundary
  carries `C` to `C'`.

## Implementation notes

Curves and surfaces are subsets, and smoothness is asked through local equations: near each of
its points a curve (a surface) is the part in the disc (in the cylinder) of the zero set of a
smooth function whose differential does not vanish on the vectors tangent to the boundary circle
(to the wall, the two discs and the two corner circles of the cylinder).  So it is a smooth
submanifold which meets the boundary transversally, and its own boundary is the part of it that
lies in the boundary of the disc (of the cylinder).
-/

open Set Metric
open scoped ContDiff

namespace BarNatan

namespace CylinderCobordism

/-- The solid cylinder over the closed unit disc of the complex plane: the points `(z, t)` with
`z` in the disc and `t` in the interval `[0, 1]`. -/
def solidCylinder : Set (ℂ × ℝ) :=
  closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The vector `v` at the point `z` of the plane is tangent to the unit circle if `z` lies on
it: then the scalar product of `z` and `v` vanishes.  At a point off the circle every vector
counts. -/
def IsTangentToDisc (z v : ℂ) : Prop :=
  ‖z‖ = 1 → z.re * v.re + z.im * v.im = 0

/-- The vector `v` at the point `q` is tangent to the part of the boundary of the solid cylinder
through `q`: it is tangent to the side wall if `q` lies on the side wall, and it is horizontal if
`q` lies in the bottom or in the top disc.  At a point in the inside of the cylinder every vector
counts. -/
def IsTangentToCylinder (q v : ℂ × ℝ) : Prop :=
  IsTangentToDisc q.1 v.1 ∧ (q.2 = 0 ∨ q.2 = 1 → v.2 = 0)

/-- The set `T` is a smooth curve in the closed unit disc, transverse to the boundary circle:
near each of its points it is the part in the disc of the zero set of a smooth function whose
differential does not vanish on the vectors tangent to the circle. -/
def IsNeatCurve (T : Set ℂ) : Prop :=
  ∀ p ∈ T, ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
    (∀ q ∈ U, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0) ∧
    T ∩ U = {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0}

/-- The curve `T` is a smoothing with boundary `B`: the set `B` is finite, and `T` is a compact
smooth curve in the closed unit disc, transverse to the boundary circle, which meets the circle
exactly in `B`.  So `T` consists of arcs that join the points of `B` in pairs and of closed
loops, without crossings. -/
def IsSmoothing (B T : Set ℂ) : Prop :=
  B.Finite ∧ IsCompact T ∧ T ⊆ closedBall (0 : ℂ) 1 ∧ IsNeatCurve T ∧ T ∩ sphere (0 : ℂ) 1 = B

/-- The set `C` is a smooth surface in the solid cylinder, transverse to its boundary: near each
of its points it is the part in the cylinder of the zero set of a smooth function whose
differential does not vanish on the vectors tangent to the part of the boundary through the
point. -/
def IsNeatSurface (C : Set (ℂ × ℝ)) : Prop :=
  ∀ p ∈ C, ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
    (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
    C ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0}

/-- The surface `C` is a cobordism from the smoothing `T₀` to the smoothing `T₁`, both with
boundary `B`, placed in the cylinder over the disc: `C` is a compact smooth surface in the solid
cylinder, transverse to its boundary, which meets the bottom disc in `T₀`, the top disc in `T₁`
and the side wall in the vertical segments over the points of `B`. -/
def IsCobordism (B T₀ T₁ : Set ℂ) (C : Set (ℂ × ℝ)) : Prop :=
  IsSmoothing B T₀ ∧ IsSmoothing B T₁ ∧ IsCompact C ∧ C ⊆ solidCylinder ∧ IsNeatSurface C ∧
    (∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ T₀) ∧ (∀ z, (z, (1 : ℝ)) ∈ C ↔ z ∈ T₁) ∧
    ∀ z t, ‖z‖ = 1 → ((z, t) ∈ C ↔ z ∈ B ∧ t ∈ Icc (0 : ℝ) 1)

/-- An isotopy of the solid cylinder that fixes its boundary carries the set `C` to the set
`C'`: there is a smooth family `H s`, for `s` in `[0, 1]`, of diffeomorphisms of the solid
cylinder, with the smooth family `G s` of their inverses, such that every `H s` fixes each point
of the side wall, of the bottom disc and of the top disc, `H 0` is the identity, and `H 1` maps
`C` onto `C'`. -/
def Isotopic (C C' : Set (ℂ × ℝ)) : Prop :=
  ∃ H G : ℝ → ℂ × ℝ → ℂ × ℝ,
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => G x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, MapsTo (H s) solidCylinder solidCylinder ∧
      MapsTo (G s) solidCylinder solidCylinder ∧
      (∀ p ∈ solidCylinder, G s (H s p) = p ∧ H s (G s p) = p) ∧
      ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p) ∧
    (∀ p ∈ solidCylinder, H 0 p = p) ∧ H 1 '' C = C'

/-- Every set is carried to itself by the constant isotopy. -/
theorem Isotopic.refl (C : Set (ℂ × ℝ)) : Isotopic C C := by
  refine ⟨fun _ p => p, fun _ p => p, contDiff_snd.contDiffOn, contDiff_snd.contDiffOn,
    fun s _ => ⟨fun p hp => hp, fun p hp => hp, fun p _ => ⟨rfl, rfl⟩, fun p _ _ => rfl⟩,
    fun p _ => rfl, ?_⟩
  simp only [image_id']

/-- For sets in the solid cylinder the relation is symmetric: the isotopy is run backwards. -/
theorem Isotopic.symm {C C' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (h : Isotopic C C') :
    Isotopic C' C := by
  obtain ⟨H, G, hH, hG, hs, h0, h1⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sub : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  have hG1 : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => ((1 : ℝ) - x.1, G 1 x.2))
      (Icc (0 : ℝ) 1 ×ˢ solidCylinder) :=
    (contDiff_const.sub contDiff_fst).contDiffOn.prodMk
      (hG.comp (f := fun x : ℝ × ℂ × ℝ => ((1 : ℝ), x.2))
        (contDiff_const.prodMk contDiff_snd).contDiffOn fun x hx => ⟨one, hx.2⟩)
  have hGs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => ((1 : ℝ), G (1 - x.1) x.2))
      (Icc (0 : ℝ) 1 ×ˢ solidCylinder) :=
    contDiffOn_const.prodMk
      (hG.comp (f := fun x : ℝ × ℂ × ℝ => ((1 : ℝ) - x.1, x.2))
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun x hx => ⟨sub x.1 hx.1, hx.2⟩)
  refine ⟨fun s p => H (1 - s) (G 1 p), fun s p => H 1 (G (1 - s) p),
    hH.comp hG1 fun x hx => ⟨sub x.1 hx.1, (hs 1 one).2.1 hx.2⟩,
    hH.comp hGs fun x hx => ⟨one, (hs _ (sub x.1 hx.1)).2.1 hx.2⟩,
    fun s hs' => ⟨fun p hp => (hs _ (sub s hs')).1 ((hs 1 one).2.1 hp),
      fun p hp => (hs 1 one).1 ((hs _ (sub s hs')).2.1 hp), fun p hp => ⟨?_, ?_⟩,
      fun p hp hb => ?_⟩, fun p hp => ?_, ?_⟩
  · show H 1 (G (1 - s) (H (1 - s) (G 1 p))) = p
    rw [((hs _ (sub s hs')).2.2.1 _ ((hs 1 one).2.1 hp)).1]
    exact ((hs 1 one).2.2.1 p hp).2
  · show H (1 - s) (G 1 (H 1 (G (1 - s) p))) = p
    rw [((hs 1 one).2.2.1 _ ((hs _ (sub s hs')).2.1 hp)).1]
    exact ((hs _ (sub s hs')).2.2.1 p hp).2
  · have hp1 : G 1 p = p := by
      have := ((hs 1 one).2.2.1 p hp).1
      rwa [(hs 1 one).2.2.2 p hp hb] at this
    show H (1 - s) (G 1 p) = p
    rw [hp1]
    exact (hs _ (sub s hs')).2.2.2 p hp hb
  · show H (1 - 0) (G 1 p) = p
    rw [sub_zero]
    exact ((hs 1 one).2.2.1 p hp).2
  · show (fun p => H (1 - 1) (G 1 p)) '' C' = C
    rw [sub_self, ← h1, image_image]
    have : ∀ p ∈ C, H 0 (G 1 (H 1 p)) = p := fun p hp => by
      rw [((hs 1 one).2.2.1 p (hC hp)).1]
      exact h0 p (hC hp)
    rw [image_congr this, image_id']

/-- The relation is transitive: the two isotopies are composed. -/
theorem Isotopic.trans {C C' C'' : Set (ℂ × ℝ)} (h : Isotopic C C') (h' : Isotopic C' C'') :
    Isotopic C C'' := by
  obtain ⟨H, G, hH, hG, hs, h0, h1⟩ := h
  obtain ⟨H', G', hH', hG', hs', h0', h1'⟩ := h'
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun s p => H' s (H s p), fun s p => G s (G' s p),
    hH'.comp (contDiff_fst.contDiffOn.prodMk hH) fun x hx => ⟨hx.1, (hs _ hx.1).1 hx.2⟩,
    hG.comp (contDiff_fst.contDiffOn.prodMk hG') fun x hx => ⟨hx.1, (hs' _ hx.1).2.1 hx.2⟩,
    fun s hs₁ => ⟨fun p hp => (hs' s hs₁).1 ((hs s hs₁).1 hp),
      fun p hp => (hs s hs₁).2.1 ((hs' s hs₁).2.1 hp), fun p hp => ⟨?_, ?_⟩, fun p hp hb => ?_⟩,
    fun p hp => ?_, ?_⟩
  · show G s (G' s (H' s (H s p))) = p
    rw [((hs' s hs₁).2.2.1 _ ((hs s hs₁).1 hp)).1]
    exact ((hs s hs₁).2.2.1 p hp).1
  · show H' s (H s (G s (G' s p))) = p
    rw [((hs s hs₁).2.2.1 _ ((hs' s hs₁).2.1 hp)).2]
    exact ((hs' s hs₁).2.2.1 p hp).2
  · show H' s (H s p) = p
    rw [(hs s hs₁).2.2.2 p hp hb]
    exact (hs' s hs₁).2.2.2 p hp hb
  · show H' 0 (H 0 p) = p
    rw [h0 p hp]
    exact h0' p hp
  · show (fun p => H' 1 (H 1 p)) '' C = C''
    rw [← h1', ← h1, image_image]

/-- The relation of isotopy on the cobordisms from `T₀` to `T₁`. -/
instance setoid (B T₀ T₁ : Set ℂ) : Setoid {C : Set (ℂ × ℝ) // IsCobordism B T₀ T₁ C} where
  r C C' := Isotopic C.1 C'.1
  iseqv :=
    ⟨fun C => Isotopic.refl C.1, fun {C _} h => h.symm C.2.2.2.2.1,
      fun h h' => h.trans h'⟩

end CylinderCobordism

/-- The **cobordisms in the cylinder over a disc** from the smoothing `T₀` to the smoothing `T₁`,
both with boundary `B`: the compact smooth surfaces `C`, not necessarily oriented or connected,
in the solid cylinder `D × [0, 1]` over the closed unit disc `D`, whose boundary consists of
`T₀` in the bottom disc `D × {0}`, of `T₁` in the top disc `D × {1}` and, in the side wall, of
the vertical segments over the points of `B`.  Two such surfaces are the same cobordism when an
isotopy of the cylinder that fixes its boundary pointwise carries one to the other.

See more: bar-natan-tangles-cobordisms p.9
See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.9
Convention: only the smooth case, for the closed unit disc of `ℂ`; "properly embedded" is read as transverse to the wall, the two discs and the corner circles; an isotopy is a smooth family of diffeomorphisms of the cylinder; the type is empty unless `T₀` and `T₁` are smoothings with boundary `B`. -/
def CylinderCobordism (B T₀ T₁ : Set ℂ) : Type :=
  Quotient (CylinderCobordism.setoid B T₀ T₁)

namespace CylinderCobordism

/-- The cobordism in the cylinder over the disc that the surface `C` is, up to isotopy. -/
def mk {B T₀ T₁ : Set ℂ} (C : Set (ℂ × ℝ)) (h : IsCobordism B T₀ T₁ C) :
    CylinderCobordism B T₀ T₁ :=
  Quotient.mk _ ⟨C, h⟩

end CylinderCobordism

end BarNatan
