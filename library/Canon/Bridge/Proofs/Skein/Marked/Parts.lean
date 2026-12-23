/-
Framed curves lying on given bands, their motions, and fields pushed along bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Fields
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# Framed curves on given bands

The loops and the arcs of a system of framed curves of `(F, B)` are kept apart when the loops
lie in a set of interior points and the arcs in a set disjoint from it.  They can then be moved
separately, each inside its own set.

## Main definitions and results

* `Skein.MarkedBridge.IsLoopsIn`, `Skein.MarkedBridge.IsArcsIn`: the two parts.
* `Skein.MarkedBridge.LoopMove`, `Skein.MarkedBridge.ArcMove`: one smooth motion of a part.
* `Skein.MarkedBridge.isIsotopic_of_moves`: motions of the parts give an isotopy.
* `Skein.MarkedBridge.contMDiffOn_field`, `Skein.MarkedBridge.arcVelocity_comp`,
  `Skein.MarkedBridge.linearIndependent_plane`: curves and fields on one band.
-/

noncomputable section

open Set Canon Canon.Skein Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Curves and fields on one band -/

/-- The differential of a band along a smooth field of parameters is a smooth field. -/
theorem contMDiffOn_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ × ℝ → F × ℝ} {s : Set (ℝ × ℝ)}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g s) (hs : UniqueDiffOn ℝ s)
    {γ V : W → ℝ × ℝ} {D : Set W} (hγ : ContDiffOn ℝ ∞ γ D) (hV : ContDiffOn ℝ ∞ V D)
    (hm : MapsTo γ D s) :
    ContMDiffOn 𝓘(ℝ, W) thickeningModel.tangent ∞
      (fun x => (⟨g (γ x), mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g s (γ x) (V x)⟩ :
        FramedPoint F)) D := by
  have h1 : ContMDiffOn 𝓘(ℝ, W) (𝓘(ℝ, ℝ × ℝ)).tangent ∞
      (fun x => atPoint 𝓘(ℝ, ℝ × ℝ) (γ x) (V x)) D := fun x hx =>
    Bundle.contMDiffWithinAt_totalSpace.2
      ⟨(hγ x hx).contMDiffWithinAt, by simpa using (hV x hx).contMDiffWithinAt⟩
  exact (hg.contMDiffOn_tangentMapWithin le_rfl hs.uniqueMDiffOn).comp h1 hm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of an annulus has every whole number as a period. -/
theorem mfderiv_band_add_int {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (k : ℤ) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g (p.1 + k, p.2) v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v := by
  have hp : p + ((k : ℝ), (0 : ℝ)) = (p.1 + k, p.2) := by ext <;> simp
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g (p + ((k : ℝ), (0 : ℝ))) from
    hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (f := fun q : ℝ × ℝ => q + ((k : ℝ), (0 : ℝ))) p
      ((hasFDerivAt_id p).add_const ((k : ℝ), (0 : ℝ))).hasMFDerivAt).mfderiv
  rw [show (g ∘ fun q : ℝ × ℝ => q + ((k : ℝ), (0 : ℝ))) = g from funext fun q => by
    show g (q + _) = g q
    rw [show q + ((k : ℝ), (0 : ℝ)) = (q.1 + k, q.2) by ext <;> simp,
      apply_add_int_of_periodic hper]] at h
  rw [← hp]
  exact (DFunLike.congr_fun h v).symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of an annulus has its period. -/
theorem mfderiv_band_add_one {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g (p.1 + 1, p.2) v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v := by
  exact (Int.cast_one (R := ℝ)) ▸ mfderiv_band_add_int hg hper 1 p v

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a rectangle in the coordinates of the parameters. -/
theorem band_apply (g : ℝ × ℝ → F × ℝ) (p v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p v : Vec3) =
      v.1 • bandVel g p + v.2 • bandAcross g p := by
  let D : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p
  show D v = v.1 • D (1, 0) + v.2 • D (0, 1)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of an annulus in the coordinates of the parameters. -/
theorem loop_apply (g : ℝ × ℝ → F × ℝ) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v : Vec3) =
      v.1 • loopVel g p + v.2 • loopAcross g p := by
  let D : ℝ × ℝ →L[ℝ] Vec3 := mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p
  show D v = v.1 • D (1, 0) + v.2 • D (0, 1)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a curve on a rectangle. -/
theorem arcVelocity_comp {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun x => g (γ x)) t = (derivWithin γ (Icc 0 1) t).1 • bandVel g (γ t) +
      (derivWithin γ (Icc 0 1) t).2 • bandAcross g (γ t) := by
  rw [arcVelocity, show (fun x => g (γ x)) = g ∘ γ from rfl,
    mfderivWithin_comp t ((hg _ (hm ht)).mdifferentiableWithinAt (by simp))
      (hγ.differentiableOn (by simp) t ht).mdifferentiableWithinAt hm
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin]
  exact band_apply g (γ t) _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a curve on an annulus. -/
theorem curveVelocity_comp_band {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    (curveVelocity thickeningModel (fun x => g (γ x)) t : Vec3) =
      (deriv γ t).1 • loopVel g (γ t) + (deriv γ t).2 • loopAcross g (γ t) := by
  rw [curveVelocity, show (fun x => g (γ x)) = g ∘ γ from rfl,
    mfderiv_comp t (hg.mdifferentiableAt (by simp)) hγ.mdifferentiableAt, mfderiv_eq_fderiv]
  exact loop_apply g (γ t) _

/-- A vector of the plane of two vectors and one with a component off it, or off the first
vector inside it, are independent. -/
theorem linearIndependent_plane {A B X : Vec3} (h : LinearIndependent ℝ ![A, B, X])
    {v w : ℝ × ℝ} {z : ℝ} (hv : v ≠ 0) (h' : v.1 * w.2 - v.2 * w.1 ≠ 0 ∨ z ≠ 0) :
    LinearIndependent ℝ ![v.1 • A + v.2 • B, w.1 • A + w.2 • B + z • X] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [Fintype.linearIndependent_iff] at h
  have hs := h ![a * v.1 + b * w.1, a * v.2 + b * w.2, b * z] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hab]
    module)
  have h1 : a * v.1 + b * w.1 = 0 := hs 0
  have h2 : a * v.2 + b * w.2 = 0 := hs 1
  have h3 : b * z = 0 := hs 2
  have hb : b = 0 := by
    rcases h' with hc | hz
    · refine (mul_eq_zero.1 ?_).resolve_right hc
      linear_combination v.1 * h2 - v.2 * h1
    · exact (mul_eq_zero.1 h3).resolve_right hz
  subst hb
  refine ⟨?_, rfl⟩
  by_contra ha
  exact hv (Prod.ext (by simpa [ha] using h1) (by simpa [ha] using h2))

/-- The images of two independent vectors under an injective map are independent. -/
theorem linearIndependent_pair_of_injective {D : ℝ × ℝ →L[ℝ] Vec3} (hD : Injective D)
    {v w : ℝ × ℝ} (h : v.1 * w.2 - v.2 * w.1 ≠ 0) : LinearIndependent ℝ ![D v, D w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [← map_smul, ← map_smul, ← map_add] at hab
  have h0 := hD (hab.trans (map_zero D).symm)
  have h1 : a * v.1 + b * w.1 = 0 := congrArg Prod.fst h0
  have h2 : a * v.2 + b * w.2 = 0 := congrArg Prod.snd h0
  exact ⟨(mul_eq_zero.1 (by linear_combination w.2 * h1 - w.1 * h2 :
      a * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination v.1 * h2 - v.2 * h1 :
      b * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h⟩

/-! ### The two parts -/

/-- Framed loops inside a set. -/
structure IsLoopsIn (K : Set (F × ℝ)) {n : ℕ} (loop : Fin n → ℝ → FramedPoint F) : Prop where
  loops : IsFramedLinkBand loop
  mem : ∀ i t, (loop i t).proj ∈ K

/-- Framed arcs inside a set, with upward transversal ends over `B`. -/
structure IsArcsIn (B : Set F) (K : Set (F × ℝ)) {m : ℕ}
    (arc : Fin m → ℝ → FramedPoint F) : Prop where
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1)
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j ∧ s = t
  mem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj ∈ K
  interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (arc i t).proj.1
  end_boundary : ∀ i b, (𝓡∂ 2).IsBoundaryPoint (arc i (endTime b)).proj.1
  end_mem : ∀ i b, (arc i (endTime b)).proj.1 ∈ B
  transverse : ∀ i b, (arcVelocity (fun u => (arc i u).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (arc i u).proj) t, (arc i t).vector]
  vertical : ∀ i b, ∃ c > (0 : ℝ), (arc i (endTime b)).vector = (0, c)

variable {B : Set F} {K K' : Set (F × ℝ)} {n m : ℕ}

/-- Loops among interior points and arcs apart from them form a system of framed curves. -/
theorem isMarkedCurves_of_parts (hd : Disjoint K K')
    (hK : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1) {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (hl : IsLoopsIn K loop) (ha : IsArcsIn B K' arc) :
    IsMarkedCurves B loop arc where
  loops := hl.loops
  smooth := ha.smooth
  injective := ha.injective
  disjoint i j s t ht := hd.ne_of_mem (hl.mem i s) (ha.mem j t ht)
  loop_interior i t := hK _ (hl.mem i t)
  arc_interior := ha.interior
  end_boundary := ha.end_boundary
  end_mem := ha.end_mem
  transverse := ha.transverse
  independent := ha.independent
  vertical := ha.vertical

/-- Arcs which agree on the interval are arcs together. -/
theorem IsArcsIn.congr {arc arc' : Fin m → ℝ → FramedPoint F} (h : IsArcsIn B K arc)
    (e : ∀ i, EqOn (arc' i) (arc i) (Icc 0 1)) : IsArcsIn B K arc' := by
  have hend : ∀ i b, arc' i (endTime b) = arc i (endTime b) := fun i b =>
    e i (by cases b <;> simp [endTime])
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc' i u).proj) t =
      arcVelocity (fun u => (arc i u).proj) t := fun i t ht => by
    exact DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
      (f := fun u => (arc i u).proj) (f₁ := fun u => (arc' i u).proj) (x := t) (s := Icc 0 1)
      (fun x hx => congrArg (fun p : FramedPoint F => p.proj) (e i hx))
      (congrArg (fun p : FramedPoint F => p.proj) (e i ht))) (1 : ℝ)
  refine ⟨fun i => (h.smooth i).congr (e i), fun i j s hs t ht hst => ?_, fun i t ht => ?_,
    fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_,
    fun i b => ?_⟩
  · exact h.injective i j s hs t ht (by rw [← e i hs, ← e j ht]; exact hst)
  · rw [e i ht]; exact h.mem i t ht
  · rw [e i (Ioo_subset_Icc_self ht)]; exact h.interior i t ht
  · rw [hend]; exact h.end_boundary i b
  · rw [hend]; exact h.end_mem i b
  · rw [hvel i _ (by cases b <;> simp [endTime])]; exact h.transverse i b
  · rw [hvel i t ht, e i ht]; exact h.independent i t ht
  · rw [hend]; exact h.vertical i b

variable (B K) in
/-- One smooth motion of arcs inside a set. -/
def ArcMove (A A' : Fin m → ℝ → FramedPoint F) : Prop :=
  ∃ Ψ : Fin m → ℝ × ℝ → FramedPoint F,
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IsArcsIn B K fun i t => Ψ i (s, t)) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = A i t) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = A' i t

variable (K) in
/-- One smooth motion of loops inside a set. -/
def LoopMove (L L' : Fin n → ℝ → FramedPoint F) : Prop :=
  ∃ Φ : Fin n → ℝ × ℝ → FramedPoint F,
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) (Icc 0 1 ×ˢ univ)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IsLoopsIn K fun i t => Φ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = L i t) ∧ ∀ i t, Φ i (1, t) = L' i t

/-- Motions of arcs join arcs to arcs. -/
theorem isArcsIn_iff_of_moves {A A' : Fin m → ℝ → FramedPoint F}
    (h : Relation.EqvGen (ArcMove B K) A A') : IsArcsIn B K A ↔ IsArcsIn B K A' := by
  induction h with
  | rel x y h =>
    obtain ⟨Ψ, -, hin, h0, h1⟩ := h
    exact ⟨fun _ => (hin 1 (by simp)).congr fun i t ht => (h1 i t ht).symm,
      fun _ => (hin 0 (by simp)).congr fun i t ht => (h0 i t ht).symm⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Motions of loops join loops to loops. -/
theorem isLoopsIn_iff_of_moves {L L' : Fin n → ℝ → FramedPoint F}
    (h : Relation.EqvGen (LoopMove K) L L') : IsLoopsIn K L ↔ IsLoopsIn K L' := by
  induction h with
  | rel x y h =>
    obtain ⟨Φ, -, hin, h0, h1⟩ := h
    have e0 : (fun i t => Φ i (0, t)) = x := funext fun i => funext fun t => h0 i t
    have e1 : (fun i t => Φ i (1, t)) = y := funext fun i => funext fun t => h1 i t
    exact ⟨fun _ => e1 ▸ hin 1 (by simp), fun _ => e0 ▸ hin 0 (by simp)⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- **Motions of the parts give an isotopy.** -/
theorem isIsotopic_of_moves (hd : Disjoint K K') (hK : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    {L L' : Fin n → ℝ → FramedPoint F} {A A' : Fin m → ℝ → FramedPoint F}
    (hL : IsLoopsIn K L) (hA : IsArcsIn B K' A) (h : IsMarkedCurves B L A)
    (h' : IsMarkedCurves B L' A') (hl : Relation.EqvGen (LoopMove K) L L')
    (ha : Relation.EqvGen (ArcMove B K') A A') :
    (⟨n, m, L, A, h⟩ : MarkedCurves F B).IsIsotopic ⟨n, m, L', A', h'⟩ := by
  have hA' : IsArcsIn B K' A' := (isArcsIn_iff_of_moves ha).1 hA
  have arcs : ∀ A A' : Fin m → ℝ → FramedPoint F, Relation.EqvGen (ArcMove B K') A A' →
      ∀ (hA : IsArcsIn B K' A) (hA' : IsArcsIn B K' A'),
      (⟨n, m, L, A, isMarkedCurves_of_parts hd hK hL hA⟩ : MarkedCurves F B).IsIsotopic
        ⟨n, m, L, A', isMarkedCurves_of_parts hd hK hL hA'⟩ := by
    intro A A' ha
    induction ha with
    | rel x y hxy =>
      intro hx hy
      obtain ⟨Ψ, hΨ, hin, h0, h1⟩ := hxy
      refine .rel _ _ (MarkedCurves.IsStep.of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _)
        (fun _ => false) (Φ := fun i p => L i p.2) (Ψ := Ψ)
        (fun i => ((hL.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn) hΨ
        (fun s hs => isMarkedCurves_of_parts hd hK hL (hin s hs)) (fun i t => rfl) h0
        (fun i t => rfl) fun i t ht => ?_)
      simpa using h1 i t ht
    | refl x => exact fun _ _ => .refl _
    | symm x y _ ih => exact fun hx hy => .symm _ _ (ih hy hx)
    | trans x y z hxy _ ih ih' =>
      exact fun hx hz =>
        let hy := (isArcsIn_iff_of_moves hxy).1 hx
        .trans _ _ _ (ih hx hy) (ih' hy hz)
  have loops : ∀ L L' : Fin n → ℝ → FramedPoint F, Relation.EqvGen (LoopMove K) L L' →
      ∀ (hL : IsLoopsIn K L) (hL' : IsLoopsIn K L'),
      (⟨n, m, L, A', isMarkedCurves_of_parts hd hK hL hA'⟩ : MarkedCurves F B).IsIsotopic
        ⟨n, m, L', A', isMarkedCurves_of_parts hd hK hL' hA'⟩ := by
    intro L L' hl
    induction hl with
    | rel x y hxy =>
      intro hx hy
      obtain ⟨Φ, hΦ, hin, h0, h1⟩ := hxy
      refine .rel _ _ (MarkedCurves.IsStep.of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _)
        (fun _ => false) (Φ := Φ) (Ψ := fun i p => A' i p.2) hΦ
        (fun i => (hA'.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
        (fun s hs => isMarkedCurves_of_parts hd hK (hin s hs) hA') h0 (fun i t _ => rfl)
        (fun i t => ?_) fun i t ht => rfl)
      simpa using h1 i t
    | refl x => exact fun _ _ => .refl _
    | symm x y _ ih => exact fun hx hy => .symm _ _ (ih hy hx)
    | trans x y z hxy _ ih ih' =>
      exact fun hx hz =>
        let hy := (isLoopsIn_iff_of_moves hxy).1 hx
        .trans _ _ _ (ih hx hy) (ih' hy hz)
  exact .trans _ _ _ (arcs A A' ha hA hA') (loops L L' hl hL ((isLoopsIn_iff_of_moves hl).1 hL))

end Skein.MarkedBridge
