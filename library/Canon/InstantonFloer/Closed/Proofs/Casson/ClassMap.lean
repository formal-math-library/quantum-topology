/-
The classes of the critical connections of a word of layers as the meetings of two sides.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CriticalGauge
import Canon.InstantonFloer.Closed.Proofs.Casson.IrreducibleSides
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTwist
import Canon.InstantonFloer.Closed.Proofs.Casson.SpaceChange
import Canon.InstantonFloer.Closed.Proofs.Casson.StabilisedMeetings
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade

/-!
# The class map

With the data of the layers first in a space of perturbations, the critical points of their times
are the critical connections of the layers.  As soon as these have tuples on the free generators
of the first side, which give meetings, are irreducible with the connection, take all meetings and
determine the class up to conjugation, the irreducible classes are the irreducible meetings.

## Main results

* `FarTopology.InstantonClosed.mem_criticalSet_firstTerms_iff`: the critical connections.
* `FarTopology.InstantonClosed.exists_classRep`: the classes as meetings.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_rightTuple_of_above`: levels above the
  layers come from the second side.
-/

noncomputable section

open InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed

open Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o' : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o'}

/-- **Critical points of layer times** are the critical connections of the layers. -/
theorem mem_criticalSet_firstTerms_iff [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {g N : ℕ} (C : CollarLayers o g) (T : Fin N → SU2Rep.TwistCurve g) (P : PerturbationFamily e)
    (hdata : ∀ k : Fin N,
      P.data k = (C.isLayer_layerMap e (T k) (layerHeight k)).datum)
    (s : Fin N → ℝ) (A : Form M) :
    A ∈ criticalSet P (firstTerms P N s) ↔ C.IsLayerCritical e T s A := by
  have hsum : ∀ a x, vectorField P (firstTerms P N s) A a x =
      starCurvature e A a x + ∑ k : Fin N, s k • P.grad k A a x := fun a x => by
    simp [vectorField, gradient_firstTerms]
  constructor
  · rintro ⟨hA, h0⟩
    refine ⟨hA, fun k => P.grad k A, fun k => by simpa only [hdata] using P.isGradient k A hA,
      fun a x => ?_⟩
    rw [← hsum, h0]
    rfl
  · rintro ⟨hA, ν, hν, he⟩
    refine ⟨hA, funext fun a => funext fun x => ?_⟩
    have h : ∀ k : Fin N, P.grad k A = ν k := fun k =>
      eq_of_isGradient (by simpa only [hdata] using P.isGradient k A hA) (hν k)
    simp only [hsum, h, he, Pi.zero_apply]

section Classes

variable {P : PerturbationFamily e} {π : P.Element} {g : ℕ}
  {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}

/-- **The irreducible classes as meetings**, from a tuple of each critical connection on the first
side: it gives a meeting, is irreducible with the connection, changes by conjugation under gauge
transformations, determines the class, and every irreducible meeting has one.  The tuple of every
point is conjugate to that of its class. -/
theorem exists_classRep (hf : IsSurfaceMap f) (hh : IsSurfaceMap h) (hinj : Function.Injective h)
    (S : Form M → SUTwoTuple (Fin g) → Prop)
    (hex : ∀ A ∈ criticalSet P π, ∃ x, S A x)
    (hmeet : ∀ A ∈ criticalSet P π, ∀ x, S A x → ∃ y, f x = h y)
    (hirr : ∀ A ∈ criticalSet P π, ∀ x, S A x → (IsIrreducible e A ↔ IsIrreducibleTuple x))
    (hgauge : ∀ A ∈ criticalSet P π, ∀ u ∈ gaugeGroup M, ∀ x x', S A x →
      S (gaugeTransform e u A) x' → ∃ k, conjugate k x = x')
    (hclass : ∀ A ∈ criticalSet P π, ∀ B ∈ criticalSet P π, ∀ x x' k, S A x → S B x' →
      conjugate k x = x' → ∃ u ∈ gaugeGroup M, B = gaugeTransform e u A)
    (hreal : ∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y → f x = h y →
      ∃ A ∈ criticalSet P π, ∃ x' k, S A x' ∧ conjugate k x = x') :
    ∃ rep : IrreducibleCriticalClass P π → SUTwoTuple (Fin g) × SUTwoTuple (Fin g),
      (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
        f (rep a).1 = h (rep a).2) ∧
      (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y → f x = h y →
        ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
      ∀ (A : IrreducibleCriticalPoint P π) x, S A.1 x →
        ∃ k, conjugate k x = (rep (IrreducibleCriticalClass.mk A)).1 := by
  have hrep : ∀ a : IrreducibleCriticalClass P π, ∃ (B : IrreducibleCriticalPoint P π)
      (p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g)), IrreducibleCriticalClass.mk B = a ∧
        S B.1 p.1 ∧ IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧ f p.1 = h p.2 := by
    rintro ⟨c, B, rfl⟩
    obtain ⟨x, hx⟩ := hex B.1 B.2.1
    obtain ⟨y, hy⟩ := hmeet B.1 B.2.1 x hx
    have hxi := (hirr B.1 B.2.1 x hx).1 B.2.2
    exact ⟨B, (x, y), rfl, hx, hxi,
      (hh.isIrreducibleTuple_iff y).1 (hy ▸ (hf.isIrreducibleTuple_iff x).2 hxi), hy⟩
  choose B p hB hS hx hy he using hrep
  refine ⟨p, fun a => ⟨hx a, hy a, he a⟩, fun x y hxi hyi hxy => ?_, fun A x hSx => ?_⟩
  swap
  · obtain ⟨u, hu, hue⟩ := exists_gauge_of_mk_eq P π (hB (IrreducibleCriticalClass.mk A)).symm
    exact hgauge A.1 A.2.1 u hu x _ hSx (by rw [← hue]; exact hS _)
  obtain ⟨A, hA, x', k, hS', hk⟩ := hreal x y hxi hyi hxy
  have hAi : IsIrreducible e A := (hirr A hA x' hS').2 (by
    rw [← hk]
    exact hxi.conj k)
  set a := IrreducibleCriticalClass.mk (⟨A, hA, hAi⟩ : IrreducibleCriticalPoint P π)
  obtain ⟨u, hu, hue⟩ := exists_gauge_of_mk_eq P π (hB a).symm
  obtain ⟨l, hl⟩ := hgauge A hA u hu x' (p a).1 hS' (by rw [← hue]; exact hS a)
  have hkl : conjugate (l * k) x = (p a).1 := by
    rw [← hl, ← hk]
    funext i
    simp [conjugate, mul_assoc]
  refine ⟨a, ⟨l * k, hkl, hinj ?_⟩, fun a' h' => ?_⟩
  · rw [hh.map_conjugate, ← hxy, ← hf.map_conjugate, hkl, he]
  · obtain ⟨m, hm, -⟩ := h'
    obtain ⟨w, hw, hwe⟩ := hclass A hA (B a').1 (B a').2.1 x' (p a').1 (m * k⁻¹) hS' (hS a') (by
      rw [← hm, ← hk]
      funext i
      simp [conjugate, mul_assoc])
    rw [← hB a']
    exact Subtype.ext (Quot.sound ⟨w, hw, hwe⟩).symm

end Classes

/-- Restriction along words which generate is injective. -/
theorem restriction_injective {g : ℕ} {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Subgroup.closure (Set.range w) = ⊤) : Function.Injective (restriction w) := by
  intro x y h
  have : FreeGroup.lift x = FreeGroup.lift y :=
    MonoidHom.eq_of_eqOn_top (hw ▸ MonoidHom.eqOn_closure fun z hz => by
      obtain ⟨j, rfl⟩ := hz
      exact congrFun h j)
  funext i
  simpa using DFunLike.congr_fun this (FreeGroup.of i)

namespace Casson.CollarLayers

variable {o : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g) {A : Form M}

/-- The tuple `x` is that of the flat connection `A` on the free generators of the first side. -/
def IsLeftTuple (e : OrientedFrame o') (A : Form M) (x : SUTwoTuple (Fin g)) : Prop :=
  ∃ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e A Subtype.val τ ∧ C.leftTuple τ = x

omit [MeasurableSpace M] [BorelSpace M] in
/-- A connection which is flat about the first side has a tuple there. -/
theorem exists_isLeftTuple (hA : IsConnection A)
    (hflat : ∀ y ∈ C.below (1 / 2), ∀ a, starCurvature e A a y = 0) :
    ∃ x, C.IsLeftTuple e A x := by
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat (e := e) hA
    (continuous_subtype_val (p := (· ∈ C.U))) fun p =>
      Filter.mem_of_superset ((C.isOpen_below (by norm_num)).mem_nhds (Or.inl p.2)) hflat
  exact ⟨_, τ, hτ, rfl⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A gauge transformation conjugates the tuple. -/
theorem IsLeftTuple.exists_conjugate (hA : IsConnection A)
    (hflat : ∀ y ∈ C.below (1 / 2), ∀ a, starCurvature e A a y = 0) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup M) {x x' : SUTwoTuple (Fin g)} (hx : C.IsLeftTuple e A x)
    (hx' : C.IsLeftTuple e (gaugeTransform e u A) x') : ∃ k, conjugate k x = x' := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  obtain ⟨τ', hτ', rfl⟩ := hx'
  obtain ⟨k, hk⟩ := exists_unitary_eq hu.2
  have hku : (fun y => (k y : ℍ[ℝ])) = u := funext hk
  refine ⟨(unitaryMatrix (k (C.inclusion C.base : M)))⁻¹, ?_⟩
  rw [leftTuple_eq_of_gaugeTransform hA (fun y hy => Filter.mem_of_superset
    ((C.isOpen_below (by norm_num)).mem_nhds (Or.inl hy)) hflat) (k := k) (hku.symm ▸ hu)
    (by rw [hku]) hτ hτ']
  funext i
  simp [conjugate, map_inv]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **A level above the layers comes from the second side**: where the connection is flat above a
height, the tuple of a higher level is the restriction of a tuple of the second side. -/
theorem exists_rightTuple_of_above [T2Space M] (hA : IsConnection A) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hflat : ∀ y ∈ C.above a, ∀ c, starCurvature e A c y = 0)
    {τ : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, b)) τ) :
    ∃ y : SUTwoTuple (Fin g), C.levelTuple τ = restriction C.rightWord y := by
  obtain ⟨r, hr, -⟩ := C.exists_raise ha hab
  obtain ⟨τA, hτA⟩ := exists_isFlatTransport_of_flat (e := e) hA
    (continuous_subtype_val (p := (· ∈ C.above a))) fun p =>
      Filter.mem_of_superset ((C.isOpen_above a).mem_nhds p.2) hflat
  have hf : IsFlatTransport e A (fun p => C.collar (p, b))
      ((τA.comap r).comap C.rightInclusion) := by
    convert (hτA.comap r).comap C.rightInclusion using 1
    exact funext fun p => (hr p).symm
  have hflat' : ∀ p, ∀ᶠ y in nhds (C.collar (p, b)), ∀ c, starCurvature e A c y = 0 := fun p =>
    Filter.mem_of_superset ((C.isOpen_above a).mem_nhds ((C.collar_mem_above ha).2 hab)) hflat
  rw [hτ.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)) hflat' hf]
  exact ⟨C.rightTuple (τA.comap r), C.levelTuple_comap C.freeRight C.rightWord (τA.comap r)
    C.rightInclusion rfl fun j => C.freeRight.apply_symm_apply _⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Conjugation commutes with restriction. -/
theorem conjugate_restriction (w : Fin g × Fin 2 → FreeGroup (Fin g))
    (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) (y : SUTwoTuple (Fin g)) :
    conjugate k (restriction w y) = restriction w (conjugate k y) :=
  (wordMap_conjugate w k y).symm

/-- **Irreducibility is seen on the first side**, when the loops of the surface generate the
second side. -/
theorem IsLayerCritical.isIrreducible_iff_of_isLeftTuple [T2Space M] [CompactSpace M]
    {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ} (hA : C.IsLayerCritical e T s A)
    (hV : Subgroup.closure (Set.range C.rightWord) = ⊤) {x : SUTwoTuple (Fin g)}
    (hx : C.IsLeftTuple e A x) : IsIrreducible e A ↔ IsIrreducibleTuple x := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  exact hA.isIrreducible_iff_isIrreducibleTuple hτ hV

/-- **Connections with conjugate tuples differ by a gauge transformation.** -/
theorem IsLayerCritical.exists_gauge_of_conjugate [T2Space M] [CompactSpace M]
    {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ} {B : Form M}
    (hA : C.IsLayerCritical e T s A) (hB : C.IsLayerCritical e T s B)
    (hV : Subgroup.closure (Set.range C.rightWord) = ⊤) {x x' : SUTwoTuple (Fin g)}
    (hx : C.IsLeftTuple e A x) (hx' : C.IsLeftTuple e B x')
    {k : Matrix.specialUnitaryGroup (Fin 2) ℂ} (hk : conjugate k x = x') :
    ∃ G ∈ gaugeGroup M, B = gaugeTransform e G A := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  obtain ⟨τ', hτ', rfl⟩ := hx'
  obtain ⟨c, hc⟩ := unitaryMatrix_surjective k⁻¹
  obtain ⟨G, hG, -, hGA⟩ := hA.exists_gaugeTransform_of_leftTuple hB hV hτ hτ' c
    (funext fun i => by
      rw [← congrFun hk i]
      simp [conjugate, map_inv, hc])
  exact ⟨_, hG, hGA⟩

/-- The times of the layers with the signs of the bands. -/
def signedTimes (e : OrientedFrame o') (T : Fin N → SU2Rep.TwistCurve g) (u : Fin N → ℝ) :
    Fin N → ℝ :=
  fun k => C.bandSign e (T k) * u k

/-- **The irreducible classes of the times of layers are the irreducible meetings**, given the
connection of each meeting.  The tuple of every point is conjugate to that of its class. -/
theorem exists_classRep_of_layers [T2Space M] [CompactSpace M]
    (hp : IsSplittingPair C.leftWord C.rightWord) (T : Fin N → SU2Rep.TwistCurve g)
    (P : PerturbationFamily e)
    (hdata : ∀ k : Fin N,
      P.data k = (C.isLayer_layerMap e (T k) (layerHeight k)).datum)
    (u : Fin N → ℝ)
    (hreal : ∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
      layerWord T u (restriction C.leftWord x) = restriction C.rightWord y →
        ∃ A, C.IsLayerCritical e T (C.signedTimes e T u) A ∧
          ∃ x' k, C.IsLeftTuple e A x' ∧ conjugate k x = x') :
    ∃ rep : IrreducibleCriticalClass P (firstTerms P N (C.signedTimes e T u)) →
        SUTwoTuple (Fin g) × SUTwoTuple (Fin g),
      (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
        layerWord T u (restriction C.leftWord (rep a).1) = restriction C.rightWord (rep a).2) ∧
      (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
        layerWord T u (restriction C.leftWord x) = restriction C.rightWord y →
          ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
      ∀ (A : IrreducibleCriticalPoint P (firstTerms P N (C.signedTimes e T u))) x,
        C.IsLeftTuple e A.1 x →
          ∃ k, conjugate k x = (rep (IrreducibleCriticalClass.mk A)).1 := by
  have hcrit := mem_criticalSet_firstTerms_iff C T P hdata (C.signedTimes e T u)
  have hflat : ∀ {A}, C.IsLayerCritical e T (C.signedTimes e T u) A →
      ∀ y ∈ C.below (1 / 2), ∀ a, starCurvature e A a y = 0 :=
    fun hA y hy a => hA.starCurvature_eq_zero_below hy a
  refine exists_classRep (f := layerWord T u ∘ restriction C.leftWord)
    (isSurfaceMap_layerWord T u (isSurfaceMap_restriction hp.closure_range_left hp.relator_left))
    (isSurfaceMap_restriction hp.closure_range_right hp.relator_right)
    (restriction_injective hp.closure_range_right) (C.IsLeftTuple e)
    (fun A hA => C.exists_isLeftTuple hA.1 (hflat ((hcrit A).1 hA))) (fun A hA x hx => ?_)
    (fun A hA x hx =>
      ((hcrit A).1 hA).isIrreducible_iff_of_isLeftTuple C hp.closure_range_right hx)
    (fun A hA G hG x x' hx hx' =>
      hx.exists_conjugate C hA.1 (hflat ((hcrit A).1 hA)) hG hx')
    (fun A hA B hB x x' k hx hx' hk => ((hcrit A).1 hA).exists_gauge_of_conjugate C
      ((hcrit B).1 hB) hp.closure_range_right hx hx' hk)
    fun x y hx hy he => by
      obtain ⟨A, hA, h⟩ := hreal x y hx hy he
      exact ⟨A, (hcrit A).2 hA, h⟩
  have hL := (hcrit A).1 hA
  obtain ⟨τU, hτU, rfl⟩ := hx
  have hj : ∀ h : ℝ, Continuous fun p => C.collar (p, h) := fun h =>
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  have h0 : ∀ p : C.surface, ∀ᶠ y in nhds (C.collar (p, 0)), ∀ a, starCurvature e A a y = 0 :=
    fun p => Filter.mem_of_superset ((C.isOpen_below (by norm_num)).mem_nhds
      ((C.collar_mem_below (by norm_num)).2 (by norm_num))) (hflat hL)
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport hA.1 (hj 0) h0
  have hN : ∀ p : C.surface,
      ∀ᶠ y in nhds (C.collar (p, 2 * (N : ℝ))), ∀ a, starCurvature e A a y = 0 := fun p => by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simpa using h0 p
    · have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hpos
      exact Filter.mem_of_superset ((C.isOpen_above (2 * (N : ℝ) - 1 / 2)).mem_nhds
        ((C.collar_mem_above (by linarith)).2 (by linarith)))
          fun y hy a => hL.starCurvature_eq_zero_above hy a
  obtain ⟨τ', hτ'⟩ := exists_isFlatTransport hA.1 (hj _) hN
  obtain ⟨k, hk⟩ :=
    hL.exists_conjugate_layerWord C (by norm_num) (by linarith) hτ hτ'
  have hu' : (fun i => C.bandSign e (T i) * C.signedTimes e T u i) = u := funext fun i => by
    rw [signedTimes, ← mul_assoc, bandSign_mul_self, one_mul]
  rw [hu', C.levelTuple_eq_restriction_left hA.1 h0 hτ hτU] at hk
  obtain ⟨y, hy⟩ : ∃ y, C.levelTuple τ' = restriction C.rightWord y := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · obtain ⟨τV, hτV⟩ := exists_isFlatTransport_of_flat (e := e) hA.1
        (continuous_subtype_val (p := (· ∈ C.V))) fun z =>
          Filter.Eventually.of_forall fun z c => hL.starCurvature_eq_zero (fun k => k.elim0) c
      have hτ0 : IsFlatTransport e A (fun p => C.collar (p, 0)) τ' := by simpa using hτ'
      exact ⟨_, C.levelTuple_eq_restriction_right hA.1 h0 hτ0 hτV⟩
    · have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hpos
      exact C.exists_rightTuple_of_above hA.1 (a := 2 * (N : ℝ) - 1 / 2) (by linarith)
        (by linarith) (fun z hz c => hL.starCurvature_eq_zero_above hz c) hτ'
  exact ⟨conjugate k y, by rw [Function.comp_apply, hk, hy, conjugate_restriction]⟩

end Casson.CollarLayers

end FarTopology.InstantonClosed
