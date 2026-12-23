/-
The classes of the colours of the standard surface by tuples.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TupleClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Domain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Meridians
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The colours of the standard surface

The last level of the tower is the standard surface.  With a bundle on a space and a loop of
every holonomy, the colours by tuples give on it exactly the classes that extend over the
standard handlebody, each from `#G` times its mass many tuples: the surface projects onto the
domain, whose classes are those of the handlebody.

## Main results

* `FusionFieldTheory.Handles.range_classPullback_carrierShadow`.
* `FusionFieldTheory.Handles.range_carrierColour_and_card`: **the classes of the colours.**
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Function Manifold3
open Surface.StandardModel

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ} {G : Type} [Group G]

/-- The level zero of the height is the standard surface. -/
theorem height_eq_zero_iff {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (q : EuclideanSpace ℝ (Fin 3)) : Tower.height g lam q = 0 ↔ q ∈ carrier g := by
  rw [Tower.height, div_eq_zero_iff,
    or_iff_left (zero_lt_one.trans_le (Tower.one_le_weight hlam _ _)).ne', sub_eq_zero]
  rfl

/-- Homotopic maps pull classes back to the same classes. -/
theorem classPullback_eq_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {f f' : C(Y, X)} (h : f.Homotopic f')
    (c : BundleClass G X) : classPullback f c = classPullback f' c := by
  obtain ⟨F⟩ := h
  induction c using Quotient.inductionOn with
  | _ P =>
    obtain ⟨S⟩ := P.nonempty_points
    refine Quotient.sound ?_
    change IsIsomorphic (P.pullback f) (P.pullback f')
    refine isIsomorphic_of_eq_gauge (P.pullbackPoints f S)
      (P.pullbackPoints f' S) (fun y => (P.toPathTransport S).toFun (F.evalAt y))
      (PathTransport.ext' fun {x y} γ => ?_)
    rw [PathTransport.gauge_toFun, toPathTransport_pullbackPoints,
      toPathTransport_pullbackPoints]
    refine eq_inv_mul_iff_mul_eq.2 ?_ |>.trans (mul_assoc _ _ _).symm
    exact ((P.toPathTransport S).toFun_map_mul_evalAt F γ).symm

/-- Classes on the surface from the domain are those that extend over the handlebody. -/
theorem range_classPullback_carrierShadow :
    Set.range (classPullback (G := G) (carrierShadow g)) =
      Set.range (classPullback (carrierIncl g)) := by
  refine Set.eq_of_subset_of_subset (Set.range_subset_iff.2 fun c => ⟨classPullback
    (handleShadow g) c, classPullback_comp _ _ c⟩) (Set.range_subset_iff.2 fun c => ?_)
  refine ⟨classPullback (upperSheet g) c, ?_⟩
  have := locallyPathConnectedSpace_carrier g
  rw [classPullback_comp]
  have hmem : ∀ (u : unitInterval) (q : carrier g),
      !₂[(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1,
        (1 - (u : ℝ)) * √(profile g ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1)) +
          (u : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 2] ∈ smoothHandlebody g := by
    rintro u ⟨q, hq⟩
    change _ ^ 2 ≤ profile g (q 0) (q 1)
    have hP : 0 ≤ profile g (q 0) (q 1) := (sq_nonneg _).trans_eq hq
    have habs : |q 2| ≤ √(profile g (q 0) (q 1)) := Real.abs_le_sqrt hq.le
    have h := abs_combination_le (abs_of_nonneg (Real.sqrt_nonneg _)).le habs u
    calc _ = |(1 - (u : ℝ)) * √(profile g (q 0) (q 1)) + (u : ℝ) * q 2| ^ 2 := (sq_abs _).symm
      _ ≤ √(profile g (q 0) (q 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := Real.sq_sqrt hP
  refine classPullback_eq_of_homotopic ⟨{
    toFun := fun p => ⟨!₂[(p.2 : EuclideanSpace ℝ (Fin 3)) 0, (p.2 : EuclideanSpace ℝ (Fin 3)) 1,
      (1 - (p.1 : ℝ)) * √(profile g ((p.2 : EuclideanSpace ℝ (Fin 3)) 0)
        ((p.2 : EuclideanSpace ℝ (Fin 3)) 1)) +
        (p.1 : ℝ) * (p.2 : EuclideanSpace ℝ (Fin 3)) 2], hmem p.1 p.2⟩
    continuous_toFun := ?_
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ }⟩ c
  · refine Continuous.subtype_mk ?_ _
    unfold profile
    fun_prop
  · apply Subtype.ext
    ext j
    fin_cases j <;> simp [upperSheet, carrierShadow, carrierIncl, handleShadow]
  · apply Subtype.ext
    ext j
    fin_cases j <;> simp [carrierIncl]

variable {a : ℝ} {B : Type} [TopologicalSpace B] {b : B}

/-- **The classes of the colours.** Let a bundle on the colour space have a loop of every
holonomy.  The colours of the standard surface by tuples of these loops give exactly the classes
that extend over the standard handlebody, each from `#G` times its mass many tuples. -/
theorem range_carrierColour_and_card [Finite G] (K : Type*) [Field K] [CharZero K]
    (E : PrincipalBundleB G B) (e : E.proj ⁻¹' {b}) (L : G → Path b b)
    (hL : ∀ u, E.holonomy e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L u))) = u)
    (ha : 0 < a) (har : a < radius g) :
    let σ := fun x : Fin g → G => classPullback
      ((handleColour ha har (L ∘ x)).comp (carrierIncl g)) (Quotient.mk _ E)
    Set.range σ = Set.range (classPullback (G := G) (carrierIncl g)) ∧
      ∀ c ∈ Set.range σ,
        (Nat.card {x // σ x = c} : K) = (Nat.card G : K) * (classMass c : K) := by
  intro σ
  have := pathConnectedSpace_planarDomain g
  have := locallyPathConnectedSpace_planarDomain g
  have := locallyPathConnectedSpace_carrier g
  have : PathConnectedSpace (carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_carrier g)
  have hX : SemilocallySimplyConnected (planarDomain g) := by
    choose φ hφ using exists_chart g
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (carrier g) :=
      { atlas := Set.range φ
        chartAt := φ
        mem_chart_source := hφ
        chart_mem_atlas := Set.mem_range_self }
    exact SemilocallySimplyConnected.of_retraction
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) (carrier g))
      (carrierUp g) (carrierShadow g) carrierShadow_carrierUp
  let y := carrierUp g (lowPoint g)
  have hy : carrierShadow g y = lowPoint g := carrierShadow_carrierUp _
  have hι : Surjective (FundamentalGroup.map (carrierShadow g) y) := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p =>
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p.map (carrierUp g).continuous).cast (congrArg (carrierUp g) hy).symm
          (congrArg (carrierUp g) hy).symm)), ?_⟩
      exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => carrierShadow_carrierUp (p t)))
  let γ : Fin g → FundamentalGroup (planarDomain g) (carrierShadow g y) := fun i =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((holeLoop g i).cast hy hy))
  let f : (Fin g → G) → C(planarDomain g, B) := fun x =>
    (handleColour ha har (L ∘ x)).comp (upperSheet g)
  have hf : ∀ x, f x (carrierShadow g y) = b := fun x =>
    (congrArg _ hy).trans (handleColour_lowPoint ha har (L ∘ x))
  have hcast : ∀ {b' : B} (h : b' = b) (e' : E.proj ⁻¹' {b'}), (e' : E.TotalSpace) = e →
      ∀ p : Path b' b', E.holonomy e' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        E.holonomy e (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (p.cast h.symm h.symm))) := by
    rintro b' rfl e' he p
    rw [Subtype.ext he]
    rfl
  let q : ∀ x, (E.pullback (f x)).proj ⁻¹' {carrierShadow g y} := fun x =>
    ⟨⟨(carrierShadow g y, (e : E.TotalSpace)), (hf x).trans e.2.symm⟩, rfl⟩
  have hhol : ∀ x i, (E.pullback (f x)).holonomy (q x) (γ i) = x i := fun x i => by
    let e' : E.proj ⁻¹' {f x (carrierShadow g y)} := ⟨e, e.2.trans (hf x).symm⟩
    change (E.pullback (f x)).holonomy (x := carrierShadow g y)
      ⟨⟨(carrierShadow g y, e'), e'.2.symm⟩, rfl⟩ (γ i) = x i
    rw [holonomy_pullback E (f x) (e'.1) e'.2.symm, hcast (hf x) _ rfl]
    exact (congrArg _ (congrArg _ (Quotient.sound
      (homotopic_map_handleLoop ha har (L ∘ x) i)))).trans (hL (x i))
  have hsurj : Surjective fun (β : FundamentalGroup (planarDomain g) (carrierShadow g y) →* G) i =>
      β (γ i) := fun x => ⟨_, funext (hhol x)⟩
  obtain ⟨τ, hτ, hrange, hcard⟩ :=
    exists_tupleClasses K hX (carrierShadow g) y hι γ (bijective_loopValues _ γ hsurj)
  have hστ : σ = τ := funext fun x => by
    have hfx : (f x).comp (carrierShadow g) =
        (handleColour ha har (L ∘ x)).comp (carrierIncl g) :=
      ContinuousMap.ext fun z => congrArg (planarColour a (L ∘ x)) (Complex.ext rfl rfl)
    refine (congrArg (classPullback · _) hfx).symm.trans ?_
    refine (classPullback_comp (f x) _ (Quotient.mk _ E)).symm.trans ?_
    exact (hτ _ (q x)).symm.trans (congrArg τ (funext (hhol x)))
  rw [hστ]
  exact ⟨hrange.trans range_classPullback_carrierShadow, hcard⟩

end FusionFieldTheory.Handles
