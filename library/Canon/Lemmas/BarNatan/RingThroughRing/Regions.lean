/-
The position of two plane circles, read off the regions that a record names.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.RingThroughRing.Frames
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The position of two circles

A record of two circles without crossings names the regions on the two sides of each circle.  When a
frame shows the plane diagram of the record, these regions tell whether the first circle lies inside
the second one: it does if every region but the outer one touches it, and it does not if the outer
one touches it.

## Main results

* `AdditionalLemmas.exists_sides`: the two sides of a simple closed plane curve.
* `AdditionalLemmas.exists_sides_of_isPlaneRecord`: the position of two circles.
-/

open Set Filter Diagram Knot
open scoped Topology

noncomputable section

namespace AdditionalLemmas

/-- **The two sides of a simple closed plane curve** `γ`: a bounded one and an unbounded one. -/
theorem exists_sides {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi))
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ R U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen R ∧ IsOpen U ∧ R.Nonempty ∧
      Bornology.IsBounded R ∧ frontier R ⊆ range γ ∧ IsPreconnected U ∧ ¬ Bornology.IsBounded U ∧
      Disjoint R U ∧ R ∪ U = (range γ)ᶜ := by
  have hpi : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let δ : Circle → ℂ := fun z => e (hp.lift (AddCircle.homeomorphCircle'.symm z))
  have hl : Continuous hp.lift := continuous_coinduced_dom.2 hc
  have hδ : Continuous δ := e.continuous.comp (hl.comp AddCircle.homeomorphCircle'.symm.continuous)
  have hδinj : Function.Injective δ := by
    refine e.injective.comp (Function.Injective.comp ?_ AddCircle.homeomorphCircle'.symm.injective)
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H t =>
        obtain ⟨k, hk⟩ := hinj s t hab
        refine sub_eq_zero.1 ?_
        rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
  have hrange : range δ = e '' range γ := by
    have h1 : range (hp.lift ∘ AddCircle.homeomorphCircle'.symm) = range hp.lift :=
      AddCircle.homeomorphCircle'.symm.surjective.range_comp _
    have h2 : range hp.lift = range γ := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        induction a using QuotientAddGroup.induction_on with
        | H s => exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨s, rfl⟩
    rw [← h2, ← h1, ← range_comp]
    rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := Jordan.jordan_curve_theorem hδ hδinj
  have hb : ∀ V : Set ℂ, Bornology.IsBounded (e ⁻¹' V) ↔ Bornology.IsBounded V := fun V => by
    constructor
    · intro h
      rw [← e.surjective.image_preimage (s := V)]
      exact e.lipschitz.isBounded_image h
    · intro h
      have : e ⁻¹' V = e.symm '' V := (e.toEquiv.symm.image_eq_preimage_symm V).symm
      rw [this]
      exact e.symm.lipschitz.isBounded_image h
  have hpre : e ⁻¹' range δ = range γ := by rw [hrange, preimage_image_eq _ e.injective]
  refine ⟨e ⁻¹' Jordan.inside (range δ), e ⁻¹' Jordan.outside (range δ), h1.preimage e.continuous,
    h4.preimage e.continuous, h2.nonempty.preimage e.surjective, (hb _).2 h3, ?_, ?_,
    (hb _).not.2 h6, h7.preimage e, ?_⟩
  · have := e.toHomeomorph.preimage_frontier (Jordan.inside (range δ))
    rw [h9] at this
    exact this.symm.subset.trans hpre.subset
  · have : e ⁻¹' Jordan.outside (range δ) = e.symm '' Jordan.outside (range δ) :=
      (e.toEquiv.symm.image_eq_preimage_symm _).symm
    rw [this]
    exact h5.isPreconnected.image _ e.symm.continuous.continuousOn
  · rw [← preimage_union, h8, preimage_compl, hpre]

variable {X : BarNatan.OrientedTangleDiagram []} {F : Frame X.toCode} {l l' : Fin X.arcs.loops}

/-- The components of a frame of two circles without crossings. -/
theorem eq_loop_or (h0 : X.numCrossings = 0) (hl : ∀ m, m = l ∨ m = l') (j : Fin F.n) :
    j = (F.loop l).1 ∨ j = (F.loop l').1 := by
  have hj : ∀ θ, F.diagram j θ ∉ F.diagram.crossings := fun θ => by
    rw [crossings_eq_empty F h0]
    exact notMem_empty _
  obtain ⟨m, hm⟩ := F.loop.surjective ⟨j, hj⟩
  have hmj : (F.loop m).1 = j := congrArg Subtype.val hm
  rcases hl m with h | h
  · exact .inl (by rw [← hmj, h])
  · exact .inr (by rw [← hmj, h])

/-- In a diagram without crossings equal points are equal in the curves. -/
theorem sameParam_of_eq (h0 : X.numCrossings = 0) {i j : Fin F.n} {s t : ℝ}
    (h : F.diagram i s = F.diagram j t) : SameParam i j s t := by
  by_contra hne
  have : F.diagram i s ∈ F.diagram.crossings := ⟨i, j, s, t, rfl, h.symm, hne⟩
  rw [crossings_eq_empty F h0] at this
  exact this

/-- A circle without crossings lies in the closure of the regions on its two sides. -/
theorem exists_regions (hX : X.IsPlaneRecord F) :
    ∃ C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ r, IsPreconnected (C r) ∧ Disjoint (C r) (⋃ i, range (F.diagram i))) ∧
      (⋃ i, range (F.diagram i))ᶜ ⊆ ⋃ r, C r ∧ ¬ Bornology.IsBounded (C (X.base none)) ∧
      ∀ l, ∀ r ∈ X.sides l, ∀ t, F.diagram (F.loop l).1 t ∈ closure (C r) := by
  obtain ⟨C, -, hC, hcov, hbase, -, hloop⟩ := hX
  refine ⟨C, fun r => ?_, hcov, hbase, fun l r hr t => ?_⟩
  · obtain ⟨q, -, hq⟩ := hC r
    rw [hq]
    exact ⟨isPreconnected_connectedComponentIn,
      disjoint_left.2 fun _ h => connectedComponentIn_subset _ _ h⟩
  · obtain ⟨hleft, r', -, hs, hr'⟩ := hloop l t
    rw [hs, Sym2.mem_iff] at hr
    rcases hr with rfl | rfl
    · refine mem_closure_of_tendsto (f := fun ε : ℝ => F.diagram (F.loop l).1 t +
        ε • Frame.leftOf (deriv (F.diagram (F.loop l).1) t)) (b := 𝓝[>] 0) ?_ hleft
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ => F.diagram (F.loop l).1 t +
        ε • Frame.leftOf (deriv (F.diagram (F.loop l).1) t) := by fun_prop
      simpa using this.tendsto 0
    · exact hr'

/-- **The position of two circles without crossings**, read off the regions of a record: the first
circle lies inside the second one if every region but the outer one touches it, and outside if the
outer one touches it. -/
theorem exists_sides_of_isPlaneRecord (hX : X.IsPlaneRecord F) (h0 : X.numCrossings = 0)
    (hne : l ≠ l') : ∃ R U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen R ∧ Bornology.IsBounded R ∧
      frontier R ⊆ range (F.diagram (F.loop l').1) ∧ IsPreconnected U ∧ ¬ Bornology.IsBounded U ∧
      (∀ θ, F.diagram (F.loop l').1 θ ∉ U) ∧
      (X.base none ∈ X.sides l → ∀ θ, F.diagram (F.loop l).1 θ ∈ U) ∧
      ((∀ m, m = l ∨ m = l') → (∀ r, r = X.base none ∨ r ∈ X.sides l) →
        ∀ θ, F.diagram (F.loop l).1 θ ∈ R) := by
  set A := F.diagram (F.loop l').1
  set B := F.diagram (F.loop l).1
  obtain ⟨C, hC, hcov, hbase, hside⟩ := exists_regions hX
  obtain ⟨R, U, hR, hU, hRne, hRb, hRf, hUc, hUb, hRU, hun⟩ := exists_sides
    (F.diagram.contDiff (F.loop l').1).continuous (F.diagram.periodic (F.loop l').1)
    fun s t h => (sameParam_of_eq h0 h).2
  have hAR : ∀ θ, A θ ∉ R ∪ U := fun θ h => by
    rw [hun] at h
    exact h ⟨θ, rfl⟩
  have hBA : ∀ θ, B θ ∈ R ∪ U := fun θ => by
    rw [hun]
    rintro ⟨t, ht⟩
    exact hne (F.loop.injective (Subtype.ext (sameParam_of_eq h0 ht).1)).symm
  -- the regions lie on one side of the second circle
  have hCs : ∀ r, C r ⊆ R ∨ C r ⊆ U := fun r =>
    (hC r).1.subset_or_subset hR hU hRU fun x hx => by
      rw [hun]
      exact fun h => disjoint_left.1 (hC r).2 hx (mem_iUnion.2 ⟨_, h⟩)
  have hCbase : C (X.base none) ⊆ U := (hCs _).resolve_left fun h => hbase (hRb.subset h)
  refine ⟨R, U, hR, hRb, hRf, hUc, hUb, fun θ h => hAR θ (.inr h), fun hb θ => ?_, fun hl hr => ?_⟩
  · refine (hBA θ).resolve_left fun h => ?_
    exact disjoint_left.1 ((hRU.mono_right hCbase).closure_right hR) h (hside l _ hb θ)
  · by_contra! hno
    obtain ⟨θ₀, hθ₀⟩ := hno
    have hBU : ∀ θ, B θ ∈ U := by
      have := (isPreconnected_range (F.diagram.contDiff (F.loop l).1).continuous).subset_or_subset
        hR hU hRU (range_subset_iff.2 hBA)
      exact range_subset_iff.1 (this.resolve_left fun h => hθ₀ (h ⟨θ₀, rfl⟩))
    have hCU : ∀ r, C r ⊆ U := fun r => by
      rcases hr r with rfl | hr
      · exact hCbase
      · refine (hCs r).resolve_left fun h => ?_
        exact disjoint_left.1 ((hRU.symm.mono_right h).closure_right hU) (hBU 0) (hside l r hr 0)
    obtain ⟨x, hx⟩ := hRne
    have hxK : x ∉ ⋃ i, range (F.diagram i) := by
      intro h
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
      rcases eq_loop_or h0 hl j with rfl | rfl
      · exact disjoint_left.1 hRU hx (hBU t)
      · exact hAR t (.inl hx)
    obtain ⟨r, hxr⟩ := mem_iUnion.1 (hcov hxK)
    exact disjoint_left.1 hRU hx (hCU r hxr)

end AdditionalLemmas

end
