/-
Inserting a pure braid into a link does not change how often a closed component of the link
winds with respect to a map from the manifold to the circle.
-/
import Canon.Clasper.PureBraidEquivalence
import Canon.Lemmas.Clasper.PureBraidOutside
import Canon.Lemmas.Clasper.TreeWinding

/-!
# Insertion of a pure braid and the winding of the components of a link

Let `w` be a continuous map from a Hausdorff space `X` to the circle, and let `i` be a
continuous map to `X` from a simply connected, locally path connected space, injective on a
compact set `B`.  On the image of `B` the map `w` has a continuous real logarithm
(`Clasper.exists_continuousOn_lift_image`).  Two closed curves that coincide at every parameter
at which one of them is outside the image of `B` therefore wind equally often with respect to
`w` (`Clasper.sameWinding_of_eq_off_image`): the difference of the logarithm at the two curves,
extended by zero, is continuous and periodic.

The box of the geometric braids is compact and the cylinder of a braid insertion is its image
under a map that is injective on it.  So a closed component of a link and of a link obtained
from it by the insertion of a pure braid, of two links related by a pure braid and of two
`P'_k`-equivalent links winds equally often with respect to every continuous map to the
circle.

## Main results

* `Clasper.exists_continuousOn_lift_image`, `Clasper.sameWinding_of_eq_off_image`.
* `Clasper.Link.IsBraidInsertion.sameWinding`, `Clasper.Link.IsRelatedByBraid.sameWinding`,
  `Clasper.Link.PEquivalentUpToIsotopy.sameWinding`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

section Lift

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {w : X → Circle} {i : Y → X}
  {B : Set Y}

/-- A continuous map to the circle has a continuous real logarithm on the image of a compact
subset `B` of a simply connected, locally path connected space under a continuous map that is
injective on `B`. -/
theorem exists_continuousOn_lift_image (hw : Continuous w) (hi : Continuous i)
    (hB : IsCompact B) (hinj : InjOn i B) :
    ∃ ϑ : X → ℝ, ContinuousOn ϑ (i '' B) ∧ ∀ x ∈ i '' B, Circle.exp (ϑ x) = w x := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let F : C(Y, Circle) := ⟨fun y => w (i y), hw.comp hi⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (F y₀)
  obtain ⟨Θ, ⟨-, hΘ'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F y₀ e₀ he₀
  have hΘ : ∀ y, Circle.exp (Θ y) = w (i y) := fun y => congrFun hΘ' y
  have hg : ∀ y ∈ B, Function.invFunOn i B (i y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  refine ⟨fun x => Θ (Function.invFunOn i B x), ?_, ?_⟩
  · have : CompactSpace B := isCompact_iff_compactSpace.1 hB
    let e : B → X := fun y => i y
    have hec : Continuous e := hi.comp continuous_subtype_val
    have hq : IsQuotientMap (rangeFactorization e) :=
      (Continuous.isClosedMap (hec.subtype_mk _)).isQuotientMap (hec.subtype_mk _)
        rangeFactorization_surjective
    rw [image_eq_range, continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    have e1 : (range e).domRestrict (fun x => Θ (Function.invFunOn i B x)) ∘
        rangeFactorization e = fun y : B => Θ y := funext fun y => congrArg Θ (hg y y.2)
    exact e1 ▸ Θ.continuous.comp continuous_subtype_val
  · rintro x ⟨y, hy, rfl⟩
    show Circle.exp (Θ (Function.invFunOn i B (i y))) = w (i y)
    rw [hg y hy, hΘ]

/-- **Closed curves that coincide outside a compact embedded piece.**  Two closed curves in a
Hausdorff space that are at the same point at every parameter at which one of them is outside
the image of the compact set `B` - under a continuous map from a simply connected, locally path
connected space which is injective on `B` - wind equally often with respect to every continuous
map to the circle. -/
theorem sameWinding_of_eq_off_image (hw : Continuous w) (hi : Continuous i) (hB : IsCompact B)
    (hinj : InjOn i B) {α β : ℝ → X} (hα : Continuous α) (hβ : Continuous β)
    (hαp : Function.Periodic α (2 * Real.pi)) (hβp : Function.Periodic β (2 * Real.pi))
    (h : ∀ s, α s ∉ i '' B ∨ β s ∉ i '' B → β s = α s) : SameWinding w α β := by
  classical
  obtain ⟨ϑ, hϑc, hϑe⟩ := exists_continuousOn_lift_image hw hi hB hinj
  have hK : IsClosed (i '' B) := (hB.image hi).isClosed
  have hpc : IsClosed {s | α s ∈ i '' B ∧ β s ∈ i '' B} :=
    (hK.preimage hα).inter (hK.preimage hβ)
  have hsub : {s | ¬ (α s ∈ i '' B ∧ β s ∈ i '' B)} ⊆ {s | β s = α s} :=
    fun s hs => h s (not_and_or.1 hs)
  refine ⟨fun s => if α s ∈ i '' B ∧ β s ∈ i '' B then ϑ (β s) - ϑ (α s) else 0, ?_,
    fun s => ?_, fun s => ?_⟩
  · refine continuous_if (fun s hs => ?_) ?_ continuousOn_const
    · have h1 : s ∈ closure {s | α s ∈ i '' B ∧ β s ∈ i '' B}ᶜ :=
        frontier_subset_closure (by rwa [frontier_compl])
      have h2 : β s = α s := closure_minimal hsub (isClosed_eq hβ hα) h1
      rw [h2, sub_self]
    · rw [hpc.closure_eq]
      exact (hϑc.comp hβ.continuousOn fun s hs => hs.2).sub
        (hϑc.comp hα.continuousOn fun s hs => hs.1)
  · show (if α (s + 2 * Real.pi) ∈ i '' B ∧ β (s + 2 * Real.pi) ∈ i '' B then
      ϑ (β (s + 2 * Real.pi)) - ϑ (α (s + 2 * Real.pi)) else 0) = _
    rw [hαp s, hβp s]
  · show w (β s) = w (α s) *
      Circle.exp (if α s ∈ i '' B ∧ β s ∈ i '' B then ϑ (β s) - ϑ (α s) else 0)
    by_cases hs : α s ∈ i '' B ∧ β s ∈ i '' B
    · rw [if_pos hs, ← hϑe _ hs.2, ← hϑe _ hs.1, ← Circle.exp_add]
      congr 1
      ring
    · rw [if_neg hs, Circle.exp_zero, mul_one]
      exact congrArg w (hsub hs)

end Lift

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}
  {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- Two links that coincide, circle by circle and after a change of parameter, at every
parameter at which one of them is outside the cylinder `i '' Braid.braidBox n` have closed
components that wind equally often with respect to every continuous map to the circle. -/
theorem sameWinding_of_eq_off_braidBox {γ γ' : Link I M P c} {n : ℕ}
    {i : EuclideanSpace ℝ (Fin 3) → M} (hi : Continuous i) (hinj : InjOn i (Braid.braidBox n))
    {j : Fin c} {φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ}
    (hφ2 : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    (hφ : ∀ s, γ.toFun j (φ s) ∉ i '' Braid.braidBox n ∨ γ'.toFun j s ∉ i '' Braid.braidBox n →
      γ'.toFun j s = γ.toFun j (φ s)) {w : M → Circle} (hw : Continuous w) :
    SameWinding w (γ.toFun j) (γ'.toFun j) := by
  have hγc : Continuous (γ.toFun j) := (γ.toLink.contMDiff j).continuous
  have h1 : SameWinding w (γ.toFun j) (γ.toFun j ∘ φ) :=
    sameWinding_comp hw hγc (γ.toLink.periodic j) φ.continuous hφ2
  refine h1.trans (sameWinding_of_eq_off_image hw hi (Braid.isCompact_braidBox n) hinj
    (hγc.comp φ.continuous) (γ'.toLink.contMDiff j).continuous (fun s => ?_)
    (γ'.toLink.periodic j) hφ)
  show γ.toFun j (φ (s + 2 * Real.pi)) = γ.toFun j (φ s)
  rw [hφ2 s, γ.toLink.periodic j (φ s)]

/-- **A braid insertion does not change the winding.**  A closed component of a link and of a
link obtained from it by the insertion of a pure braid winds equally often with respect to every
continuous map to the circle. -/
theorem IsBraidInsertion.sameWinding {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) {w : M → Circle}
    (hw : Continuous w) (j : Fin c) : SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨β, i, -, hi, -, hinj, -, -, -, hcirc⟩ := h
  obtain ⟨φ, hφ2, hφ⟩ := hcirc j
  exact sameWinding_of_eq_off_braidBox hi.continuous hinj hφ2 hφ hw

/-- A closed component of two links related by a pure braid winds equally often with respect to
every continuous map to the circle: neither an ambient isotopy nor the insertion of a braid
changes the winding. -/
theorem IsRelatedByBraid.sameWinding {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsRelatedByBraid o γ' b) {w : M → Circle}
    (hw : Continuous w) (j : Fin c) : SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨γ₀, γ₀', h1, h2, h3⟩ := h
  exact (h1.sameWinding hw j).trans ((h3.sameWinding hw j).trans (h2.sameWinding hw j).symm)

/-- A closed component of two `P'_k`-equivalent links winds equally often with respect to every
continuous map to the circle. -/
theorem PEquivalentUpToIsotopy.sameWinding {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.PEquivalentUpToIsotopy k γ') {w : M → Circle} (hw : Continuous w) (j : Fin c) :
    SameWinding w (γ.toFun j) (γ'.toFun j) := by
  obtain ⟨-, n, b, -, γ₀, γ₀', β, i, h0, h0', -, hi, -, hinj, -, -, -, hcirc⟩ := h
  obtain ⟨φ, hφ2, hφ⟩ := hcirc j
  exact (h0.sameWinding hw j).trans ((sameWinding_of_eq_off_braidBox hi.continuous hinj hφ2 hφ
    hw).trans (h0'.sameWinding hw j).symm)

end Link

end Clasper
