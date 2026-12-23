/-
A component of a gluing of two-dimensional bordisms in which a pair of pants is attached to one
component along two circles: a handle.
-/
import Canon.Lemmas.Bordism.GluingCore
import Canon.Lemmas.Surface.TypeHandle

/-!
# A handle in a gluing of two-dimensional bordisms

* `BordismB.sum_endSign_mul_degree_fibreCircle`: the sign law on a component: for a map from a
  component of a two-dimensional bordism to the circle the degrees along its end circles
  (`BordismB.fibreCircle`), with the sign `1` for incoming and `-1` for outgoing circles, add up
  to zero.
* `BordismB.degree_add_degree_eq_zero_of_endSign_eq`: hence a map which has degree zero along
  the other boundary loops has opposite degrees along two end circles of a component which are
  both incoming or both outgoing.
* `BordismB.IsGluing.exists_isOfType_core_of_two_circles`: let `uP` be a component of the first
  piece of a gluing which is a surface of genus zero with three boundary circles, joined to one
  component of the second piece by two circles of the middle manifold.  Then the core of their
  component has the genus of that component plus one.

The two pieces are oriented surfaces and the circles of the middle manifold are boundary circles
of both; this enters through the degrees of maps to the circle: on each piece the degrees along
the boundary circles of a component, with signs, add up to zero (`BordismB.HasGenus.isSurface`).
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-! ### The sign law on a component -/

/-- The components of a bordism are open and closed. -/
theorem isClopen_fibre (W : BordismB M N) (v : ConnectedComponents W.carrier) :
    IsClopen (ConnectedComponents.mk ⁻¹' {v} : Set W.carrier) :=
  (isComponentMap_mk (X := W.carrier)).isLocallyConstant.isClopen_fiber v

/-- An end circle of a two-dimensional bordism, as a loop in the component that contains it. -/
def fibreCircle (W : BordismB M N) {v : ConnectedComponents W.carrier}
    (e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier)
    (he : ConnectedComponents.mk (endCircles W e 1) = v) :
    C(Circle, ↥(ConnectedComponents.mk ⁻¹' {v} : Set W.carrier)) where
  toFun z := ⟨endCircles W e z,
    (mem_iff_of_isClopen (isClopen_fibre W v) (endCircles W e) z 1).2 he⟩
  continuous_toFun := (endCircles W e).continuous.subtype_mk _

/-- The points of the loop of an end circle in its component are the points of the end
circle. -/
@[simp]
theorem coe_fibreCircle (W : BordismB M N) {v : ConnectedComponents W.carrier}
    (e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier)
    (he : ConnectedComponents.mk (endCircles W e 1) = v) (z : Circle) :
    (fibreCircle W e he z : W.carrier) = endCircles W e z :=
  rfl

/-- A map from an open and closed subset to the circle, extended by `1`. -/
def extendOne {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) (f : C(↥S, Circle)) :
    C(X, Circle) where
  toFun x := by
    classical
    exact if hx : x ∈ S then f ⟨x, hx⟩ else 1
  continuous_toFun := by
    classical
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S
    · have h1 : ContinuousAt
          ((fun y => if hy : y ∈ S then f ⟨y, hy⟩ else 1) ∘ (Subtype.val : ↥S → X)) ⟨x, hx⟩ := by
        have : ((fun y => if hy : y ∈ S then f ⟨y, hy⟩ else 1) ∘ (Subtype.val : ↥S → X)) = f := by
          funext y
          simp [y.2]
        rw [this]
        exact f.continuous.continuousAt
      exact (hS.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 h1
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hS.compl.isOpen.mem_nhds hx] with y hy
      rw [dif_neg hy]

/-- On the subset the extension by `1` is the map. -/
theorem extendOne_apply_of_mem {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClopen S)
    (f : C(↥S, Circle)) {x : X} (hx : x ∈ S) : extendOne hS f x = f ⟨x, hx⟩ := by
  simp [extendOne, hx]

/-- **The sign law on a component.**  For a map from a component of a two-dimensional bordism
to the circle, the degrees along the end circles of the component, counted with the sign `1`
for incoming and `-1` for outgoing circles, add up to zero. -/
theorem sum_endSign_mul_degree_fibreCircle (W : BordismB M N)
    (v : ConnectedComponents W.carrier)
    (f : C(↥(ConnectedComponents.mk ⁻¹' {v} : Set W.carrier), Circle)) :
    ∑ e : {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
        ConnectedComponents.mk (endCircles W e 1) = v},
      endSign M N e.1 * Circle.degree (f.comp (fibreCircle W e.1 e.2)) = 0 := by
  classical
  set u : C(W.carrier, Circle) := extendOne (isClopen_fibre W v) f with hu
  have key := ((hasGenus W).isSurface.exists_degree_iff
    fun e => degree (endCircles W e) (cls u)).1 ⟨cls u, fun _ => rfl⟩ v
  rw [← key, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [degree_cls]
  congr 2
  ext z
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hu,
    extendOne_apply_of_mem (isClopen_fibre W v) f
      ((mem_iff_of_isClopen (isClopen_fibre W v) (endCircles W e.1) z 1).2 e.2)]
  rfl

/-- **The sign law for two end circles of the same kind.**  Let a component of a two-dimensional
bordism be identified with a space `A`, and let `a₁`, `a₂` be the loops of two different end
circles of the component which are both incoming or both outgoing.  A map from `A` to the circle
which has degree zero along all loops of points without planar neighbourhood that miss `a₁` and
`a₂` has opposite degrees along `a₁` and `a₂`. -/
theorem degree_add_degree_eq_zero_of_endSign_eq (W : BordismB M N)
    (v : ConnectedComponents W.carrier) {A : Type*} [TopologicalSpace A]
    (φ : ↥(ConnectedComponents.mk ⁻¹' {v} : Set W.carrier) ≃ₜ A)
    {e₁ e₂ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier} (hne : e₁ ≠ e₂)
    (he₁ : ConnectedComponents.mk (endCircles W e₁ 1) = v)
    (he₂ : ConnectedComponents.mk (endCircles W e₂ 1) = v)
    (hs : endSign M N e₁ = endSign M N e₂) (a₁ a₂ : C(Circle, A))
    (ha₁ : ∀ z, a₁ z = φ (fibreCircle W e₁ he₁ z)) (ha₂ : ∀ z, a₂ z = φ (fibreCircle W e₂ he₂ z))
    (f : C(A, Circle))
    (hf : ∀ δ : C(Circle, A), (∀ z, ¬ Surface.IsPlanarAt (δ z)) →
      (∀ z, δ z ∉ range a₁ ∪ range a₂) → Circle.degree (f.comp δ) = 0) :
    Circle.degree (f.comp a₁) + Circle.degree (f.comp a₂) = 0 := by
  classical
  set φc : C(↥(ConnectedComponents.mk ⁻¹' {v} : Set W.carrier), A) := ⟨φ, φ.continuous⟩ with hφc
  have key := sum_endSign_mul_degree_fibreCircle W v (f.comp φc)
  have hne' : (⟨e₁, he₁⟩ : {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
      ConnectedComponents.mk (endCircles W e 1) = v}) ≠ ⟨e₂, he₂⟩ := fun h =>
    hne (congrArg Subtype.val h)
  rw [Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) hne'] at key
  · have h1 : (f.comp φc).comp (fibreCircle W e₁ he₁) = f.comp a₁ := by
      ext z
      simp only [ContinuousMap.comp_apply, ha₁]
      rfl
    have h2 : (f.comp φc).comp (fibreCircle W e₂ he₂) = f.comp a₂ := by
      ext z
      simp only [ContinuousMap.comp_apply, ha₂]
      rfl
    rw [h1, h2, hs, ← mul_add] at key
    have hs2 : endSign M N e₂ ≠ 0 := by
      rcases e₂ with i | j <;> simp
    exact (mul_eq_zero.1 key).resolve_left hs2
  · rintro ⟨e, he⟩ - ⟨hne1, hne2⟩
    have h0 : Circle.degree (f.comp (φc.comp (fibreCircle W e he))) = 0 := by
      refine hf _ (fun z => ?_) fun z hz => ?_
      · show ¬ Surface.IsPlanarAt (φ (fibreCircle W e he z))
        rw [Surface.isPlanarAt_homeomorph_iff, isPlanarAt_fibre_iff]
        exact W.not_isPlanarAt_endCircles e z
      · rcases hz with ⟨w, hw⟩ | ⟨w, hw⟩
        · rw [ha₁] at hw
          have h3 : endCircles W e₁ w = endCircles W e z :=
            congrArg Subtype.val (φ.injective hw)
          have h4 := W.injective_endCircles (a₁ := (e₁, w)) (a₂ := (e, z)) h3
          exact hne1 (Subtype.ext (Prod.ext_iff.1 h4).1.symm)
        · rw [ha₂] at hw
          have h3 : endCircles W e₂ w = endCircles W e z :=
            congrArg Subtype.val (φ.injective hw)
          have h4 := W.injective_endCircles (a₁ := (e₂, w)) (a₂ := (e, z)) h3
          exact hne2 (Subtype.ext (Prod.ext_iff.1 h4).1.symm)
    show endSign M N e * Circle.degree ((f.comp φc).comp (fibreCircle W e he)) = 0
    rw [ContinuousMap.comp_assoc, h0, mul_zero]

namespace IsGluing

variable {E : BordismB M L} {W' : BordismB L N}
  {W : BordismB M N} {j₁ : E.carrier → W.carrier} {j₂ : W'.carrier → W.carrier}

/-- **Two circles to one component: a handle.**  The core of a component that contains `uP`, a
surface of genus zero with three boundary circles, and one component of the second piece, joined
to `uP` by two circles of the middle manifold: the genus increases by one. -/
theorem exists_isOfType_core_of_two_circles (h : IsGluing E W' W j₁ j₂)
    (uP : ConnectedComponents E.carrier) (c : ConnectedComponents W.carrier)
    (e₁ e₂ : ConnectedComponents L.carrier) (hne : e₁ ≠ e₂)
    (heq : W'.compIn e₁ = W'.compIn e₂) (hP : h.compMap (Sum.inl uP) = c)
    (hv : ∀ v', h.compMap (Sum.inr v') = c ↔ v' = W'.compIn e₁)
    (he : ∀ e, E.compOut e = uP ↔ e = e₁ ∨ e = e₂) {g n : ℕ}
    (hA : Surface.IsOfType
      ↥(ConnectedComponents.mk ⁻¹' {W'.compIn e₁} : Set W'.carrier) g n 0)
    (hB : Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {uP} : Set E.carrier) 0 3 0) :
    ∃ n', Surface.IsOfType ↥(h.core uP c) (g + 1) n' 0 := by
  classical
  set v := W'.compIn e₁ with hvdef
  -- the two circles in the two pieces
  have hv₁ : ConnectedComponents.mk (endCircles W' (Sum.inl e₁) 1) = v := mk_endCircles_inl W' e₁ 1
  have hv₂ : ConnectedComponents.mk (endCircles W' (Sum.inl e₂) 1) = v :=
    (mk_endCircles_inl W' e₂ 1).trans heq.symm
  have hu₁ : ConnectedComponents.mk (endCircles E (Sum.inr e₁) 1) = uP :=
    (mk_endCircles_inr E e₁ 1).trans ((he e₁).2 (Or.inl rfl))
  have hu₂ : ConnectedComponents.mk (endCircles E (Sum.inr e₂) 1) = uP :=
    (mk_endCircles_inr E e₂ 1).trans ((he e₂).2 (Or.inr rfl))
  -- the component of the second piece has at least two boundary circles
  have hn : 2 ≤ n := by
    rw [endCount_eq_of_isOfType W' v hA, endCount]
    have : Nontrivial {e : ConnectedComponents L.carrier ⊕ ConnectedComponents N.carrier //
        ConnectedComponents.mk (endCircles W' e 1) = v} :=
      ⟨⟨⟨Sum.inl e₁, hv₁⟩, ⟨Sum.inl e₂, hv₂⟩, fun h' =>
        hne (Sum.inl_injective (congrArg Subtype.val h'))⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.2 this
  obtain ⟨n, rfl⟩ : ∃ n'', n = n'' + 2 := ⟨n - 2, by omega⟩
  -- the two pieces in the gluing
  have hcore : h.core uP c = j₂ '' (ConnectedComponents.mk ⁻¹' {v}) ∪
      j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) := h.core_eq_union uP c v hP hv
  let φA : ↥(ConnectedComponents.mk ⁻¹' {v} : Set W'.carrier) ≃ₜ
      ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v})) := h.fibreHomeomorphRight v
  let φB : ↥(ConnectedComponents.mk ⁻¹' {uP} : Set E.carrier) ≃ₜ
      ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {uP})) := h.fibreHomeomorphLeft uP
  let a₁ : C(Circle, ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v}))) :=
    (⟨φA, φA.continuous⟩ : C(_, _)).comp (fibreCircle W' (Sum.inl e₁) hv₁)
  let a₂ : C(Circle, ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v}))) :=
    (⟨φA, φA.continuous⟩ : C(_, _)).comp (fibreCircle W' (Sum.inl e₂) hv₂)
  let b₁ : C(Circle, ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {uP}))) :=
    (⟨φB, φB.continuous⟩ : C(_, _)).comp (fibreCircle E (Sum.inr e₁) hu₁)
  let b₂ : C(Circle, ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {uP}))) :=
    (⟨φB, φB.continuous⟩ : C(_, _)).comp (fibreCircle E (Sum.inr e₂) hu₂)
  have ha₁v : ∀ z, (a₁ z : W.carrier) = h.seamCircle e₁ z := fun z => rfl
  have ha₂v : ∀ z, (a₂ z : W.carrier) = h.seamCircle e₂ z := fun z => rfl
  have hb₁v : ∀ z, (b₁ z : W.carrier) = h.seamCircle e₁ z := fun z =>
    (h.seamCircle_apply_left e₁ z).symm
  have hb₂v : ∀ z, (b₂ z : W.carrier) = h.seamCircle e₂ z := fun z =>
    (h.seamCircle_apply_left e₂ z).symm
  have hA' := (h.isOfType_image_fibre_right_iff v).2 hA
  have hB' := (h.isOfType_image_fibre_left_iff uP).2 hB
  have key := Surface.IsOfType.union_of_inter_eq_two_circles hA' hB' a₁ a₂ b₁ b₂
    (fun z => (ha₁v z).trans (hb₁v z).symm) (fun z => (ha₂v z).trans (hb₂v z).symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨n + 1, by rw [hcore]; exact key⟩
  · -- the first circle is embedded
    intro z w hzw
    have h1 := congrArg Subtype.val hzw
    rw [ha₁v, ha₁v] at h1
    exact (Prod.ext_iff.1 (h.injective_seamCircle (a₁ := (e₁, z)) (a₂ := (e₁, w)) h1)).2
  · -- the second circle is embedded
    intro z w hzw
    have h1 := congrArg Subtype.val hzw
    rw [ha₂v, ha₂v] at h1
    exact (Prod.ext_iff.1 (h.injective_seamCircle (a₁ := (e₂, z)) (a₂ := (e₂, w)) h1)).2
  · -- the two circles are disjoint
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h1 := congrArg Subtype.val hw
    rw [ha₂v, ha₁v] at h1
    exact hne (Prod.ext_iff.1 (h.injective_seamCircle (a₁ := (e₂, w)) (a₂ := (e₁, z)) h1)).1.symm
  · -- the two pieces meet in the two circles
    rw [inter_comm, h.image_fibre_inter_image_fibre uP v]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_image, mem_union, mem_range, exists_prop]
    constructor
    · rintro ⟨e, ⟨heu, -⟩, z, rfl⟩
      rcases (he e).1 heu with rfl | rfl
      · exact ⟨a₁ z, Or.inl ⟨z, rfl⟩, ha₁v z⟩
      · exact ⟨a₂ z, Or.inr ⟨z, rfl⟩, ha₂v z⟩
    · rintro ⟨y, ⟨z, rfl⟩ | ⟨z, rfl⟩, rfl⟩
      · exact ⟨e₁, ⟨(he e₁).2 (Or.inl rfl), rfl⟩, z, (ha₁v z).symm⟩
      · exact ⟨e₂, ⟨(he e₂).2 (Or.inr rfl), heq.symm⟩, z, (ha₂v z).symm⟩
  · -- the circles consist of boundary points of the component of the second piece
    rintro x (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact h.not_isPlanarAt_seamCircle_right v _ e₁ ⟨z, (ha₁v z).symm⟩
    · exact h.not_isPlanarAt_seamCircle_right v _ e₂ ⟨z, (ha₂v z).symm⟩
  · -- the circles consist of boundary points of the component of the first piece
    rintro x (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact h.not_isPlanarAt_seamCircle_left uP _ e₁ ⟨z, (hb₁v z).symm⟩
    · exact h.not_isPlanarAt_seamCircle_left uP _ e₂ ⟨z, (hb₂v z).symm⟩
  · -- the sign law on the component of the second piece: both circles are incoming
    exact fun f hf => degree_add_degree_eq_zero_of_endSign_eq W' v φA
      (e₁ := Sum.inl e₁) (e₂ := Sum.inl e₂) (fun h' => hne (Sum.inl_injective h')) hv₁ hv₂ rfl
      a₁ a₂ (fun _ => rfl) (fun _ => rfl) f hf
  · -- the sign law on the component of the first piece: both circles are outgoing
    exact fun f hf => degree_add_degree_eq_zero_of_endSign_eq E uP φB
      (e₁ := Sum.inr e₁) (e₂ := Sum.inr e₂) (fun h' => hne (Sum.inr_injective h')) hu₁ hu₂ rfl
      b₁ b₂ (fun _ => rfl) (fun _ => rfl) f hf

end IsGluing

end BordismB
