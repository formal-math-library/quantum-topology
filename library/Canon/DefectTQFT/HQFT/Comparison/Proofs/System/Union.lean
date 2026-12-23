/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.AssignUnion

/-!
# The state sum of a union of glued systems

A system is a part of another when an injective map of the spaces carries its tetrahedra to some
of those of the other.  When two parts share out the tetrahedra of a glued system, its sum is the
sum over the labels and states at their common middles of the products of the two sums with these
frozen, with the weights of the common vertices and edges counted once.

## Main definitions

* `FieldTheoryResults.RimSystem.IsPart`: a system is a part of another.

## Main results

* `FieldTheoryResults.RimSystem.IsPart.systemSumWith_eq`: the sum of a part in the larger system.
* `FieldTheoryResults.RimSystem.systemSumWith_union`: the sum of a union.
* `FieldTheoryResults.RimSystem.systemSumWith_union_disjoint`: parts without common middles and vertices.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂}

/-- The system `T` is a part of `U` along the map `i` of the spaces and `ι` of the tetrahedra. -/
structure IsPart (T : TetraSystem W₁ B₁) (U : TetraSystem W B) (i : C(W₁, W))
    (ι : Fin T.card → Fin U.card) : Prop where
  injective : Injective i
  cell_eq : ∀ t y, U.cell (ι t) y = i (T.cell t y)
  positive_eq : ∀ t, U.positive (ι t) = T.positive t

namespace IsPart

variable {T : TetraSystem W₁ B₁} {U : TetraSystem W B} {i : C(W₁, W)}
  {ι : Fin T.card → Fin U.card} (h : IsPart T U i ι)

include h in
/-- The middles of the edges of a part. -/
theorem edgeCentre_eq (t : Fin T.card) (a b : Fin 4) :
    U.edgeCentre (ι t) a b = i (T.edgeCentre t a b) :=
  h.cell_eq t _

include h in
/-- The middles of the faces of a part. -/
theorem faceCentre_eq (t : Fin T.card) (j : Fin 4) :
    U.faceCentre (ι t) j = i (T.faceCentre t j) :=
  h.cell_eq t _

variable {G : Type w'} [Group G] {ρ : PathDegree W G} {ρ₁ : PathDegree W₁ G}
  (hρ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i.continuous))

include h hρ in
/-- A label of a part has the degree that it has in the larger system. -/
theorem colourDeg_eq (hU : U.IsGlued) {x : W₁} (hx : x ∈ T.edgeCentres) :
    colourDeg ρ U (i x) = colourDeg ρ₁ T x := by
  have h' : ∃ t a b, a < b ∧ T.edgeCentre t a b = x := T.mem_edgeCentres.1 hx
  simp only [colourDeg, PathDegree.centreValue, dif_pos h', id]
  obtain ⟨hab, he⟩ := h'.choose_spec.choose_spec.choose_spec
  have e := ρ.centreValue_eq id hU (T := U) (t := ι h'.choose) hab
  rw [h.edgeCentre_eq, he] at e
  rw [PathDegree.centreValue] at e
  refine (congrArg (·⁻¹) e).trans (congrArg (·⁻¹) ?_)
  rw [id, hρ]
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show _ = i (T.edge _ _ _ s)
  rw [edge_apply, edge_apply, h.cell_eq]

variable {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k)

include h in
/-- The states of a face of a part. -/
theorem stateSet_eq (χ : W → J) {x : W₁} (hx : x ∈ T.faceCentres) :
    stateSet U st χ (i x) = stateSet T st (χ ∘ i) x := by
  obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hx
  rw [← h.faceCentre_eq, stateSet_faceCentre, stateSet_faceCentre]
  simp only [h.edgeCentre_eq, comp_apply]

omit [Field k] in
include h in
/-- The weights of the tetrahedra of a part. -/
theorem cellWeight_eq (t : Fin T.card) (χ : W → J) (s : W → I₀) :
    cellWeight U gp gn (ι t) χ s = cellWeight T gp gn t (χ ∘ i) (s ∘ i) := by
  simp only [cellWeight, h.edgeCentre_eq, h.faceCentre_eq, h.positive_eq, comp_apply]

variable [Nonempty J] [Nonempty I₀]

include h hρ in
/-- **The sum of a part in the larger system.** -/
theorem systemSumWith_eq (hU : U.IsGlued)
    (Φ : (W₁ → J) → (W₁ → I₀) → k) :
    systemSumWith ρ₁ T gp gn col st d c Φ =
      c⁻¹ ^ (T.vertexPoints.image i).card *
        assignSum (fun p => col (colourDeg ρ U p)) (T.edgeCentres.image i)
          (fun _ => Classical.arbitrary J) fun χ => (∏ p ∈ T.edgeCentres.image i, d (χ p)) *
            assignSum (stateSet U st χ) (T.faceCentres.image i) (fun _ => Classical.arbitrary I₀)
              fun s => Φ (χ ∘ i) (s ∘ i) * ∏ t, cellWeight U gp gn (ι t) χ s := by
  rw [systemSumWith, Finset.card_image_of_injective _ h.injective]
  refine congrArg _ (Eq.symm ?_)
  refine assignSum_map h.injective (fun x hx => congrArg col (h.colourDeg_eq hρ hU hx)) _
    fun χ _ => ?_
  rw [Finset.prod_image fun x _ y _ e => h.injective e]
  refine congrArg _ (assignSum_map h.injective (fun x hx => h.stateSet_eq st χ hx) _
    fun s _ => ?_)
  simp only [h.cellWeight_eq]

omit [Nonempty J] [Nonempty I₀] in
/-- A frozen value of the part read in the larger system. -/
theorem frozenAt_comp (E F : Finset W₁) (E' F' : Finset W) (hE : E' = E.image i)
    (hF : F' = F.image i) (κ χ : W → J) (τ s : W → I₀) :
    frozenAt (k := k) E' F' κ τ χ s = frozenAt E F (κ ∘ i) (τ ∘ i) (χ ∘ i) (s ∘ i) := by
  subst hE hF
  refine if_congr (and_congr ?_ ?_) rfl rfl <;>
    exact ⟨fun H x hx => H _ (Finset.mem_image_of_mem i hx),
      fun H x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact H y hy⟩

omit [Nonempty J] [Nonempty I₀] in
include h in
/-- The weights of a part see the values at its middles. -/
theorem prod_cellWeight_congr {χ χ' : W → J} {s s' : W → I₀}
    (hχ : EqOn χ χ' ↑(T.edgeCentres.image i)) (hs : EqOn s s' ↑(T.faceCentres.image i)) :
    ∏ t, cellWeight U gp gn (ι t) χ s = ∏ t, cellWeight U gp gn (ι t) χ' s' := by
  refine Finset.prod_congr rfl fun t _ => ?_
  have he : ∀ a b, a < b → χ (U.edgeCentre (ι t) a b) = χ' (U.edgeCentre (ι t) a b) :=
    fun a b hab => hχ (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨_, T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩, (h.edgeCentre_eq t a b).symm⟩))
  have hf : ∀ j, s (U.faceCentre (ι t) j) = s' (U.faceCentre (ι t) j) := fun j =>
    hs (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨_, T.mem_faceCentres.2 ⟨t, j, rfl⟩, (h.faceCentre_eq t j).symm⟩))
  simp only [cellWeight, hf, he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 2 3 (by decide), he 1 3 (by decide), he 0 3 (by decide)]

omit [Nonempty J] [Nonempty I₀] in
include h in
/-- The states of a face of a part see the labels at its middles. -/
theorem stateSet_congr {χ χ' : W → J} (hχ : EqOn χ χ' ↑(T.edgeCentres.image i)) {x : W}
    (hx : x ∈ T.faceCentres.image i) : stateSet U st χ x = stateSet U st χ' x := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hy
  have he : ∀ p q : Fin 3, p < q → χ (U.edgeCentre (ι t) (j.succAbove p) (j.succAbove q)) =
      χ' (U.edgeCentre (ι t) (j.succAbove p) (j.succAbove q)) := fun p q hpq =>
    hχ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, T.mem_edgeCentres.2
      ⟨t, _, _, Fin.strictMono_succAbove j hpq, rfl⟩, (h.edgeCentre_eq t _ _).symm⟩))
  rw [← h.faceCentre_eq, stateSet_faceCentre, stateSet_faceCentre, he 1 2 (by decide),
    he 0 2 (by decide), he 0 1 (by decide)]

end IsPart

variable {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂} {U : TetraSystem W B}
  {i₁ : C(W₁, W)} {i₂ : C(W₂, W)} {ι₁ : Fin T₁.card → Fin U.card}
  {ι₂ : Fin T₂.card → Fin U.card}

/-- The points of a system that two parts share out are those of the parts. -/
theorem image_union_eq (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) :
    U.edgeCentres = T₁.edgeCentres.image i₁ ∪ T₂.edgeCentres.image i₂ ∧
      U.faceCentres = T₁.faceCentres.image i₁ ∪ T₂.faceCentres.image i₂ ∧
      U.vertexPoints = T₁.vertexPoints.image i₁ ∪ T₂.vertexPoints.image i₂ := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_edgeCentres, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨t, a, b, hab, rfl⟩
      obtain ⟨t | t, rfl⟩ := e.surjective t
      · exact Or.inl ⟨_, ⟨t, a, b, hab, rfl⟩, by rw [he₁, h₁.edgeCentre_eq]⟩
      · exact Or.inr ⟨_, ⟨t, a, b, hab, rfl⟩, by rw [he₂, h₂.edgeCentre_eq]⟩
    · rintro (⟨_, ⟨t, a, b, hab, rfl⟩, rfl⟩ | ⟨_, ⟨t, a, b, hab, rfl⟩, rfl⟩)
      exacts [⟨_, a, b, hab, h₁.edgeCentre_eq t a b⟩, ⟨_, a, b, hab, h₂.edgeCentre_eq t a b⟩]
  · ext x
    simp only [mem_faceCentres, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨t, j, rfl⟩
      obtain ⟨t | t, rfl⟩ := e.surjective t
      · exact Or.inl ⟨_, ⟨t, j, rfl⟩, by rw [he₁, h₁.faceCentre_eq]⟩
      · exact Or.inr ⟨_, ⟨t, j, rfl⟩, by rw [he₂, h₂.faceCentre_eq]⟩
    · rintro (⟨_, ⟨t, j, rfl⟩, rfl⟩ | ⟨_, ⟨t, j, rfl⟩, rfl⟩)
      exacts [⟨_, j, h₁.faceCentre_eq t j⟩, ⟨_, j, h₂.faceCentre_eq t j⟩]
  · ext x
    simp only [mem_vertexPoints, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨t, j, rfl⟩
      obtain ⟨t | t, rfl⟩ := e.surjective t
      · exact Or.inl ⟨_, ⟨t, j, rfl⟩, by rw [he₁, h₁.cell_eq]⟩
      · exact Or.inr ⟨_, ⟨t, j, rfl⟩, by rw [he₂, h₂.cell_eq]⟩
    · rintro (⟨_, ⟨t, j, rfl⟩, rfl⟩ | ⟨_, ⟨t, j, rfl⟩, rfl⟩)
      exacts [⟨_, j, h₁.cell_eq t _⟩, ⟨_, j, h₂.cell_eq t _⟩]

variable {G : Type w'} [Group G] {ρ : PathDegree W G} {ρ₁ : PathDegree W₁ G}
  {ρ₂ : PathDegree W₂ G} {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k)
  [Nonempty J] [Nonempty I₀]

/-- **The sum of a union**: over the labels and states at the common middles, the products of the
sums of the parts with these frozen, with the common vertices and edges counted once. -/
theorem systemSumWith_union (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) (hU : U.IsGlued)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρ₂ : ∀ {x y : W₂} (p : Path x y), ρ₂.deg p = ρ.deg (p.map i₂.continuous))
    (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    {Φ₁ : (W₁ → J) → (W₁ → I₀) → k} {Φ₂ : (W₂ → J) → (W₂ → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₁.edgeCentres → EqOn s s' ↑T₁.faceCentres →
      Φ₁ χ s = Φ₁ χ' s')
    (hΦ₂ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      Φ₂ χ s = Φ₂ χ' s') :
    systemSumWith ρ U gp gn col st d c
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * Φ₂ (χ ∘ i₂) (s ∘ i₂)) =
      assignSum (fun p => col (colourDeg ρ U p))
        (T₁.edgeCentres.image i₁ ∩ T₂.edgeCentres.image i₂) (fun _ => Classical.arbitrary J)
        fun κ => assignSum (stateSet U st κ)
          (T₁.faceCentres.image i₁ ∩ T₂.faceCentres.image i₂) (fun _ => Classical.arbitrary I₀)
          fun τ =>
            c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
                (∏ p ∈ T₁.edgeCentres.image i₁ ∩ T₂.edgeCentres.image i₂, d (κ p))⁻¹ *
              (systemSumWith ρ₁ T₁ gp gn col st d c fun χ s =>
                  frozenAt (T₁.edgeCentres.filter fun x => i₁ x ∈ T₂.edgeCentres.image i₂)
                    (T₁.faceCentres.filter fun x => i₁ x ∈ T₂.faceCentres.image i₂)
                    (κ ∘ i₁) (τ ∘ i₁) χ s * Φ₁ χ s) *
              systemSumWith ρ₂ T₂ gp gn col st d c fun χ s =>
                  frozenAt (T₂.edgeCentres.filter fun x => i₂ x ∈ T₁.edgeCentres.image i₁)
                    (T₂.faceCentres.filter fun x => i₂ x ∈ T₁.faceCentres.image i₁)
                    (κ ∘ i₂) (τ ∘ i₂) χ s * Φ₂ χ s := by
  obtain ⟨hE, hF, hV⟩ := image_union_eq e he₁ he₂ h₁ h₂
  set E₁ := T₁.edgeCentres.image i₁
  set E₂ := T₂.edgeCentres.image i₂
  set F₁ := T₁.faceCentres.image i₁
  set F₂ := T₂.faceCentres.image i₂
  set V₁ := T₁.vertexPoints.image i₁
  set V₂ := T₂.vertexPoints.image i₂
  let P : (W → J) → (W → I₀) → k := fun χ s =>
    (∏ p ∈ E₁, d (χ p)) * (Φ₁ (χ ∘ i₁) (s ∘ i₁) * ∏ t, cellWeight U gp gn (ι₁ t) χ s)
  let Q : (W → J) → (W → I₀) → k := fun χ s =>
    (∏ p ∈ E₂, d (χ p)) * (∏ p ∈ E₁ ∩ E₂, d (χ p))⁻¹ *
      (Φ₂ (χ ∘ i₂) (s ∘ i₂) * ∏ t, cellWeight U gp gn (ι₂ t) χ s)
  have hP : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E₁ → EqOn s s' ↑F₁ → P χ s = P χ' s' :=
    fun χ χ' s s' he hf => congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => by rw [he hp])
      (congrArg₂ (· * ·) (hΦ₁ (fun x hx => he (Finset.mem_image_of_mem _ hx))
        fun x hx => hf (Finset.mem_image_of_mem _ hx)) (h₁.prod_cellWeight_congr gp gn he hf))
  have hQ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E₂ → EqOn s s' ↑F₂ → Q χ s = Q χ' s' :=
    fun χ χ' s s' he hf => congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun p hp => by rw [he hp])
      (congrArg (·⁻¹) (Finset.prod_congr rfl fun p hp => by rw [he (Finset.mem_inter.1 hp).2])))
      (congrArg₂ (· * ·) (hΦ₂ (fun x hx => he (Finset.mem_image_of_mem _ hx))
        fun x hx => hf (Finset.mem_image_of_mem _ hx)) (h₂.prod_cellWeight_congr gp gn he hf))
  have hprod : ∀ χ s, ∏ t, cellWeight U gp gn t χ s =
      (∏ t, cellWeight U gp gn (ι₁ t) χ s) * ∏ t, cellWeight U gp gn (ι₂ t) χ s := fun χ s => by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp only [he₁, he₂]
  have hst : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑(E₁ ∩ E₂) → ∀ x ∈ F₁ ∩ F₂,
      stateSet U st χ x = stateSet U st χ' x := by
    intro χ χ' he x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨y₂, hy₂, hy⟩ := Finset.mem_image.1 hx₂
    obtain ⟨t, j, rfl⟩ := T₁.mem_faceCentres.1 hy₁
    obtain ⟨t', j', rfl⟩ := T₂.mem_faceCentres.1 hy₂
    rw [← h₁.faceCentre_eq, ← h₂.faceCentre_eq] at hy
    have hmem : ∀ p q : Fin 3, p < q →
        χ (U.edgeCentre (ι₁ t) (j.succAbove p) (j.succAbove q)) =
          χ' (U.edgeCentre (ι₁ t) (j.succAbove p) (j.succAbove q)) := fun p q hpq => by
      refine he (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨Finset.mem_image.2
        ⟨_, T₁.mem_edgeCentres.2 ⟨t, _, _, Fin.strictMono_succAbove j hpq, rfl⟩,
          (h₁.edgeCentre_eq t _ _).symm⟩, Finset.mem_image.2
        ⟨_, T₂.mem_edgeCentres.2 ⟨t', _, _, Fin.strictMono_succAbove j' hpq, rfl⟩, ?_⟩⟩))
      rw [← h₂.edgeCentre_eq]
      exact U.edgeCentre_eq_of_faceCentre_eq (a := (ι₂ t', j')) (b := (ι₁ t, j)) hy p q
    rw [← h₁.faceCentre_eq, stateSet_faceCentre, stateSet_faceCentre, hmem 1 2 (by decide),
      hmem 0 2 (by decide), hmem 0 1 (by decide)]
  -- the whole sum, its weights shared out
  have hsum : systemSumWith ρ U gp gn col st d c
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * Φ₂ (χ ∘ i₂) (s ∘ i₂)) =
      c⁻¹ ^ (V₁ ∪ V₂).card * assignSum (fun p => col (colourDeg ρ U p)) (E₁ ∪ E₂)
        (fun _ => Classical.arbitrary J) fun χ =>
          assignSum (stateSet U st χ) (F₁ ∪ F₂) (fun _ => Classical.arbitrary I₀) fun s =>
            P χ s * Q χ s := by
    rw [systemSumWith, hE, hF, hV]
    refine congrArg _ (assignSum_congr fun χ hχ _ => ?_)
    rw [mul_assignSum]
    refine assignSum_congr fun s _ _ => ?_
    have hK : ∏ p ∈ E₁ ∩ E₂, d (χ p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      hd _ _ (hχ p (Finset.mem_union_left _ (Finset.mem_inter.1 hp).1))
    have hsplit : ∏ p ∈ E₁ ∪ E₂, d (χ p) =
        (∏ p ∈ E₁, d (χ p)) * ((∏ p ∈ E₂, d (χ p)) * (∏ p ∈ E₁ ∩ E₂, d (χ p))⁻¹) := by
      rw [← mul_assoc, ← Finset.prod_union_inter, mul_inv_cancel_right₀ hK]
    rw [hsplit, hprod]
    simp only [P, Q]
    ring
  rw [hsum, assignSum_assignSum_union_mul (st := stateSet U st) _ _ hP hQ
    (fun _ _ he x hx => h₁.stateSet_congr st he hx)
    (fun _ _ he x hx => h₂.stateSet_congr st he hx) hst, mul_assignSum]
  refine assignSum_congr fun κ _ _ => ?_
  rw [mul_assignSum]
  refine assignSum_congr fun τ _ _ => ?_
  have hi₁ : E₁ ∩ E₂ = (T₁.edgeCentres.filter fun x => i₁ x ∈ E₂).image i₁ ∧
      F₁ ∩ F₂ = (T₁.faceCentres.filter fun x => i₁ x ∈ F₂).image i₁ :=
    ⟨by rw [← Finset.filter_mem_eq_inter, Finset.filter_image],
      by rw [← Finset.filter_mem_eq_inter, Finset.filter_image]⟩
  have hi₂ : E₁ ∩ E₂ = (T₂.edgeCentres.filter fun x => i₂ x ∈ E₁).image i₂ ∧
      F₁ ∩ F₂ = (T₂.faceCentres.filter fun x => i₂ x ∈ F₁).image i₂ :=
    ⟨by rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image],
      by rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image]⟩
  rw [h₁.systemSumWith_eq hρ₁ gp gn col st d c hU,
    h₂.systemSumWith_eq hρ₂ gp gn col st d c hU]
  simp only [← IsPart.frozenAt_comp (i := i₁) _ _ _ _ hi₁.1 hi₁.2,
    ← IsPart.frozenAt_comp (i := i₂) _ _ _ _ hi₂.1 hi₂.2]
  -- the weights of the common vertices and edges
  have hpow : c⁻¹ ^ (V₁ ∪ V₂).card =
      c ^ (V₁ ∩ V₂).card * (c⁻¹ ^ V₁.card * c⁻¹ ^ V₂.card) := by
    rw [← pow_add, ← Finset.card_union_add_card_inter, pow_add, mul_left_comm, ← mul_pow,
      mul_inv_cancel₀ hc, one_pow, mul_one]
  have hkey : ∀ (E : Finset W) (F : Finset W) (M : (W → J) → (W → I₀) → k)
      (N : (W → J) → k) (r : k), (∀ χ, (∀ x ∈ E₁ ∩ E₂, χ x = κ x) → N χ = r) →
      (assignSum (fun p => col (colourDeg ρ U p)) E (fun _ => Classical.arbitrary J) fun χ =>
        assignSum (stateSet U st χ) F (fun _ => Classical.arbitrary I₀) fun s =>
          frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * (N χ * M χ s)) =
        r * assignSum (fun p => col (colourDeg ρ U p)) E (fun _ => Classical.arbitrary J)
          fun χ => assignSum (stateSet U st χ) F (fun _ => Classical.arbitrary I₀) fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * M χ s := fun E F M N r hN => by
    rw [mul_assignSum]
    refine assignSum_congr fun χ _ _ => ?_
    rw [mul_assignSum]
    refine assignSum_congr fun s _ _ => ?_
    by_cases h : (∀ x ∈ E₁ ∩ E₂, χ x = κ x) ∧ ∀ x ∈ F₁ ∩ F₂, s x = τ x
    · rw [hN χ h.1]
      ring
    · simp only [show frozenAt (k := k) (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s = 0 from if_neg h]
      ring
  have hQ' : (assignSum (fun p => col (colourDeg ρ U p)) E₂ (fun _ => Classical.arbitrary J)
        fun χ => assignSum (stateSet U st χ) F₂ (fun _ => Classical.arbitrary I₀) fun s =>
          frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * Q χ s) =
      (∏ p ∈ E₁ ∩ E₂, d (κ p))⁻¹ * assignSum (fun p => col (colourDeg ρ U p)) E₂
        (fun _ => Classical.arbitrary J) fun χ =>
          assignSum (stateSet U st χ) F₂ (fun _ => Classical.arbitrary I₀) fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s *
              ((∏ p ∈ E₂, d (χ p)) *
                (Φ₂ (χ ∘ i₂) (s ∘ i₂) * ∏ t, cellWeight U gp gn (ι₂ t) χ s)) := by
    refine Eq.trans ?_ (hkey E₂ F₂ _ (fun χ => (∏ p ∈ E₁ ∩ E₂, d (χ p))⁻¹) _ fun χ hχ =>
      congrArg (·⁻¹) (Finset.prod_congr rfl fun p hp => by rw [hχ p hp]))
    refine assignSum_congr fun χ _ _ => assignSum_congr fun s _ _ => ?_
    simp only [Q]
    ring
  have hmove : ∀ (E F : Finset W) (Φ M : (W → J) → (W → I₀) → k),
      (assignSum (fun p => col (colourDeg ρ U p)) E (fun _ => Classical.arbitrary J) fun χ =>
        (∏ p ∈ E, d (χ p)) * assignSum (stateSet U st χ) F (fun _ => Classical.arbitrary I₀)
          fun s => frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * Φ χ s * M χ s) =
        assignSum (fun p => col (colourDeg ρ U p)) E (fun _ => Classical.arbitrary J) fun χ =>
          assignSum (stateSet U st χ) F (fun _ => Classical.arbitrary I₀) fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s *
              ((∏ p ∈ E, d (χ p)) * (Φ χ s * M χ s)) := fun E F Φ M =>
    assignSum_congr fun χ _ _ => (mul_assignSum _ _).trans <| assignSum_congr fun s _ _ => by
      ring
  rw [hpow, hQ', hmove E₁ F₁ (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁)),
    hmove E₂ F₂ (fun χ s => Φ₂ (χ ∘ i₂) (s ∘ i₂))]
  ring

/-- **Parts without common middles and vertices**: the sum is the product. -/
theorem systemSumWith_union_disjoint (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) (hU : U.IsGlued)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρ₂ : ∀ {x y : W₂} (p : Path x y), ρ₂.deg p = ρ.deg (p.map i₂.continuous))
    (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (hdisj : Disjoint (range i₁) (range i₂))
    {Φ₁ : (W₁ → J) → (W₁ → I₀) → k} {Φ₂ : (W₂ → J) → (W₂ → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₁.edgeCentres → EqOn s s' ↑T₁.faceCentres →
      Φ₁ χ s = Φ₁ χ' s')
    (hΦ₂ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      Φ₂ χ s = Φ₂ χ' s') :
    systemSumWith ρ U gp gn col st d c
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * Φ₂ (χ ∘ i₂) (s ∘ i₂)) =
      systemSumWith ρ₁ T₁ gp gn col st d c Φ₁ * systemSumWith ρ₂ T₂ gp gn col st d c Φ₂ := by
  have hno : ∀ (X : Finset W₁) (Y : Finset W₂), X.image i₁ ∩ Y.image i₂ = ∅ := fun X Y =>
    Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx₁
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx₂
      exact Set.disjoint_left.1 hdisj (mem_range_self y) (hz ▸ mem_range_self z)
  have hf₁ : ∀ (X : Finset W₁) (Y : Finset W₂), (X.filter fun x => i₁ x ∈ Y.image i₂) = ∅ :=
    fun X Y => Finset.filter_eq_empty_iff.2 fun x _ h => Set.disjoint_left.1 hdisj
      (mem_range_self x) ((Finset.mem_image.1 h).elim fun z hz => hz.2 ▸ mem_range_self z)
  have hf₂ : ∀ (X : Finset W₂) (Y : Finset W₁), (X.filter fun x => i₂ x ∈ Y.image i₁) = ∅ :=
    fun X Y => Finset.filter_eq_empty_iff.2 fun x _ h => Set.disjoint_right.1 hdisj
      (mem_range_self x) ((Finset.mem_image.1 h).elim fun z hz => hz.2 ▸ mem_range_self z)
  rw [systemSumWith_union gp gn col st d c e he₁ he₂ h₁ h₂ hU hρ₁ hρ₂ hc hd hΦ₁ hΦ₂]
  simp only [hno]
  simp only [hf₁, hf₂]
  simp [assignSum, frozenAt]

end FieldTheoryResults.RimSystem

end
