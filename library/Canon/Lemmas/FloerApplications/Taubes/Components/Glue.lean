/-
The gluing signs of curves in two parts multiply.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Transport
import Canon.Lemmas.FloerApplications.Signs.Product.Order
import Canon.Lemmas.FloerApplications.Taubes.Components.Split

/-!
# Gluing signs multiply over components

Let a family of curves be the union of two families, each with borders that glue with a sign.
Then the borders of the union, followed by the ends of the first family and those of the second,
glue with the product of the signs.

## Main results

* `FarFloer.Taubes.carriesWithSign_append`: the gluing signs multiply.
* `FarFloer.Taubes.carriesWithSign_exchange_neg`,
  `FarFloer.Taubes.carriesWithSign_exchange_pos`: two neighbouring ends are exchanged with the sign
  of graded lines.
-/

open scoped Manifold ContDiff Topology
open Set EmbeddedContact SingularInstanton FarFloer.Signs

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) {u : ι → Parametrisation M} (d : OrientationData α J)
  (lab : EndLabels u)

/-- Borders along the two parts, each followed by its ends, against their union followed by all
ends: the order changes without a sign when the border of the second part is even. -/
theorem isReordered_withEnds
    (b₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k))))
    (b₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k))))
    (hm : Even b₂.m) (hn : Even b₂.n) (L₁ : List (Σ k, (u (e (.inl k))).Domain))
    (L₂ : List (Σ k, (u (e (.inr k))).Domain)) (shift : ℝ) :
    IsReordered
      (lab.withEnds d ((extendBorder (fun k => e (.inl k)) b₁).append
          (extendBorder (fun k => e (.inr k)) b₂))
        (L₁.map (liftPoint fun k => e (.inl k)) ++ L₂.map (liftPoint fun k => e (.inr k))) shift)
      ((splitEquiv α J e u).push
        (productBorder (EndLabels.withEnds d (fun k => lab (e (.inl k))) b₁ L₁ shift)
          (EndLabels.withEnds d (fun k => lab (e (.inr k))) b₂ L₂ shift))) 1 := by
  rw [splitEquiv_push,
    ← withEnds_extendBorder (i := fun k => e (.inl k)) (e.injective.comp Sum.inl_injective) d lab,
    ← withEnds_extendBorder (i := fun k => e (.inr k)) (e.injective.comp Sum.inr_injective) d lab]
  let F : (Σ k, (u k).Domain) → Border (SectionAlong u) (FormAlong u) := fun x =>
    lab.endBorder d x shift
  have h := (isReordered_append_foldl F
    (lab.withEnds d (extendBorder (fun k => e (.inl k)) b₁) (L₁.map (liftPoint _)) shift)
    (extendBorder (fun k => e (.inr k)) b₂) (L₂.map (liftPoint _))).trans
      ((isReordered_foldl_append F (extendBorder (fun k => e (.inl k)) b₁)
        (extendBorder (fun k => e (.inr k)) b₂) hm hn (L₁.map (liftPoint _))).foldl F
          (L₂.map (liftPoint _)))
  rw [EndLabels.withEnds, List.foldl_append]
  exact h.symm

variable {e d lab}

/-- **Gluing signs multiply over components.**  The borders of the second family are even, and so
is the number of unknowns of the first or the index of the second. -/
theorem carriesWithSign_append {neg₁ pos₁ : List (Σ k, (u (e (.inl k))).Domain)}
    {neg₂ pos₂ : List (Σ k, (u (e (.inr k))).Domain)}
    {b₁ c₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k)))}
    {b₂ c₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))}
    {σ₁ σ₂ : ℤ}
    (h₁ : EndLabels.CarriesWithSign d (fun k => lab (e (.inl k))) neg₁ pos₁ b₁ c₁ σ₁)
    (h₂ : EndLabels.CarriesWithSign d (fun k => lab (e (.inr k))) neg₂ pos₂ b₂ c₂ σ₂)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hb : Even b₂.m ∧ Even b₂.n) (hc : Even c₂.m ∧ Even c₂.n)
    (hpar : ∀ T, Even (((EndLabels.withEnds d (fun k => lab (e (.inl k))) b₁ neg₁ (-T)).m +
      (EndLabels.withEnds d (fun k => lab (e (.inl k))) c₁ pos₁ T).m) *
        ((EndLabels.withEnds d (fun k => lab (e (.inr k))) b₂ neg₂ (-T)).m +
          (EndLabels.withEnds d (fun k => lab (e (.inr k))) b₂ neg₂ (-T)).n))) :
    lab.CarriesWithSign d
      (neg₁.map (liftPoint fun k => e (.inl k)) ++ neg₂.map (liftPoint fun k => e (.inr k)))
      (pos₁.map (liftPoint fun k => e (.inl k)) ++ pos₂.map (liftPoint fun k => e (.inr k)))
      ((extendBorder (fun k => e (.inl k)) b₁).append (extendBorder (fun k => e (.inr k)) b₂))
      ((extendBorder (fun k => e (.inl k)) c₁).append (extendBorder (fun k => e (.inr k)) c₂))
      (σ₁ * σ₂) := by
  obtain ⟨T₁, h₁⟩ := h₁
  obtain ⟨T₂, h₂⟩ := h₂
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have k := transportSign_productBorder (h₁ T ((le_max_left _ _).trans hT))
    (h₂ T ((le_max_right _ _).trans hT)) hσ₁ hσ₂
  rw [(hpar T).neg_one_pow, one_mul] at k
  obtain ⟨-, F, hF⟩ := k.1 0 ⟨le_rfl, zero_le_one⟩
  have k' := (splitEquiv α J e u).transportSign_push
    (D' := fun r => normalOperator α J u (lab.switchFunction T r))
    (fun w hw w' hw' => by
      rw [← hF] at hw hw' ⊢
      exact F.sub_mem hw hw') (hF ▸ F.zero_mem)
    (fun t x => splitEquiv_normalOperator e u (lab.switchFunction T t) x) k
  have := transportSign_of_isReordered k' (mul_ne_zero hσ₁ hσ₂)
    (isReordered_withEnds e d lab b₁ b₂ hb.1 hb.2 neg₁ neg₂ (-T))
    (isReordered_withEnds e d lab c₁ c₂ hc.1 hc.2 pos₁ pos₂ T)
  simpa using this

section

variable {neg pos : List (Σ k, (u k).Domain)} {b c : Border (SectionAlong u) (FormAlong u)} {σ : ℤ}

omit e in
/-- Two neighbouring ends of a list exchanged. -/
theorem isReordered_withEnds_exchange (L L' : List (Σ k, (u k).Domain)) (x y : Σ k, (u k).Domain)
    (shift : ℝ) :
    let f := d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)
    let g := d.framing (lab.orbit y.1 y.2) (lab.cover y.1 y.2)
    IsReordered (lab.withEnds d b (L ++ y :: x :: L') shift)
      (lab.withEnds d b (L ++ x :: y :: L') shift) ((-1) ^ (g.m * f.m + g.n * f.n)) := by
  let F : (Σ k, (u k).Domain) → Border (SectionAlong u) (FormAlong u) := fun x =>
    lab.endBorder d x shift
  have h := (isReordered_append_swap (lab.withEnds d b L shift) (F y) (F x)).foldl F L'
  rw [EndLabels.withEnds, EndLabels.withEnds, List.foldl_append, List.foldl_append]
  exact h

omit e in
/-- **Exchanging two neighbouring negative ends** changes the sign as for graded lines. -/
theorem carriesWithSign_exchange_neg {L L' : List (Σ k, (u k).Domain)} {x y : Σ k, (u k).Domain}
    (h : lab.CarriesWithSign d (L ++ x :: y :: L') pos b c σ) (hσ : σ ≠ 0) :
    let f := d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)
    let g := d.framing (lab.orbit y.1 y.2) (lab.cover y.1 y.2)
    lab.CarriesWithSign d (L ++ y :: x :: L') pos b c ((-1) ^ (g.m * f.m + g.n * f.n) * σ) := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  simpa using transportSign_of_isReordered (h T hT) hσ
    (isReordered_withEnds_exchange L L' x y (-T)) (.refl _)

omit e in
/-- **Exchanging two neighbouring positive ends** changes the sign as for graded lines. -/
theorem carriesWithSign_exchange_pos {L L' : List (Σ k, (u k).Domain)} {x y : Σ k, (u k).Domain}
    (h : lab.CarriesWithSign d neg (L ++ x :: y :: L') b c σ) (hσ : σ ≠ 0) :
    let f := d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)
    let g := d.framing (lab.orbit y.1 y.2) (lab.cover y.1 y.2)
    lab.CarriesWithSign d neg (L ++ y :: x :: L') b c (σ * (-1) ^ (g.m * f.m + g.n * f.n)) := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  simpa using transportSign_of_isReordered (h T hT) hσ (.refl _)
    (isReordered_withEnds_exchange L L' x y T)

end

end FarFloer.Taubes

end
