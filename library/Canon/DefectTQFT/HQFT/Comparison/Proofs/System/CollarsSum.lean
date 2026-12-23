/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.ImageTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionAbsorb
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Degree

/-!
# A system with a family of collars

When a family of systems is attached to a first one at middles of the first, and a functional is
a sum of products over the family, each system of the family turns its factor into a function of
the labels and states of the first.

## Main results

* `FieldTheoryResults.RimSystem.systemSumWith_sum_family`: the sum is linear in its functional.
* `FieldTheoryResults.RimSystem.systemSumWith_union_collars_mul`: the sum of the union with a further
  factor on the first part, the values frozen at given points.
* `FieldTheoryResults.RimSystem.systemSumWith_union_collars`: the sum of the union.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

/-- The sum with a sum of functionals is the sum of the sums. -/
theorem systemSumWith_sum_family {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'}
    [Group G] (ρ : PathDegree W G) (T : TetraSystem W B) {k : Type*} [Field k] {J I₀ : Type*}
    [Nonempty J] [Nonempty I₀] (gp gn : TetWeights k J I₀) (col : G → Finset J)
    (st : J → J → J → Finset I₀) (d : J → k) (c : k) {K : Type*} [Fintype K]
    (Φ : K → (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c (fun χ s => ∑ κ, Φ κ χ s) =
      ∑ κ, systemSumWith ρ T gp gn col st d c (Φ κ) := by
  simp only [systemSumWith, assignSum, Finset.sum_mul, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable {W W₁ : Type} [TopologicalSpace W] [TopologicalSpace W₁] {B : Set W} {B₁ : Set W₁}
  {ι : Type} [Fintype ι] {V : ι → Type} [∀ c, TopologicalSpace (V c)] {Bc : ∀ c, Set (V c)}
  {T₁ : TetraSystem W₁ B₁} {i₁ : C(W₁, W)} (T : ∀ c, TetraSystem (V c) (Bc c)) (j : ∀ c, C(V c, W))
  (hj : IsAlone T j) {G : Type w'} [Group G] {ρ : PathDegree W G} {ρ₁ : PathDegree W₁ G}
  {ρc : ∀ c, PathDegree (V c) G} {k : Type*} [Field k]
  {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
  (d : J → k) (q : k) [Nonempty J] [Nonempty I₀]

/-- **The sum of a union with a family of systems**, with a further factor on the first part and
given values to freeze at. -/
theorem systemSumWith_union_collars_mul (hT : ∀ c, (T c).IsGlued) {U : TetraSystem W B}
    (hU : U.IsGlued) {ι₁ : Fin T₁.card → Fin U.card}
    {ι₂ : Fin (imageSystem T j hj).card → Fin U.card}
    (e : Fin T₁.card ⊕ Fin (imageSystem T j hj).card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁)
    (h₂ : IsPart (imageSystem T j hj) U ⟨Subtype.val, continuous_subtype_val⟩ ι₂)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρc : ∀ (c) {x y : V c} (p : Path x y), (ρc c).deg p = ρ.deg (p.map (j c).continuous))
    (hq : q ≠ 0) (hd : ∀ a, ∀ l ∈ col a, d l ≠ 0)
    (inner : ∀ c, Set (V c))
    (hsep : ∀ c v c' v', v ∉ inner c → j c v = j c' v' → (⟨c, v⟩ : Σ c, V c) = ⟨c', v'⟩)
    (hinV : ∀ c, ∀ v ∈ (T c).vertexPoints,
      j c v ∈ T₁.vertexPoints.image i₁ ↔ v ∈ inner c)
    (hinE : ∀ c, ∀ v ∈ (T c).edgeCentres, j c v ∈ T₁.edgeCentres.image i₁ ↔ v ∈ inner c)
    (hinF : ∀ c, ∀ v ∈ (T c).faceCentres, j c v ∈ T₁.faceCentres.image i₁ ↔ v ∈ inner c)
    {Φ₁ : (W₁ → J) → (W₁ → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₁.edgeCentres → EqOn s s' ↑T₁.faceCentres →
      Φ₁ χ s = Φ₁ χ' s')
    {K : Type*} [Fintype K] (f : K → ∀ c, (V c → J) → (V c → I₀) → k)
    (hf : ∀ κ c ⦃χ χ' s s'⦄, EqOn χ χ' ↑(T c).edgeCentres → EqOn s s' ↑(T c).faceCentres →
      f κ c χ s = f κ c χ' s')
    (κ₀ : (W₁ → J) → ∀ c, V c → J) (τ₀ : (W₁ → I₀) → ∀ c, V c → I₀)
    (hκ₀ : ∀ χ c, ∀ x ∈ T₁.edgeCentres, ∀ v ∈ (T c).edgeCentres, j c v = i₁ x →
      κ₀ χ c v = χ x)
    (hτ₀ : ∀ s c, ∀ x ∈ T₁.faceCentres, ∀ v ∈ (T c).faceCentres, j c v = i₁ x →
      τ₀ s c v = s x) :
    systemSumWith ρ U gp gn col st d q
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * ∑ κ, ∏ c, f κ c (χ ∘ j c) (s ∘ j c)) =
      systemSumWith ρ₁ T₁ gp gn col st d q fun χ s => Φ₁ χ s * ∑ κ, ∏ c,
        q⁻¹ ^ ((T c).vertexPoints.filter fun v => v ∉ inner c).card *
          assignSum (fun p => col (colourDeg (ρc c) (T c) p))
            ((T c).edgeCentres.filter fun v => v ∉ inner c) (κ₀ χ c) (fun μ =>
            (∏ p ∈ (T c).edgeCentres.filter fun v => v ∉ inner c, d (μ p)) *
              assignSum (stateSet (T c) st μ) ((T c).faceCentres.filter fun v => v ∉ inner c)
                (τ₀ s c) fun r => f κ c μ r * ∏ t, cellWeight (T c) gp gn t μ r) := by
  set i₂ : C(imageSet j, W) := ⟨Subtype.val, continuous_subtype_val⟩
  set Φ₂ : K → (imageSet j → J) → (imageSet j → I₀) → k :=
    fun κ χ s => ∏ c, f κ c (χ ∘ toImage j c) (s ∘ toImage j c) with hΦ₂
  have hmem : ∀ c, (∀ v ∈ (T c).edgeCentres,
      toImage j c v ∈ (imageSystem T j hj).edgeCentres) ∧ ∀ v ∈ (T c).faceCentres,
      toImage j c v ∈ (imageSystem T j hj).faceCentres := fun c => by
    rw [edgeCentres_imageSystem, faceCentres_imageSystem]
    exact ⟨fun v hv => Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hv⟩,
      fun v hv => Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hv⟩⟩
  refine Eq.trans ?_ ((systemSumWith_union_transfer gp gn col st d q e he₁ he₂ h₁ h₂ hU hρ₁
    (ρ₂ := ρ.comap i₂) (fun _ => rfl) hq hd (Φ₁ := Φ₁) hΦ₁
    (Φ₂ := fun χ s => ∑ κ, Φ₂ κ χ s) fun χ χ' s s' h h' => ?_).trans
      (systemSumWith_congr T₁ ρ₁ gp gn col st d q fun χ s hχ hs => ?_))
  · simp only [hΦ₂]
    rfl
  · exact Finset.sum_congr rfl fun κ _ => Finset.prod_congr rfl fun c _ =>
      hf κ c (fun v hv => h ((hmem c).1 v hv)) fun v hv => h' ((hmem c).2 v hv)
  have hadmE : ∀ c, ∀ v ∈ (T c).edgeCentres, v ∈ inner c →
      κ₀ χ c v ∈ col (colourDeg (ρc c) (T c) v) := by
    intro c v hv hin
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 ((hinE c v hv).2 hin)
    rw [hκ₀ χ c x hx v hv hxv.symm,
      ← colourDeg_imageSystem T j hj hT hU h₂ (ρ₂ := ρ.comap i₂) (fun _ => rfl) hρc c hv,
      ← h₂.colourDeg_eq (ρ₁ := ρ.comap i₂) (fun _ => rfl) hU ((hmem c).1 v hv),
      show i₂ (toImage j c v) = i₁ x from hxv.symm, h₁.colourDeg_eq hρ₁ hU hx]
    exact hχ x hx
  have hadmF : ∀ c (μ : V c → J), (∀ v ∈ (T c).edgeCentres, v ∈ inner c → μ v = κ₀ χ c v) →
      ∀ v ∈ (T c).faceCentres, v ∈ inner c → τ₀ s c v ∈ stateSet (T c) st μ v := by
    intro c μ hμ v hv hin
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 ((hinF c v hv).2 hin)
    rw [hτ₀ s c x hx v hv hxv.symm]
    obtain ⟨t, l, rfl⟩ := (T c).mem_faceCentres.1 hv
    obtain ⟨t', l', rfl⟩ := T₁.mem_faceCentres.1 hx
    obtain ⟨u, hu⟩ : ∃ u, ∀ y, U.cell (ι₂ u) y = j c ((T c).cell t y) :=
      ⟨imageIndex T ⟨c, t⟩, fun y => (h₂.cell_eq _ y).trans
        (congrArg (fun f : C(stdSimplex ℝ (Fin 4), imageSet j) => (f y).1)
          (imageCell_index T j c t))⟩
    have hedge := U.edgeCentre_eq_of_faceCentre_eq (a := (ι₂ u, l)) (b := (ι₁ t', l'))
      ((hu _).trans (hxv.symm.trans (h₁.faceCentre_eq t' l').symm))
    -- the edges of the face come from edges of the first part
    have key : ∀ p r : Fin 3, p < r →
        μ ((T c).edgeCentre t (l.succAbove p) (l.succAbove r)) =
          χ (T₁.edgeCentre t' (l'.succAbove p) (l'.succAbove r)) := by
      intro p r hpr
      have e₁ : j c ((T c).edgeCentre t (l.succAbove p) (l.succAbove r)) =
          i₁ (T₁.edgeCentre t' (l'.succAbove p) (l'.succAbove r)) :=
        ((hu _).symm.trans (hedge p r)).trans (h₁.edgeCentre_eq t' _ _)
      have hm : T₁.edgeCentre t' (l'.succAbove p) (l'.succAbove r) ∈ T₁.edgeCentres :=
        T₁.mem_edgeCentres.2 ⟨t', _, _, Fin.strictMono_succAbove l' hpr, rfl⟩
      have hm' : (T c).edgeCentre t (l.succAbove p) (l.succAbove r) ∈ (T c).edgeCentres :=
        (T c).mem_edgeCentres.2 ⟨t, _, _, Fin.strictMono_succAbove l hpr, rfl⟩
      rw [hμ _ hm' ((hinE c _ hm').1 (e₁ ▸ Finset.mem_image_of_mem _ hm)),
        hκ₀ χ c _ hm _ hm' e₁]
    have h := hs _ hx
    rw [stateSet_faceCentre] at h
    rwa [stateSet_faceCentre, key 1 2 (by decide), key 0 2 (by decide), key 0 1 (by decide)]
  refine congrArg (Φ₁ χ s * ·) ?_
  rw [transferFunctional]
  simp only [Finset.mul_sum, systemSumWith_sum_family]
  exact Finset.sum_congr rfl fun κ _ => transferFunctional_imageSystem T j hj gp gn col st d q
    hT hU h₂ (ρ₂ := ρ.comap i₂) (fun _ => rfl) hρc h₁.injective hq hd inner hsep hinV hinE hinF
    (hf κ) (κ₀ χ) (τ₀ s) (hκ₀ χ) (hτ₀ s) hadmE hadmF

/-- **The sum of a union with a family of systems that turn the factors of a functional into
functions of the first part.** -/
theorem systemSumWith_union_collars (hT : ∀ c, (T c).IsGlued) {U : TetraSystem W B}
    (hU : U.IsGlued) {ι₁ : Fin T₁.card → Fin U.card}
    {ι₂ : Fin (imageSystem T j hj).card → Fin U.card}
    (e : Fin T₁.card ⊕ Fin (imageSystem T j hj).card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁)
    (h₂ : IsPart (imageSystem T j hj) U ⟨Subtype.val, continuous_subtype_val⟩ ι₂)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρc : ∀ (c) {x y : V c} (p : Path x y), (ρc c).deg p = ρ.deg (p.map (j c).continuous))
    (hq : q ≠ 0) (hd : ∀ a, ∀ l ∈ col a, d l ≠ 0)
    (inner : ∀ c, Set (V c))
    (hsep : ∀ c v c' v', v ∉ inner c → j c v = j c' v' → (⟨c, v⟩ : Σ c, V c) = ⟨c', v'⟩)
    (hinV : ∀ c, ∀ v ∈ (T c).vertexPoints,
      j c v ∈ T₁.vertexPoints.image i₁ ↔ v ∈ inner c)
    (hinE : ∀ c, ∀ v ∈ (T c).edgeCentres, j c v ∈ T₁.edgeCentres.image i₁ ↔ v ∈ inner c)
    (hinF : ∀ c, ∀ v ∈ (T c).faceCentres, j c v ∈ T₁.faceCentres.image i₁ ↔ v ∈ inner c)
    {K : Type*} [Fintype K] (f : K → ∀ c, (V c → J) → (V c → I₀) → k)
    (hf : ∀ κ c ⦃χ χ' s s'⦄, EqOn χ χ' ↑(T c).edgeCentres → EqOn s s' ↑(T c).faceCentres →
      f κ c χ s = f κ c χ' s')
    (g : K → (W₁ → J) → (W₁ → I₀) → ι → k)
    (hg : ∀ κ χ s, (∀ p ∈ T₁.edgeCentres, χ p ∈ col (colourDeg ρ₁ T₁ p)) →
      (∀ p ∈ T₁.faceCentres, s p ∈ stateSet T₁ st χ p) →
      ∀ c (κ₀ : V c → J) (τ₀ : V c → I₀),
        (∀ x ∈ T₁.edgeCentres, ∀ v ∈ (T c).edgeCentres, j c v = i₁ x → κ₀ v = χ x) →
        (∀ x ∈ T₁.faceCentres, ∀ v ∈ (T c).faceCentres, j c v = i₁ x → τ₀ v = s x) →
        q⁻¹ ^ ((T c).vertexPoints.filter fun v => v ∉ inner c).card *
          assignSum (fun p => col (colourDeg (ρc c) (T c) p))
            ((T c).edgeCentres.filter fun v => v ∉ inner c) κ₀ (fun μ =>
            (∏ p ∈ (T c).edgeCentres.filter fun v => v ∉ inner c, d (μ p)) *
              assignSum (stateSet (T c) st μ) ((T c).faceCentres.filter fun v => v ∉ inner c)
                τ₀ fun r => f κ c μ r * ∏ t, cellWeight (T c) gp gn t μ r) =
          g κ χ s c) :
    systemSumWith ρ U gp gn col st d q (fun χ s => ∑ κ, ∏ c, f κ c (χ ∘ j c) (s ∘ j c)) =
      systemSumWith ρ₁ T₁ gp gn col st d q fun χ s => ∑ κ, ∏ c, g κ χ s c := by
  let κ₀ : (W₁ → J) → ∀ c, V c → J := fun χ c v =>
    extend i₁ χ (fun _ => Classical.arbitrary J) (j c v)
  let τ₀ : (W₁ → I₀) → ∀ c, V c → I₀ := fun s c v =>
    extend i₁ s (fun _ => Classical.arbitrary I₀) (j c v)
  have hκ₀ : ∀ χ c, ∀ x ∈ T₁.edgeCentres, ∀ v ∈ (T c).edgeCentres, j c v = i₁ x →
      κ₀ χ c v = χ x := fun χ c x _ v _ h =>
    (congrArg _ h).trans (h₁.injective.extend_apply _ _ _)
  have hτ₀ : ∀ s c, ∀ x ∈ T₁.faceCentres, ∀ v ∈ (T c).faceCentres, j c v = i₁ x →
      τ₀ s c v = s x := fun s c x _ v _ h =>
    (congrArg _ h).trans (h₁.injective.extend_apply _ _ _)
  refine Eq.trans ?_ ((systemSumWith_union_collars_mul T j hj gp gn col st d q hT hU e he₁ he₂
    h₁ h₂ hρ₁ hρc hq hd inner hsep hinV hinE hinF (Φ₁ := fun _ _ => 1) (fun _ _ _ _ _ _ => rfl)
    f hf κ₀ τ₀ hκ₀ hτ₀).trans
      (systemSumWith_congr T₁ ρ₁ gp gn col st d q fun χ s hχ hs => ?_))
  · simp only [one_mul]
  · rw [one_mul]
    exact Finset.sum_congr rfl fun κ _ => Finset.prod_congr rfl fun c _ =>
      hg κ χ s hχ hs c (κ₀ χ c) (τ₀ s c) (hκ₀ χ c) (hτ₀ s c)

end FieldTheoryResults.RimSystem

end
