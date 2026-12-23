/-
Exponents of the weights of edges under gluing.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Systems
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Weights

/-!
# Exponents under gluing

Exponents at the tetrahedra of a triangulated bordism have the dual weights when they add up at
every edge to the Euler weight of its dual face.  A choice of owners gives such exponents, and
those of two pieces together are such exponents for the glued bordism: at an edge of the common
end they give `1 + 1 = 2`.

## Main definitions

* `FieldTheoryResults.Orbifold.HasDualWeights t n`: the exponents add up to the dual weights.

## Main results

* `FieldTheoryResults.Orbifold.hasDualWeights_ownerExponent`: a choice of owners gives such exponents.
* `FieldTheoryResults.Orbifold.IsGluedTriangulation.exists_hasDualWeights`: gluing.
-/

open Function
open scoped Manifold
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum

noncomputable section

namespace FieldTheoryResults.Orbifold

section Shares

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {T : TriangulationB M}
  {T' : TriangulationB M'} {g : Fin T.numVertices → Fin T'.numVertices}
  {n : T.Simplex 3 → Fin 4 → Fin 4 → ℕ} {n' : T'.Simplex 3 → Fin 4 → Fin 4 → ℕ}

/-- The share of the image of an edge is that of the edge. -/
theorem edgeShare_image (hg : Injective g) {s : T.Simplex 3} {s' : T'.Simplex 3}
    (hv : ∀ i, s'.vertex i = g (s.vertex i)) (hn : n' s' = n s)
    (e : Finset (Fin T.numVertices)) : edgeShare T' n' (e.image g) s' = edgeShare T n e s := by
  unfold edgeShare
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hv, hv, hn]
  refine if_congr (and_congr_right' ?_) rfl rfl
  rw [← (Finset.image_injective hg).eq_iff, Finset.image_insert, Finset.image_singleton]

/-- An edge which is the image of none gets no share from the image of a tetrahedron. -/
theorem edgeShare_eq_zero_of_forall_ne {s : T.Simplex 3} {s' : T'.Simplex 3}
    (hv : ∀ i, s'.vertex i = g (s.vertex i)) {e : Finset (Fin T'.numVertices)}
    (he : ∀ a : T.Simplex 1, a.1.image g ≠ e) : edgeShare T' n' e s' = 0 := by
  refine Finset.sum_eq_zero fun x _ => if_neg fun ⟨hx, hxe⟩ => he (s.edge x.1 x.2 hx) ?_
  rw [← hxe, hv, hv]
  show Finset.image g {s.vertex x.1, s.vertex x.2} = _
  rw [Finset.image_insert, Finset.image_singleton]

end Shares

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The exponents add up at every edge to the Euler weight of its dual face. -/
def HasDualWeights (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ e : t.toTriangulation.Simplex 1,
    ∑ s, edgeShare t.toTriangulation n e.1 s = dualWeight t e.1

section Owner

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ')

/-- **A choice of owners gives exponents with the dual weights.** -/
theorem hasDualWeights_ownerExponent
    {owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3}
    (ho : ∀ e, e.1 ⊆ (owner e).1) : HasDualWeights t (ownerExponent t owner) := by
  classical
  intro e
  have hedge : ∀ (s : t.toTriangulation.Simplex 3) (i j : Fin 4) (h : i < j),
      ({s.vertex i, s.vertex j} : Finset _) = e.1 → s.edge i j h = e :=
    fun s i j h he => Subtype.ext he
  rw [Finset.sum_eq_single (owner e)]
  · have hmem : ∀ v ∈ e.1, ∃ i, (owner e).vertex i = v := fun v hv => by
      have := Finset.range_orderEmbOfFin (owner e).1 (owner e).2.2
      exact (Set.ext_iff.1 this v).2 (ho e hv)
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.2.2
    obtain ⟨i, rfl⟩ := hmem a (by simp [he])
    obtain ⟨j, rfl⟩ := hmem b (by simp [he])
    have hij : i ≠ j := fun h => hab (congrArg _ h)
    obtain ⟨p, q, hpq, hp⟩ : ∃ p q, p < q ∧
        ({(owner e).vertex p, (owner e).vertex q} : Finset _) = e.1 := by
      rcases hij.lt_or_gt with h | h
      · exact ⟨i, j, h, he.symm⟩
      · exact ⟨j, i, h, (Finset.pair_comm _ _).trans he.symm⟩
    rw [edgeShare, Finset.sum_eq_single (p, q) ?_ (fun h => absurd (Finset.mem_univ _) h),
      if_pos ⟨hpq, hp⟩, ownerExponent, dif_pos hpq, psiExponent, hedge _ _ _ hpq hp, if_pos rfl]
    rintro ⟨x, y⟩ - hne
    refine if_neg fun ⟨hxy, hxe⟩ => ?_
    have h2 : ∀ z, (owner e).vertex z ∈ e.1 → z = p ∨ z = q := fun z hz => by
      rw [← hp, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.imp (fun h => (owner e).vertex.injective h) fun h => (owner e).vertex.injective h
    rcases h2 x (hxe ▸ Finset.mem_insert_self _ _) with rfl | rfl <;>
      rcases h2 y (hxe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with rfl | rfl
    · exact lt_irrefl _ hxy
    · exact hne rfl
    · exact lt_asymm hxy hpq
    · exact lt_irrefl _ hxy
  · intro s _ hs
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rw [ownerExponent, dif_pos hx.1, psiExponent, hedge _ _ _ hx.1 hx.2, if_neg hs.symm]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

end Owner

section Gluing

variable {Z : BordismB.ClosedOrientedManifold 2} {W₂ : BordismB Y Z} {W₃ : BordismB X Z}
  {τ'' : OrderedTriangulation Z} {j₁ : W.carrier → W₃.carrier} {j₂ : W₂.carrier → W₃.carrier}
  {t₁ : BordismTriangulation W τ τ'} {t₂ : BordismTriangulation W₂ τ' τ''}
  {t₃ : BordismTriangulation W₃ τ τ''}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t₃.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t₃.toTriangulation.numVertices}

/-- **The exponents of the pieces together have the dual weights of the glued bordism.** -/
theorem IsGluedTriangulation.exists_hasDualWeights
    (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t₃ g₁ g₂)
    {n₁ : t₁.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    {n₂ : t₂.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    (h₁ : HasDualWeights t₁ n₁) (h₂ : HasDualWeights t₂ n₂) :
    ∃ n, (∀ s, n (h.left s) = n₁ s) ∧ (∀ s, n (h.right s) = n₂ s) ∧ HasDualWeights t₃ n := by
  classical
  let ν : t₁.toTriangulation.Simplex 3 ⊕ t₂.toTriangulation.Simplex 3 ≃
      t₃.toTriangulation.Simplex 3 :=
    ((orbifoldTet t₁).symm.sumCongr (orbifoldTet t₂).symm).trans
      (h.tetEquiv.trans (orbifoldTet t₃))
  have hl : ∀ s, ν (.inl s) = h.left s := fun s =>
    (h.orbifoldTet_tetEquiv_inl _).trans (congrArg h.left ((orbifoldTet t₁).apply_symm_apply s))
  have hr : ∀ s, ν (.inr s) = h.right s := fun s =>
    (h.orbifoldTet_tetEquiv_inr _).trans (congrArg h.right ((orbifoldTet t₂).apply_symm_apply s))
  have hn₁ : ∀ s, (Sum.elim n₁ n₂ ∘ ν.symm) (h.left s) = n₁ s := fun s => by
    rw [← hl, comp_apply, Equiv.symm_apply_apply]; rfl
  have hn₂ : ∀ s, (Sum.elim n₁ n₂ ∘ ν.symm) (h.right s) = n₂ s := fun s => by
    rw [← hr, comp_apply, Equiv.symm_apply_apply]; rfl
  refine ⟨_, hn₁, hn₂, fun e => ?_⟩
  rw [← ν.sum_comp, Fintype.sum_sum_type]
  simp only [hl, hr]
  have hv₁ := fun (s : t₁.toTriangulation.Simplex 3) i => congrFun (h.left_vertex s) i
  have hv₂ := fun (s : t₂.toTriangulation.Simplex 3) i => congrFun (h.right_vertex s) i
  have hA := h.isAmalgam
  have case₁ : ∀ a : t₁.toTriangulation.Simplex 1, a.1.image g₁ = e.1 →
      ∑ s, edgeShare _ (Sum.elim n₁ n₂ ∘ ν.symm) e.1 (h.left s) = dualWeight t₁ a.1 :=
    fun a ha => by
      rw [← h₁ a, ← ha]
      exact Finset.sum_congr rfl fun s _ =>
        edgeShare_image hA.strictMono₀.injective (hv₁ s) (hn₁ s) _
  have case₂ : ∀ b : t₂.toTriangulation.Simplex 1, b.1.image g₂ = e.1 →
      ∑ s, edgeShare _ (Sum.elim n₁ n₂ ∘ ν.symm) e.1 (h.right s) = dualWeight t₂ b.1 :=
    fun b hb => by
      rw [← h₂ b, ← hb]
      exact Finset.sum_congr rfl fun s _ =>
        edgeShare_image hA.strictMono₁.injective (hv₂ s) (hn₂ s) _
  by_cases hboth : (∃ a : t₁.toTriangulation.Simplex 1, a.1.image g₁ = e.1) ∧
      ∃ b : t₂.toTriangulation.Simplex 1, b.1.image g₂ = e.1
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := hboth
    obtain ⟨q, hqa, hqb⟩ := h.image_eq_image_iff.1 (ha.trans hb.symm)
    have hq := h.isFull_left.outVertex_reflect q (hqa.symm ▸ a.2.1)
    obtain ⟨w, w₁, w₂⟩ := h.dualWeight_seam hq
    rw [case₁ a ha, case₂ b hb, ← hqa, ← hqb, w₁, w₂, ← ha, ← hqa, w]
  rcases h.simplexCases e with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [case₁ a ha, Finset.sum_eq_zero fun s _ => edgeShare_eq_zero_of_forall_ne (hv₂ s)
      fun b hb => hboth ⟨⟨a, ha⟩, b, hb⟩, add_zero, ← ha]
    refine (h.dualWeight_left (Finset.card_pos.1 (by rw [a.2.2]; norm_num)) fun q hq hqa =>
      hboth ⟨⟨a, ha⟩, ⟨q.image t₂.inVertex, t₂.mem_faces_of_mem_endFaces (Or.inl ⟨q, hq, rfl⟩),
        ?_⟩, ?_⟩).symm
    · rw [Finset.card_image_of_injective q t₂.strictMono_inVertex.injective,
        ← Finset.card_image_of_injective q t₁.strictMono_outVertex.injective, hqa, a.2.2]
    · show (q.image t₂.inVertex).image g₂ = e.1
      rw [← h.image_image_eq, hqa, ha]
  · rw [case₂ b hb, Finset.sum_eq_zero fun s _ => edgeShare_eq_zero_of_forall_ne (hv₁ s)
      fun a ha => hboth ⟨⟨a, ha⟩, b, hb⟩, zero_add, ← hb]
    refine (h.dualWeight_right (Finset.card_pos.1 (by rw [b.2.2]; norm_num)) fun q hq hqb =>
      hboth ⟨⟨⟨q.image t₁.outVertex, t₁.mem_faces_of_mem_endFaces (Or.inr ⟨q, hq, rfl⟩), ?_⟩,
        ?_⟩, b, hb⟩).symm
    · rw [Finset.card_image_of_injective q t₁.strictMono_outVertex.injective,
        ← Finset.card_image_of_injective q t₂.strictMono_inVertex.injective, hqb, b.2.2]
    · show (q.image t₁.outVertex).image g₁ = e.1
      rw [h.image_image_eq, hqb, hb]

end Gluing

end FieldTheoryResults.Orbifold

end
