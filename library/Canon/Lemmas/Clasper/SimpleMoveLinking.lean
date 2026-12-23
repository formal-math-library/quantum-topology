/-
A simple move of degree one changes linking numbers only between the components through the two
disk-leaves.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.TrivialLeafEdge
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Knot.CarrierComponents

/-!
# Simple `C_1`-moves and linking numbers

A simple tree clasper of degree `1` meets a link in two points.  A sublink which avoids one of
the two components through these points sees a trivial disk-leaf, so surgery leaves it alone.

## Main results

* `Clasper.IsAtlas.of_isClosed_subset`: an atlas in standard position for a set is in standard
  position for every part of it that is closed and has a closed complement in it.
* `Clasper.Link.IsSimpleCMove.exists_modelLinking_eq`: in the model space a simple `C_1`-move
  keeps the linking integral of every pair of components that does not contain both of two given
  components.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

section Subset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- An atlas in standard position with respect to a set is in standard position with respect to
every part of it which is closed and has a closed complement in it: each vertical segment of the
set in the chart of a disk-leaf is connected, so it lies in the part or outside it. -/
theorem IsAtlas.of_isClosed_subset {γ γ' : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hsub : γ' ⊆ γ)
    (hc : IsClosed γ') (hc' : IsClosed (γ \ γ')) :
    IsAtlas o γ' leaf diskLeaf node edge ends twist χ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp hm => h8 l p hp (hsub hm),
    fun v p hp hm => h9 v p hp (hsub hm), fun d => ?_⟩
  obtain ⟨F, hF, hiff⟩ := h10 d
  set η := χ (Sum.inr (Sum.inl d)) with hη
  refine ⟨F.filter fun ζ => η (0, ζ) ∈ γ', fun ζ hζ => hF ζ (Finset.mem_filter.1 hζ).1,
    fun p hp => ?_⟩
  have hline : ∀ ζ ∈ F, ∀ x ∈ Ioo (-1 : ℝ) 1, ((x, ζ) : ℝ × ℂ) ∈ diskLeafDomain :=
    fun ζ hζ x hx => Or.inl ⟨abs_lt.2 hx, lt_trans (hF ζ hζ) (by norm_num)⟩
  have key : ∀ ζ ∈ F, ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
      η (x, ζ) ∈ γ' → η (y, ζ) ∈ γ' := by
    intro ζ hζ x hx y hy hx'
    by_contra hy'
    have hcon : IsPreconnected ((fun z : ℝ => η (z, ζ)) '' Ioo (-1) 1) :=
      isPreconnected_Ioo.image _ (((h1 _).continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn fun z hz => hline ζ hζ z hz)
    obtain ⟨_, ⟨z, -, rfl⟩, hz, -, hz'⟩ := isPreconnected_closed_iff.1 hcon γ' (γ \ γ') hc hc'
      (by
        rintro _ ⟨z, hz, rfl⟩
        by_cases hm : η (z, ζ) ∈ γ'
        · exact Or.inl hm
        · exact Or.inr ⟨(hiff _ (hline ζ hζ z hz)).2 hζ, hm⟩)
      ⟨_, mem_image_of_mem _ hx, hx'⟩
      ⟨_, mem_image_of_mem _ hy, (hiff _ (hline ζ hζ y hy)).2 hζ, hy'⟩
    exact hz' hz
  have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> exact abs_lt.1 h
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  rw [Finset.mem_filter]
  constructor
  · intro hm
    exact ⟨(hiff p hp).1 (hsub hm), key _ ((hiff p hp).1 (hsub hm)) _ hp1 _ h0 hm⟩
  · rintro ⟨hpF, hm⟩
    exact key _ hpF _ h0 _ hp1 hm

end Subset

namespace Link

variable {c : ℕ} {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} {P : Fin 0 × Bool → ℝ × ℂ}
  {γ γ₁ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P c}

/-- Surgery on an edge keeps the linking integral of two components that both avoid one of its
disk-leaves. -/
theorem IsSurgery.modelLinking_eq_of_avoids {T : GraphClasper o γ.carrier} (hT : T.IsTree)
    (hS : T.IsStrict) (hk : T.degree = 1) (h : γ.IsSurgery T γ₁) (d : Fin T.numDiskLeaves)
    {i j : Fin c} (hij : i ≠ j) (hi : ∀ s, γ.toFun i s ∉ T.diskLeaf d)
    (hj : ∀ s, γ.toFun j s ∉ T.diskLeaf d) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ₁.toFun i) (γ₁.toFun j) := by
  obtain ⟨f, ⟨N, κ, ν, ⟨ends, twist, χ, hA, hN, hκ⟩, hK, hreg⟩, -, hcirc⟩ := h
  let e : Fin 2 ↪ Fin c := ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hij | exact absurd hab hij.symm⟩
  let δ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P 2 := ofLink (γ.toLink.sublink e)
  let δ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P 2 := ofLink (γ₁.toLink.sublink e)
  have hmemδ : ∀ {x}, x ∈ δ.carrier ↔ ∃ b s, γ.toFun (e b) s = x := by
    intro x
    rw [mem_carrier]
    exact ⟨fun hx => hx.elim (fun ⟨i, _⟩ => i.elim0) id, Or.inr⟩
  have hmemγ : ∀ {x}, x ∈ γ.carrier ↔ ∃ b s, γ.toFun b s = x := by
    intro x
    rw [mem_carrier]
    exact ⟨fun hx => hx.elim (fun ⟨i, _⟩ => i.elim0) id, Or.inr⟩
  have hsub : δ.carrier ⊆ γ.carrier := fun x hx => by
    obtain ⟨b, s, rfl⟩ := hmemδ.1 hx
    exact hmemγ.2 ⟨e b, s, rfl⟩
  have hc : IsClosed δ.carrier := by
    rw [carrier_eq_toLink_carrier]
    exact (isCompact_iUnion fun b => δ.toLink.isCompact_range b).isClosed
  have hc' : IsClosed (γ.carrier \ δ.carrier) := by
    have hset : γ.carrier \ δ.carrier = ⋃ b : {b : Fin c // ∀ a, e a ≠ b},
        range (γ.toFun b.1) := by
      ext x
      simp only [mem_sdiff, hmemγ, hmemδ, mem_iUnion, mem_range, Subtype.exists]
      constructor
      · rintro ⟨⟨b, s, rfl⟩, hn⟩
        exact ⟨b, fun a ha => hn ⟨a, s, by rw [ha]⟩, s, rfl⟩
      · rintro ⟨b, hb, s, rfl⟩
        exact ⟨⟨b, s, rfl⟩, fun ⟨a, t, ht⟩ => hb a (γ.toLink.injective ht).1⟩
    rw [hset]
    exact (isCompact_iUnion fun b : {b : Fin c // ∀ a, e a ≠ b} =>
      γ.toLink.isCompact_range b.1).isClosed
  have hA' := hA.of_isClosed_subset hsub hc hc'
  let T' : GraphClasper o δ.carrier :=
    { numLeaves := T.numLeaves, numDiskLeaves := T.numDiskLeaves, numNodes := T.numNodes,
      numEdges := T.numEdges, leaf := T.leaf, diskLeaf := T.diskLeaf, node := T.node,
      edge := T.edge, exists_atlas' := ⟨ends, twist, χ, hA'⟩ }
  have hd : T'.diskLeaf d ∩ δ.carrier = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxδ⟩
    obtain ⟨b, s, rfl⟩ := hmemδ.1 hxδ
    fin_cases b
    · exact hi s hx
    · exact hj s hx
  have hs : δ.IsSurgery T' δ' := ⟨f, ⟨N, κ, ν, ⟨ends, twist, χ, hA', hN, hκ⟩, hK, hreg⟩,
    fun a => a.elim0, fun b s => hcirc (e b) s⟩
  have he := hs.equivalent_of_trivial_diskLeaf_of_isTree (T := T') hT hS hk hd
  exact (he.modelLinking_eq (i := 0) (j := 1) (by decide)).symm

/-- **A simple `C_1`-move changes linking numbers only between the two components it clasps.**
For a simple `C_1`-move of links without arcs in the model space there are components `l`, `l'`,
those through the two disk-leaves, such that the linking integral of two components is kept
unless they include both `l` and `l'`. -/
theorem IsSimpleCMove.exists_modelLinking_eq (h : γ.IsSimpleCMove o 1 γ') :
    ∃ l l' : Fin c, ∀ i j, i ≠ j → (i ≠ l ∧ j ≠ l ∨ i ≠ l' ∧ j ≠ l') →
      modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) := by
  obtain ⟨T, γ₁, hT, hS, hsimple, hk, hs, he⟩ := h
  have hd2 : T.numDiskLeaves = 2 := by
    have hn : T.numNodes = 0 := by simpa [GraphClasper.degree] using hk
    have := hT.numDiskLeaves_eq hS
    have := hS.2
    omega
  have hcomp : ∀ d, ∃ l, ∀ i, i ≠ l → ∀ s, γ.toFun i s ∉ T.diskLeaf d := by
    intro d
    obtain ⟨x, hx⟩ := hsimple d
    have hxγ : x ∈ γ.carrier := (hx.superset (mem_singleton x)).2
    rcases mem_carrier.1 hxγ with ⟨i, -⟩ | ⟨l, t, ht⟩
    · exact i.elim0
    · refine ⟨l, fun i hil s hm => hil ?_⟩
      have hsx : γ.toFun i s = x := hx.subset ⟨hm, mem_carrier.2 (Or.inr ⟨i, s, rfl⟩)⟩
      exact (γ.toLink.injective (hsx.trans ht.symm)).1
  obtain ⟨l, hl⟩ := hcomp ⟨0, by omega⟩
  obtain ⟨l', hl'⟩ := hcomp ⟨1, by omega⟩
  refine ⟨l, l', fun i j hij hcase => ?_⟩
  rw [← he.modelLinking_eq hij]
  rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact hs.modelLinking_eq_of_avoids hT hS hk _ hij (hl i hi) (hl j hj)
  · exact hs.modelLinking_eq_of_avoids hT hS hk _ hij (hl' i hi) (hl' j hj)

end Link

end Clasper
