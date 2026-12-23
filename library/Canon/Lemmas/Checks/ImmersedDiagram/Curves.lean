/-
A compact set that is a one-dimensional manifold off finitely many points is a union of curves.
-/
import Canon.Lemmas.Topology.OpenArcEnds
import Canon.Lemmas.Topology.OpenArcFinite

/-!
# Circles and closed intervals

`Checks.ImmersedDiagram.Curves n m` is the disjoint union of `n` circles and `m` closed
intervals.  Let `K` be a compact subset of a Hausdorff space and let finitely many points `M` of
`K` be given, such that `K \ M` is dense in `K` and is covered by finitely many open arcs.  Then
`K` is the image of such a union under a continuous map that sends the ends of the intervals, and
nothing else, to `M`, and is injective elsewhere: `Checks.ImmersedDiagram.exists_curves`.
-/

open Set Topology

namespace Checks.ImmersedDiagram

/-- The disjoint union of `n` circles and `m` closed intervals. -/
abbrev Curves (n m : ℕ) : Type := (Fin n × Circle) ⊕ (Fin m × unitInterval)

/-- The boundary points of the union of circles and intervals: the ends of the intervals. -/
def ends (n m : ℕ) : Set (Curves n m) := {x | ∃ i, x = .inr (i, 0) ∨ x = .inr (i, 1)}

variable {n m : ℕ}

/-- No point of a circle is an end. -/
theorem inl_notMem_ends (x : Fin n × Circle) : (.inl x : Curves n m) ∉ ends n m := by
  rintro ⟨i, h | h⟩ <;> exact Sum.inl_ne_inr h

/-- A point of an interval is an end exactly if it is `0` or `1`. -/
theorem inr_mem_ends {x : Fin m × unitInterval} :
    (.inr x : Curves n m) ∈ ends n m ↔ x.2 = 0 ∨ x.2 = 1 := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact Or.inl (congrArg Prod.snd (Sum.inr_injective h))
    · exact Or.inr (congrArg Prod.snd (Sum.inr_injective h))
  · rintro (h | h)
    · exact ⟨x.1, Or.inl (by rw [← h])⟩
    · exact ⟨x.1, Or.inr (by rw [← h])⟩

/-- There are finitely many ends. -/
theorem finite_ends (n m : ℕ) : (ends n m).Finite := by
  refine ((finite_range fun i : Fin m => (.inr (i, 0) : Curves n m)).union
    (finite_range fun i : Fin m => (.inr (i, 1) : Curves n m))).subset ?_
  rintro _ ⟨i, rfl | rfl⟩
  exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K M : Set X}

/-- One member of the disjoint cover of `K \ M` by arcs and circles: a circle, or an arc with its
ends. -/
private theorem exists_curve (hK : IsCompact K) (hM : (K ∩ M).Finite) {Y : Set ↥(K \ M)}
    (hYc : IsClosed Y) {χ : ℝ → ↥(K \ M)} (hχ : IsOpenEmbedding χ) (hχY : range χ = Y) :
    ∃ δ : unitInterval → X, Continuous δ ∧ range δ ⊆ K ∧ range δ \ M = Subtype.val '' Y ∧
      (∀ t, δ t ∈ M ↔ t = 0 ∨ t = 1) ∧ ∀ s t, δ s = δ t → s = t ∨ δ s ∈ M := by
  have hsub : Subtype.val '' Y ⊆ K := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2.1
  set K' : Set X := closure (Subtype.val '' Y)
  have hK' : K' ⊆ K := closure_minimal hsub hK.isClosed
  have hdiff : K' \ M = Subtype.val '' Y := by
    ext x
    constructor
    · rintro ⟨hx, hxM⟩
      have h1 : (⟨x, hK' hx, hxM⟩ : ↥(K \ M)) ∈ closure Y := closure_subtype.2 hx
      rw [hYc.closure_eq] at h1
      exact ⟨_, h1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨subset_closure ⟨y, hy, rfl⟩, y.2.2⟩
  have hmem : ∀ t, (χ t).1 ∈ K' \ M := fun t => hdiff ▸ ⟨χ t, hχY ▸ mem_range_self t, rfl⟩
  let χ' : ℝ → ↥(K' \ M) := fun t => ⟨(χ t).1, hmem t⟩
  have hχ' : Continuous χ' := (continuous_subtype_val.comp hχ.continuous).subtype_mk _
  have hι : Continuous fun z : ↥(K' \ M) => (⟨z.1, hK' z.2.1, z.2.2⟩ : ↥(K \ M)) :=
    continuous_subtype_val.subtype_mk _
  have hemb : IsEmbedding χ' := IsEmbedding.of_comp hχ' hι hχ.isEmbedding
  have hsurj : range χ' = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨y, hy, hyz⟩ : z.1 ∈ Subtype.val '' Y := hdiff ▸ z.2
    obtain ⟨t, rfl⟩ : y ∈ range χ := hχY ▸ hy
    exact ⟨t, Subtype.ext hyz⟩
  obtain ⟨δ, hδ, hδK, h0, h1, hint, hinj⟩ :=
    OpenArc.exists_continuous_unitInterval_of_isOpenEmbedding_diff
      (hK.of_isClosed_subset isClosed_closure hK') (hM.subset (inter_subset_inter_left M hK'))
      (fun m hm => by rw [hdiff]; exact hm.1) ⟨hemb, hsurj ▸ isOpen_univ⟩ hsurj
  refine ⟨δ, hδ, hδK ▸ hK', hδK ▸ hdiff, fun t => ⟨fun ht => ?_, ?_⟩, fun s t h => ?_⟩
  · by_contra h
    push Not at h
    exact hint t h.1 h.2 ht
  · rintro (rfl | rfl)
    exacts [h0, h1]
  · rcases hinj s t h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl h, Or.inr h0, Or.inr h1]

/-- **A compact set with a finite atlas off finitely many points is a union of curves.**  Let `K`
be compact, with finitely many points in `M`, all of them limits of points of `K \ M`, and let
finitely many open arcs cover `K \ M`.  Then `K` is the image of finitely many circles and closed
intervals under a continuous map that sends exactly the ends of the intervals to `M` and is
injective apart from them. -/
theorem exists_curves (hK : IsCompact K) (hM : (K ∩ M).Finite)
    (hcl : ∀ m ∈ K ∩ M, m ∈ closure (K \ M)) {F : Set (ℝ → ↥(K \ M))} (hF : F.Finite)
    (hemb : ∀ φ ∈ F, IsOpenEmbedding φ) (hcov : ⋃ φ ∈ F, range φ = univ) :
    ∃ (n m : ℕ) (Φ : Curves n m → X), Continuous Φ ∧ range Φ = K ∧
      (∀ x, Φ x ∈ M ↔ x ∈ ends n m) ∧
      ∀ x y, Φ x = Φ y → x = y ∨ (x ∈ ends n m ∧ y ∈ ends n m) := by
  classical
  obtain ⟨𝒞, h𝒞, hdisj, hun, hmem⟩ := OpenArc.exists_finite_pairwiseDisjoint_of_finite hF hemb
  rw [hcov] at hun
  have hclosed : ∀ Y ∈ 𝒞, IsClosed Y := fun Y hY => by
    have hc : Yᶜ = ⋃₀ (𝒞 \ {Y}) := by
      ext x
      constructor
      · intro hx
        obtain ⟨Z, hZ, hxZ⟩ : x ∈ ⋃₀ 𝒞 := hun ▸ mem_univ x
        exact ⟨Z, ⟨hZ, fun h => hx (h ▸ hxZ)⟩, hxZ⟩
      · rintro ⟨Z, ⟨hZ, hne⟩, hxZ⟩ hxY
        exact disjoint_left.1 (hdisj hZ hY hne) hxZ hxY
    rw [← isOpen_compl_iff, hc]
    exact isOpen_sUnion fun Z hZ => (hmem Z hZ.1).1
  have heq : ∀ {Y Z : Set ↥(K \ M)} {y : ↥(K \ M)}, Y ∈ 𝒞 → Z ∈ 𝒞 → y ∈ Y → y ∈ Z → Y = Z :=
    fun hY hZ hy hz => by
      by_contra hne
      exact disjoint_left.1 (hdisj hY hZ hne) hy hz
  -- the circles and the arcs
  let A : Set (Set ↥(K \ M)) := {Y ∈ 𝒞 | ∃ γ : Circle → ↥(K \ M), IsEmbedding γ ∧ range γ = Y}
  let B : Set (Set ↥(K \ M)) := 𝒞 \ A
  have hA : Finite A := h𝒞.subset fun Y hY => hY.1
  have hB : Finite B := h𝒞.subset fun Y hY => hY.1
  choose γ hγ hγY using fun Y : A => Y.2.2
  choose δ hδ hδK hδY hδM hδinj using fun Y : B =>
    let h := (hmem Y.1 Y.2.1).2.resolve_right fun h => Y.2.2 ⟨Y.2.1, h⟩
    exists_curve hK hM (hclosed _ Y.2.1) h.choose_spec.1 h.choose_spec.2
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin B
  let Φ : Curves n m → X :=
    Sum.elim (fun x => (γ (a.symm x.1) x.2 : X)) fun x => δ (b.symm x.1) x.2
  have hΦM : ∀ x, Φ x ∈ M ↔ x ∈ ends n m := by
    rintro (x | x)
    · exact iff_of_false (fun h => (γ (a.symm x.1) x.2).2.2 h) (inl_notMem_ends x)
    · exact (hδM (b.symm x.1) x.2).trans inr_mem_ends.symm
  have hcirc : ∀ (Y : A) z, γ Y z ∈ Y.1 := fun Y z => hγY Y ▸ mem_range_self z
  have harc : ∀ (Y : B) t, δ Y t ∉ M → ∃ y ∈ Y.1, (y : X) = δ Y t := fun Y t ht => by
    have h1 : δ Y t ∈ range (δ Y) \ M := ⟨mem_range_self t, ht⟩
    rwa [hδY] at h1
  have hcont : Continuous Φ := Continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun i =>
      continuous_subtype_val.comp (hγ (a.symm i)).continuous)
    (continuous_prod_of_discrete_left.2 fun i => hδ (b.symm i))
  refine ⟨n, m, Φ, hcont, Subset.antisymm ?_ ?_, hΦM, ?_⟩
  · rintro _ ⟨x | x, rfl⟩
    exacts [(γ (a.symm x.1) x.2).2.1, hδK (b.symm x.1) (mem_range_self x.2)]
  · have hsub : K \ M ⊆ range Φ := fun x hx => by
      obtain ⟨Y, hY, hxY⟩ : (⟨x, hx⟩ : ↥(K \ M)) ∈ ⋃₀ 𝒞 := hun ▸ mem_univ _
      by_cases hYA : Y ∈ A
      · obtain ⟨z, hz⟩ : (⟨x, hx⟩ : ↥(K \ M)) ∈ range (γ ⟨Y, hYA⟩) := hγY ⟨Y, hYA⟩ ▸ hxY
        exact ⟨.inl (a ⟨Y, hYA⟩, z), by simp [Φ, hz]⟩
      · have h1 : x ∈ range (δ ⟨Y, hY, hYA⟩) \ M := hδY ⟨Y, hY, hYA⟩ ▸ ⟨_, hxY, rfl⟩
        obtain ⟨t, ht⟩ := h1.1
        exact ⟨.inr (b ⟨Y, hY, hYA⟩, t), by simp [Φ, ht]⟩
    exact fun x hx => by
      by_cases hxM : x ∈ M
      · exact closure_minimal hsub (isCompact_range hcont).isClosed (hcl x ⟨hx, hxM⟩)
      · exact hsub ⟨hx, hxM⟩
  · have hmix : ∀ x y, Φ (.inl x) ≠ Φ (.inr y) := fun x y h => by
      have hy : δ (b.symm y.1) y.2 ∉ M := fun h1 =>
        (γ (a.symm x.1) x.2).2.2 (show Φ (.inl x) ∈ M from h ▸ h1)
      obtain ⟨z, hz, hzy⟩ := harc _ _ hy
      have h1 : γ (a.symm x.1) x.2 = z := Subtype.ext (h.trans hzy.symm)
      exact (b.symm y.1).2.2 (heq (a.symm x.1).2.1 (b.symm y.1).2.1 (hcirc _ _) (h1 ▸ hz) ▸
        (a.symm x.1).2)
    rintro (⟨i, s⟩ | ⟨i, s⟩) (⟨j, t⟩ | ⟨j, t⟩) h
    · left
      have h1 : γ (a.symm i) s = γ (a.symm j) t := Subtype.ext h
      obtain rfl : i = j := a.symm.injective (Subtype.ext (heq (a.symm i).2.1 (a.symm j).2.1
        (hcirc (a.symm i) s) (h1.symm ▸ hcirc (a.symm j) t)))
      rw [(hγ (a.symm i)).injective h1]
    · exact absurd h (hmix _ _)
    · exact absurd h.symm (hmix _ _)
    · by_cases hM' : Φ (.inr (i, s)) ∈ M
      · exact Or.inr ⟨(hΦM _).1 hM', (hΦM _).1 (h ▸ hM')⟩
      · left
        obtain ⟨y, hy, hys⟩ := harc (b.symm i) s hM'
        obtain ⟨z, hz, hzt⟩ := harc (b.symm j) t (show Φ (.inr (j, t)) ∉ M from h ▸ hM')
        obtain rfl : y = z := Subtype.ext (hys.trans (h.trans hzt.symm))
        obtain rfl : i = j := b.symm.injective (Subtype.ext (heq (b.symm i).2.1 (b.symm j).2.1
          hy hz))
        rw [(hδinj _ s t h).resolve_right hM']

end Checks.ImmersedDiagram
