/-
Temperley–Lieb diagrams are the isotopy classes of disjoint arcs in the square.
-/
import Canon.Lemmas.Checks.TemperleyLieb.DrawnArcs
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Jordan.Straighten
import Canon.Lemmas.Jordan.Tripods

/-!
# Temperley–Lieb diagrams are the isotopy classes of disjoint arcs

Two systems of disjoint arcs in the square with the same ends join these ends in the same pairs
exactly when an isotopy of the square that keeps its boundary carries one system to the other.  So
the crossingless pairings `TemperleyLiebB.Diagram` are the isotopy classes of the ways to join the
boundary points by disjoint arcs.

That arcs with the same pairing are isotopic is the Schoenflies theorem with disjoint crosscuts,
followed by Alexander's trick.

## Main results

* `Checks.DrawnArcs.isAmbientIsotopic_iff`
* `Checks.DrawnArcs.exists_equiv_isotopyClasses`
-/

open Set Sum Jordan
open scoped unitInterval

namespace Checks.DrawnArcs

open TemperleyLiebB TemperleyLieb

variable {m n a a' : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {arc' : Fin a' → ℝ → ℝ × ℝ}
  {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}

/-- Some isotopy of the plane that moves no point off the open unit square carries `C` to `C'`. -/
def IsAmbientIsotopic (C C' : Set (ℝ × ℝ)) : Prop :=
  ∃ Ψ : I → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Continuous (fun q : I × (ℝ × ℝ) => Ψ q.1 q.2) ∧
    (∀ p, Ψ 0 p = p) ∧ (∀ t, ∀ p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, Ψ t p = p) ∧ Ψ 1 '' C = C'

/-- The chosen points do not lie in the open square. -/
theorem mark_notMem (x : Fin m ⊕ Fin n) : mark x ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rcases x with i | j
  exacts [fun h => lt_irrefl _ h.2.1, fun h => lt_irrefl _ h.2.2]

/-- The arcs correspond to the pairs, each given by the point that comes first. -/
theorem exists_bijective (h : IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ))
    (hf : Joins arc f) :
    ∃ i : {x // boundaryPos x < boundaryPos (f x)} → Fin a, Function.Bijective i ∧
      ∀ x, ({arc (i x) 0, arc (i x) 1} : Set (ℝ × ℝ)) = {mark x.1, mark (f x.1)} := by
  obtain ⟨hinv, hfix, -⟩ := isDiagram_of_joins h hf
  choose i hi using hf
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x => i x.1, ⟨fun x y hxy => ?_, fun j => ?_⟩, fun x => hi x.1⟩
  · have e := (hi x.1).symm.trans ((congrArg (fun k => ({arc k 0, arc k 1} : Set (ℝ × ℝ)))
      hxy).trans (hi y.1))
    rcases Set.pair_eq_pair_iff.1 e with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Subtype.ext (mark_injective h0)
    · have hx := x.2
      have hy := y.2
      rw [mark_injective h0, hinv] at hx
      exact absurd hx hy.not_gt
  · obtain ⟨x, hx⟩ : arc j 0 ∈ range (mark : Fin m ⊕ Fin n → ℝ × ℝ) := by
      rw [range_mark, ← h.2.2.2.2.2]
      exact mem_iUnion.2 ⟨j, Or.inl rfl⟩
    have key : ∀ y, (mark x = mark y ∨ mark x = mark (f y)) → i y = j := fun y hy => by
      have h2 : arc j 0 ∈ ({arc (i y) 0, arc (i y) 1} : Set (ℝ × ℝ)) := by
        rw [hi, ← hx]
        exact hy
      rcases h2 with h2 | h2
      exacts [(h.2.2.1 _ _ _ m0 _ m0 h2).1.symm, (h.2.2.1 _ _ _ m0 _ m1 h2).1.symm]
    rcases lt_trichotomy (boundaryPos x) (boundaryPos (f x)) with h1 | h1 | h1
    · exact ⟨⟨x, h1⟩, key x (Or.inl rfl)⟩
    · exact absurd (boundaryPos_injective h1).symm (hfix x)
    · exact ⟨⟨f x, by rwa [hinv]⟩, key (f x) (Or.inr (by rw [hinv]))⟩

/-- **Disjoint arcs that join the same points are isotopic.** -/
theorem isAmbientIsotopic_of_joins
    (h : IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) (hf : Joins arc f)
    (h' : IsParametrisation m n arc' (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) (hf' : Joins arc' f) :
    IsAmbientIsotopic (picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ))
      (picture arc' (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) := by
  classical
  let e : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let A : Set ℂ := Icc 0 1 ×ℂ Icc 0 1
  have hA : Convex ℝ A := ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hAc : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hAi : interior A = Ioo 0 1 ×ℂ Ioo 0 1 := by
    rw [Complex.interior_reProdIm, interior_Icc]
  have hAn : (interior A).Nonempty := ⟨⟨1 / 2, 1 / 2⟩, by rw [hAi]; constructor <;> norm_num⟩
  have heA (p : ℝ × ℝ) : e p ∈ interior A ↔ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [hAi]
    exact Iff.rfl
  have hmark (x : Fin m ⊕ Fin n) : e (mark x) ∈ frontier A := by
    rw [hAc.isClosed.frontier_eq]
    refine ⟨?_, fun h => mark_notMem x ((heA _).1 h)⟩
    rcases x with i | j
    exacts [⟨Ioo_subset_Icc_self (div_mem_Ioo i), le_rfl, zero_le_one⟩,
      ⟨Ioo_subset_Icc_self (div_mem_Ioo j), zero_le_one, le_rfl⟩]
  -- the arcs as crosscuts of the square
  have cut : ∀ {a : ℕ} {arc : Fin a → ℝ → ℝ × ℝ},
      IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) → Joins arc f →
      ∃ L : {x // boundaryPos x < boundaryPos (f x)} → Set ℂ,
        (∀ x, IsArc (L x) (e (mark x.1)) (e (mark (f x.1)))) ∧
        (∀ x, L x ⊆ inside (frontier A) ∪ {e (mark x.1), e (mark (f x.1))}) ∧
        (∀ x y, x ≠ y → Disjoint (L x) (L y)) ∧
        e '' picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) = ⋃ x, L x := by
    intro a arc h hf
    obtain ⟨i, hi, hiL⟩ := exists_bijective h hf
    have hL (j : Fin a) : IsArc (arc j '' Icc 0 1) (arc j 0) (arc j 1) :=
      ⟨arc j, (h.1 j).1.continuous.continuousOn, fun s hs t ht hst =>
        (h.2.2.1 j j s hs t ht hst).2, rfl, rfl, rfl⟩
    refine ⟨fun x => e '' (arc (i x) '' Icc 0 1), fun x => ?_, fun x => ?_, fun x y hxy => ?_, ?_⟩
    · have hc := (hL (i x)).image e.continuous.continuousOn e.injective.injOn
      rcases Set.pair_eq_pair_iff.1 (hiL x) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rwa [h0, h1] at hc
      · rw [h0, h1] at hc
        exact hc.symm
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [inside_frontier_of_convex hA hAc hAn, ← image_pair, ← hiL x]
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inr ⟨_, Or.inl rfl, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr ⟨_, Or.inr rfl, rfl⟩
      exact Or.inl ((heA _).2 ((h.1 _).2.2 t ⟨h0, h1⟩))
    · rw [disjoint_image_iff e.injective]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      exact hxy (hi.1 (h.2.2.1 _ _ t ht s hs hst).1.symm)
    · rw [← image_iUnion, hi.2.iUnion_comp fun j => arc j '' Icc 0 1, picture,
        iUnion_of_empty fun j : Fin 0 => range (Fin.elim0 j : ℝ → ℝ × ℝ), union_empty]
  obtain ⟨L, hL, hLJ, hd, hu⟩ := cut h hf
  obtain ⟨L', hL', hLJ', hd', hu'⟩ := cut h' hf'
  have hJ := isJordanCurve_frontier_of_convex hA hAc hAn
  obtain ⟨H, hHc, hHi, hHA, hHJ, hHL⟩ := exists_homeomorph_cell_of_crosscuts Finset.univ hJ hJ
    (h₀ := id) continuousOn_id (injOn_id _) (image_id _) L L' (fun x => e (mark x.1))
    (fun x => e (mark (f x.1))) (fun x _ => hL x) (fun x _ => hLJ x) (fun x _ => hmark _)
    (fun x _ => hmark _) (fun x _ y _ => hd x y) (fun x _ => hL' x) (fun x _ => hLJ' x)
    fun x _ y _ => hd' x y
  obtain ⟨g, hg, hgH⟩ := hJ.exists_homeomorph_of_eqOn hHc hHi hHA hHJ
  have hLc (x) : L x ⊆ cell (frontier A) := (hLJ x).trans (union_subset_union_right _
    (pair_subset (hmark _) (hmark _)))
  rw [inside_frontier_of_convex hA hAc hAn] at hg
  obtain ⟨Ψ, hc, h0, h1, hΨ⟩ := exists_family_of_convex hA hAc.isBounded g hg
  refine ⟨fun t => e.trans ((Ψ t).trans e.symm), ?_, fun p => ?_, fun t p hp => ?_, ?_⟩
  · exact e.symm.continuous.comp (hc.comp (continuous_fst.prodMk
      (e.continuous.comp continuous_snd)))
  · change e.symm (Ψ 0 (e p)) = p
    rw [h0]
    exact e.symm_apply_apply p
  · change e.symm (Ψ t (e p)) = p
    rw [hΨ t _ fun h => hp ((heA p).1 h)]
    exact e.symm_apply_apply p
  · have key : g '' (e '' picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) =
        e '' picture arc' (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
      rw [hu, hu', image_iUnion]
      exact iUnion_congr fun x => ((hgH.mono (hLc x)).image_eq).trans (hHL x (Finset.mem_univ x))
    change (fun p => e.symm (Ψ 1 (e p))) '' _ = _
    rw [h1, ← image_image (fun z => e.symm (g z)) e, ← image_image e.symm g, key, image_image]
    simp

/-- The points of the boundary lie on every embedded 1-manifold. -/
theorem mark_mem {C : Set (ℝ × ℝ)} (hC : IsEmbeddedDiagram m n C) (x : Fin m ⊕ Fin n) :
    mark x ∈ C := by
  obtain ⟨D, hD, -⟩ := existsUnique_diagram hC
  exact connectedComponentIn_subset _ _ ((hD x x).2 (Or.inl rfl))

/-- An isotopy keeps the pairing of the boundary points. -/
theorem IsAmbientIsotopic.mark_mem_iff {C C' : Set (ℝ × ℝ)} (h : IsAmbientIsotopic C C')
    (hC : IsEmbeddedDiagram m n C) (x y : Fin m ⊕ Fin n) :
    mark y ∈ connectedComponentIn C' (mark x) ↔ mark y ∈ connectedComponentIn C (mark x) := by
  obtain ⟨Ψ, -, -, hΨ, rfl⟩ := h
  have key (z : Fin m ⊕ Fin n) : Ψ 1 (mark z) = mark z := hΨ 1 _ (mark_notMem z)
  have h1 := (Ψ 1).image_connectedComponentIn (mark_mem hC x)
  have h2 := (Ψ 1).injective.mem_set_image (s := connectedComponentIn C (mark x)) (a := mark y)
  rwa [h1, key, key] at h2

/-- **Embedded 1-manifolds without circles are isotopic exactly when they join the boundary points
in the same pairs.** -/
theorem isAmbientIsotopic_iff {C C' : Set (ℝ × ℝ)} (hC : IsEmbeddedDiagram m n C)
    (hC' : IsEmbeddedDiagram m n C') (h0 : circleComponents m n C = ∅)
    (h0' : circleComponents m n C' = ∅) :
    IsAmbientIsotopic C C' ↔ ∀ x y : Fin m ⊕ Fin n,
      mark y ∈ connectedComponentIn C' (mark x) ↔ mark y ∈ connectedComponentIn C (mark x) := by
  refine ⟨fun h => h.mark_mem_iff hC, fun h => ?_⟩
  obtain ⟨D, hD, -⟩ := existsUnique_diagram hC
  -- a 1-manifold without circles consists of arcs which draw its pairing
  have key : ∀ {K : Set (ℝ × ℝ)}, IsEmbeddedDiagram m n K → circleComponents m n K = ∅ →
      (∀ x y, mark y ∈ connectedComponentIn K (mark x) ↔ y = x ∨ y = D.1 x) →
      ∃ (a : ℕ) (arc : Fin a → ℝ → ℝ × ℝ), IsParametrisation m n arc
        (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) ∧ Joins arc D.1 ∧ picture arc Fin.elim0 = K := by
    rintro _ ⟨a, c, arc, circle, hp, rfl⟩ hK hKD
    obtain rfl : c = 0 := by rw [← hp.ncard_circleComponents, hK, ncard_empty]
    obtain rfl : circle = Fin.elim0 := Subsingleton.elim _ _
    obtain ⟨f, hf⟩ := exists_joins_of_isParametrisation hp
    refine ⟨a, arc, hp, ?_, rfl⟩
    convert hf using 1
    funext x
    exact ((mark_mem_component_iff hp hf x (D.1 x)).1 ((hKD x _).2 (Or.inr rfl))).resolve_left
      (D.2.2.1 x)
  obtain ⟨a, arc, hp, hJ, rfl⟩ := key hC h0 hD
  obtain ⟨a', arc', hp', hJ', rfl⟩ := key hC' h0' fun x y => (h x y).trans (hD x y)
  exact isAmbientIsotopic_of_joins hp hJ hp' hJ'

/-- **The Temperley–Lieb diagrams are the isotopy classes of embedded 1-manifolds without circles**:
the diagram of a class joins the boundary points that lie in one component. -/
theorem exists_equiv_isotopyClasses (m n : ℕ) :
    ∃ P : Quot (fun C C' : {C // IsEmbeddedDiagram m n C ∧ circleComponents m n C = ∅} =>
        IsAmbientIsotopic C.1 C'.1) ≃ Diagram m n, ∀ C x y,
      mark y ∈ connectedComponentIn C.1 (mark x) ↔ y = x ∨ y = (P (Quot.mk _ C)).1 x := by
  choose D hD hD' using fun C : {C // IsEmbeddedDiagram m n C ∧ circleComponents m n C = ∅} =>
    existsUnique_diagram C.2.1
  refine ⟨Equiv.ofBijective (Quot.lift D fun C C' h => ?_) ⟨?_, fun f => ?_⟩, hD⟩
  · exact hD' C' (D C) fun x y => (h.mark_mem_iff C.2.1 x y).trans (hD C x y)
  · rintro ⟨C⟩ ⟨C'⟩ h
    refine Quot.sound ((isAmbientIsotopic_iff C.2.1 C'.2.1 C.2.2 C'.2.2).2 fun x y => ?_)
    rw [hD, hD, show D C = D C' from h]
  · obtain ⟨a, arc, h, hf⟩ := exists_joins f.2
    have hc : circleComponents m n (picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) = ∅ := by
      rw [h.circleComponents_picture, range_eq_empty]
    exact ⟨Quot.mk _ ⟨_, ⟨a, 0, arc, _, h, rfl⟩, hc⟩, (hD' _ f (mark_mem_component_iff h hf)).symm⟩

end Checks.DrawnArcs
