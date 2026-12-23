import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Strand
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Locality

/-!
# Values of one and of two vertices

A piece in which a graph is one vertex has its colour as value; a piece in which it is two vertices
on the two sides of a line has their composition as value, since the edges that cross the line fix
the order of the other legs.

## Main results

* `BordismPresentation.StringNets.IsPair.hasValue`: the value of two vertices.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- A list without repetitions is fixed by the rotations that keep its last entry. -/
theorem eq_of_isRotated_concat {α : Type*} {l l' : List α} {a : α} (h : l ++ [a] ~r l' ++ [a])
    (hn : (l ++ [a]).Nodup) : l = l' := by
  obtain ⟨k, hk, hr⟩ := List.isRotated_iff_mod.1 h
  rw [List.rotate_eq_drop_append_take hk] at hr
  have ht := List.take_append_drop k (l ++ [a])
  rcases List.eq_nil_or_concat (List.take k (l ++ [a])) with h₁ | ⟨u, c, h₁⟩
  · rw [h₁] at ht hr
    simpa using ht.symm.trans ((List.append_nil _).symm.trans hr)
  rcases List.eq_nil_or_concat (List.drop k (l ++ [a])) with h₂ | ⟨w, d, h₂⟩
  · rw [h₂] at ht hr
    simpa using ht.symm.trans ((List.append_nil _).trans hr)
  rw [h₁, h₂, List.concat_eq_append, List.concat_eq_append] at ht hr
  rw [← List.append_assoc] at ht hr
  obtain ⟨hc, rfl⟩ := (List.append_inj' ht rfl).imp_right List.singleton_inj.1
  obtain ⟨-, rfl⟩ := (List.append_inj' hr rfl).imp_right List.singleton_inj.1
  rw [← hc, List.append_assoc, List.append_assoc] at hn
  exact absurd (by simp) (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1

/-- The same for the rotations that keep its first entry. -/
theorem eq_of_isRotated_cons {α : Type*} {l l' : List α} {a : α} (h : a :: l ~r a :: l')
    (hn : (a :: l).Nodup) : l = l' :=
  have hl := List.isRotated_concat a l
  eq_of_isRotated_concat (hl.trans (h.trans (List.isRotated_concat a l').symm)) (hl.nodup_iff.2 hn)

/-- The legs with given points and colours. -/
theorem exists_legs {C : Type u} {p : List ℂ} {V : List (C × Bool)} (e : p.length = V.length) :
    ∃ L : List (Leg C), L.map Leg.point = p ∧ L.map Leg.colour = V :=
  ⟨(p.zip V).map fun x => ⟨x.1, x.2⟩, by simpa [Function.comp_def] using List.map_fst_zip e.le,
    by simpa [Function.comp_def] using List.map_snd_zip e.ge⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U₀ : Set S} {g : ℂ → S}
  {Q : Set ℂ} {n : ℂ} {b : ℝ} {A X B L : List (Leg C)} {x : Leg C}

/-- The crossing points of a pair lie on the line. -/
theorem re_eq_of_isPair {G : ColouredGraph C σ U} {y x w : List ℂ} {V W : List (C × Bool)}
    {φ : 𝟙_ C ⟶ lineObj V} {ψ : 𝟙_ C ⟶ lineObj W} (H : G.IsPair g Q n b y x w φ ψ) (hn : n ≠ 0)
    {z : ℂ} (hz : z ∈ x) : (conj n * z).re = b := by
  obtain ⟨⟨v, m, hs, -⟩, -, -, hi, -⟩ := H
  exact (mem_frontier_of_frontier_inter_lowerSide hn
    (hs.2.1 z (List.mem_append_right _ hz))).resolve_left fun h => h.1.2 (hi z hz)

/-- The line of a pair with a crossing point is a line. -/
theorem ne_zero_of_isPair {G : ColouredGraph C σ U} {y x w : List ℂ} {V W : List (C × Bool)}
    {φ : 𝟙_ C ⟶ lineObj V} {ψ : 𝟙_ C ⟶ lineObj W} (H : G.IsPair g Q n b y x w φ ψ) {z : ℂ}
    (hz : z ∈ x) : n ≠ 0 := by
  rintro rfl
  obtain ⟨⟨v, m, hs, -⟩, ⟨v', m', hs', -⟩, -, hi, -⟩ := H
  have h1 : (0 : ℝ) ≤ b := by simpa using (interior_subset hs.1).2
  have h := hs.2.1 z (List.mem_append_right _ hz)
  simp only [map_zero, zero_mul, Complex.zero_re, h1, ofPred_true, inter_univ] at h
  exact h.2 (hi z hz)

variable [PivotalCategoryB C]

/-- **The value of a vertex** with straight legs is its colour. -/
theorem IsCorolla.hasValue {G : ColouredGraph C σ U} {φ : 𝟙_ C ⟶ lineObj (L.map Leg.colour)}
    (H : G.IsCorolla g Q (L.map Leg.point) φ) : HasValue G.toGraphData g Q L φ := by
  obtain ⟨v, m, hs, hV, rfl⟩ := H
  exact .vertex v m hV hs

/-- **The value of a pair of vertices** is their composition. -/
theorem IsPair.hasValue {G : ColouredGraph C σ U}
    {φ : 𝟙_ C ⟶ lineObj (A.map Leg.colour ++ X.map Leg.colour)}
    {ψ : 𝟙_ C ⟶ lineObj (oppositeLine (X.map Leg.colour) ++ B.map Leg.colour)}
    (H : G.IsPair g Q n b (A.map Leg.point) (X.map Leg.point) (B.map Leg.point) φ ψ)
    (hc : IsCutLegs Q n b A X B) :
    HasValue G.toGraphData g Q (A ++ B) (glueLines (A.map Leg.colour) (X.map Leg.colour)
      (B.map Leg.colour) φ ψ ≫ castLine (by simp)) := by
  obtain ⟨⟨v, m, hs, hV, rfl⟩, ⟨v', m', hs', hV', rfl⟩, -⟩ := H
  have h₁ := HasValue.vertex (L := A ++ X) v m (hV.trans (by simp)) (by rwa [List.map_append])
  have h₂ := HasValue.vertex
    (L := (X.map fun x => ⟨x.point, opposite x.colour⟩).reverse ++ B) v' m'
    (hV'.trans (by simp [Function.comp_def]))
    (by simpa [Function.comp_def, -Complex.mul_re] using hs')
  simpa using HasValue.cut n b rfl rfl hc.ne_zero hc.interior_line hc.off_line hc.ascending hc.order
    h₁ h₂

/-- **An edge that crosses the line fixes the order** of the legs of a pair of vertices. -/
theorem isCutLegs_of_isPair [T2Space S] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U₀ g)
    (hQ : IsPiece Q) {φ : 𝟙_ C ⟶ lineObj (A.map Leg.colour ++ [x.colour])}
    {ψ : 𝟙_ C ⟶ lineObj (oppositeLine [x.colour] ++ B.map Leg.colour)}
    (H : G.IsPair g Q n b (A.map Leg.point) [x.point] (B.map Leg.point) φ ψ) :
    IsCutLegs Q n b A [x] B := by
  have hn := ne_zero_of_isPair H (List.mem_singleton_self _)
  have hxb := re_eq_of_isPair H hn (List.mem_singleton_self _)
  obtain ⟨⟨v, m, hs, hV, -⟩, ⟨v', m', hs', hV', -⟩, hoff, hi, -⟩ := H
  have hxi := hi _ (List.mem_singleton_self _)
  rw [← List.map_append] at hoff
  have hoff' : ∀ a ∈ A ++ B, (conj n * a.point).re ≠ b := fun a ha =>
    hoff _ (List.mem_map_of_mem ha)
  have H₁ : HasLegs G.toGraphData g (Q ∩ lowerSide n b) (A ++ [x]) :=
    hasLegs_of_isStar G hd (hQ.inter_lowerSide n b) (hV.trans (by simp)) (by rwa [List.map_append])
  have H₂ : HasLegs G.toGraphData g (Q ∩ upperSide n b) (flipLeg x :: B) :=
    hasLegs_of_isStar G hd (hQ.inter_upperSide n b) hV' hs'
  obtain ⟨V, X, W, hc, hr₁, hr₂, -⟩ := exists_cutLegs G hd hQ hn ⟨_, hxi, hxb⟩ H₁ H₂
    fun z hz hzs hzb => by
      obtain ⟨a, ha, rfl⟩ := H₁.exists_leg z (mem_frontier_inter hz hQ.isClosed hzb.le) hzs
      rcases List.mem_append.1 ha with ha | ha
      · exact hoff' a (List.mem_append_left _ ha) hzb
      · exact hz.2 (List.mem_singleton.1 ha ▸ hxi)
  have hXx : ∀ a ∈ X, a = x := fun a ha => by
    rcases List.mem_append.1 (hr₁.mem_iff.2 (List.mem_append_right V ha)) with h | h
    · exact absurd (hc.interior_line a ha).2 (hoff' a (List.mem_append_left _ h))
    · exact List.mem_singleton.1 h
  have hX : X = [x] := by
    rcases X with - | ⟨a, - | ⟨c, X⟩⟩
    · have := hr₁.mem_iff.1 (List.mem_append_right A (List.mem_singleton_self x))
      rw [List.append_nil] at this
      exact absurd hxb (hc.off_line x (List.mem_append_left _ this))
    · rw [hXx a (by simp)]
    · have := List.rel_of_pairwise_cons hc.ascending (List.mem_cons_self)
      rw [hXx a (by simp), hXx c (by simp)] at this
      exact absurd this (lt_irrefl _)
  subst hX
  rwa [eq_of_isRotated_concat hr₁ H₁.nodup.of_map, eq_of_isRotated_cons hr₂ H₂.nodup.of_map]

end BordismPresentation.StringNets
