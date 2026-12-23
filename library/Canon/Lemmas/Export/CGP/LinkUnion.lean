/-
The coloured points of the recolourings of a union of a closed ribbon graph and a framed link.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.Export.CGP.WithLoops

/-!
# Recolourings of graphs with added loops

The coloured points of every recolouring of the loops of a union of a graph with a framed link
are those of the graph and those of the link, whatever the parametrisation and the colours of the
union were.

## Main results

* `Export.mem_figure_recolouring`: the coloured points of a recolouring.
* `Export.IsWithLoops.mem_recolouring_iff`: the coloured points of a recoloured union.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Real
open RibbonGraphB

noncomputable section

universe v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The point of a coloured point of a closed diagram is a point of the diagram. -/
theorem fst_mem_support {G : Diagram (∅ : Boundary C) ∅}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ G.figure.1) :
    z.1 ∈ G.support := by
  obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hz
  exact .inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)

variable {A B : Boundary C}

/-- The coloured point `(p, τ, ν, Y)` is in a recolouring exactly when, with some colour, it is in
the graph and `Y` is the colour of the rule. -/
theorem mem_figure_recolouring {Λ Λ' : Diagram A B} {κ : Fin n → Fin Λ.graph.ribbons}
    {V : Fin n → C} (h : Λ.IsRecolouring κ V Λ')
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ Λ'.figure.1 ↔ ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ Λ.figure.1 ∧
      ((∀ i, z.1 ∉ Λ.strand (κ i) '' Icc 0 1) ∧ z.2.2.2 = X ∨
        ∃ i, z.1 ∈ Λ.strand (κ i) '' Icc 0 1 ∧ z.2.2.2 = V i) := by
  rw [h.2]
  constructor
  · rintro ⟨X, hX, ⟨hno, e⟩ | ⟨i, s, hs, hz, e⟩⟩
    · exact ⟨X, hX, .inl ⟨fun i ⟨s, hs, hz⟩ => hno i s hs hz.symm, e⟩⟩
    · exact ⟨X, hX, .inr ⟨i, ⟨s, hs, hz.symm⟩, e⟩⟩
  · rintro ⟨X, hX, ⟨hno, e⟩ | ⟨i, ⟨s, hs, hz⟩, e⟩⟩
    · exact ⟨X, hX, .inl ⟨fun i s hs hz => hno i ⟨s, hs, hz.symm⟩, e⟩⟩
    · exact ⟨X, hX, .inr ⟨i, s, hs, hz.symm, e⟩⟩

variable {G Λ Λ' : Diagram (∅ : Boundary C) ∅} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
  {c V : Fin n → C} {κ : Fin n → Fin Λ.graph.ribbons}

/-- **The coloured points of a recoloured union**: those of the graph, and those of the link in
the new colours. -/
theorem IsWithLoops.mem_recolouring_iff (h : IsWithLoops G L c Λ κ)
    (hR : Λ.IsRecolouring κ V Λ') (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ Λ'.figure.1 ↔ z ∈ G.figure.1 ∨ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      ∃ e : ℝ, z = (spaceCoords (L.toFun i (2 * π * s)),
        a • spaceCoords (deriv (L.toFun i) (2 * π * s)),
        b • spaceCoords (L.framing i (2 * π * s)) +
          e • spaceCoords (deriv (L.toFun i) (2 * π * s)), V i) := by
  obtain ⟨hinj, hκ, hfig⟩ := h
  have hG : G.figure.1 = {z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s} :=
    (congrArg Prod.fst hfig).symm
  have hder : ∀ i s, deriv (Λ.strand (κ i)) s =
      (2 * π) • spaceCoords (deriv (L.toFun i) (2 * π * s)) := fun i s => by
    rw [show Λ.strand (κ i) = fun s => spaceCoords (L.toFun i (2 * π * s)) from
      funext fun s => ((hκ i).2.2.2 s).1, (component_spec L i).2.2 s]
  rw [mem_figure_recolouring hR]
  constructor
  · rintro ⟨X, hX, hrule⟩
    rcases hrule with ⟨hno, e⟩ | ⟨i, hi, e⟩
    · refine .inl (hG.symm ▸ ?_)
      refine ⟨?_, fun i s he => ?_⟩
      · convert hX using 1
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e))
      · obtain ⟨s', hs', e'⟩ := (component_spec L i).2.1.exists_mem_Ico₀ one_pos s
        exact hno i ⟨s', Ico_subset_Icc_self hs',
          by rw [((hκ i).2.2.2 s').1, ← e', ← ((hκ i).2.2.2 s).1, he]⟩
    · obtain ⟨r, s, hs, a, ha, b, hb, d, hz⟩ := hX
      simp only [Prod.mk.injEq] at hz
      obtain ⟨h1, h2, h3, -⟩ := hz
      obtain ⟨s', hs', he⟩ := hi
      obtain rfl := (Λ.strand_injective r (κ i) s s' hs hs' (h1.symm.trans he.symm)).1
      obtain ⟨hp, β, hβ, η, hf⟩ := (hκ i).2.2.2 s
      refine .inr ⟨i, s, hs, a * (2 * π), mul_pos ha Real.two_pi_pos, b * β, mul_pos hb hβ,
        b * η + d * (2 * π), ?_⟩
      refine Prod.ext (h1.trans hp) (Prod.ext ?_ (Prod.ext ?_ e))
      · rw [h2, hder, smul_smul]
        simp [(hκ i).2.1, outward]
      · rw [h3, hder, hf]
        simp only [smul_add, smul_smul, add_smul]
        abel
  · rintro (hz | ⟨i, s, hs, a, ha, b, hb, e, rfl⟩)
    · refine ⟨z.2.2.2, (hG.subset hz).1, .inl ⟨fun i hi => ?_, rfl⟩⟩
      obtain ⟨s, -, he⟩ := hi
      exact (hG.subset hz).2 i s he.symm
    · obtain ⟨hp, β, hβ, η, hf⟩ := (hκ i).2.2.2 s
      refine ⟨c i, ⟨κ i, s, hs, a / (2 * π), div_pos ha Real.two_pi_pos, b / β, div_pos hb hβ,
        (e - b / β * η) / (2 * π), ?_⟩, .inr ⟨i, ⟨s, hs, hp⟩, rfl⟩⟩
      refine Prod.ext hp.symm (Prod.ext ?_ (Prod.ext ?_ (hκ i).2.2.1.symm))
      · show a • _ = _
        rw [hder, smul_smul]
        simp [(hκ i).2.1, outward, div_mul_cancel₀ a Real.two_pi_pos.ne']
      · show b • spaceCoords _ + e • spaceCoords _ =
          (b / β) • Λ.framing (κ i) s + ((e - b / β * η) / (2 * π)) • deriv (Λ.strand (κ i)) s
        rw [hder, hf, smul_add, smul_smul, smul_smul, smul_smul,
          div_mul_cancel₀ b hβ.ne', div_mul_cancel₀ _ Real.two_pi_pos.ne', sub_smul]
        abel

end Export

end
