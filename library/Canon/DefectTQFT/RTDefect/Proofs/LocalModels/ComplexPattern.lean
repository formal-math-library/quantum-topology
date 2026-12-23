/-
The topological walls of a complex.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# The topological walls of a complex

A complex seen in a space through a homeomorphism, with colours for some labels of walls, gives
topological walls: the strata of these labels, with the front side of the complex.  Without
strata below the walls they are closed, and they are tame near points with wall vertices.

## Main definitions and results

* `FieldTheoryResults.RTDefect.complexPattern`: the walls.
* `FieldTheoryResults.RTDefect.isTameOn_complexPattern`: they are tame.
* `FieldTheoryResults.RTDefect.isCarried_complexPattern`: isomorphisms carry them to each other.
-/

open Set Filter Topology CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {L : Fin 4 → Type w} {c : ℕ} {P Q : StratifiedComplex L c}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Near a point of a complex without strata below the walls every wall passes through it. -/
theorem eventually_wall_eq (hF : P.Frontier) (hlow : ∀ s x, P.label s = some x → (2 : Fin 4) ≤ x.1)
    (x : P.Space) :
    ∀ᶠ w in 𝓝 x, ∀ y : L 2, P.labelAt w = some ⟨2, y⟩ → P.labelAt x = some ⟨2, y⟩ := by
  filter_upwards [eventually_support_subset x] with w hw y hy
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  rcases hF hy hw hz with h | h
  · exact hz.trans (congrArg some h)
  · exact absurd h (not_lt.2 (hlow _ _ hz))

/-- The topological walls of the labels with a colour in a complex, seen through a
homeomorphism. -/
def complexPattern (h : P.Space ≃ₜ X) (col : L 2 → Option (WallAlgebra θ)) :
    WallPattern θ X where
  support := {x | ∃ y A, P.labelAt (h.symm x) = some ⟨2, y⟩ ∧ col y = some A}
  front := h.symm ⁻¹' frontSet P
  colour x := x.2.choose_spec.choose

variable {h : P.Space ≃ₜ X} {h' : Q.Space ≃ₜ Y} {col : L 2 → Option (WallAlgebra θ)}

/-- The points of the walls. -/
theorem mem_support_complexPattern {x : X} :
    x ∈ (complexPattern h col).support ↔
      ∃ y A, P.labelAt (h.symm x) = some ⟨2, y⟩ ∧ col y = some A :=
  Iff.rfl

/-- The colour at a point of a wall is that of its label. -/
theorem colour_complexPattern (x : (complexPattern h col).support) {y : L 2}
    (hy : P.labelAt (h.symm x.1) = some ⟨2, y⟩) :
    col y = some ((complexPattern h col).colour x) := by
  obtain ⟨h₁, h₂⟩ := x.2.choose_spec.choose_spec
  exact (congrArg col (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hy.symm.trans h₁))).2)).trans
    h₂

/-- **The walls of a complex are tame** near points with wall vertices. -/
theorem isTameOn_complexPattern {n : ℕ} [NeZero n] (hc : c ≤ 1) (hn : n + c = 3) (hF : P.Frontier)
    (hlow : ∀ s x, P.label s = some x → (2 : Fin 4) ≤ x.1) {U : Set X}
    (hU : ∀ x ∈ (complexPattern h col).support ∩ U,
      ∃ v, 0 < (h.symm x).1 v ∧ IsWallVertex P v) :
    (complexPattern h col).IsTameOn n U where
  isClosed := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h.symm.continuous.continuousAt.eventually
      (eventually_wall_eq hF hlow (h.symm x))] with w hw
    exact fun ⟨y, A, hy, hA⟩ => hx ⟨y, A, hw y hy, hA⟩
  exists_chart x hx := by
    obtain ⟨y, A, hy, hA⟩ := hx.1
    obtain ⟨φ, hxφ, hφ⟩ := exists_chart_frontSet hc hn hy (hU x hx)
    refine ⟨h.symm.toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, hxφ⟩, fun w hw => ?_⟩
    obtain ⟨hwall, hone, hfront, hback⟩ := hφ _ hw.2
    refine ⟨⟨fun ⟨y', A', hy', _⟩ => hwall.1 (hone ⟨y', hy'⟩),
      fun h0 => ⟨y, A, hwall.2 h0, hA⟩⟩, hfront, hback⟩
  eventually_colour_eq x := by
    obtain ⟨y, A, hy, hA⟩ := x.2
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (h.symm.continuous.continuousAt.eventually
        (eventually_wall_eq hF hlow (h.symm x.1)))] with w hw
    obtain ⟨y', A', hy', hA'⟩ := w.2
    exact Option.some_inj.1 <| (colour_complexPattern w hy').symm.trans
      (colour_complexPattern x (hw y' hy'))

/-- **An isomorphism carries the walls** to those of the second complex, with the front sides
wherever both complexes have wall vertices. -/
theorem isCarried_complexPattern (hc : c ≤ 1) (e : Iso P Q) (g : X ≃ₜ Y)
    (hg : ∀ p, g (h p) = h' (e.toHomeomorph p))
    (hP : ∀ x ∈ (complexPattern h col).support,
      ∃ v, 0 < (h.symm x).1 v ∧ IsWallVertex P v)
    (hQ : ∀ y ∈ (complexPattern h' col).support,
      ∃ v, 0 < (h'.symm y).1 v ∧ IsWallVertex Q v) :
    (complexPattern h col).IsCarried g (complexPattern h' col) := by
  have hsymm : ∀ x, h'.symm (g x) = e.toHomeomorph (h.symm x) := fun x => by
    rw [h'.symm_apply_eq, ← hg, h.apply_symm_apply]
  have hlab : ∀ x, Q.labelAt (h'.symm (g x)) = P.labelAt (h.symm x) := fun x => by
    rw [hsymm, e.labelAt_eq]
  have hmem : ∀ x, g x ∈ (complexPattern h' col).support ↔ x ∈ (complexPattern h col).support :=
    fun x => by simp only [mem_support_complexPattern, hlab]
  refine ⟨hmem, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, A, hy, -⟩ := id hx
    have hq := hQ _ ((hmem x).2 hx)
    rw [hsymm] at hq
    filter_upwards [h.symm.continuous.continuousAt.eventually
      (eventually_mem_frontSet_iso hc e hy (hP x hx) hq)] with w hw
    show h'.symm (g w) ∈ frontSet Q ↔ _
    rwa [hsymm]
  · obtain ⟨y, A, hy, -⟩ := x.2
    exact Option.some_inj.1 <| (colour_complexPattern ⟨g x.1, (hmem _).2 x.2⟩
      ((hlab x.1).trans hy)).symm.trans (colour_complexPattern x hy)

end FieldTheoryResults.RTDefect

end
