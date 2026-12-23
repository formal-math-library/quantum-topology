/-
Open Jacobi diagrams read among the diagrams that may have components without legs.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Open diagrams as diagrams with coloured legs

The symmetrisation of a Kontsevich integral gives diagrams in which every component has a leg;
the Gaussian integral produces components without legs.  The first space maps to the second by
forgetting that condition.

## Main definitions

* `FiniteTypeFoundations.ofOpenSpace X`: the map of spaces.
* `FiniteTypeFoundations.ofOpenSeries X`: the map of series, degree by degree.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {X : Type}

/-- The relations of open diagrams hold among the diagrams with coloured legs. -/
theorem span_relators_le_ker (X : Type) :
    Submodule.span ℚ (TangleSpace.relators ℚ (fun _ : X => SiteKind.asterisk)) ≤
      LinearMap.ker (Finsupp.lift (DiagramSpace ℚ X) ℚ (TangleDiagram X)
        fun D => DiagramSpace.of ℚ D.graph D.site) := by
  let φ : TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ] DiagramSpace ℚ X :=
    TangleSpace.lift (fun D => DiagramSpace.of ℚ D.graph D.site)
      (fun D E ⟨f, g, hG, hl⟩ => by
        rw [hG]
        exact DiagramSpace.of_map D.graph f g D.site E.site (TangleDiagram.site_of_iso g hl))
      (fun D v i j hij => DiagramSpace.of_swap_slots D.graph D.site v hij)
      (fun D v w hD hvw => DiagramSpace.of_ihx D.graph D.site hvw hD)
      (fun _ s _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> cases hs)
      (fun _ _ _ hs _ => by cases hs)
  have e : φ.comp (TangleSpace.mk ℚ (fun _ : X => SiteKind.asterisk)) =
      Finsupp.lift (DiagramSpace ℚ X) ℚ (TangleDiagram X)
        fun D => DiagramSpace.of ℚ D.graph D.site :=
    Submodule.liftQ_mkQ _ _ _
  intro x hx
  rw [LinearMap.mem_ker, ← e, LinearMap.comp_apply,
    show TangleSpace.mk ℚ (fun _ : X => SiteKind.asterisk) x = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]

/-- The map that sends an open diagram, each component having a leg, to the same diagram among
the diagrams with coloured legs. -/
def ofOpenSpace (X : Type) :
    TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ] DiagramSpace ℚ X :=
  Submodule.liftQ _ _ (span_relators_le_ker X)

/-- The value on a diagram. -/
theorem ofOpenSpace_of (D : TangleDiagram X) :
    ofOpenSpace X (TangleSpace.of ℚ _ D) = DiagramSpace.of ℚ D.graph D.site := by
  change Finsupp.lift (DiagramSpace ℚ X) ℚ (TangleDiagram X)
    (fun D => DiagramSpace.of ℚ D.graph D.site) (Finsupp.single D 1) = _
  rw [Finsupp.lift_apply, Finsupp.sum_single_index, one_smul]
  exact zero_smul ℚ _

/-- The map keeps the degree. -/
theorem ofOpenSpace_mem_degreePart {d : ℕ}
    {x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk) d) :
    ofOpenSpace X x ∈ DiagramSpace.degreePart ℚ X d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [ofOpenSpace_of]
    refine DiagramSpace.of_mem_degreePart D.graph D.site ?_
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices D.graph
    rw [TangleDiagram.degree] at hD
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The map of series, degree by degree. -/
def ofOpenSeries (X : Type)
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk))) :
    JacobiSeries ℚ X :=
  GradedCompletion.mk _ fun d => ⟨ofOpenSpace X (G.1 d), ofOpenSpace_mem_degreePart (G.2 d)⟩

/-- Its terms. -/
theorem component_ofOpenSeries
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk)))
    (d : ℕ) :
    GradedCompletion.component _ d (ofOpenSeries X G) = ofOpenSpace X (G.1 d) := by
  rw [ofOpenSeries, GradedCompletion.component_mk]

end FiniteTypeFoundations

end
