/-
The figure of a gluing of a changed dual graph to a dual graph.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.ExtraFigure

/-!
# Composites of changed dual graphs

When the first of two glued pieces has its dual graph changed off a set and the second has its
dual graph, the glued graph is the dual graph of the pasted system changed off the image of the
set and the second piece.

## Main results

* `FieldTheoryResults.Orbifold.figure_of_joined`: the glued figure.
* `FieldTheoryResults.Orbifold.support_subset_of_joined`: the glued points.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB BordismB.IsGluing DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S₁ S₂ : DecoratedSurface C} {U₁ : BordismB S₀.surface S₁.surface}
  {U₂ : BordismB S₁.surface S₂.surface} {X : BordismB S₀.surface S₂.surface}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
  {k₁ : C(U₁.carrier, X.carrier)} {k₂ : C(U₂.carrier, X.carrier)}

/-- **The figure of a joined graph.**  Join the dual graph of `T₁`, kept in `U` and with the
figure `F` added, to that of `T₂`.  The result is the dual graph of the pasted system, kept in
the image of `U` and in the second piece, with the image of `F` added. -/
theorem figure_of_joined (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂)
    (h : CanPaste T₁ T₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
    {d₁ : T₁.DualData C} {d₂ : T₂.DualData C}
    (hobj : ∀ a b, IsSeamPair T₁ T₂ k₁ k₂ a b → d₁.obj a = d₂.obj b)
    (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (hT : h.paste.IsRegular) (hd : (DualData.paste h d₁ d₂ hobj).MarksMatch)
    {U : Set U₁.carrier} {F : BordismFigure C U₁.carrier}
    (G₁ : CobordismGraph (S := S₀) (S' := S₁) U₁) (G₂ : CobordismGraph (S := S₁) (S' := S₂) U₂)
    (G : CobordismGraph (S := S₀) (S' := S₂) X)
    (hG₁ : G₁.figure = figureWithin (d₁.ribbons hT₁ hd₁).figure U ⊔ F)
    (hG₂ : G₂.figure = (d₂.ribbons hT₂ hd₂).figure)
    (hsupp : G.support = k₁ '' G₁.support ∪ k₂ '' G₂.support)
    (hfst : {z ∈ G.figure.1 | z.1 ∉ range (k₁ ∘ U₁.outEnd)} =
      (G₁.figure.map k₁).1 ∪ (G₂.figure.map k₂).1)
    (hsnd : G.figure.2 = (G₁.figure.map k₁).2 ∪ (G₂.figure.map k₂).2) :
    G.figure = figureWithin ((DualData.paste h d₁ d₂ hobj).ribbons hT hd).figure
        (k₁ '' U ∪ range k₂) ⊔ F.map k₁ := by
  obtain ⟨R₁, hR₁⟩ := BordismRibbons.exists_cobordismGraph (d₁.ribbons hT₁ hd₁)
  obtain ⟨R₂, hR₂⟩ := BordismRibbons.exists_cobordismGraph (d₂.ribbons hT₂ hd₂)
  obtain ⟨R, hR⟩ := BordismRibbons.exists_cobordismGraph
    ((DualData.paste h d₁ d₂ hobj).ribbons hT hd)
  obtain ⟨β, hβ, -⟩ := S₁.isLagrangian
  obtain ⟨hsR, hfR, hsndR⟩ : R.support = k₁ '' R₁.support ∪ k₂ '' R₂.support ∧
      {z ∈ R.figure.1 | z.1 ∉ range (k₁ ∘ U₁.outEnd)} =
        (R₁.figure.map k₁).1 ∪ (R₂.figure.map k₂).1 ∧
      R.figure.2 = (R₁.figure.map k₁).2 ∪ (R₂.figure.map k₂).2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hR.2, hR₁.2, hR₂.2]
      exact DualData.points_paste h d₁ d₂ hobj hT₁ hT₂ _ hd₁ hd₂ _
    · rw [hR.1, hR₁.1, hR₂.1, ← DualData.figure_paste_fst h d₁ d₂ hobj hT₁ hT₂ hT hd₁ hd₂ hd
        (fun x => hg.contMDiff_left.mdifferentiable (by simp) x)
        (fun x => hg.contMDiff_right.mdifferentiable (by simp) x)]
      refine Set.ext fun z => and_congr_right fun hz => not_congr ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        exact ⟨U₁.outEnd y, (Set.ext_iff.1 U₁.boundary_eq _).2
          (Or.inr ((mem_outSeam_iff U₁ _).2 ⟨y, rfl⟩)), hy⟩
      · rintro ⟨x, hx, hxz⟩
        have hns : k₁ x ∉ (𝓡∂ (2 + 1)).boundary X.carrier := fun hb => by
          have h' := ((DualData.figure_ribbons_fst _ _ _ z).1 hz).1
          rw [hxz] at hb
          rw [← ModelWithCorners.compl_boundary] at h'
          exact h' hb
        obtain ⟨y, hy⟩ := (mem_outSeam_iff U₁ _).1
          (of_not_not fun hn => hns ((hg.left_mem_boundary_iff x).2 ⟨hx, hn⟩))
        exact ⟨y, by rw [← hxz, hy]; rfl⟩
    · rw [hR.1, hR₁.1, hR₂.1]
      exact DualData.figure_paste_snd h d₁ d₂ hobj hT₁ hT₂ _ hd₁ hd₂ _
  -- both joined graphs have the straight ribbons on the seam
  have hseam := (DecoratedCobordism.figure_seam (M := ⟨U₁, G₁, 0⟩) (N := ⟨U₂, G₂, 0⟩) hg G
    hsupp hfst).trans (DecoratedCobordism.figure_seam (M := ⟨U₁, R₁, 0⟩) (N := ⟨U₂, R₂, 0⟩)
      hg R hsR hfR).symm
  set W : Set X.carrier := k₁ '' U ∪ range k₂
  have hW : range (k₁ ∘ U₁.outEnd) ⊆ W := by
    rintro _ ⟨y, rfl⟩
    exact Or.inr ⟨U₂.inEnd y, ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  have hoff : ∀ {z : U₁.carrier}, k₁ z ∈ W → k₁ z ∉ range (k₁ ∘ U₁.outEnd) → z ∈ U := by
    intro z hz hn
    rcases hz with hz | ⟨y, hy⟩
    · exact hg.injective_left.mem_set_image.1 hz
    · obtain ⟨m, rfl, -⟩ := (hg.eq_iff z y).1 hy.symm
      exact absurd ⟨m, rfl⟩ hn
  rw [← hR.1]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · by_cases hz : z.1 ∈ range (k₁ ∘ U₁.outEnd)
    · refine ⟨fun hG => Or.inl ⟨((Set.ext_iff.1 hseam z).1 ⟨hG, hz⟩).1, hW hz⟩, ?_⟩
      rintro (⟨hzR, -⟩ | hF)
      · exact ((Set.ext_iff.1 hseam z).2 ⟨hzR, hz⟩).1
      · obtain ⟨y, hy, rfl⟩ := hF
        exact ((Set.ext_iff.1 hfst _).2 (Or.inl ⟨y, hG₁ ▸ Or.inr hy, rfl⟩)).1
    · constructor
      · intro hG
        rcases (Set.ext_iff.1 hfst z).1 ⟨hG, hz⟩ with ⟨y, hy, rfl⟩ | hy
        · rw [hG₁] at hy
          rcases hy with hy | hy
          · exact Or.inl ⟨((Set.ext_iff.1 hfR _).2 (Or.inl ⟨y, hR₁.1.symm ▸ hy.1, rfl⟩)).1,
              Or.inl (mem_image_of_mem _ hy.2)⟩
          · exact Or.inr ⟨y, hy, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hy
          exact Or.inl ⟨((Set.ext_iff.1 hfR _).2 (Or.inr ⟨y, hR₂.1.trans hG₂.symm ▸ hy, rfl⟩)).1,
            Or.inr (mem_range_self _)⟩
      · rintro (⟨hzR, hzW⟩ | hF)
        · rcases (Set.ext_iff.1 hfR z).1 ⟨hzR, hz⟩ with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          · refine ((Set.ext_iff.1 hfst _).2 (Or.inl ⟨y, ?_, rfl⟩)).1
            rw [hG₁]
            exact Or.inl ⟨hR₁.1 ▸ hy, hoff hzW hz⟩
          · exact ((Set.ext_iff.1 hfst _).2 (Or.inr ⟨y, hG₂.trans hR₂.1.symm ▸ hy, rfl⟩)).1
        · obtain ⟨y, hy, rfl⟩ := hF
          exact ((Set.ext_iff.1 hfst _).2 (Or.inl ⟨y, hG₁ ▸ Or.inr hy, rfl⟩)).1
  · constructor
    · intro hw
      rw [hsnd] at hw
      rcases hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hG₁] at hy
        rcases hy with hy | hy
        · exact Or.inl ⟨hsndR ▸ Or.inl ⟨y, hR₁.1.symm ▸ hy.1, rfl⟩,
            (range_comp k₁ y.1).trans_subset ((image_mono hy.2).trans subset_union_left)⟩
        · exact Or.inr ⟨y, hy, rfl⟩
      · refine Or.inl ⟨hsndR ▸ Or.inr ⟨y, hR₂.1.trans hG₂.symm ▸ hy, rfl⟩, ?_⟩
        rintro _ ⟨q, rfl⟩
        exact Or.inr (mem_range_self _)
    · rintro (⟨hwR, hwW⟩ | ⟨y, hy, rfl⟩)
      · rw [hsndR] at hwR
        rw [hsnd]
        rcases hwR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · refine Or.inl ⟨y, ?_, rfl⟩
          rw [hG₁]
          refine Or.inl ⟨hR₁.1 ▸ hy, ?_⟩
          rintro x ⟨q, rfl⟩
          refine hoff (hwW ⟨q, rfl⟩) ?_
          rintro ⟨m, hm⟩
          obtain ⟨t, -, hc⟩ := (DualData.figure_ribbons_snd _ _ _ _).1 (hR₁.1 ▸ hy)
          obtain ⟨p, hp⟩ : y.1 q ∈ range (unitSquare.domRestrict (T₁.plaque t)) :=
            hc.range_eq ▸ mem_range_self q
          have hi := plaque_mem_interior (T := T₁) t p.2
          rw [← ModelWithCorners.compl_boundary] at hi
          refine hi (?_ : T₁.plaque t p.1 ∈ _)
          rw [show T₁.plaque t p.1 = U₁.outEnd m from hp.trans (hg.injective_left hm.symm)]
          exact (Set.ext_iff.1 U₁.boundary_eq _).2 (Or.inr ((mem_outSeam_iff U₁ _).2 ⟨m, rfl⟩))
        · exact Or.inr ⟨y, hG₂.trans hR₂.1.symm ▸ hy, rfl⟩
      · rw [hsnd]
        exact Or.inl ⟨y, hG₁ ▸ Or.inr hy, rfl⟩

/-- The points of a joined graph are on the pasted dual graph or on the added points. -/
theorem support_subset_of_joined (h : CanPaste T₁ T₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
    {d₁ : T₁.DualData C} {d₂ : T₂.DualData C}
    (hobj : ∀ a b, IsSeamPair T₁ T₂ k₁ k₂ a b → d₁.obj a = d₂.obj b)
    (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (hT : h.paste.IsRegular) (hd : (DualData.paste h d₁ d₂ hobj).MarksMatch)
    {L : Set U₁.carrier} {A₁ : Set U₁.carrier} {A₂ : Set U₂.carrier} {A : Set X.carrier}
    (hA : A = k₁ '' A₁ ∪ k₂ '' A₂) (h₁ : A₁ ⊆ (d₁.ribbons hT₁ hd₁).points ∪ L)
    (h₂ : A₂ ⊆ (d₂.ribbons hT₂ hd₂).points) :
    A ⊆ ((DualData.paste h d₁ d₂ hobj).ribbons hT hd).points ∪ k₁ '' L := by
  rw [hA, DualData.points_paste h d₁ d₂ hobj hT₁ hT₂ hT hd₁ hd₂ hd]
  rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · rcases h₁ hy with hy | hy
    · exact Or.inl (Or.inl (mem_image_of_mem _ hy))
    · exact Or.inr (mem_image_of_mem _ hy)
  · exact Or.inl (Or.inr (mem_image_of_mem _ (h₂ hy)))

end FieldTheoryResults.Orbifold

end
