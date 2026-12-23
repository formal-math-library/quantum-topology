/-
The value of a cut closed system with figures added in the first piece.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapPaste
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Composite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Split

/-!
# Values of cut systems

A regular system of a closed bordism, pasted from two pieces, with its dual graph changed inside
the first piece, has as value the map of the changed first piece followed by the map of the
coloured system of the second.  The first piece keeps its regular form; the second may be any
oriented system with smooth free faces.

## Main results

* `FieldTheoryResults.Orbifold.exists_graph_of_cut`: the graph and its value.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB BordismB.IsGluing RibbonGraphB Set Function
open Filter Topology AlgebraicTopology DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **The graph of a cut system with figures added.**  In the closed bordism `W` the dual graph
of the regular pasted system, kept off the changed part of the first piece, with the image of `F`
added, is a graph.  Its value is the map of the first piece with its changed graph followed by the
map of the coloured system of the second. -/
theorem exists_graph_of_cut (hZ : IsGraphFunctor obj map μ η) {S₀ S₁ S₂ : DecoratedSurface C}
    [IsEmpty S₀.surface.carrier] [IsEmpty S₂.surface.carrier] (W : BordismB S₀.surface S₂.surface)
    {U₁ : BordismB S₀.surface S₁.surface} {U₂ : BordismB S₁.surface S₂.surface}
    {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
    {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
    {j₁ : C(U₁.carrier, W.carrier)} {j₂ : C(U₂.carrier, W.carrier)}
    (hP : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary W.carrier))
    (hglue : ∀ x y, j₁ x = j₂ y ↔ ∃ m, x = U₁.outEnd m ∧ y = U₂.inEnd m)
    {d₁ : T₁.DualData C} {d₂ : T₂.DualData C}
    (hobj : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b → d₁.obj a = d₂.obj b)
    (hT₁ : T₁.IsRegular) (hd₁ : d₁.MarksMatch) (ho₂ : T₂.IsOriented U₂.orientation)
    (hfree₂ : ∀ a, T₂.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₁.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₂.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.outEnd (g₀ z))
    (hd₂ : d₂.MarksMatch) (hT : hP.paste.IsRegular)
    (hd : (DualData.paste hP d₁ d₂ hobj).MarksMatch)
    {U L : Set U₁.carrier} (hLc : IsClosed L)
    (hLint : ∀ x ∈ L, x ∉ (𝓡∂ (2 + 1)).boundary U₁.carrier)
    (hLreg : ∀ x ∈ L, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ x)
    {F : BordismFigure C U₁.carrier} (hF : ∀ z ∈ F.1, z.1 ∈ L)
    (G₁ : CobordismGraph (S := S₀) (S' := S₁) U₁)
    (hG₁ : G₁.figure = figureWithin (d₁.ribbons hT₁ hd₁).figure U ⊔ F)
    (hs₁ : G₁.support ⊆ (d₁.ribbons hT₁ hd₁).points ∪ L)
    {n n₁ n₂ : ℤ}
    (hn : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₁.surface.carrier ℝ 1),
      S₁.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        n = n₁ + n₂ - β.maslovIndexB (U₁.pushLagrangian S₀.lagrangian) S₁.lagrangian
          (U₂.pullLagrangian S₂.lagrangian)) :
    ∃ G : CobordismGraph (S := S₀) (S' := S₂) W,
      G.figure = figureWithin ((DualData.paste hP d₁ d₂ hobj).ribbons hT hd).figure
        (j₁ '' U ∪ range j₂) ⊔ F.map j₁ ∧
      ∀ g₂ : obj S₁ ⟶ obj S₂, d₂.IsGraphMap map n₂ g₂ →
        map ⟨W, G, n⟩ = map ⟨U₁, G₁, n₁⟩ ≫ g₂ := by
  classical
  -- the second piece made regular without moving the seam
  have hT₁' : (T₁.map (Homeomorph.refl _) (image_id _)).IsRegular := hT₁
  obtain ⟨E₂, hE₂, q', hq', hR₂, hM₂, hin₂, hout₂⟩ :=
    DualData.exists_regular_witness_inTrack (d := d₂) ho₂ hfree₂ hd₂ (IsSmoothingTrack.refl S₁)
      fun a ha g₀ hg₀ => SurgeryHQFT.exists_seam_germ hP (f := id) injective_id hglue hT₁'
        (r := id) (fun _ => rfl) ha hg₀
  obtain ⟨G₂, hG₂⟩ := BordismRibbons.exists_cobordismGraph ((d₂.map E₂ hE₂).ribbons hR₂ hM₂)
  -- the glued cobordism
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing (⟨U₁, G₁, n₁⟩ : DecoratedCobordism S₀ S₁)
    (⟨U₂, G₂, n₂⟩ : DecoratedCobordism S₁ S₂)
  obtain ⟨f₁, f₂, hg, hsupp, hfst, hsnd, -⟩ := hX
  obtain ⟨β, hβ, hweight⟩ := hn
  let X' : DecoratedCobordism S₀ S₂ := ⟨X.toBordismB, X.graph, n⟩
  have hX' : DecoratedCobordism.IsGluing (⟨U₁, G₁, n₁⟩ : DecoratedCobordism S₀ S₁)
      (⟨U₂, G₂, n₂⟩ : DecoratedCobordism S₁ S₂) X' :=
    ⟨f₁, f₂, hg, hsupp, hfst, hsnd, β, hβ, hweight⟩
  let k₁ : C(U₁.carrier, X.toBordismB.carrier) := ⟨f₁, hg.continuous_left⟩
  let k₂ : C(U₂.carrier, X.toBordismB.carrier) := ⟨f₂, hg.continuous_right⟩
  have hK : BordismB.IsGluing U₁ U₂ X.toBordismB k₁ k₂ := hg
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_homeomorph_of_pieces (a₁ := j₁)
    (a₂ := j₂.comp ⟨E₂.symm, E₂.symm.continuous⟩) (b₁ := k₁) (b₂ := k₂) hP.injective₁
    (hP.injective₂.comp E₂.symm.injective) hg.injective_left hg.injective_right
    (by
      show range j₁ ∪ range (j₂ ∘ E₂.symm) = univ
      rw [range_comp, E₂.symm.range_coe, image_univ]
      exact hP.cover)
    hg.range_union fun x y => by
      refine (hglue x (E₂.symm y)).trans ((hg.eq_iff x y).trans ?_).symm
      refine exists_congr fun m => and_congr_right fun _ => ?_
      rw [E₂.symm_apply_eq, hin₂]
      rfl
  have hΦ₂' : ∀ y, Φ (j₂ y) = k₂ (E₂ y) := fun y =>
    (congrArg Φ (congrArg j₂ (E₂.symm_apply_apply y).symm)).trans (hΦ₂ (E₂ y))
  have hΦb : Φ '' (𝓡∂ (2 + 1)).boundary W.carrier =
      (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier := Brouwer.image_boundary_of_homeomorph _ _ Φ
  have hΦs : Φ.symm '' (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier =
      (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [← hΦb, image_image]
    simp only [Homeomorph.symm_apply_apply, image_id']
  obtain ⟨hP', hre⟩ := hP.exists_map (k₁ := k₁) (k₂ := k₂) (Homeomorph.refl _) (image_id _)
    E₂ hE₂ Φ hΦb hΦ₁ hΦ₂'
  have hd₁' : (d₁.map (Homeomorph.refl _) (image_id _)).MarksMatch := hd₁
  have hobj' := DualData.obj_eq_of_isSeamPair hK _ (d₂.map E₂ hE₂) hd₁' hM₂
  have hR := hP'.isRegular_of_isGluing hK hT₁' hR₂
  have hM := DualData.marksMatch_paste hP' _ _ hobj' hK hT₁' hR₂ hd₁' hM₂
  -- the joined graph
  have hfigX := figure_of_joined hK hP' hobj' hT₁' hR₂ hd₁' hM₂ hR hM G₁ G₂ X.graph
    (U := U) (F := F) hG₁ hG₂.1 hsupp hfst hsnd
  have hsuppX := support_subset_of_joined hP' hobj' hT₁' hR₂ hd₁' hM₂ hR hM
    (A₁ := G₁.support) (A₂ := G₂.support) (A := X.graph.support) hsupp hs₁ hG₂.2.le
  -- the comparison
  have hσ : IsReindex (hP'.paste.map Φ.symm hΦs) hP.paste (Equiv.refl _) := fun t =>
    ⟨ContinuousMap.ext fun y => ((congrArg Φ.symm (DFunLike.congr_fun (hre t).1 y)).trans
      (Φ.symm_apply_apply _)).symm, (hre t).2.symm⟩
  have hR' : (hP'.paste.map Φ.symm hΦs).IsRegular := hσ.symm.isRegular hT
  have hfree : ∀ a, hP'.paste.mate a ≠ none := fun a ha => by
    obtain ⟨q, -, -⟩ := exists_card_zero_le_one a.2
    have h := hP'.paste.free_face_mem
      (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)) ha q
    rcases (Set.ext_iff.1 X.toBordismB.boundary_eq _).1 h with
      ⟨z, -, -⟩ | ⟨z, -, -⟩ <;> exact isEmptyElim z.2
  have hpobj : ∀ a : Fin hP.paste.card × Fin 4, (DualData.paste hP' _ _ hobj').obj a =
      (DualData.paste hP d₁ d₂ hobj).obj a := fun a => rfl
  have hd' : ((DualData.paste hP' _ _ hobj').map Φ.symm hΦs).MarksMatch :=
    hσ.symm.marksMatch (fun a => hpobj a) hd
  have hLΦ : ∀ x ∈ L,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Φ.symm (k₁ x) := fun x hx => by
    have hk : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₁ x :=
      hg.isLocalDiffeomorphAt_left x fun hs => hLint x hx
        ((Set.ext_iff.1 U₁.boundary_eq _).2 (Or.inr hs))
    refine hk.of_comp_right ?_
    rw [show Φ.symm ∘ k₁ = j₁ from funext fun x => by
      show Φ.symm (k₁ x) = j₁ x
      rw [← hΦ₁ x, Φ.symm_apply_apply]]
    exact hLreg x hx
  obtain ⟨G, hG, hdiff⟩ := exists_graph_of_regular X' Φ.symm (hB := hΦs) hR hR' hfree
    (L := k₁ '' L) ((hLc.isCompact.image k₁.continuous).isClosed)
    (by rintro _ ⟨x, hx, rfl⟩; exact hLΦ x hx)
    (hsuppX.trans (union_subset_union_left _ fun p hp => by
      rcases (DualData.mem_points_ribbons _ _ _).1 hp with ⟨a, t, ht, rfl⟩ | ⟨t, q, hq, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨t, q, hq, rfl⟩)))
  refine ⟨G, ?_, fun g₂ hg₂ => ?_⟩
  · refine hG.trans ?_
    show X.graph.figure.map Φ.symm = _
    have hrib := (map_figure_ribbons hR hR' hfree hM hd').trans
      (hσ.figure_eq (d := (DualData.paste hP' _ _ hobj').map Φ.symm hΦs)
        (d' := DualData.paste hP d₁ d₂ hobj) (fun a => (hpobj a).symm)
        (fun t => by
          induction t using Fin.addCases with
          | left t =>
            exact (DualData.coupon_paste_left hP d₁ d₂ hobj t).trans
              (DualData.coupon_paste_left hP' _ _ hobj' t).symm
          | right t =>
            exact (DualData.coupon_paste_right hP d₁ d₂ hobj t).trans
              (DualData.coupon_paste_right hP' _ _ hobj' t).symm)
        hR' hT hd' hd).symm
    rw [hfigX]
    refine (show ∀ (A B : BordismFigure C X.toBordismB.carrier),
        (A ⊔ B).map Φ.symm = A.map Φ.symm ⊔ B.map Φ.symm from fun A B =>
        Prod.ext (image_union _ _ _) (image_union _ _ _)) _ _ |>.trans ?_
    refine congrArg₂ (· ⊔ ·) ?_ ?_
    · rw [figureWithin_map _ _ Φ.symm.injective, hrib]
      congr 1
      rw [image_union, image_image]
      refine congrArg₂ (· ∪ ·) (image_congr fun x _ => ?_) ?_
      · show Φ.symm (k₁ x) = j₁ x
        rw [← hΦ₁ x, Φ.symm_apply_apply]
      · ext z
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          refine ⟨E₂.symm y, ?_⟩
          rw [← hΦ₂ y, Φ.symm_apply_apply]
          rfl
        · rintro ⟨y, rfl⟩
          exact ⟨k₂ (E₂ y), mem_range_self _, by rw [← hΦ₂' y, Φ.symm_apply_apply]⟩
    · rw [BordismFigure.map_map_of_mem _ _ _
          (fun z _ => hK.contMDiff_left.mdifferentiable (by simp) _)
          fun z hz => (hLΦ _ (hF z hz)).mdifferentiableAt (by simp)]
      exact congrArg (fun f => F.map f) (funext fun x => by
        show Φ.symm (k₁ x) = j₁ x
        rw [← hΦ₁ x, Φ.symm_apply_apply])
  · have e₂ : g₂ = map ⟨U₂, G₂, n₂⟩ :=
      hg₂.eq hZ ⟨E₂, hE₂, fun _ y => y, q', hR₂, hM₂, G₂, IsSmoothingTrack.refl S₁, hq',
        hin₂, hout₂, hG₂.1, rfl⟩
    rw [e₂]
    exact (hZ.map_congr X' _ hdiff).symm.trans (hZ.map_comp _ _ _ hX')

end FieldTheoryResults.Orbifold

end
