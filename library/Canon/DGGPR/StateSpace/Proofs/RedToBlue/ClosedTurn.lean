import Canon.DGGPR.StateSpace.Proofs.Closed.FamilyModel
import Canon.DGGPR.StateSpace.Proofs.Closed.RedToBlue
import Canon.DGGPR.StateSpace.Proofs.Closed.Values
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Closings

/-!
# A red cycle of a closed cobordism turns blue

When one red cycle may turn blue in space, it may do so in closed bichrome cobordisms: the component
of the cycle has a surgery presentation, and the others do not change.

## Main results

* `DGGPR.TurnsBlue.exists_isClosedValue`: the values of connected closed cobordisms.
* `DGGPR.TurnsBlue.eq_of_isTurn`: the values of closed cobordisms.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (mapFigure mapGraph mapColouring_arrow)
open DefectTQFT.RT

noncomputable section

universe w v u

namespace DGGPR

/-- **A connected part of a closed composite.** When the part with one colour is connected and meets
the first piece, it lies there. -/
theorem DecoratedCobordism.IsGluing.colourPart {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RigidCategory K] {S : DecoratedSurface K} (hS : S = DecoratedSurface.empty)
    {P Q X : DecoratedCobordism S S} (h : P.IsGluing Q X) {c : K}
    (hX : _root_.IsPreconnected (BordismFigure.colourPart X.graph.figure c))
    (hP : ∃ z ∈ P.graph.figure.1, z.2.2.2 = c) :
    _root_.IsPreconnected (BordismFigure.colourPart P.graph.figure c) ∧
      ∀ z ∈ Q.graph.figure.1, z.2.2.2 ≠ c := by
  subst hS
  obtain ⟨j₁, j₂, h₁, h₂, hr, -⟩ := h.exists_isPart
  have ho : ∀ {M j}, X.IsPart M j → IsOpen (range j) := fun h =>
    h.isLocalDiffeomorph.isOpen_range
  have hmem : ∀ {M j}, X.IsPart M j → ∀ z ∈ M.graph.figure.1, z.2.2.2 = c →
      j z.1 ∈ BordismFigure.colourPart X.graph.figure c := fun h z hz hc => by
    obtain ⟨hz', -⟩ := (congrArg Prod.fst h.figure).superset (mem_image_of_mem _ hz)
    exact ⟨_, hz', hc, .inl rfl⟩
  obtain ⟨z₀, hz₀, hc₀⟩ := hP
  have hsub : BordismFigure.colourPart X.graph.figure c ⊆ range j₁ :=
    hX.subset_isClopen ⟨⟨hr ▸ ho h₂⟩, ho h₁⟩ ⟨_, hmem h₁ z₀ hz₀ hc₀, mem_range_self _⟩
  refine ⟨?_, fun z hz hc => (hr.subset (mem_range_self z.1)) (hsub (hmem h₂ z hz hc))⟩
  have e : j₁ '' BordismFigure.colourPart P.graph.figure c =
      BordismFigure.colourPart X.graph.figure c := by
    rw [← BordismFigure.colourPart_map h₁.injective, ← h₁.figure]
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro p ⟨z, hz, hc, hp⟩
      exact ⟨z, hz.1, hc, hp.imp_right fun ⟨w, hw, h⟩ => ⟨w, hw.1, h⟩⟩
    · obtain ⟨z, hz, hc, hp'⟩ := id hp
      refine ⟨z, ⟨hz, hsub ⟨z, hz, hc, .inl rfl⟩⟩, hc, hp'.imp_right ?_⟩
      rintro ⟨w, hw, hzw, hpw⟩
      exact ⟨w, ⟨hw, fun q => hsub ⟨z, hz, hc, .inr ⟨w, hw, hzw, mem_range_self q⟩⟩⟩, hzw, hpw⟩
  rw [← e] at hX
  exact (h₁.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    h₁.injective).isInducing.isPreconnected_image.1 hX

/-- The colours of a closed composite are those of its pieces. -/
theorem DecoratedCobordism.IsGluing.colour_of_eq {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RigidCategory K] {S : DecoratedSurface K} (hS : S = DecoratedSurface.empty)
    {P Q X : DecoratedCobordism S S} (h : P.IsGluing Q X) {p : K → Prop}
    (hX : ∀ z ∈ X.graph.figure.1, p z.2.2.2) :
    (∀ z ∈ P.graph.figure.1, p z.2.2.2) ∧ ∀ z ∈ Q.graph.figure.1, p z.2.2.2 := by
  subst hS
  obtain ⟨j₁, j₂, h₁, h₂, -, -⟩ := h.exists_isPart
  exact ⟨fun z hz => hX _ ((congrArg Prod.fst h₁.figure).superset (mem_image_of_mem _ hz)).1,
    fun z hz => hX _ ((congrArg Prod.fst h₂.figure).superset (mem_image_of_mem _ hz)).1⟩

section Readings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {K : Type u} {S S' : DecoratedSurface C}

/-- A cobordism that is diffeomorphic to a bichrome one is bichrome. -/
theorem BichromeCobordism.isBichrome_of_isDiffeomorphic (N : BichromeCobordism i S S')
    {M : DecoratedCobordism S.blue S'.blue} (h : M.IsDiffeomorphic N.toDecorated) :
    IsBichrome i M.graph.diagram := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  have e := (M.graph.figure_map ψ hψ).trans hfig
  refine IsBichrome.of_figure (G₁ := M.graph.map ψ hψ) N.isBichrome ?_ ?_
    (fun z hz => N.isBichrome.colour_figure ((congrArg Prod.fst e).subset hz)) fun w hw => .inr
      ⟨(congrArg Prod.snd e).subset hw, fun z _ => by rw [e]⟩
  all_goals
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p.colour, rfl⟩

variable [Nontrivial C]

/-- Two bichrome readings of a graph are equal when its edges have equal colours in both and a label
is read alike. -/
theorem DecoratedCobordism.figure_read_eq
    {Q : DecoratedCobordism (S.labelled K) (S'.labelled K)} {s s' : C → K}
    (hs : ∃ X, s X = s' X)
    (hQ : ∀ z ∈ Q.graph.figure.1, (relabel s).obj z.2.2.2 = (relabel s').obj z.2.2.2)
    (h : IsBichrome i (Q.read s).graph.diagram) (h' : IsBichrome i (Q.read s').graph.diagram) :
    (Q.read s).graph.figure = (Q.read s').graph.figure := by
  rw [Q.figure_read, Q.figure_read]
  have hr : ∀ r, (Q.read s).graph.diagram.colouring.ribbon r =
      (Q.read s').graph.diagram.colouring.ribbon r := fun r => by
    obtain ⟨-, z, hz, -, e⟩ := Q.graph.exists_mem_figure_of_strand (r := r)
      ⟨by norm_num, by norm_num⟩ (strand_half_mem_openCube _ r)
    exact (congrArg _ e.symm).trans ((hQ z hz).trans (congrArg _ e))
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (hQ z hz))))
  · refine Prod.ext rfl ?_
    obtain ⟨-, _, ⟨c, rfl⟩, hf, -⟩ := (Q.graph.mem_figure_snd_iff w).1 hw
    have key : ∀ s : C → K, Arrow.mk ((Q.read s).graph.diagram.colouring.coupon c) =
        (relabel s).mapArrow.obj w.2 := fun s =>
      (mapColouring_arrow (isStrictOnObjects_relabel s) Q.graph.diagram.colouring c).trans
        (congrArg (relabel s).mapArrow.obj hf.symm)
    refine (key s).symm.trans (Eq.trans ?_ (key s'))
    have hne : ∀ {s s' : C → K} {top : Bool} {l : List (BichromeColour C × Bool)} {d : Bool},
        (∀ r, (Q.read s).graph.diagram.colouring.ribbon r =
          (Q.read s').graph.diagram.colouring.ribbon r) →
        (∀ top, ∀ b ∈ (Q.read s).graph.diagram.graph.legs c top,
          ∃ V, (Q.read s).graph.diagram.colouring.ribbon b.1 = BichromeColour.blue V) →
        ((Q.read s').graph.diagram.graph.legs c top).map (fun b =>
          ((Q.read s').graph.diagram.colouring.ribbon b.1,
            (Q.read s').graph.diagram.graph.upward b !top)) = (BichromeColour.red C, d) :: l →
        False := fun hr h₁ h₂ => by
      obtain ⟨b, hb, e⟩ := List.mem_map.1 (h₂.symm ▸ List.mem_cons_self)
      obtain ⟨V, hV⟩ := h₁ _ b hb
      exact red_ne_blue V ((congrArg Prod.fst e).symm.trans ((hr b.1).symm.trans hV))
    rcases h.coupon c with ⟨h₁, f, hf₁⟩ | h₁ | h₁ <;> rcases h'.coupon c with ⟨h₂, g, hg⟩ | h₂ | h₂
    · obtain ⟨X, hX⟩ := hs
      have e : f = g := (hf₁ ⟨X⟩).symm.trans ((congrArg (fun g : Arrow (BichromeColour C) =>
        Arrow.mk (g.hom.app ⟨X⟩)) (key s)).trans ((congrArg (fun x => Arrow.mk (w.2.hom.app ⟨x⟩))
          hX).trans ((congrArg (fun g : Arrow (BichromeColour C) => Arrow.mk (g.hom.app ⟨X⟩))
            (key s')).symm.trans (hg ⟨X⟩))))
      exact discreteArrow_ext fun X => (hf₁ X).trans (e.trans (hg X).symm)
    · exact (hne (top := false) hr h₁ h₂.1).elim
    · exact (hne (top := true) hr h₁ h₂.2.1).elim
    · exact (hne (s := s') (s' := s) (top := false) (fun r => (hr r).symm) h₂ h₁.1).elim
    · exact h₁.2.2.trans h₂.2.2.symm
    · exact absurd ((congrArg List.length h₁.1).symm.trans ((List.length_map _).trans
        ((List.length_map _).symm.trans (congrArg List.length h₂.1)))) (by simp)
    · exact (hne (s := s') (s' := s) (top := true) (fun r => (hr r).symm) h₂ h₁.2.1).elim
    · exact absurd ((congrArg List.length h₁.1).symm.trans ((List.length_map _).trans
        ((List.length_map _).symm.trans (congrArg List.length h₂.1)))) (by simp)
    · exact h₁.2.2.trans h₂.2.2.symm

end Readings

open LabelColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Nontrivial C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)}
  {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y} {P V : C}

/-- The empty surface with more labels is empty. -/
theorem DecoratedSurface.labelled_empty {C : Type u} [Category.{v} C] {K : Type u} :
    (DecoratedSurface.empty : DecoratedSurface C).labelled K = DecoratedSurface.empty := by
  have h : ∀ S S' : DecoratedSurface (Discrete K ⥤ C),
      S.toExtendedSurface = S'.toExtendedSurface → HEq S.marks S'.marks → S = S' := by
    rintro ⟨S, m, _, _⟩ ⟨S', m', _, _⟩ rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact h _ _ rfl (heq_of_eq (image_empty _))

/-- **A red cycle of a connected closed cobordism turns blue.** -/
theorem TurnsBlue.exists_isClosedValue (hE : TurnsBlue k θ hF Λ t P V E)
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    {U : Fin 2 → DecoratedCobordism
      ((DecoratedSurface.empty : DecoratedSurface C).labelled (Fin 2 → C))
      ((DecoratedSurface.empty : DecoratedSurface C).labelled (Fin 2 → C))}
    (hU : Spanning.IsCubeFamily U E) (hc : ∀ a, ConnectedSpace (U a).toBordismB.carrier)
    (hcol : ∀ a, ∀ z ∈ (U a).graph.figure.1, (∃ j, z.2.2.2 = red C j) ∨ ∃ W, z.2.2.2 = blue W)
    (hred : _root_.IsPreconnected (BordismFigure.colourPart (U 0).graph.figure (red C 0)))
    (h₀ : IsBichrome i ((U 0).read fun X _ => X).graph.diagram)
    (h₁ : IsBichrome i ((U 1).read fun X => ![P, X]).graph.diagram) :
    ∃ z, IsClosedValue k θ hF Λ t D δ ⟨_, h₀⟩ z ∧ IsClosedValue k θ hF Λ t D δ ⟨_, h₁⟩ z := by
  have ex : ∀ {S : DecoratedSurface (LabelColour (Fin 2) C)} (_ : S = DecoratedSurface.empty)
      (X : DecoratedCobordism S S) (_ : Nonempty X.toBordismB.carrier),
      ∃ T, X.HasClosedGraph T := by
    rintro S rfl X _
    exact X.exists_hasClosedGraph
  choose T hT using fun a => ex DecoratedSurface.labelled_empty (U a) (hc a).toNonempty
  have : IsEmpty ((DecoratedSurface.empty : DecoratedSurface C).labelled
      (Fin 2 → C)).surface.carrier := DecoratedSurface.isEmpty_surface_empty (C := C)
  obtain ⟨M, hM, g, hg, χ, N, rest, n, hN, hcN, hχ, hinj, hor, hr₁, hr₂, hm⟩ :=
    hU.exists_familyModel hc hT
  have hfig : ∀ a (s : C → Fin 2 → C), ((mapGraph (isStrictOnObjects_relabel s)
      (T a)).mapDiffeomorph (g a) (hg a)).figure =
        mapFigure (relabel s) ((T a).mapDiffeomorph (g a) (hg a)).figure := by
    intro a s
    have h := LatticeConjectures.Skein.figure_mapGraph (isStrictOnObjects_relabel s) (T a)
    refine Prod.ext ?_ ?_
    · show _ '' (mapGraph (isStrictOnObjects_relabel s) (T a)).figure.1 = _ '' (_ '' (T a).figure.1)
      rw [h, image_image]
      exact image_image _ _ _
    · show _ '' (mapGraph (isStrictOnObjects_relabel s) (T a)).figure.2 = _ '' (_ '' (T a).figure.2)
      rw [h, image_image]
      exact image_image _ _ _
  have hb : ∀ a (s : C → Fin 2 → C), IsBichrome i ((U a).read s).graph.diagram → ∀ {n : ℕ}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
      {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
      {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
      {κ : Fin n → Fin G.graph.ribbons}, CGP.IsSurgeryPresentation Tb φ G κ
        ((mapGraph (isStrictOnObjects_relabel s) (T a)).mapDiffeomorph (g a) (hg a)) →
        (∀ j, G.colouring.ribbon (κ j) = BichromeColour.red C) → IsBichrome i G := by
    intro a s hs n L Tb φ G κ h hκ
    have h' := h.comp_diffeomorph (g a).symm (hg a).diffeomorph_symm
    rw [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph] at h'
    exact hs.of_isSurgeryPresentation
      (Recolour.hasClosedGraph (isStrictOnObjects_relabel s) (hT a)) h' hκ
  have hA : _root_.IsPreconnected
      (((T 0).mapDiffeomorph (g 0) (hg 0)).colourPart (red C 0)) := by
    have e : ((T 0).mapDiffeomorph (g 0) (hg 0)).colourPart (red C 0) =
        g 0 '' BordismFigure.colourPart (T 0).figure (red C 0) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, hc, rfl | ⟨_, ⟨w, hw, rfl⟩, ⟨q, hq⟩, ⟨q', rfl⟩⟩⟩
        · exact ⟨_, ⟨z, hz, hc, .inl rfl⟩, rfl⟩
        · exact ⟨_, ⟨z, hz, hc, .inr ⟨w, hw, ⟨q, (g 0).injective hq⟩, ⟨q', rfl⟩⟩⟩, rfl⟩
      · rintro _ ⟨p, ⟨z, hz, hc, hp⟩, rfl⟩
        refine ⟨_, ⟨z, hz, rfl⟩, hc, ?_⟩
        rcases hp with rfl | ⟨w, hw, ⟨q, hq⟩, ⟨q', rfl⟩⟩
        · exact .inl rfl
        · exact .inr ⟨_, ⟨w, hw, rfl⟩, ⟨q, congrArg (g 0) hq⟩, ⟨q', rfl⟩⟩
    rw [e, hT 0]
    exact hred.image _ (g 0).continuous.continuousOn
  obtain ⟨z, hz₀, hz₁⟩ := hE.exists_isRenormalizedValueAt hR M _ hN hcN hχ hinj hor hr₁ hr₂
    (fun a => (hm a).2) (fun a => by
      rintro _ ⟨z, hz, rfl⟩
      exact hcol a z ((congrArg Prod.fst (hT a)).subset hz)) hA (hfig 0 _) (hfig 1 _) (by
      rintro _ (rfl | rfl)
      · exact hb 0 _ h₀
      · exact hb 1 _ h₁)
  have key : ∀ a (s : C → Fin 2 → C) (h : IsBichrome i ((U a).read s).graph.diagram),
      IsRenormalizedValueAt k θ hF Λ t D δ ((mapGraph (isStrictOnObjects_relabel s)
        (T a)).mapDiffeomorph (g a) (hg a)) V z →
      IsClosedValue k θ hF Λ t D δ ⟨_, h⟩ (δ ^ n * z) := by
    intro a s h hz
    have hz' := hz.mapDiffeomorph (g a).symm (hg a).diffeomorph_symm
    rw [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph] at hz'
    exact (hm a).1 ▸ IsClosedValue.connected (⟨_, h⟩ : BichromeCobordism i DecoratedSurface.empty
      DecoratedSurface.empty) (hc a) _
      (Recolour.hasClosedGraph (isStrictOnObjects_relabel s) (hT a)) V z hz'
  exact ⟨_, key 0 _ h₀ hz₀, key 1 _ h₁ hz₁⟩

/-- **A red cycle of a closed cobordism turns blue** and the value stays the same, when this is so
in space. -/
theorem TurnsBlue.eq_of_isTurn (hE : TurnsBlue k θ hF Λ t P V E)
    (hE₀ : ∃ z ∈ (Spanning.columnFigure (E 0)).1, z.2.2.2 = red C 0)
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    {Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : ∀ X, X.IsAdmissible → ∀ z, IsClosedValue k θ hF Λ t D δ X z ↔ z = Z X)
    (hcongr : ∀ X X', X.toDecorated.IsDiffeomorphic X'.toDecorated → Z X = Z X')
    (hmul : ∀ M N X, M.toDecorated.IsGluing N.toDecorated X.toDecorated → Z X = Z M * Z N)
    {X₀ X₁ : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (hX₀ : X₀.IsAdmissible) (hX₁ : X₁.IsAdmissible)
    (h : BichromeCobordism.IsTurn P E X₀ X₁) : Z X₀ = Z X₁ := by
  obtain ⟨U, hU, hcol, hred, h₀, h₁⟩ := h
  obtain ⟨A, Q, hA, hAQ⟩ := hU.exists_parts_of_eq DecoratedSurface.labelled_empty
  have hA₀ : ∃ z ∈ (A 0).graph.figure.1, z.2.2.2 = red C 0 := by
    obtain ⟨z, hz, hc⟩ := hE₀
    obtain ⟨B, χ, N, rest, n, hA'⟩ := id hA
    obtain ⟨ψ, hψ, -, hfig⟩ := hA'.member 0
    obtain ⟨z', hz', e⟩ := (congrArg Prod.fst hfig).superset (.inr ⟨z, hz, rfl⟩)
    exact ⟨z', hz', (congrArg (fun q : Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × LabelColour (Fin 2) C => q.2.2.2) e).trans hc⟩
  obtain ⟨hredA, hQ⟩ := (hAQ 0).2.colourPart DecoratedSurface.labelled_empty hred hA₀
  have hg := fun a (s : C → Fin 2 → C) => (hAQ a).2.read s
  have b₀ := X₀.isBichrome_of_isDiffeomorphic h₀
  have b₁ := X₁.isBichrome_of_isDiffeomorphic h₁
  obtain ⟨bA₀, bQ₀⟩ := b₀.of_isGluing DecoratedSurface.blue_empty (hg 0 _)
  obtain ⟨bA₁, bQ₁⟩ := b₁.of_isGluing DecoratedSurface.blue_empty (hg 1 _)
  have hadm : ∀ a (s : C → Fin 2 → C) {X : BichromeCobordism i DecoratedSurface.empty
      DecoratedSurface.empty}, X.IsAdmissible → ((U a).read s).IsDiffeomorphic X.toDecorated →
      ∀ b : IsBichrome i ((A a).read s).graph.diagram,
        (⟨_, b⟩ : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty).IsAdmissible :=
    fun a s X hX h b => BichromeCobordism.HasProjectiveEdges.isAdmissible
      ((hg a s).exists_mem_connectedComponent DecoratedSurface.blue_empty
        (p := fun c => ∃ V : C, Projective V ∧ c = BichromeColour.blue V)
        ((hX.hasProjectiveEdges fun x => isEmptyElim x).congr
          (N := ⟨_, X.isBichrome_of_isDiffeomorphic h⟩) h.symm)).1
  obtain ⟨z, hz₀, hz₁⟩ := hE.exists_isClosedValue hR hA (fun a => (hAQ a).1)
    (fun a => ((hAQ a).2.colour_of_eq DecoratedSurface.labelled_empty
      (p := fun c => (∃ j, c = red C j) ∨ ∃ W, c = blue W) (hcol a)).1) hredA bA₀ bA₁
  have eA : Z ⟨_, bA₀⟩ = Z ⟨_, bA₁⟩ := ((hZ _ (hadm 0 _ hX₀ h₀ bA₀) z).1 hz₀).symm.trans
    ((hZ _ (hadm 1 _ hX₁ h₁ bA₁) z).1 hz₁)
  have eQ : Z ⟨_, bQ₀⟩ = Z ⟨_, bQ₁⟩ := by
    refine hcongr _ _ ⟨Diffeomorph.refl _ _ _, ⟨fun x => Q.toBordismB.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, (BordismFigure.map_id_eq _).trans
        (DecoratedCobordism.figure_read_eq ⟨P, ?_⟩ (fun z hz => ?_) bQ₀ bQ₁), rfl⟩
    · exact funext fun j => by fin_cases j <;> rfl
    · rcases ((hAQ 0).2.colour_of_eq DecoratedSurface.labelled_empty
        (p := fun c => (∃ j, c = red C j) ∨ ∃ W, c = blue W) (hcol 0)).2 z hz with
        ⟨j, hj⟩ | ⟨W, hW⟩
      · obtain rfl : j = 1 := by
          fin_cases j
          · exact (hQ z hz hj).elim
          · rfl
        rw [hj]
        exact (relabel_red fun _ => rfl).trans (relabel_red fun _ => rfl).symm
      · rw [hW]
        exact (LabelColour.relabel_blue _ W).trans (LabelColour.relabel_blue _ W).symm
  rw [← hcongr ⟨_, b₀⟩ X₀ h₀, ← hcongr ⟨_, b₁⟩ X₁ h₁, hmul ⟨_, bA₀⟩ ⟨_, bQ₀⟩ ⟨_, b₀⟩ (hg 0 _), eA,
    eQ]
  exact (hmul ⟨_, bA₁⟩ ⟨_, bQ₁⟩ ⟨_, b₁⟩ (hg 1 _)).symm

end DGGPR

end
