import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# Universal arrows along invertible morphisms

If `e : c ⟶ G d` is a universal arrow and `γ : d ⟶ d'` is invertible, the composite `G γ ∘ e` is a
universal arrow: its comparison maps are those of `e` after precomposition with `γ`, which is a
homotopy equivalence.

See more: Lurie, *Higher topos theory*, Section 5.2.2.

## Main results

* `InfinityCat.IsUniversalArrow.of_compStruct`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace InfinityCat

open MapSpace

variable {C D : SSet.{u}} [SSet.Quasicategory C] {M : SSet.{u}}

/-- A triangle of edges gives a composition of their constant transformations. -/
theorem edgeCls_comp {a b c : C _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} (s : SSet.Edge.CompStruct f g h) :
    edgeCls f M ≫ edgeCls g M = edgeCls h M := by
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨snd M Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩ <;>
  · rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    simp only [s.d₀, s.d₁, s.d₂]

/-- The constant transformation at a degenerate edge is the identity. -/
theorem edgeCls_id (a : C _⦋0⦌) : edgeCls (SSet.Edge.id a) M = 𝟙 _ := by
  have h : snd M Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.Edge.id a).edge =
      fst M Δ[1] ≫ SSet.const a := by
    have e : SSet.yonedaEquiv.symm (SSet.Edge.id a).edge = (SSet.const a : Δ[1] ⟶ C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.Edge.id_edge]
      exact congrArg (fun g ↦ C.map g a) (congrArg Quiver.Hom.op
        (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [e, SSet.comp_const, SSet.comp_const]
  refine Eq.trans ?_ (MapEdge.cls_fst (SSet.const a) (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _))
  simp only [edgeCls, h]

/-- Composition with an edge of the source is carried to composition with its image. -/
theorem imageCls_comp [SSet.Quasicategory D] (G : D ⟶ C) {d d' y : D _⦋0⦌} (γ : SSet.Edge d d')
    {ψ : M ⟶ SSet.mapSpace D d' y} {χ : M ⟶ SSet.mapSpace D d y}
    (h : edgeCls γ M ≫ MapSpace.cls ψ = MapSpace.cls χ) :
    edgeCls (γ.map G) M ≫ imageCls G ψ = imageCls G χ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ G, ?_, ?_, ?_⟩
  · rw [reassoc_of% h₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [reassoc_of% h₀]
  · rw [reassoc_of% h₁]

variable [SSet.Quasicategory D]

/-- The composite of a universal arrow with the image of an invertible morphism is a universal
arrow. -/
theorem IsUniversalArrow.of_compStruct {G : D ⟶ C} {c : C _⦋0⦌} {d d' : D _⦋0⦌}
    {e : SSet.Edge c (G.app _ d)} {γ : SSet.Edge d d'} {e' : SSet.Edge c (G.app _ d')}
    (s : SSet.Edge.CompStruct e (γ.map G) e') (hγ : IsInvertibleEdge γ)
    (he : IsUniversalArrow G e) : IsUniversalArrow G e' := by
  intro y
  obtain ⟨φ, hφ, hφe⟩ := he y
  obtain ⟨g, l, ⟨sg⟩, ⟨sl⟩⟩ := hγ
  -- precomposition with an edge is its comparison map for the identity
  have hpre : ∀ {a b : D _⦋0⦌} (k : SSet.Edge a b), ∃ p : SSet.mapSpace D b y ⟶ SSet.mapSpace D a y,
      ∀ {N : SSet.{u}} (ψ : N ⟶ SSet.mapSpace D b y),
        edgeCls k N ≫ MapSpace.cls ψ = MapSpace.cls (ψ ≫ p) := by
    intro a b k
    obtain ⟨h, h₀, h₁, hh⟩ :=
      MapEdge.exists_cls_eq (edgeCls k _ ≫ MapSpace.cls (𝟙 (SSet.mapSpace D b y)))
    obtain ⟨p, rfl⟩ := exists_family_eq h h₀ h₁
    obtain ⟨σ, e₂, e₀, e₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hh.symm
    refine ⟨p, fun ψ ↦ (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨ψ ▷ _ ≫ σ, ?_, ?_, ?_⟩⟩
    · rw [whisker_exchange_assoc, e₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, e₀, ← family_comp, Category.comp_id]
    · rw [whisker_exchange_assoc, e₁, ← family_comp]
  obtain ⟨p, hp⟩ := hpre γ
  obtain ⟨pg, hpg⟩ := hpre g
  obtain ⟨pl, hpl⟩ := hpre l
  have hgp : MapSpace.cls (pg ≫ p) = MapSpace.cls (𝟙 _) := by
    have h₁ := hpg (𝟙 (SSet.mapSpace D d y))
    rw [Category.id_comp] at h₁
    rw [← hp pg, ← h₁, ← Category.assoc, edgeCls_comp sg, edgeCls_id, Category.id_comp]
  have hpl' : MapSpace.cls (p ≫ pl) = MapSpace.cls (𝟙 _) := by
    have h₁ := hp (𝟙 (SSet.mapSpace D d' y))
    rw [Category.id_comp] at h₁
    rw [← hpl p, ← h₁, ← Category.assoc, edgeCls_comp sl, edgeCls_id, Category.id_comp]
  have hpe : InfinityFoundations.IsHomotopyEquivalence p := by
    refine (isHomotopyEquivalence_iff p).2 ⟨pl, hpl', ?_⟩
    -- a left and a right inverse agree
    have e₁ : MapSpace.cls (pg ≫ p ≫ pl) = MapSpace.cls pl := by
      simpa only [Category.assoc, Category.id_comp] using cls_comp_eq hgp pl
    have e₂ : MapSpace.cls (pg ≫ p ≫ pl) = MapSpace.cls pg := by
      simpa only [Category.comp_id] using comp_cls_eq hpl' pg
    exact (cls_comp_eq (e₁.symm.trans e₂) p).trans hgp
  refine ⟨p ≫ φ, ?_, ?_⟩
  · refine (isComparisonMap_iff _).2 ?_
    have h₁ := hp (𝟙 (SSet.mapSpace D d' y))
    rw [Category.id_comp] at h₁
    obtain ⟨σ, h₂', h₀', h₁'⟩ := hφ
    rw [← edgeCls_comp s, Category.assoc, imageCls_comp G γ h₁]
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(p ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂', CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, h₀']
      simp only [family, Category.assoc]
    · rw [whisker_exchange_assoc, h₁']
      simp only [family, comp_whiskerRight, Category.assoc]
  · obtain ⟨q, hq, hq'⟩ := (isHomotopyEquivalence_iff φ).1 hφe
    obtain ⟨r, hr, hr'⟩ := (isHomotopyEquivalence_iff p).1 hpe
    refine (isHomotopyEquivalence_iff _).2 ⟨q ≫ r, ?_, ?_⟩
    · refine Eq.trans ?_ hr
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
        cls_comp_eq (comp_cls_eq hq p) r
    · refine Eq.trans ?_ hq'
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
        cls_comp_eq (comp_cls_eq hr' q) φ

end InfinityCat
