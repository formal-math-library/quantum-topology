import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Limits

/-!
# Connected components of schemes

Over an algebraically closed field the connected components of a product are the products of the
components of the factors. The components of a disjoint union are those of its parts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.SchemeComponents

/-- The map on connected components. -/
def map {X Y : Scheme.{u}} (f : X ⟶ Y) : ConnectedComponents X → ConnectedComponents Y :=
  f.continuous.connectedComponentsMap

@[simp]
lemma map_mk {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    map f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) :=
  rfl

section Product

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (g : Y ⟶ Spec (.of k))

/-- The preimage of a component of `Y` in `X ×ₖ Y` is connected, for `X` connected. -/
lemma isConnected_preimage_snd [QuasiCompact f] [ConnectedSpace X] (y : Y) :
    _root_.IsConnected (pullback.snd f g ⁻¹' connectedComponent y) := by
  have := LanglandsSpectral.geometricallyConnected_of_isAlgClosed f
  exact Topology.IsCoinducing.isConnected_preimage_of_isClosed
    (pullback.snd f g).isConnected_preimage_singleton
    (Flat.isQuotientMap_of_surjective (pullback.snd f g)).isCoinducing isClosed_connectedComponent
    isConnected_connectedComponent

/-- Two points of a product lie in the same component if their projections do. -/
lemma mk_eq_of_fst_of_snd [QuasiCompact f] (z z' : (pullback f g : Scheme.{u}))
    (h₁ : ConnectedComponents.mk (pullback.fst f g z) = .mk (pullback.fst f g z'))
    (h₂ : ConnectedComponents.mk (pullback.snd f g z) = .mk (pullback.snd f g z')) :
    ConnectedComponents.mk z = .mk z' := by
  let c : TopologicalSpace.Closeds X :=
    ⟨connectedComponent (pullback.fst f g z), isClosed_connectedComponent⟩
  let T := (Scheme.IdealSheafData.vanishingIdeal c).subscheme
  let ι : T ⟶ X := (Scheme.IdealSheafData.vanishingIdeal c).subschemeι
  have hι : Set.range ι = connectedComponent (pullback.fst f g z) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : Nonempty T := (Set.range_nonempty_iff_nonempty (f := ι)).1
    (hι ▸ ⟨_, mem_connectedComponent⟩)
  have : ConnectedSpace T :=
    { isPreconnected_univ := by
        rw [← ι.isEmbedding.isInducing.isPreconnected_image, Set.image_univ, hι]
        exact isPreconnected_connectedComponent
      toNonempty := inferInstance }
  let q : pullback (ι ≫ f) g ⟶ pullback f g :=
    (pullbackRightPullbackFstIso f g ι).inv ≫ pullback.snd _ _
  have hq : q ≫ pullback.snd f g = pullback.snd _ _ := by
    rw [Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]
  have hr : Set.range q = pullback.fst f g ⁻¹' Set.range ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Scheme.Hom.surjective _), Set.image_univ, Scheme.Pullback.range_snd]
  have hA := ((isConnected_preimage_snd (ι ≫ f) g (pullback.snd f g z)).image q
    q.continuous.continuousOn).isPreconnected
  have hmem (w : (pullback f g : Scheme.{u})) (h₁ : ConnectedComponents.mk (pullback.fst f g z) =
      .mk (pullback.fst f g w)) (h₂ : ConnectedComponents.mk (pullback.snd f g z) =
      .mk (pullback.snd f g w)) :
      w ∈ q '' (pullback.snd (ι ≫ f) g ⁻¹' connectedComponent (pullback.snd f g z)) := by
    obtain ⟨v, rfl⟩ : w ∈ Set.range q := by
      rw [hr, hι]
      exact ConnectedComponents.coe_eq_coe'.1 h₁.symm
    refine ⟨v, ?_, rfl⟩
    rw [Set.mem_preimage, ← hq]
    exact ConnectedComponents.coe_eq_coe'.1 h₂.symm
  exact ConnectedComponents.coe_eq_coe'.2
    (hA.subset_connectedComponent (hmem z' h₁ h₂) (hmem z rfl rfl))

/-- The components of a product are the pairs of components of the factors. -/
lemma bijective_fst_snd [QuasiCompact f] :
    Function.Bijective fun c => (map (pullback.fst f g) c, map (pullback.snd f g) c) := by
  constructor
  · intro a b h
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe b
    exact mk_eq_of_fst_of_snd f g z z' (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    obtain ⟨z, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y
      (Subsingleton.elim _ _)
    exact ⟨ConnectedComponents.mk z, rfl⟩

end Product

section Coproduct

/-- The components of an open and closed subspace are components of the whole space. -/
lemma connectedComponentsMap_injective {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {i : α → β} (hi : Topology.IsOpenEmbedding i) (h : IsClosed (Set.range i)) :
    Function.Injective hi.continuous.connectedComponentsMap := by
  intro a b hab
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe b
  have hs : connectedComponent (i x) ⊆ Set.range i :=
    IsClopen.connectedComponent_subset ⟨h, hi.isOpen_range⟩ ⟨x, rfl⟩
  have hp : _root_.IsPreconnected (i ⁻¹' connectedComponent (i x)) := by
    rw [← hi.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hs]
    exact isPreconnected_connectedComponent
  exact ConnectedComponents.coe_eq_coe'.2 (hp.subset_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 hab.symm) mem_connectedComponent)

/-- The components of a disjoint union are those of its parts. -/
lemma nonempty_isColimit {X Y Z : Scheme.{u}} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsColimit (BinaryCofan.mk i j)) :
    Nonempty (IsColimit (BinaryCofan.mk (↾map i) (↾map j))) := by
  obtain ⟨hi, hj, hc⟩ := (TopCat.binaryCofan_isColimit_iff _).1
    ⟨mapIsColimitOfPreservesOfIsColimit Scheme.forgetToTop.{u} _ _ h⟩
  have hi : Topology.IsOpenEmbedding i := hi
  have hj : Topology.IsOpenEmbedding j := hj
  have hc : IsCompl (Set.range i) (Set.range j) := hc
  have hci : IsClopen (Set.range i) :=
    ⟨hc.symm.compl_eq ▸ hj.isOpen_range.isClosed_compl, hi.isOpen_range⟩
  refine (Types.binaryCofan_isColimit_iff _).2
    ⟨connectedComponentsMap_injective hi hci.isClosed, connectedComponentsMap_injective hj
      (hc.compl_eq ▸ hi.isOpen_range.isClosed_compl), ?_, ?_⟩
  · refine Set.disjoint_iff_forall_ne.2 ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact Set.disjoint_iff_forall_ne.1 hc.disjoint (hci.connectedComponent_subset ⟨x, rfl⟩
      (ConnectedComponents.coe_eq_coe'.1 hab.symm)) ⟨y, rfl⟩ rfl
  · refine codisjoint_iff_le_sup.2 fun c _ => ?_
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hc.codisjoint.top_le (Set.mem_univ z)
    exacts [Or.inl ⟨.mk x, rfl⟩, Or.inr ⟨.mk y, rfl⟩]

end Coproduct

/-- The components of an affine line over `Y` are those of `Y`. -/
lemma bijective_line {L Y : Scheme.{u}} (p : L ⟶ Y) (e : L ≅ 𝔸(PUnit.{u + 1}; Y))
    (he : e.hom ≫ 𝔸(PUnit.{u + 1}; Y) ↘ Y = p) : Function.Bijective (map p) := by
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : GeometricallyIrreducible p :=
    he ▸ (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible _ _).2 inferInstance
  have ho : IsOpenMap p := by
    rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (AffineSpace.isOpenMap_over Y).comp e.hom.isOpenEmbedding.isOpenMap
  exact (ho.isQuotientMap p.continuous p.surjective).isCoinducing.connectedComponentsMap_bijective
    fun y => (p.isIrreducible_preimage ho isIrreducible_singleton).isConnected

end ComplementaryLemmas.SchemeComponents
