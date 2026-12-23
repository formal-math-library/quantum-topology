/-
The cut along a disc over a small model, with its scars.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarCut
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBundle
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ProductModel

/-!
# The cut along a disc over a small model

In the chains of a cut the parallel cells are a product.  The labels on the band meet it in its
two ends and the labels on a scar off the disc do not meet it, so over a small model of the base
the scars go to a subcomplex.

## Main results

* `LowDimensionalTopology.Tower.centre_scar_off_product`: scar labels are off the product.
* `LowDimensionalTopology.Tower.exists_marked_model`: the small list and the scars in it.
-/

open Set Function Topology
open Canon Manifold3 AbstractSimplicialComplex NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {G : Finset (Finset (Fin (d.1 + 1)))}
  {L : (Fin ((cutChains d y).1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
  (hy : IsLabelledNumbers V y) (hdisj : Disjoint (flatSet V y) (scarSet d G))
  {Φ : Type} {B : Bundle.FlagSurface Φ} {P : Bundle.ProductLabels B ((cutChains d y).1 + 1)}
  (hends : ∀ φ k l, L (Pi.single (P.lab φ k l) 1) ∈ placedBand V y {r | |r| ≤ 1 / 4} ↔ l ≠ none)
  (hlevel : ∀ φ k l l' i,
    L (Pi.single (P.lab φ k l) 1) i = 0 ↔ L (Pi.single (P.lab φ k l') 1) i = 0)
include hd hV hy hdisj hends hlevel

/-- **A label on a scar is off the product.** -/
theorem centre_scar_off_product {s : Finset (Fin (d.1 + 1))} (hs : s ∈ G) (φ : Φ) (k : Fin 3)
    (l : Bundle.Level) : ¬ ∀ i ∉ s, L (Pi.single (P.lab φ k l) 1) i = 0 := fun h => by
  have hb := (hends φ k (some true)).2 (by simp)
  obtain ⟨t, z, -, hz⟩ := mem_iUnion.1 hb
  obtain ⟨V', hV', -, -, -, hsp⟩ := exists_memberLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b =>
    Fin.ext ((hV' t b).symm.trans (hV t b))
  obtain ⟨u, hu, hus⟩ := exists_mem_flatSet_of_mem_band hV hd hy
    (p := ⟨_, (hsp _).2 ⟨t, z, hz⟩⟩) hb
  exact disjoint_left.1 hdisj hu ⟨s, hs, fun i hi => by_contra fun his =>
    hus i hi ((hlevel φ k (some true) l i).2 (h i his))⟩

variable {φ : tetrahedraSpace (cutChains d y) ≃ₜ cutComplement V y}
  {q : (Fin ((cutChains d y).1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {G' : Finset (Finset (Fin ((cutChains d y).1 + 1)))}

/-- **The small list and the scars in it.**  Over a model of the base of the product the cut has a
list with six tetrahedra over a triangle and the simplices outside, and the scars of the cut go
to a subcomplex. -/
theorem exists_marked_model
    (hcentre : ∀ v, L (Pi.single v 1) = centreOf
      (IsCellListing.labelFace (cutCells d (coordinateList y)) (keyPoint (d.1 + 1)) v))
    (hd' : IsTetrahedronList (cutChains d y))
    (hφ : ∀ p, (φ p : Fin (d.1 + 1) → ℝ) = L p)
    (hsupp : ∀ (p : tetrahedraSpace (cutChains d y)) (S : Finset (Fin (d.1 + 1))),
      (∀ i ∉ S, (φ p : Fin (d.1 + 1) → ℝ) i = 0) ↔
        ∀ v, (p : Fin ((cutChains d y).1 + 1) → ℝ) v ≠ 0 → ∀ i ∉ S, L (Pi.single v 1) i = 0)
    (hband : ∀ p : tetrahedraSpace (cutChains d y), q p ∈ placedBand V y {0} ↔
      (φ p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4})
    (hscar : ∀ p, p ∈ scarSet (cutChains d y) G' ↔ q p ∈ placedBand V y {0} ∨
      (φ p : Fin (d.1 + 1) → ℝ) ∈ Subtype.val '' scarSet d G)
    [Fintype Φ] [Fintype B.CellPoint] [DecidableEq B.CellPoint]
    (hP : P.IsSeparatedPart (cutChains d y).2) {s K : ℕ}
    (M : Bundle.BaseModel P (P.IsSpecialCell (cutChains d y).2) s K) (hM : M.HasLoneVertices) :
    ∃ (d₂ : ℕ × List (List ℕ)) (h : tetrahedraSpace (cutChains d y) ≃ₜ tetrahedraSpace d₂)
      (g : (Fin (d₂.1 + 1) → ℝ) → Fin ((cutChains d y).1 + 1) → ℝ)
      (F : Finset (Finset (Fin (d₂.1 + 1)))),
      IsTetrahedronList d₂ ∧
      d₂.2.length ≤ {m | m ∈ (cutChains d y).2 ∧
        ∃ j ∈ m, ∀ i ∈ P.range, (i : ℕ) ≠ j}.ncard + 6 * s ∧
      d₂.1 ≤ 4 * d₂.2.length ∧
      (∀ u : tetrahedraSpace d₂, g u = h.symm u) ∧ ContinuousOn g (tetrahedraSpace d₂) ∧
      HasPiecesOn ((Fintype.card Φ * s + 1) * (729 * K + 1)) g (tetrahedraSpace d₂) ∧
      h '' scarSet (cutChains d y) G' = scarSet d₂ F := by
  classical
  have hspace : ∀ z ∈ cutComplement V y, z ∈ tetrahedraSpace d := fun z hz => by
    obtain ⟨t, u, -, hu⟩ := mem_iUnion.1 hz
    obtain ⟨V', hV', -, -, -, hsp⟩ := exists_memberLabels hd
    obtain rfl : V' = V := funext fun t => funext fun b =>
      Fin.ext ((hV' t b).symm.trans (hV t b))
    exact (hsp _).2 ⟨t, u, hu⟩
  obtain ⟨d₂, h, g, ρ, hd₂, hlen, hlab, hbij, hinv, hhc, hgc, -, hgK, -, hmark⟩ :=
    Bundle.exists_productModel hd' hP M hM
  have hgmaps : ∀ u : tetrahedraSpace d₂, g u ∈ tetrahedraSpace (cutChains d y) := fun u => by
    obtain ⟨p, hp, e⟩ := hbij.surjOn u.2
    rw [← e, hinv.1 hp]
    exact hp
  let η : tetrahedraSpace (cutChains d y) ≃ₜ tetrahedraSpace d₂ :=
    { toFun := fun p => ⟨h p, hbij.mapsTo p.2⟩
      invFun := fun u => ⟨g u, hgmaps u⟩
      left_inv := fun p => Subtype.ext (hinv.1 p.2)
      right_inv := fun u => Subtype.ext (hinv.2 u.2)
      continuous_toFun := (hhc.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _
      continuous_invFun :=
        (hgc.comp_continuous continuous_subtype_val fun u => u.2).subtype_mk hgmaps }
  -- the band
  obtain ⟨F₀, -, hF₀⟩ := hmark (fun v => L (Pi.single v 1) ∈ placedBand V y {r | |r| ≤ 1 / 4})
    true univ (fun ψ k l => (hends ψ k l).trans
      ⟨fun g => ⟨fun _ => g, mem_univ _⟩, fun g => g.1 rfl⟩) ⟨M.tri, by
      rw [show B.markedPoints univ = Bundle.trianglesSpace (range B.flagCells) by
        simp [Bundle.FlagSurface.markedPoints]]
      exact M.bijOn.image_eq⟩
  -- the old scars
  have hold : ∀ s₁ : Finset (Fin (d.1 + 1)), ∃ F : Finset (Finset (Fin (d₂.1 + 1))), s₁ ∈ G →
      h '' {x ∈ tetrahedraSpace (cutChains d y) | ∀ v, x v ≠ 0 →
        ∀ i ∉ s₁, L (Pi.single v 1) i = 0} = ⋃ f ∈ F, closedFace f := fun s₁ => by
    by_cases hs₁ : s₁ ∈ G
    · obtain ⟨F, -, hF⟩ := hmark (fun v => ∀ i ∉ s₁, L (Pi.single v 1) i = 0) false ∅
        (fun ψ k l => iff_of_false
          (centre_scar_off_product hd hV hy hdisj hends hlevel hs₁ ψ k l) fun g => g.2)
        ⟨∅, by
          rw [show B.markedPoints (∅ : Set B.CellPoint) = ∅ from eq_empty_of_forall_notMem
            fun x hx => by
              obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := mem_iUnion₂.1 hx.1
              obtain ⟨k, hk⟩ := Bundle.BaseModel.exists_cellPoint_ne_zero hψ
              exact hx.2 _ hk]
          simp [Bundle.trianglesSpace]⟩
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun g => absurd g hs₁⟩
  choose F₁ hF₁ using hold
  refine ⟨d₂, η, g, F₀ ∪ G.biUnion F₁, hd₂, hlen, hlab, fun u => rfl, hgc, hgK, ?_⟩
  -- the band is a marked subcomplex
  have hq : ∀ p : tetrahedraSpace (cutChains d y), q p ∈ placedBand V y {0} ↔
      ∀ v, (p : Fin ((cutChains d y).1 + 1) → ℝ) v ≠ 0 →
        L (Pi.single v 1) ∈ placedBand V y {r | |r| ≤ 1 / 4} := fun p => by
    have hp := ((IsLabelledNumbers.isCellListing hV).tetrahedraSpace_chainList
      hy.isCellFamily).subset p.2
    rw [hband, hφ, linearMap_eq_chainPoint hcentre p.1, chainPoint_mem_band_iff hy hp]
    simp only [hcentre]
  have hold' : ∀ p : tetrahedraSpace (cutChains d y),
      (φ p : Fin (d.1 + 1) → ℝ) ∈ Subtype.val '' scarSet d G ↔
        ∃ s₁ ∈ G, ∀ v, (p : Fin ((cutChains d y).1 + 1) → ℝ) v ≠ 0 →
          ∀ i ∉ s₁, L (Pi.single v 1) i = 0 := fun p => by
    constructor
    · rintro ⟨z, ⟨s₁, hs₁, hz⟩, e⟩
      exact ⟨s₁, hs₁, (hsupp p s₁).1 fun i hi => by
        rw [← e]; exact not_not.1 fun g => hi (hz i g)⟩
    · rintro ⟨s₁, hs₁, hv⟩
      exact ⟨⟨_, hspace _ (φ p).2⟩, ⟨s₁, hs₁, fun i hi => by_contra fun his =>
        hi ((hsupp p s₁).2 hv i his)⟩, rfl⟩
  have hface : ∀ (u : tetrahedraSpace d₂) (f : Finset (Fin (d₂.1 + 1))),
      (∀ i, (u : Fin (d₂.1 + 1) → ℝ) i ≠ 0 → i ∈ f) ↔ (u : Fin (d₂.1 + 1) → ℝ) ∈ closedFace f :=
    fun u f => ⟨fun g => ⟨by
      obtain ⟨_, -, g', -⟩ := mem_iUnion₂.1 u.2
      exact g', fun i hi => not_not.1 fun g' => hi (g i g')⟩,
      fun g i hi => by_contra fun g' => hi (g.2 i g')⟩
  ext u
  obtain ⟨p, rfl⟩ := η.surjective u
  have hmem : ∀ (Q : Fin ((cutChains d y).1 + 1) → Prop) (F : Finset (Finset (Fin (d₂.1 + 1)))),
      h '' {x ∈ tetrahedraSpace (cutChains d y) | ∀ v, x v ≠ 0 → Q v} = ⋃ f ∈ F, closedFace f →
      ((∀ v, (p : Fin ((cutChains d y).1 + 1) → ℝ) v ≠ 0 → Q v) ↔
        ∃ f ∈ F, ∀ i, (η p : Fin (d₂.1 + 1) → ℝ) i ≠ 0 → i ∈ f) := fun Q F hF => by
    constructor
    · intro g
      obtain ⟨f, hf, hfp⟩ := mem_iUnion₂.1 (hF.subset ⟨p.1, ⟨p.2, g⟩, rfl⟩)
      exact ⟨f, hf, (hface (η p) f).2 hfp⟩
    · rintro ⟨f, hf, hfp⟩
      obtain ⟨x, ⟨hx, hQ⟩, e⟩ :=
        hF.superset (mem_iUnion₂.2 ⟨f, hf, (hface (η p) f).1 hfp⟩)
      obtain rfl : x = p.1 := hbij.injOn hx p.2 e
      exact hQ
  rw [η.injective.mem_set_image, hscar, hq, hold', hmem _ F₀ hF₀]
  constructor
  · rintro (⟨f, hf, hfp⟩ | ⟨s₁, hs₁, hv⟩)
    · exact ⟨f, Finset.mem_union_left _ hf, hfp⟩
    · obtain ⟨f, hf, hfp⟩ := (hmem _ _ (hF₁ s₁ hs₁)).1 hv
      exact ⟨f, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s₁, hs₁, hf⟩), hfp⟩
  · rintro ⟨f, hf, hfp⟩
    rcases Finset.mem_union.1 hf with hf | hf
    · exact Or.inl ⟨f, hf, hfp⟩
    · obtain ⟨s₁, hs₁, hf⟩ := Finset.mem_biUnion.1 hf
      exact Or.inr ⟨s₁, hs₁, (hmem _ _ (hF₁ s₁ hs₁)).2 ⟨f, hf, hfp⟩⟩

end LowDimensionalTopology.Tower
