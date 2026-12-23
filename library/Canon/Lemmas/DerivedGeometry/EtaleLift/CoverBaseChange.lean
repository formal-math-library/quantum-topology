import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.InfinityCat.CechConerveEdge

/-!
# Étale coverings pull back

When dg algebras model all animated algebras, an étale covering `a → b` pulls back along any map
`a → a'`: its cobase change closes the square.  The edge to the zeroth term of an augmented Čech
conerve of a covering is a covering, being the covering up to invertible edges.

## Main results

* `DerivedGeometry.exists_baseChange_etaleCoverings`: base change.
* `DerivedGeometry.augmentationEdge_mem_etaleCoverings`: augmentations of conerves.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Étale coverings pull back along every map.** -/
theorem exists_baseChange_etaleCoverings [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {a b a' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : Edge a b) (g : Edge a a')
    (hf : f.edge ∈ etaleCoverings k) :
    ∃ (b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (f' : Edge a' b') (h : Edge b b')
      (c : Edge a b'), f'.edge ∈ etaleCoverings k ∧ Nonempty (Edge.CompStruct f h c) ∧
        Nonempty (Edge.CompStruct g f' c) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨b', f', he, hff, ⟨β, hβ⟩, -⟩ := exists_isEtale_cobaseChange hT f g hf.1 hf.2
  obtain ⟨h, rfl⟩ := TwoCells.exists_homMk_eq β
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct g f'
  exact ⟨b', f', h, c, ⟨he, hff⟩, (TwoCells.nonempty_compStruct_iff f h c).2
    (hβ.trans ((TwoCells.nonempty_compStruct_iff g f' c).1 ⟨s⟩)), ⟨s⟩⟩

/-- **The edge to the zeroth term of an augmented Čech conerve of a covering is a covering.** -/
theorem augmentationEdge_mem_etaleCoverings
    {A B : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : Edge A B)
    (hf : f.edge ∈ etaleCoverings k)
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k)
    (hX : IsAugmentedCechConerve f X) :
    X.app _ (augmentationEdge (AsSmall.up.obj (WithInitial.of ⦋0⦌))).edge ∈ etaleCoverings k := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨p, q, hp, hq, h⟩ := hX.exists_homMk_augmentation
  obtain ⟨P⟩ : Nonempty p.InvStruct := hp.nonempty_invStruct
  have hp' : IsInvertibleEdge P.inv := ⟨p, p, ⟨P.invHomId⟩, ⟨P.homInvId⟩⟩
  have hc := (InfinityCat.isInvertibleEdge_iff_isIso_class p).1 hp
  have e : SSet.Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      P.inv.toTruncated = inv (SSet.Truncated.HomotopyCategory.homMk p.toTruncated) :=
    IsIso.eq_inv_of_hom_inv_id (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨P.homInvId⟩).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _))
  have key := (IsIso.eq_inv_comp _).2 h
  rw [← e] at key
  have hu : (InfinityCat.augmentationEdge.map X).edge ∈ etaleCoverings k :=
    ⟨animatedAlgebras.IsEtale.of_homMk_eq hp' hq key hf.1,
      animatedAlgebras.IsFaithfullyFlat.of_homMk_eq hp' hq key hf.2⟩
  exact hu

end DerivedGeometry

end
