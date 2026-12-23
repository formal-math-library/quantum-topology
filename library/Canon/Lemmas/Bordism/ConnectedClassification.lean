/-
Classification of the connected two-dimensional bordisms with empty incoming end.
-/
import Canon.Lemmas.Bordism.HandledCount

/-!
# Connected surfaces with empty incoming end are classified by their genus

Two connected two-dimensional oriented bordisms from the empty manifold to the same one-manifold
`N` with the same genus are equivalent: there is an orientation-preserving diffeomorphism
between them which respects the collars of the outgoing end.  For `N` empty this is the
classification of the closed connected oriented surfaces up to orientation-preserving
diffeomorphism.

The proof puts the classes of the two bordisms in normal form: the class of every bordism with
empty incoming end is a handled forest (`BordismB.isHandledForest_mk`), a connected handled
forest is a handled spider with relabelled legs or a closed surface
(`BordismB.IsHandledForest.eq_of_compCount`), and the relabelling of the legs does not matter
(`BordismB.hspider_comp_hom_of_isGeometric`).

## Main results

* `BordismB.Hom.mk_eq_hspider_or_closedSurface`: the class of a connected bordism of genus `γ`
  with empty incoming end is the handled spider with `γ` handles, its legs relabelled, or the
  closed surface with `γ` handles.
* `BordismB.equiv_of_genus_eq`: connected bordisms with empty incoming end, the same outgoing
  end and the same genus are equivalent.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {N : ClosedOrientedManifold 1}

/-- The class of a connected bordism of genus `γ` with empty incoming end is the handled spider
with `γ` handles followed by a relabelling of its legs, or the closed surface with `γ`
handles. -/
theorem Hom.mk_eq_hspider_or_closedSurface (W : BordismB (ClosedOrientedManifold.empty 1) N)
    [ConnectedSpace W.carrier] {γ : ℕ} (hγ : ∀ c, genus W c = γ) :
    (∃ (k : ℕ) (φ : BraidRep.tensorPow circle (k + 1) ≅ N), IsGeometric φ ∧
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) = hspider γ k ≫ φ.hom) ∨
    ∃ ψ : 𝟙_ (ClosedOrientedManifold 1) ≅ N, IsGeometric ψ ∧
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) = closedSurface γ ≫ ψ.hom := by
  have hc : Hom.compCount (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) = 1 :=
    (Hom.compCount_mk W).trans (card_connectedComponents_eq_one W)
  have hs : Hom.genusSum (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) = γ := by
    rw [Hom.genusSum_mk, Finset.sum_congr rfl fun c _ => hγ c, Finset.sum_const,
      Finset.card_univ, card_connectedComponents_eq_one W, one_smul]
  have key := (isHandledForest_mk W).eq_of_compCount.2 hc
  rwa [hs] at key

/-- **Classification of the connected surfaces with empty incoming end.**  Two connected
two-dimensional oriented bordisms from the empty manifold to the same one-manifold whose genera
agree are equivalent.  For the empty outgoing end: two closed connected oriented surfaces of the
same genus are diffeomorphic by an orientation-preserving diffeomorphism. -/
theorem equiv_of_genus_eq (W W' : BordismB (ClosedOrientedManifold.empty 1) N)
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier]
    (h : ∀ c c', genus W c = genus W' c') : W.Equiv W' := by
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have hγ : ∀ c, genus W c = genus W (ConnectedComponents.mk x) := fun c => by
    rw [Subsingleton.elim c (ConnectedComponents.mk x)]
  have hγ' : ∀ c', genus W' c' = genus W (ConnectedComponents.mk x) := fun c' => (h _ c').symm
  refine Hom.mk_eq_mk_iff.1 ?_
  rcases Hom.mk_eq_hspider_or_closedSurface W hγ with ⟨k, φ, hφ, e⟩ | ⟨ψ, hψ, e⟩ <;>
    rcases Hom.mk_eq_hspider_or_closedSurface W' hγ' with ⟨k', φ', hφ', e'⟩ | ⟨ψ', hψ', e'⟩
  · have hk : k = k' := by
      have h1 := hφ.card_circles_eq
      have h2 := hφ'.card_circles_eq
      rw [card_circles_tensorPow_circle] at h1 h2
      omega
    subst hk
    have hπ := hspider_comp_hom_of_isGeometric (genus W (ConnectedComponents.mk x)) k
      (hφ.trans hφ'.symm)
    exact e.trans (((by
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id] : (hspider (genus W (ConnectedComponents.mk x)) k ≫
          (φ ≪≫ φ'.symm).hom) ≫ φ'.hom = hspider (genus W (ConnectedComponents.mk x)) k ≫
            φ.hom).symm.trans (congrArg (· ≫ φ'.hom) hπ)).trans e'.symm)
  · exfalso
    have h1 := hφ.card_circles_eq
    have h2 := hψ'.card_circles_eq
    rw [card_circles_tensorPow_circle] at h1
    rw [card_circles_unit] at h2
    omega
  · exfalso
    have h1 := hψ.card_circles_eq
    have h2 := hφ'.card_circles_eq
    rw [card_circles_unit] at h1
    rw [card_circles_tensorPow_circle] at h2
    omega
  · obtain ⟨d, hd, rfl⟩ := hψ
    obtain ⟨d', hd', rfl⟩ := hψ'
    have hdd : (isoOfDiffeo d hd).hom = (isoOfDiffeo d' hd').hom :=
      Hom.ofDiffeo_congr hd hd' fun y =>
        isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y
    exact e.trans ((congrArg (closedSurface (genus W (ConnectedComponents.mk x)) ≫ ·) hdd).trans
      e'.symm)

end BordismB
