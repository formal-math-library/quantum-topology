import Canon.Lemmas.ComplementaryLemmas.EtalePush.Comp
import Canon.Lemmas.EtaleDuality.SectionCriterion

/-!
# The inverse image of étale sheaves along the identity

The inverse image along the identity is the identity. A map from an inverse image is an epimorphism
if every section of the target is locally the image of a section.

## Main definitions

* `EtaleDuality.EtaleSheaf.pullId`: the inverse image along the identity.

## Main results

* `EtaleDuality.EtaleSheaf.epi_homEquiv_symm`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry ComplementaryLemmas

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable (κ : Type u) [CommRing κ]

/-- The inverse image along the identity is the identity. -/
def pullId (X : Scheme.{u}) : pull κ (𝟙 X) ≅ 𝟭 _ :=
  (pullPushAdj κ (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight
    (Functor.sheafPushforwardContinuousId' (etaleBaseChangeId X) (ModuleCat.{u} κ) _).symm)

variable {κ}

/-- If the sections of `G` over affine étale schemes are images of sections of `F`, then the map
from the inverse image of `F` to `G` is an epimorphism. -/
theorem epi_homEquiv_symm {X Y : Scheme.{u}} {g : Y ⟶ X} {F : EtaleSheaf κ X} {G : EtaleSheaf κ Y}
    {u : F ⟶ (push κ g).obj G}
    (h : ∀ (T : Y.AffineEtale) (t : G.obj.obj (op ((Scheme.AffineEtale.Spec Y).obj T))),
      ∃ (W : X.Etale) (s : F.obj.obj (op W))
        (b : (Scheme.AffineEtale.Spec Y).obj T ⟶ g.etaleBaseChange.obj W),
          G.obj.map b.op (u.hom.app _ s) = t) :
    Epi (((pullPushAdj κ g).homEquiv F G).symm u) := by
  refine (Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {T} t ↦
    (mem_smallEtaleTopology_iff _).2 fun x ↦ ?_⟩
  obtain ⟨c, i, x, rfl⟩ := exists_affineEtale T x
  obtain ⟨W, s, b, h⟩ := h c (G.obj.map i.op t)
  exact ⟨_, i, ⟨((pull κ g).obj F).obj.map b.op (pullSection g s),
    (homEquiv_symm_map_pullSection u b s).trans h⟩, x, rfl⟩

end EtaleDuality.EtaleSheaf
