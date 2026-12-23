/-
Planar bordisms from the empty manifold to the circle are discs.
-/
import Canon.Lemmas.Bordism.Forest
import Canon.Lemmas.Bordism.SurfaceTypeStep

/-!
# Planar bordisms with one boundary circle are discs

A two-dimensional bordism from the empty manifold to the circle which is planar (every component
has genus zero and meets the circle) is equivalent to the standard disc: there is an
orientation-preserving diffeomorphism between the two that respects the collars of the circle.

The proof peels the critical points of an adapted Morse function with distinct critical values
one at a time, from the bottom (`BordismB.IsMorseOn.exists_isGluing_isElementaryModel`), and
shows that the class of the part already peeled is a forest (`BordismB.IsForest`): a disjoint
union of spheres with holes, up to relabelling of the outgoing end.  A disc starts a new sphere,
a reversed pair of pants adds a hole to a sphere, a reversed disc closes a hole, and a pair of
pants joins two spheres; the two other cases, a pair of pants on two holes of the same sphere
and a reversed disc on a sphere with one hole, would give a handle or a closed component, and
are excluded because the whole bordism is planar.  A forest with one outgoing circle is the
disc.

## Main results

* `BordismB.IsMorseOn.isForest_comp`: the inductive step over the critical points.
* `BordismB.equiv_disc_of_isPlanar`: a planar bordism from the empty manifold to the circle is
  equivalent to the disc.
* `BordismB.equiv_disc_of_genus_eq_zero`: a connected bordism from the empty manifold to the
  circle all of whose genera vanish is equivalent to the disc.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The class of an elementary bordism is the class of a diffeomorphism followed by the
disjoint union of an identity and the class of the piece. -/
theorem mk_relabelIn_cylinder_sum {M M₁ S L₀ : ClosedOrientedManifold 1} (P : BordismB S L₀)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier)
    (hφ : M.orientation.Preserves (M₁.sum S).orientation φ) :
    (Hom.mk (((cylinder M₁).sum P).relabelIn φ hφ) : M ⟶ M₁ ⊗ L₀) =
      (isoOfDiffeo φ hφ : M ≅ M₁ ⊗ S).hom ≫ M₁ ◁ (Hom.mk P : S ⟶ L₀) :=
  (Hom.ofDiffeo_comp_mk ((cylinder M₁).sum P) φ hφ).symm

/-- A forest followed by the class of an elementary bordism, the disjoint union of a cylinder
and a disc, a reversed disc, a pair of pants or a reversed pair of pants with relabelled
incoming end, is a forest as soon as the composite is planar. -/
theorem IsForest.comp_mk_of_isElementaryModel {p : 𝟙_ (ClosedOrientedManifold 1) ⟶ M}
    (hp : IsForest p) {ε₁ ε₂ : ℝ} {E : BordismB M L} {pE : E.carrier}
    (hE : IsElementaryModel ε₁ ε₂ E pE) (hpl : Hom.IsPlanar (p ≫ (Hom.mk E : M ⟶ L))) :
    IsForest (p ≫ (Hom.mk E : M ⟶ L)) := by
  obtain ⟨hP, φ, hφ, pP⟩ := hE
  rw [mk_relabelIn_cylinder_sum, ← Category.assoc] at hpl ⊢
  have hq := IsForest.iso p _ (isGeometric_isoOfDiffeo φ hφ) hp
  cases hP with
  | disc => exact hq.comp_whiskerLeft_disc
  | cap => exact hq.comp_whiskerLeft_cap hpl
  | pants => exact hq.comp_whiskerLeft_pants hpl
  | copants => exact hq.comp_whiskerLeft_copants

/-- **The normal form of planar bordisms with empty incoming end**, inductive step over the
critical points of a Morse function: a forest followed by a bordism with an adapted Morse
function with `n` critical points is a forest as soon as the composite is planar. -/
theorem IsMorseOn.isForest_comp (n : ℕ) :
    ∀ {L : ClosedOrientedManifold 1} {W : BordismB L N} {f : W.carrier → ℝ} {a b : ℝ},
      IsMorseOn W f a b → (criticalSet W f).ncard = n → Set.InjOn f (criticalSet W f) →
      ∀ p : 𝟙_ (ClosedOrientedManifold 1) ⟶ L, IsForest p →
        Hom.IsPlanar (p ≫ (Hom.mk W : L ⟶ N)) → IsForest (p ≫ (Hom.mk W : L ⟶ N)) := by
  induction n with
  | zero =>
    intro L W f a b h hn _ p hp _
    obtain ⟨ψ, hψ, e⟩ := h.exists_equiv_ofDiffeo ((Set.ncard_eq_zero h.finite_criticalSet).1 hn)
    rw [Hom.mk_eq_mk e]
    exact IsForest.iso p (isoOfDiffeo ψ hψ) (isGeometric_isoOfDiffeo ψ hψ) hp
  | succ n ih =>
    intro L W f a b h hn hinj p hp hpl
    obtain ⟨L', E, W', j₁, j₂, f', t, ε₁, ε₂, pE, hglue, hE, hf', hn', hinj'⟩ :=
      h.exists_isGluing_isElementaryModel hn hinj
    have hcomp : (Hom.mk W : L ⟶ N) = ((Hom.mk E : L ⟶ L') ≫ (Hom.mk W' : L' ⟶ N) : L ⟶ N) :=
      (Hom.mk_comp_mk_eq_of_isGluing hglue).symm
    rw [hcomp, ← Category.assoc] at hpl ⊢
    exact ih hf' hn' hinj' _ (hp.comp_mk_of_isElementaryModel hE hpl.of_comp) hpl

/-- **Planar bordisms with one boundary circle are discs.**  A planar bordism from the empty
manifold to the circle is equivalent to the disc: there is an orientation-preserving
diffeomorphism between them that respects the collars of the circle. -/
theorem equiv_disc_of_isPlanar (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    (hW : W.IsPlanar) : W.Equiv disc := by
  obtain ⟨f₀, hf₀⟩ := exists_isMorseOn W
  obtain ⟨f, hf, -, hinj⟩ := hf₀.exists_injOn
  have key := hf.isForest_comp _ rfl hinj (𝟙 (𝟙_ (ClosedOrientedManifold 1))) IsForest.unit
    (by rw [Category.id_comp]; exact Hom.isPlanar_mk_iff.2 hW)
  rw [Category.id_comp] at key
  exact Hom.mk_eq_mk_iff.1 key.eq_mk_disc

/-- **Connected bordisms of genus zero with one boundary circle are discs.**  A connected
bordism from the empty manifold to the circle all of whose genera vanish is equivalent to the
disc. -/
theorem equiv_disc_of_genus_eq_zero (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    [ConnectedSpace W.carrier] (h : ∀ c, genus W c = 0) : W.Equiv disc :=
  equiv_disc_of_isPlanar W
    ⟨h, fun _ => Or.inr ⟨ConnectedComponents.mk (1 : Circle), Subsingleton.elim _ _⟩⟩

end BordismB
