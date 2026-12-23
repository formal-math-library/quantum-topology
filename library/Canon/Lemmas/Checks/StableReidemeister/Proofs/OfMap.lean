/-
Links in thickened surfaces whose diagrams are carried onto each other are stably equivalent.
-/
import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Virtual.GaussDiagramMap

/-!
# Stable equivalence of links with one diagram

A map of surfaces need only be injective on the projection of a link, and preserve the orientation
along it, to carry the link to a stably equivalent one: both have the same Gauss diagram.

## Main results

* `Virtual.SurfaceLink.orientedStablyEquivalent_of_map`.
-/

namespace Virtual.SurfaceLink

variable {P Q : SurfaceLink}

/-- Let `g` be a map from the surface of `P` to the surface of `Q` such that `g × id` carries the
components of the link of `P` to those of the link of `Q`, in some order.  If the projection of `P`
is regular, and `g` is injective on it and preserves the orientation along it, then `P` and `Q` are
stably equivalent. -/
theorem orientedStablyEquivalent_of_map (hP : P.IsRegular) (e : Fin P.n ≃ Fin Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hl : ∀ i t, Q.link (e i) t = (g (P.link i t).1, (P.link i t).2)) :
    P.OrientedStablyEquivalent Q := by
  have hn : P.n = Q.n := by simpa using Fintype.card_congr e
  have hcast : ∀ {m n : ℕ} (h : m = n) (G : GaussDiagramB m), (h ▸ G).toSuccessor = G.toSuccessor :=
    fun h G => by subst h; rfl
  -- the components of `Q` in the order of those of `P`
  let σ : Equiv.Perm (Fin Q.n) := (finCongr hn.symm).trans e
  let Q' : SurfaceLink := Q.withLink (Q.link.reindex σ) (fun i => Q.mem_interior (σ i)) fun x => by
    obtain ⟨i, t, h⟩ := Q.meets x
    exact ⟨σ.symm i, t, by rwa [← σ.apply_symm_apply i] at h⟩
  have hQ : Q.IsIsotopic Q' := ⟨_, _, _, Q.link.equivalent_reindex σ, rfl⟩
  obtain ⟨G, hG⟩ := hP.exists_hasGaussDiagram
  have hG' : Q'.HasGaussDiagram (hn ▸ G) := hG.of_map (Q := Q') hn g hinj ho hl
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  obtain ⟨M, hM⟩ := Q'.exists_isModelledBy
  refine .trans _ _ _ ((orientedStablyEquivalent_iff_isStablyEquivalent hL hM).2 ?_)
    (.symm _ _ (.rel _ _ (.inl hQ)))
  exact Canon.LinkInThickenedSurface.isStablyEquivalent_of_isVirtuallyEquivalent (.refl _)
    (hL.isGaussDiagramOf hG) (hcast hn G ▸ hM.isGaussDiagramOf hG')

end Virtual.SurfaceLink
