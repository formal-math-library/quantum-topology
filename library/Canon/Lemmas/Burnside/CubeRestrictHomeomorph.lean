/-
The parts of the realisation of a cube-shaped diagram over convex sets of vertices, compared
with the realisations of other diagrams.
-/
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.CubeRestrictCofibre
import Canon.Lemmas.HomotopyCoherent.PathCast

/-!
# Parts of a realisation and other diagrams

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n` and `S` a
convex set of vertices. The part of the realisation of `G` over `S` is the homotopy colimit of
the diagram on `2^n_+` with the spaces of `G` at the vertices of `S` and points elsewhere.

* If a second diagram `G'` on the cube has spaces with one point outside `S` and is conjugate to
  `G` on the sequences of morphisms between vertices of `S`, by homeomorphisms of the spaces
  at the vertices of `S` that keep the base points, then the homotopy colimit of the extension of
  `G'` is homeomorphic to the part of the realisation of `G` over `S`.
* Let `T` be a set of vertices that no morphism leaves. If the spaces of `G` are compact
  Hausdorff spaces with cofibred base points and the homotopy colimit of the extension of `G` is
  stably contractible, then the part over the complement of `T` is, stably, the suspension of
  the part over `T`.

## Main definitions

* `Burnside.CubePlus.restrictSpaceHomeomorph`: the homeomorphisms from the spaces of a
  restriction to the spaces of a diagram with points outside the set.

## Main results

* `Burnside.CubePlus.exists_homeomorph_restrictHocolim`: the part of a realisation over a convex
  set is the realisation of a conjugate diagram with points outside the set.
* `Burnside.CubePlus.stablyEquivalent_restrictHocolim_diff_suspend`: the part over the
  complement of a set that no morphism leaves is the suspension of the part over the set, when
  the whole is stably contractible.
-/

universe w t

open CategoryTheory HomotopyCoherentDiagram Topology

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X Y : Cube n → Type w} [∀ v, TopologicalSpace (X v)]
  [∀ v, TopologicalSpace (Y v)] {bX : ∀ v, X v} {bY : ∀ v, Y v}

open Classical in
/-- The homeomorphisms from the spaces of the restriction to a set `S` of a diagram with the
spaces `X` to the spaces `Y` of a diagram with one-point spaces outside `S`, given by
homeomorphisms at the vertices of `S`: the given homeomorphism at a vertex of `S`, and the
homeomorphism of two one-point spaces elsewhere. -/
noncomputable def restrictSpaceHomeomorph (bX : ∀ v, X v) (bY : ∀ v, Y v) (S : Set (Cube n))
    (h : ∀ v, v ∈ S → X v ≃ₜ Y v) (htriv : ∀ u, u ∉ S → Subsingleton (Y u)) (v : Cube n) :
    RestrictSpace X bX S v ≃ₜ Y v :=
  if hv : v ∈ S then (RestrictSpace.homeomorphOfMem hv).trans (h v hv)
  else
    { toFun := fun _ => bY v
      invFun := fun _ => RestrictSpace.pt X bX S v
      left_inv := fun a => (RestrictSpace.eq_pt_of_notMem hv a).symm
      right_inv := fun _ => (htriv v hv).elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- At a vertex of the set, the homeomorphism from the space of the restriction is the given
homeomorphism on the underlying point. -/
theorem restrictSpaceHomeomorph_of_mem (S : Set (Cube n)) (h : ∀ v, v ∈ S → X v ≃ₜ Y v)
    (htriv : ∀ u, u ∉ S → Subsingleton (Y u)) {v : Cube n} (hv : v ∈ S)
    (a : RestrictSpace X bX S v) :
    restrictSpaceHomeomorph bX bY S h htriv v a = h v hv a.1 := by
  rw [restrictSpaceHomeomorph, dif_pos hv]
  rfl

/-- The homeomorphisms from the spaces of a restriction keep the base points. -/
theorem restrictSpaceHomeomorph_pt (S : Set (Cube n)) (h : ∀ v, v ∈ S → X v ≃ₜ Y v)
    (htriv : ∀ u, u ∉ S → Subsingleton (Y u)) (hbase : ∀ v hv, h v hv (bX v) = bY v)
    (v : Cube n) :
    restrictSpaceHomeomorph bX bY S h htriv v (RestrictSpace.pt X bX S v) = bY v := by
  by_cases hv : v ∈ S
  · rw [restrictSpaceHomeomorph_of_mem S h htriv hv]
    exact hbase v hv
  · exact (htriv v hv).elim _ _

variable (G : HomotopyCoherentDiagram X bX) (G' : HomotopyCoherentDiagram Y bY)

/-- **The part of a realisation over a convex set is the realisation of a conjugate diagram.**
Let `G` and `G'` be homotopy coherent diagrams on the cube `2^n` and `S` a convex set of
vertices such that the spaces of `G'` at the vertices outside `S` have one point. Let
homeomorphisms from the spaces of `G` to the spaces of `G'` at the vertices of `S` keep the base
points and commute with the maps of the two diagrams on the sequences of morphisms between
vertices of `S`. Then the part of the realisation of `G` over `S` and the homotopy colimit of
the extension of `G'` to `2^n_+` are homeomorphic as pointed spaces. -/
theorem exists_homeomorph_restrictHocolim (S : Set (Cube n)) (hS : IsConvex S)
    (h : ∀ v, v ∈ S → X v ≃ₜ Y v) (hbase : ∀ v hv, h v hv (bX v) = bY v)
    (hnat : ∀ {v v' : Cube n} (p : Quiver.Path v v') (hv : v ∈ S) (hv' : v' ∈ S)
      (t : ℕ → unitInterval) (a : X v),
      G'.map p (fun j => t j, h v hv a) = h v' hv' (G.map p (fun j => t j, a)))
    (htriv : ∀ u, u ∉ S → Subsingleton (Y u)) :
    ∃ e : (restrictHocolim G S hS).right ≃ₜ (Hocolim (extend G')).right,
      e (restrictHocolim G S hS).pt = (Hocolim (extend G')).pt := by
  have hmap : ∀ {v w : Cube n} (p : Quiver.Path v w) (t : Fin (p.length - 1) → unitInterval)
      (a : RestrictSpace X bX S v),
      G'.map p (t, restrictSpaceHomeomorph bX bY S h htriv v a) =
        restrictSpaceHomeomorph bX bY S h htriv w ((G.restrict S hS).map p (t, a)) := by
    intro v w p t a
    by_cases hw : w ∈ S
    · by_cases hv : v ∈ S
      · obtain ⟨t', rfl⟩ := exists_eq_restrict t
        rw [restrictSpaceHomeomorph_of_mem S h htriv hv,
          restrictSpaceHomeomorph_of_mem S h htriv hw]
        refine (hnat p hv hw t' a.1).trans (congrArg (h w hw) ?_)
        exact (restrictMap_of_mem G p hv hw _ a).symm
      · rw [RestrictSpace.eq_pt_of_notMem hv a, restrictSpaceHomeomorph_pt S h htriv hbase,
          G'.map_base, (G.restrict S hS).map_base, restrictSpaceHomeomorph_pt S h htriv hbase]
    · exact (htriv w hw).elim _ _
  exact ⟨hocolimHomeomorph (G.restrict S hS) G' (restrictSpaceHomeomorph bX bY S h htriv)
    (restrictSpaceHomeomorph_pt S h htriv hbase) hmap, rfl⟩

section Suspend

open FormalSuspension

variable [∀ v, T2Space (X v)] [∀ v, CompactSpace (X v)]

/-- **The part over the complement of a closed set of vertices is a suspension.** Let `G` be a
homotopy coherent diagram of compact Hausdorff spaces with cofibred base points on the cube
`2^n`, and let `T` be a set of vertices that no morphism leaves. If the homotopy colimit of the
extension of `G` to `2^n_+` is stably contractible, that is, if one of its formal suspensions is
stably homotopy equivalent to a formal suspension of a one-point space, then the part of the
realisation over the complement of `T` is stably homotopy equivalent to the suspension of the
part over `T`. -/
theorem stablyEquivalent_restrictHocolim_diff_suspend
    (hb : ∀ v, Cofibred ({bX v} : Set (X v))) {T : Set (Cube n)}
    (hT : IsForwardClosedIn T Set.univ) {P : PointedTopCat.{t}} [Subsingleton P.right]
    {a b : ℤ} (hG : StablyEquivalent ⟨Hocolim (extend G), a⟩ ⟨P, b⟩) (d : ℤ) :
    StablyEquivalent
      ⟨restrictHocolim G (Set.univ \ T) (hT.isConvex_diff isConvex_univ), d⟩
      ⟨restrictHocolim G T (hT.isConvex isConvex_univ), d + 1⟩ := by
  have hseq := isCofibreSequence_restrictHocolimMap G hb (hT.isConvex isConvex_univ)
    isConvex_univ (hT.isConvex_diff isConvex_univ) hT.isRestrictable hT.isRestrictable_diff
    (Set.subset_univ _) rfl
  have hQ : StablyEquivalent ⟨restrictHocolim G Set.univ isConvex_univ, a⟩ ⟨P, b⟩ :=
    (stablyEquivalent_of_basedHomotopyEquiv
      (E := ⟨restrictHocolim G Set.univ isConvex_univ, a⟩) (F := ⟨Hocolim (extend G), a⟩) rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
        (restrictHocolimUnivHomeomorph G) (restrictHocolimUnivHomeomorph_pt G))).trans hG
  exact hseq.stablyEquivalent_collapse_suspend hQ d

end Suspend

end CubePlus

end Burnside
