import Canon.Bridge.Proofs.ClarkMorrisonWalker.LinkCategory
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SphereIsotopy
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.TrackOrientation

/-!
# Tracks of isotopies of oriented links in the slab

An isotopy of links of space, read in the three-sphere with period one, has as tracks the slabs
of its tracks. Isotopies to links of space keep their composition laws under this reading.

## Main definitions

* `Knot.Link.Isotopy.toSpaceIsotopy`: an isotopy in the sphere to the link of a link of space;
* `Knot.Link.Isotopy.spaceTrackIsotopy`: an isotopy in space read in the sphere.

## Main results

* `Knot.LinkCobordism.IsTrackOf.toSlab`;
* `Knot.Link.Isotopy.isIsotopic_toSpaceIsotopy`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real Metric

namespace Canon.SphereIsotopy

variable {A A' B B' C C' : SphereLink}

/-- An isotopy between equal links. -/
def castEnds (hA : A = A') (hB : B = B') (f : SphereIsotopy A B) : SphereIsotopy A' B' :=
  hB ▸ hA ▸ f

/-- Changing the ends to equal ones keeps the curves. -/
theorem curve_castEnds (hA : A = A') (hB : B = B') (f : SphereIsotopy A B)
    (i : Fin A'.numComponents) :
    (f.castEnds hA hB).curve i = f.curve (Fin.cast (congrArg SphereLink.numComponents hA.symm) i) :=
  by subst hA hB; rfl

/-- Changing the ends commutes with composition. -/
theorem castEnds_trans (hA : A = A') (hB : B = B') (hC : C = C') (f : SphereIsotopy A B)
    (g : SphereIsotopy B C) :
    (f.trans g).castEnds hA hC = (f.castEnds hA hB).trans (g.castEnds hB hC) := by
  subst hA hB hC; rfl

/-- Isotopic isotopies stay isotopic between equal ends. -/
theorem IsIsotopic.castEnds {f g : SphereIsotopy A B} (h : f.IsIsotopic g) (hA : A = A')
    (hB : B = B') : (f.castEnds hA hB).IsIsotopic (g.castEnds hA hB) := by
  subst hA hB; exact h

end Canon.SphereIsotopy

namespace Knot

namespace Link

variable {n : ℕ}

/-- The associated link of the sphere goes to the link of the sphere of period one. -/
theorem toSphereLink_associatedSphereLink (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    M.associatedSphereLink.toSphereLink = M.toPeriodOne.toSphereLink := by
  rw [← toSphereLink_toSphere, show M.associatedSphereLink = M.toSphere from
    Link.ext fun i s => (Isotopy.associatedSphereLink_coe M i s).trans (toSphere_apply M i s).symm]

namespace Isotopy

variable {Z Z' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An isotopy in the sphere to the link of a link of space, read with period one. -/
def toSpaceIsotopy (σ : Isotopy Z M.associatedSphereLink) :
    Canon.SphereIsotopy Z.toSphereLink M.toPeriodOne.toSphereLink :=
  σ.toSphereIsotopy.castEnds rfl (toSphereLink_associatedSphereLink M)

/-- An isotopy in space read in the sphere with period one. -/
def spaceTrackIsotopy (g : Isotopy M M') :
    Canon.SphereIsotopy M.toPeriodOne.toSphereLink M'.toPeriodOne.toSphereLink :=
  g.toSphere.toSphereIsotopy.castEnds (toSphereLink_associatedSphereLink M)
    (toSphereLink_associatedSphereLink M')

/-- The curves of an isotopy in space read in the sphere. -/
theorem spaceTrackIsotopy_curve (g : Isotopy M M') (i : Fin n) (τ t : ℝ) :
    g.spaceTrackIsotopy.curve i τ t =
      (Canon.toSphereThree ((g.toFun τ) i (2 * π * t))).1 := by
  refine (congrFun (congrFun (Canon.SphereIsotopy.curve_castEnds
    (toSphereLink_associatedSphereLink M) (toSphereLink_associatedSphereLink M')
    g.toSphere.toSphereIsotopy i) τ) t).trans ?_
  rw [toSphereThree_eq_stereoInv]
  exact congrArg Subtype.val (associatedSphereLink_coe (g.toFun τ) i (2 * π * t))

/-- An isotopy in the sphere that agrees through isotopies to links of space with one in space
does so with period one. -/
theorem isIsotopic_toSpaceIsotopy {f : Isotopy Z Z'} {σ : Isotopy Z M.associatedSphereLink}
    {σ' : Isotopy Z' M'.associatedSphereLink} {g : Isotopy M M'}
    (h : (σ.trans g.toSphere).IsIsotopic (f.trans σ')) :
    (σ.toSpaceIsotopy.trans g.spaceTrackIsotopy).IsIsotopic
      (f.toSphereIsotopy.trans σ'.toSpaceIsotopy) := by
  open Canon.SphereIsotopy in
  have h1 := (isIsotopic_iff.1 (toSphereIsotopy_trans σ g.toSphere)).symm.trans
    ((isIsotopic_iff.1 (isIsotopic_toSphereIsotopy h)).trans
      (isIsotopic_iff.1 (toSphereIsotopy_trans f σ')))
  have h2 := (Canon.SphereIsotopy.isIsotopic_iff.2 h1).castEnds rfl
    (toSphereLink_associatedSphereLink M')
  rwa [Canon.SphereIsotopy.castEnds_trans rfl (toSphereLink_associatedSphereLink M),
    Canon.SphereIsotopy.castEnds_trans rfl rfl] at h2

end Isotopy

end Link

namespace LinkCobordism

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- In the slab the track of an isotopy of oriented links is the track of its isotopy in the
sphere. -/
theorem IsTrackOf.toSlab {S : LinkCobordism L L'} {f : Link.Isotopy L L'} (h : S.IsTrackOf f) :
    S.toSlab.IsTrackOf f.spaceTrackIsotopy := by
  intro τ hτ
  refine ⟨(f.toFun τ).toPeriodOne, Equiv.refl _, ⟨?_, fun i s => ?_⟩,
    fun i t => f.spaceTrackIsotopy_curve i τ t⟩
  · rw [Link.image_toPeriodOne]
    ext x
    exact ⟨fun hx => (h.2 τ x).1 hx.1, fun hx => ⟨(h.2 τ x).2 hx, hτ⟩⟩
  set y := 2 * π * s with hy
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)
  have h0 : ∀ t < 0, f.toFun t = L := fun t ht => by
    obtain ⟨ε, hε, he⟩ := f.start'
    exact he t (by linarith)
  obtain ⟨hV, hsm, hinj, hopen, -⟩ := isPositiveChart_traceMap f.toFun hΦ i y
  have hcar : S.carrier = {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier} :=
    Set.ext fun p => h.2 p.2 p.1
  have hφ : IsPositiveChart S.carrier S.coframe (Ioo (y - π) (y + π) ×ˢ univ)
      (fun q : ℝ × ℝ => (f.toFun q.2 i q.1, q.2)) :=
    ⟨hV, hsm, hinj, hcar ▸ hopen, fun q _ => wedge_coframe_traceMap_pos S hΦ h.2 h0 i q⟩
  have hq : (y, τ) ∈ Ioo (y - π) (y + π) ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, mem_univ _⟩
  have hp : (f.toFun τ i y, τ) ∈ S.surface :=
    ⟨(h.2 τ _).2 (mem_iUnion.2 ⟨i, y, rfl⟩), hτ⟩
  refine ⟨(fderiv ℝ (fun p : ℝ × ℝ => f.toFun p.1 i p.2) (τ, y) (1, 0), 1), one_pos, ?_⟩
  refine (S.isPositiveFrame_toSlab_iff hφ hq hp).2
    ⟨(0, 1), (2 * π, 0), (Link.fderiv_traceMap_snd f.toFun (hΦ i) (y, τ)).symm, ?_, ?_⟩
  · have hz : ((2 * π : ℝ), (0 : ℝ)) = (2 * π) • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [hz, map_smul, Link.fderiv_traceMap_fst f.toFun (hΦ i) (y, τ)]
    show (deriv (fun r => f.toFun τ i (2 * π * r)) s, (0 : ℝ)) = _
    rw [Link.deriv_curve_comp_const_mul]
    simp [hy]
  · show (0 : ℝ) * 0 - 1 * (2 * π) < 0
    linarith [pi_pos]

end LinkCobordism

end Knot

end
