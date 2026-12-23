/-
The ball with handles attached as a polyhedron.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedron
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.FurtherTheorems.TuraevShadow.Proofs.Attach
import Canon.FurtherTheorems.TuraevShadow.Proofs.ConeBall
import Canon.FurtherTheorems.TuraevShadow.Proofs.ExteriorPolyhedron

/-!
# The polyhedral trace of a surgery

A polyhedral 3-sphere that consists of a polyhedron `Q` and of attaching regions of handles of index
two is coned off, and the handles are added.  The result is a four-manifold, bounded by the union
of `Q` and the free regions of the handles.

## Main definitions

* `FurtherTheorems.ShadowExistence.ballPart`, `FurtherTheorems.ShadowExistence.handlePart`: the cone and
  the handles.

## Main results

* `FurtherTheorems.ShadowExistence.isLocallyCube_trace`
-/

open Set Metric PLBlob PLTopology Geometry.SimplicialComplex HandleCalculus Canon

noncomputable section

namespace FurtherTheorems.ShadowExistence

section Image

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : Set V} {k : ℕ}

/-- An affine embedding with an affine left inverse keeps germs. -/
theorem sameGerm_image {f : V →ᴬ[ℝ] W} {g : W →ᴬ[ℝ] V} (h : ∀ v, g (f v) = v) {x : V}
    (hx : x ∈ P) : SameGerm P x (f '' P) (f x) :=
  ⟨f, g, .of_affine hx rfl
    ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap f univ⟩
    ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap g univ⟩
    (.of_forall fun v hv => ⟨mem_image_of_mem f hv, h v⟩)
    (.of_forall fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      rw [h]
      exact ⟨hv, rfl⟩)⟩

/-- An affine embedding carries manifolds to manifolds. -/
theorem isLocallyCube_image {f : V →ᴬ[ℝ] W} {g : W →ᴬ[ℝ] V} (h : ∀ v, g (f v) = v)
    (hP : ∀ x ∈ P, IsLocallyCube k P x) : ∀ y ∈ f '' P, IsLocallyCube k (f '' P) y := by
  rintro _ ⟨x, hx, rfl⟩
  exact isLocallyCube_of_sameGerm (sameGerm_image h hx).symm (hP x hx)

/-- An affine embedding carries the boundary to the boundary. -/
theorem boundarySet_image [NeZero k] {f : V →ᴬ[ℝ] W} {g : W →ᴬ[ℝ] V} (h : ∀ v, g (f v) = v) :
    boundarySet k (f '' P) = f '' boundarySet k P := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := boundarySet_subset _ hy
    exact ⟨x, (mem_boundarySet_iff_of_sameGerm (sameGerm_image h hx)).2 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_boundarySet_iff_of_sameGerm (sameGerm_image h (boundarySet_subset _ hx))).1 hx

/-- A linear embedding carries manifolds to manifolds. -/
theorem isLocallyCube_image_linear {f : V →L[ℝ] W} {g : W →L[ℝ] V} (h : ∀ v, g (f v) = v)
    (hP : ∀ x ∈ P, IsLocallyCube k P x) : ∀ y ∈ f '' P, IsLocallyCube k (f '' P) y :=
  isLocallyCube_image (f := f.toContinuousAffineMap) (g := g.toContinuousAffineMap) h hP

/-- A linear embedding carries the boundary to the boundary. -/
theorem boundarySet_image_linear [NeZero k] {f : V →L[ℝ] W} {g : W →L[ℝ] V}
    (h : ∀ v, g (f v) = v) : boundarySet k (f '' P) = f '' boundarySet k P :=
  boundarySet_image (f := f.toContinuousAffineMap) (g := g.toContinuousAffineMap) h

/-- A linear embedding carries polyhedra to polyhedra. -/
theorem isCompactPolyhedron_image_linear [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : V →L[ℝ] W} {g : W →L[ℝ] V} (h : ∀ v, g (f v) = v) (hP : IsCompactPolyhedron P) :
    IsCompactPolyhedron (f '' P) :=
  FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image hP f.continuous.continuousOn
    (isPLOn_continuousAffineMap f.toContinuousAffineMap P).2
    (Function.LeftInverse.injective h).injOn

end Image

variable {N m : ℕ}

/-- The inclusion of the space of the exterior and the handles as the part of height `0`. -/
def levelMap (N : ℕ) : (Fin N → ℝ) × (Fin 5 → ℝ) →L[ℝ] ℝ × (Fin N → ℝ) × (Fin 5 → ℝ) :=
  .inr ℝ ℝ _

/-- The inclusion of the space of the handles. -/
def handleMap (N : ℕ) : (Fin 5 → ℝ) →L[ℝ] ℝ × (Fin N → ℝ) × (Fin 5 → ℝ) :=
  (levelMap N).comp (.inr ℝ (Fin N → ℝ) _)

/-- The projection is a left inverse of the inclusion at height `0`. -/
theorem snd_levelMap (q : (Fin N → ℝ) × (Fin 5 → ℝ)) :
    ContinuousLinearMap.snd ℝ ℝ _ (levelMap N q) = q := rfl

/-- The projection is a left inverse of the inclusion of the space of the handles. -/
theorem snd_handleMap (z : Fin 5 → ℝ) : ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) _).comp
    (ContinuousLinearMap.snd ℝ ℝ _)) (handleMap N z) = z := rfl

/-- The sphere made of the exterior `Q` and the attaching regions of the handles. -/
def spherePart (m : ℕ) (Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))) :
    Set (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)) :=
  levelMap N '' (Q ∪ Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2))

/-- The cone over the sphere made of the exterior `Q` and the attaching regions. -/
def ballPart (m : ℕ) (Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))) :
    Set (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)) :=
  coneOver (1, 0) (spherePart m Q)

/-- The handles. -/
def handlePart (N m : ℕ) : Set (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)) :=
  handleMap N '' prodSet (heights m) (Icc (-1) 1)

/-- The apex of the cone sees the sphere. -/
theorem isRadialBase_spherePart (Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))) :
    IsRadialBase ((1, 0) : ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)) (spherePart m Q) := by
  have h0 : ∀ b ∈ spherePart m Q, b.1 = 0 := by
    rintro _ ⟨q, -, rfl⟩
    rfl
  refine ⟨fun h => one_ne_zero (h0 _ h), fun b hb b' hb' t _ h => ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [Prod.fst_sub, h0 b hb, h0 b' hb', Prod.smul_fst, smul_eq_mul] at h1
  obtain rfl : t = 1 := by linarith
  simpa using h

/-- The part of the cone at height `0` is the sphere. -/
theorem mem_spherePart_of_mem_ballPart {Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))}
    {x : ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)} (hx : x ∈ ballPart m Q) (h0 : x.1 = 0) :
    x ∈ spherePart m Q := by
  obtain ⟨⟨b, t⟩, ⟨hb, -⟩, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := id hb
  have h1 : (1 : ℝ) + t * (0 - 1) = 0 := h0
  obtain rfl : t = 1 := by linarith
  simpa using hb

variable {Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))}

/-- The attaching regions of handles are manifolds. -/
theorem isLocallyCube_attaching {x : Fin 5 → ℝ}
    (hx : x ∈ prodSet (heights m) (attachingRegion 4 2)) :
    IsLocallyCube 3 (prodSet (heights m) (attachingRegion 4 2)) x :=
  isLocallyCube_prodSet_finite (finite_heights m) hx (isLocallyCube_attachingRegion hx.2)

/-- The sphere made of the exterior and the attaching regions is a polyhedron. -/
theorem isCompactPolyhedron_spherePart (hQp : IsCompactPolyhedron Q) :
    IsCompactPolyhedron (spherePart m Q) :=
  isCompactPolyhedron_image_linear snd_levelMap
    (FurtherTheory.SmoothTriangulation.isCompactPolyhedron_union hQp
      (isCompactPolyhedron_image_linear (f := .inr ℝ (Fin N → ℝ) (Fin 5 → ℝ)) (g := .snd ℝ _ _)
        (fun _ => rfl) (isCompactPolyhedron_of_isLocallyCube (isCompact_attaching m)
          fun _ => isLocallyCube_attaching)))

/-- The cone meets the handles in their attaching regions. -/
theorem ballPart_inter_handlePart
    (hQ : ∀ z, (0, z) ∈ Q → z ∈ prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion)) :
    ballPart m Q ∩ handlePart N m = handleMap N '' prodSet (heights m) (attachingRegion 4 2) := by
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    obtain ⟨q, hq, hqz⟩ := mem_spherePart_of_mem_ballPart hx rfl
    obtain rfl : q = (0, z) := congrArg Prod.snd hqz
    rcases hq with hq | ⟨z', hz', h⟩
    · have := hQ z hq
      exact ⟨z, ⟨this.1, this.2.1⟩, rfl⟩
    · obtain rfl : z' = z := congrArg Prod.snd h
      exact ⟨z', hz', rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, z, ⟨hz.1, hz.2.1⟩, rfl⟩
    exact subset_coneOver _ _ ⟨(0, z), .inr ⟨z, hz, rfl⟩, rfl⟩

/-- **The polyhedral trace.**  The ball with the handles is a four-manifold bounded by the exterior
and the free regions of the handles. -/
theorem isLocallyCube_trace (hQp : IsCompactPolyhedron Q)
    (hQm : TopManifold.IsTopologicalManifold 3 Q)
    (hQb : boundarySet 3 Q = Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion))
    (hQ : ∀ z, (0, z) ∈ Q → z ∈ prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion))
    (e : ↥(Q ∪ Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∀ x ∈ ballPart m Q ∪ handlePart N m, IsLocallyCube 4 (ballPart m Q ∪ handlePart N m) x) ∧
      boundarySet 4 (ballPart m Q ∪ handlePart N m) =
        levelMap N '' (Q ∪ Prod.mk 0 '' prodSet (heights m) freeRegion) := by
  have hD := finite_heights m
  have hQc : IsCompact Q := GluingSpines.isCompact_of_isCompactPolyhedron hQp
  -- the regions at the heights of the handles
  have hfree : ∀ x ∈ prodSet (heights m) freeRegion,
      IsLocallyCube 3 (prodSet (heights m) freeRegion) x := fun x hx =>
    isLocallyCube_prodSet_finite hD hx (isLocallyCube_freeRegion hx.2)
  -- the ball
  have hSp : IsCompactPolyhedron (spherePart m Q) := isCompactPolyhedron_spherePart hQp
  have hemb : Topology.IsEmbedding (levelMap N) :=
    Function.LeftInverse.isEmbedding (f := ContinuousLinearMap.snd ℝ ℝ _) snd_levelMap
      (by fun_prop) (by fun_prop)
  obtain ⟨hBp, hB, hBb⟩ := isLocallyCube_coneOver hSp
    ((hemb.homeomorphImage _).symm.trans e) (isRadialBase_spherePart Q)
  have hinter := ballPart_inter_handlePart hQ
  have hmk : ∀ P : Set (Fin 5 → ℝ), levelMap N '' (Prod.mk 0 '' P) = handleMap N '' P := fun P =>
    image_image _ _ _
  have hcl : ∀ P : Set (Fin 5 → ℝ), IsCompact P → IsClosed (handleMap N '' P) := fun P hP =>
    (hP.image (handleMap N).continuous).isClosed
  have hQl : ∀ x ∈ Q, IsLocallyCube 3 Q x := by
    classical
    obtain ⟨K, hK, rfl⟩ := hQp
    exact (isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK).1
      (ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_topological hK
        hQm.toOther)
  have hcube : IsCompact (prodSet (heights m) (Icc (-1 : Fin 4 → ℝ) 1)) :=
    isCompact_prodSet hD.isCompact isCompact_Icc
  have hfreec : IsCompact (prodSet (heights m) freeRegion) := isCompact_prodSet hD.isCompact
    (isCompact_Icc.of_isClosed_subset isClosed_freeRegion fun _ h => h.1)
  have hprod : ∀ P P' : Set (Fin 4 → ℝ), prodSet (heights m) (P ∪ P') =
      prodSet (heights m) P ∪ prodSet (heights m) P' := fun P P' => by
    ext z
    exact and_or_left
  have h := isLocallyCube_attach (k := 2) (A := ballPart m Q) (B := handlePart N m)
    (Q := levelMap N '' Q) (R := handleMap N '' prodSet (heights m) freeRegion)
    (Y := handleMap N '' prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion))
    (GluingSpines.isCompact_of_isCompactPolyhedron hBp).isClosed (hcl _ hcube)
    (hQc.image (levelMap N).continuous).isClosed (hcl _ hfreec) hB
    (isLocallyCube_image_linear snd_handleMap fun x hx =>
      isLocallyCube_prodSet_finite hD hx (isLocallyCube_Icc _))
    (hinter ▸ isLocallyCube_image_linear snd_handleMap fun _ => isLocallyCube_attaching)
    (isLocallyCube_image_linear snd_levelMap hQl) (isLocallyCube_image_linear snd_handleMap hfree)
    (by
      rw [hinter]
      refine hBb.trans ?_
      rw [spherePart, image_union, hmk, union_comm])
    (by
      rw [hinter, handlePart, boundarySet_image_linear snd_handleMap, boundarySet_prodSet_finite hD,
        boundarySet_cube, hprod, image_union])
    (by
      rw [hinter, boundarySet_image_linear snd_handleMap, boundarySet_prodSet_finite hD,
        boundarySet_attachingRegion])
    (by rw [boundarySet_image_linear snd_levelMap, hQb, hmk])
    (by
      rw [boundarySet_image_linear snd_handleMap, boundarySet_prodSet_finite hD,
        boundarySet_freeRegion])
    ?_ ?_
  · rw [image_union, hmk]
    exact h
  · rw [hinter]
    ext x
    constructor
    · rintro ⟨⟨z, -, rfl⟩, q, hq, h⟩
      obtain rfl : q = (0, z) := congrArg Prod.snd h
      exact ⟨z, hQ z hq, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hzQ : (0, z) ∈ boundarySet 3 Q := hQb ▸ ⟨z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz.1, hz.2.1⟩, rfl⟩, _, boundarySet_subset _ hzQ, rfl⟩
  · rw [hinter, ← image_inter (Function.LeftInverse.injective (g := fun x => x.2.2) fun _ => rfl)]
    congr 1
    ext z
    exact and_and_left.symm

end FurtherTheorems.ShadowExistence
