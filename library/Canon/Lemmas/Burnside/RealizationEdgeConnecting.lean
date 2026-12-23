/-
The connecting homomorphisms of the edges of the cube in the realisation of a spatial refinement.
-/
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.BoxMap.WedgeWellPointed
import Canon.Lemmas.Burnside.CubeConstantCohomology
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.CubeRestrictBottom
import Canon.Lemmas.Burnside.CubeRestrictTop
import Canon.Lemmas.Burnside.RealizationEdgeCohomology

/-!
# The connecting homomorphisms of the edges in the realisation of a spatial refinement

Let `R` be a spatial refinement, by wedges of spheres of dimension `k`, of a diagram `F` on the
cube category `2^n` in the Burnside category.  The cohomology in the degree `k + m` of the part
of the realisation of `R` over a vertex `v` with `m` coordinates `1`, with coefficients in a
finite module `M` over a commutative ring, is identified with the module of functions on the
set `F(v)` with values in `M`, in such a way that the connecting
homomorphism of every edge of the cube becomes the pull-back of functions along the
correspondence of the edge, multiplied by a sign of the edge that can be prescribed.

The identification is made in three steps.  The maps of the morphisms to `v` compare the part
over `v` with the same part of the identity diagram of the wedge of spheres at `v`.  For the
identity diagram of a pointed space the connecting homomorphisms of the edges are isomorphisms
that anticommute around the faces of the cube, so the cohomology of the part over `v` is
identified with the cohomology of the space itself, `m` degrees lower, with the connecting
homomorphisms of the edges becoming the prescribed signs; this identification is natural in the
space.  The cohomology of the wedge of spheres is the group of functions on `F(v)`.

## Main results

* `Burnside.CubePlus.exists_constVertexEquiv`: the identification for the identity diagram of
  a pointed space.
* `Burnside.CubePlus.restrictCohomologyOfStrictMap_constVertexEquiv`: it is natural in the
  space.
* `Burnside.SpatialRefinement.exists_vertexEquiv`: the identification for a spatial refinement.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology Function

namespace Burnside

namespace CubePlus

open Cube

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ}
  {Y : Type w} [TopologicalSpace Y] (y₀ : Y)

/-- **The cohomology of the parts over the vertices of the identity diagram of a pointed
space.**  Let the identity diagram of the pointed space `(Y, y₀)` on the cube have cofibre
sequences, and let `sg` be signs of the edges of the cube that square to one and anticommute
around the faces.  There are isomorphisms from the cohomology of `Y` relative to `y₀` in the
degree `k` to the cohomology in the degree `k + m` of the part of the realisation over every
vertex with `m` coordinates `1`, such that the connecting homomorphism of every edge carries
the isomorphism of its lower end to the sign of the edge times the isomorphism of its upper
end, and such that the isomorphism of the vertex `(0, …, 0)` is inverse to the pull-back along
the inclusion of `Y` in the part over this vertex. -/
theorem exists_constVertexEquiv (hK : HasCofibreSequences (constDiagram n Y y₀)) (k : ℕ)
    (sg : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (update s c true) c' = -(sg s c' * sg (update s c' true) c)) :
    ∃ θ : ∀ (m : ℕ) (s : Fin n → Bool), CubeSigns.weight s = m →
        (relativeCohomology R Y M {y₀} k ≃ₗ[R] constCohomology (n := n) R M y₀ k m s),
      (∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : CubeSigns.weight s = m)
        (ht : CubeSigns.weight t = m + 1), s c = false → t = update s c true →
        ∀ y, constConnecting R M y₀ hK k m s t (θ m s hs y) = sg s c • θ (m + 1) t ht y) ∧
      ∀ (e : Y ≃ₜ (restrictHocolim (constDiagram n Y y₀) {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))).right)
        (he : e y₀ = (restrictHocolim (constDiagram n Y y₀) {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))).pt),
        (∀ a, e a = Hocolim.mk
          (extend ((constDiagram n Y y₀).restrict {(Cube.mk fun _ => false : Cube n)}
            (isConvex_singleton (Cube.mk fun _ => false))))
          (Quiver.Path.nil :
            Quiver.Path (vertex (Cube.mk fun _ => false)) (vertex (Cube.mk fun _ => false)))
          (fun j => j.elim0) ⟨a, Or.inl rfl⟩) →
        ∀ (h : CubeSigns.weight (fun _ : Fin n => false) = 0) (y : relativeCohomology R Y M {y₀} k),
          relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he
            (θ 0 (fun _ => false) h y) = y := by
  obtain ⟨e, he, hmk⟩ := exists_homeomorph_restrictHocolim_zero (constDiagram n Y y₀)
    (isConvex_singleton (Cube.mk fun _ => false))
  obtain ⟨ψ, hψ0, hψ⟩ := CubeSigns.exists_normalForm
    (H := fun m s => constCohomology (n := n) R M y₀ k m s) (constConnecting R M y₀ hK k) sg
    (fun m s c hs hc => bijective_constConnecting R M y₀ hK k m s c hs hc)
    (fun m s c c' hs hcc hc hc' => constConnecting_comp R M y₀ hK k m s c c' hs hcc hc hc')
    h1 hanti
  let ζ : relativeCohomology R Y M {y₀} k ≃ₗ[R]
      constCohomology (n := n) R M y₀ k 0 (fun _ => false) :=
    (LinearEquiv.ofBijective (relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he)
      (relativeCohomology.bijective_pointedMap_of_homeomorph R M k e he)).symm
  refine ⟨fun m s hs => ζ.trans (ψ m s hs), fun m s t c hs ht hc hst y => ?_,
    fun e' he' hmk' h y => ?_⟩
  · exact hψ m s t c hs ht hc hst (ζ y)
  · have hee : relativeCohomology.pointedMap R M k ⟨e', e'.continuous⟩ he' =
        relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he :=
      relativeCohomology.pointedMap_congr R M k _ _ fun a => (hmk' a).trans (hmk a).symm
    rw [hee]
    change relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he (ψ 0 _ h (ζ y)) = y
    rw [hψ0]
    exact (LinearEquiv.ofBijective (relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he)
      (relativeCohomology.bijective_pointedMap_of_homeomorph R M k e he)).apply_symm_apply y

variable {y₀} {Y' : Type w} [TopologicalSpace Y'] {y₀' : Y'}

/-- **The identifications for the identity diagrams are natural in the space.**  Let `θ` and
`θ'` be identifications, as in `Burnside.CubePlus.exists_constVertexEquiv` and for the same
signs, of the cohomology of the pointed spaces `(Y, y₀)` and `(Y', y₀')` with the cohomology of
the parts over the vertices of the realisations of their identity diagrams.  For a pointed map
`g : Y → Y'`, the homomorphism of the cohomology of the parts over a vertex induced by `g` is,
under these identifications, the pull-back along `g`. -/
theorem restrictCohomologyOfStrictMap_constVertexEquiv
    (hK : HasCofibreSequences (constDiagram n Y y₀))
    (hK' : HasCofibreSequences (constDiagram n Y' y₀')) (k : ℕ)
    (sg : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (θ : ∀ (m : ℕ) (s : Fin n → Bool), CubeSigns.weight s = m →
      (relativeCohomology R Y M {y₀} k ≃ₗ[R] constCohomology (n := n) R M y₀ k m s))
    (θ' : ∀ (m : ℕ) (s : Fin n → Bool), CubeSigns.weight s = m →
      (relativeCohomology R Y' M {y₀'} k ≃ₗ[R] constCohomology (n := n) R M y₀' k m s))
    (hθ : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : CubeSigns.weight s = m)
      (ht : CubeSigns.weight t = m + 1), s c = false → t = update s c true →
      ∀ y, constConnecting R M y₀ hK k m s t (θ m s hs y) = sg s c • θ (m + 1) t ht y)
    (hθ' : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : CubeSigns.weight s = m)
      (ht : CubeSigns.weight t = m + 1), s c = false → t = update s c true →
      ∀ y, constConnecting R M y₀' hK' k m s t (θ' m s hs y) = sg s c • θ' (m + 1) t ht y)
    (hθ0 : ∀ (e : Y ≃ₜ (restrictHocolim (constDiagram n Y y₀) {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).right)
      (he : e y₀ = (restrictHocolim (constDiagram n Y y₀) {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).pt),
      (∀ a, e a = Hocolim.mk
        (extend ((constDiagram n Y y₀).restrict {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))))
        (Quiver.Path.nil :
          Quiver.Path (vertex (Cube.mk fun _ => false)) (vertex (Cube.mk fun _ => false)))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩) →
      ∀ (h : CubeSigns.weight (fun _ : Fin n => false) = 0) (y : relativeCohomology R Y M {y₀} k),
        relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he (θ 0 (fun _ => false) h y) = y)
    (hθ0' : ∀ (e : Y' ≃ₜ (restrictHocolim (constDiagram n Y' y₀')
        {(Cube.mk fun _ => false : Cube n)} (isConvex_singleton (Cube.mk fun _ => false))).right)
      (he : e y₀' = (restrictHocolim (constDiagram n Y' y₀') {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).pt),
      (∀ a, e a = Hocolim.mk
        (extend ((constDiagram n Y' y₀').restrict {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))))
        (Quiver.Path.nil :
          Quiver.Path (vertex (Cube.mk fun _ => false)) (vertex (Cube.mk fun _ => false)))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩) →
      ∀ (h : CubeSigns.weight (fun _ : Fin n => false) = 0)
        (y : relativeCohomology R Y' M {y₀'} k),
        relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he (θ' 0 (fun _ => false) h y) = y)
    (g : C(Y, Y')) (hg : g y₀ = y₀') (m : ℕ) (s : Fin n → Bool) (hs : CubeSigns.weight s = m)
    (y : relativeCohomology R Y' M {y₀'} k) :
    restrictCohomologyOfStrictMap R M ((constDiagramMap n g hg).on {(⟨s⟩ : Cube n)})
        (isConvex_singleton ⟨s⟩) (k + m) (θ' m s hs y) =
      θ m s hs (relativeCohomology.pointedMap R M k g hg y) := by
  have h0 : CubeSigns.weight (fun _ : Fin n => false) = 0 := by
    simp [CubeSigns.weight]
  -- the homomorphisms induced by `g` commute with the connecting homomorphisms of the edges
  have hf : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n), CubeSigns.weight s = m → s c = false →
      t = update s c true → ∀ x : constCohomology (n := n) R M y₀' k m s,
      restrictCohomologyOfStrictMap R M ((constDiagramMap n g hg).on {(⟨t⟩ : Cube n)})
          (isConvex_singleton ⟨t⟩) (k + (m + 1)) (constConnecting R M y₀' hK' k m s t x) =
        constConnecting R M y₀ hK k m s t
          (restrictCohomologyOfStrictMap R M ((constDiagramMap n g hg).on {(⟨s⟩ : Cube n)})
            (isConvex_singleton ⟨s⟩) (k + m) x) := by
    intro m s t c hs hc ht x
    have ht' : CubeSigns.weight t = m + 1 := by
      rw [ht, CubeSigns.weight_update_true hc, hs]
    have htr := isCofibreTriple_pair (n := n) (v := ⟨s⟩) (w := ⟨t⟩) hs ht'
    have key := restrictConnecting_restrictCohomologyOfStrictMap R M hK hK' htr
      ((constDiagramMap n g hg).on {(⟨s⟩ : Cube n), ⟨t⟩}) (k + m) x
    rw [constConnecting, constConnecting, vertexConnecting_of_isCofibreTriple R M hK' htr,
      vertexConnecting_of_isCofibreTriple R M hK htr]
    exact key.symm
  -- the vertex `(0, …, 0)`
  obtain ⟨e, he, hmk⟩ := exists_homeomorph_restrictHocolim_zero (constDiagram n Y y₀)
    (isConvex_singleton (Cube.mk fun _ => false))
  obtain ⟨e', he', hmk'⟩ := exists_homeomorph_restrictHocolim_zero (constDiagram n Y' y₀')
    (isConvex_singleton (Cube.mk fun _ => false))
  have hzero : ∀ y : relativeCohomology R Y' M {y₀'} k,
      restrictCohomologyOfStrictMap R M
          ((constDiagramMap n g hg).on {(Cube.mk fun _ => false : Cube n)})
          (isConvex_singleton (Cube.mk fun _ => false)) (k + 0) (θ' 0 (fun _ => false) h0 y) =
        θ 0 (fun _ => false) h0 (relativeCohomology.pointedMap R M k g hg y) := by
    intro y
    refine (relativeCohomology.bijective_pointedMap_of_homeomorph R M k e he).1 ?_
    rw [hθ0 e he hmk h0]
    have hcomm := relativeCohomology.pointedMap_pointedMap_comm R M k
      (restrictHocolimOfStrictMap ((constDiagramMap n g hg).on {(Cube.mk fun _ => false : Cube n)})
        (isConvex_singleton (Cube.mk fun _ => false))) ⟨e, e.continuous⟩ ⟨e', e'.continuous⟩ g he
      (restrictHocolimOfStrictMap_pt _ _) hg he'
      (fun a => restrictHocolimOfStrictMap_zero
        ((constDiagramMap n g hg).on {(Cube.mk fun _ => false : Cube n)})
        (isConvex_singleton (Cube.mk fun _ => false))
        hmk hmk' a) (θ' 0 (fun _ => false) h0 y)
    rw [hθ0' e' he' hmk' h0] at hcomm
    exact hcomm
  -- the normal forms, with the cohomology of the part over `(0, …, 0)` as the source
  have key := CubeSigns.map_normalForm
    (H := fun m s => constCohomology (n := n) R M y₀' k m s)
    (H' := fun m s => constCohomology (n := n) R M y₀ k m s)
    (κ := constConnecting R M y₀' hK' k) (sg := sg) (constConnecting R M y₀ hK k) h1
    (fun m s hs => (θ' 0 (fun _ => false) h0).symm.trans (θ' m s hs))
    (fun m s hs => (θ 0 (fun _ => false) h0).symm.trans (θ m s hs))
    (fun h x => (θ' 0 (fun _ => false) h0).apply_symm_apply x)
    (fun h x => (θ 0 (fun _ => false) h0).apply_symm_apply x)
    (fun m s t c hs ht hc hst x => hθ' m s t c hs ht hc hst _)
    (fun m s t c hs ht hc hst x => hθ m s t c hs ht hc hst _)
    (fun m s => restrictCohomologyOfStrictMap R M
      ((constDiagramMap n g hg).on {(⟨s⟩ : Cube n)}) (isConvex_singleton ⟨s⟩) (k + m))
    (fun m s t c hs hc ht x => hf m s t c hs hc ht x) m s hs (θ' 0 (fun _ => false) h0 y)
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at key
  rw [key, hzero y, LinearEquiv.symm_apply_apply]

/-- **The identifications on a vertex of a diagram, restricted along a map into the space at
the vertex.**  Let `G` be a diagram, `v` a vertex with `m` coordinates `1` and `φ` a strict map
on `{v}` from the identity diagram of `(Y', y₀')` to `G` that is `g` at `v`.  For identifications
`θ` and `θ'` as in `Burnside.CubePlus.exists_constVertexEquiv` for the space of `G` at `v` and
for `Y'`, the homomorphism of `φ` carries the class of the part of `G` over `v` that comes from
`y` to the class of the pull-back of `y` along `g`. -/
theorem restrictCohomologyOfStrictMap_coneStrictMapOn_constVertexEquiv
    {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
    (G : HomotopyCoherentDiagram X base) (k : ℕ) (sg : (Fin n → Bool) → Fin n → ℤ)
    (h1 : ∀ s c, sg s c * sg s c = 1) (v : Cube n) {m : ℕ} (hv : v.weight = m)
    (hK : HasCofibreSequences (constDiagram n (X v) (base v)))
    (hK' : HasCofibreSequences (constDiagram n Y' y₀'))
    (θ' : ∀ (m : ℕ) (s : Fin n → Bool), CubeSigns.weight s = m →
      (relativeCohomology R Y' M {y₀'} k ≃ₗ[R] constCohomology (n := n) R M y₀' k m s))
    (θ : ∀ (m : ℕ) (s : Fin n → Bool), CubeSigns.weight s = m →
      (relativeCohomology R (X v) M {base v} k ≃ₗ[R]
        constCohomology (n := n) R M (base v) k m s))
    (hθ' : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : CubeSigns.weight s = m)
      (ht : CubeSigns.weight t = m + 1), s c = false → t = update s c true →
      ∀ y, constConnecting R M y₀' hK' k m s t (θ' m s hs y) = sg s c • θ' (m + 1) t ht y)
    (hθ : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : CubeSigns.weight s = m)
      (ht : CubeSigns.weight t = m + 1), s c = false → t = update s c true →
      ∀ y, constConnecting R M (base v) hK k m s t (θ m s hs y) = sg s c • θ (m + 1) t ht y)
    (hθ0' : ∀ (e : Y' ≃ₜ (restrictHocolim (constDiagram n Y' y₀')
        {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).right)
      (he : e y₀' = (restrictHocolim (constDiagram n Y' y₀') {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).pt),
      (∀ a, e a = Hocolim.mk
        (extend ((constDiagram n Y' y₀').restrict {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))))
        (Quiver.Path.nil :
          Quiver.Path (vertex (Cube.mk fun _ => false)) (vertex (Cube.mk fun _ => false)))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩) →
      ∀ (h : CubeSigns.weight (fun _ : Fin n => false) = 0)
        (y : relativeCohomology R Y' M {y₀'} k),
        relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he (θ' 0 (fun _ => false) h y) = y)
    (hθ0 : ∀ (e : X v ≃ₜ (restrictHocolim (constDiagram n (X v) (base v))
        {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).right)
      (he : e (base v) = (restrictHocolim (constDiagram n (X v) (base v))
        {(Cube.mk fun _ => false : Cube n)}
        (isConvex_singleton (Cube.mk fun _ => false))).pt),
      (∀ a, e a = Hocolim.mk
        (extend ((constDiagram n (X v) (base v)).restrict {(Cube.mk fun _ => false : Cube n)}
          (isConvex_singleton (Cube.mk fun _ => false))))
        (Quiver.Path.nil :
          Quiver.Path (vertex (Cube.mk fun _ => false)) (vertex (Cube.mk fun _ => false)))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩) →
      ∀ (h : CubeSigns.weight (fun _ : Fin n => false) = 0)
        (y : relativeCohomology R (X v) M {base v} k),
        relativeCohomology.pointedMap R M k ⟨e, e.continuous⟩ he (θ 0 (fun _ => false) h y) = y)
    (φ : StrictMapOn ({v} : Set (Cube n)) (constDiagram n Y' y₀') G)
    (g : C(Y', X v)) (hg : g y₀' = base v) (hφ : ∀ a, φ.toFun v a = g a)
    (y : relativeCohomology R (X v) M {base v} k) :
    restrictCohomologyOfStrictMap R M φ (isConvex_singleton v) (k + m)
        (restrictCohomologyOfStrictMap R M
          (coneStrictMapOn G v {v} (isConvex_singleton v) fun _ _ _ hy _ _ => hy)
          (isConvex_singleton v) (k + m) (θ m v.vertex hv y)) =
      θ' m v.vertex hv (relativeCohomology.pointedMap R M k g hg y) :=
  (restrictCohomologyOfStrictMap_comp R M
    (coneStrictMapOn G v {v} (isConvex_singleton v) fun _ _ _ hy _ _ => hy)
    φ ((constDiagramMap n g hg).on {v}) (isConvex_singleton v)
    (fun c hc a => by
      obtain rfl : c = v := hc
      exact ((congrArg (coneFun G c c) (hφ a)).trans (coneFun_self G c _)).symm)
    (k + m) (θ m v.vertex hv y)).symm.trans
    (restrictCohomologyOfStrictMap_constVertexEquiv R M hK' hK k sg h1 θ' θ hθ' hθ hθ0' hθ0
      g hg m v.vertex hv y)

end CubePlus

namespace SpatialRefinement

variable (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] [Module.Finite S M]
  {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}}

-- two comparisons with identity diagrams are unfolded in one proof
set_option maxHeartbeats 400000 in
/-- **The cohomology of the parts over the vertices of the realisation of a spatial refinement,
and the connecting homomorphisms of the edges.**  Let `R` be a spatial refinement by wedges of
spheres of dimension `k` of a diagram `F` on the cube in the Burnside category, and let `sg` be
signs of the edges of the cube that square to one and anticommute around the faces.  There are
isomorphisms, one for every vertex `v` with `m` coordinates `1`, of the cohomology with
coefficients in a finite module `M` in the degree `k + m` of the part of the realisation over
`v` with the functions on the set `F(v)` with values in `M`, under which the connecting
homomorphism of every edge, from the vertex `w` with a coordinate `c` changed from `1` to `0` to
the vertex `w`, is the sign of the edge times the pull-back of functions along the correspondence
of the edge, and under which a class is zero at `x ∈ F(v)` exactly when it pulls back to zero
along every strict map on `{v}` from the identity diagram of a sphere that is the inclusion of
the sphere of `x` at `v`. -/
theorem exists_vertexEquiv_sphere (R : SpatialRefinement F k)
    (sg : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (update s c true) c' = -(sg s c' * sg (update s c' true) c)) :
    ∃ τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
        (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) (k + m) ≃ₗ[S]
          ((F.obj ⟨v⟩).carrier → M)),
      (∀ (m : ℕ) (v : Cube n) (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier)
        (φ : StrictMapOn ({v} : Set (Cube n))
          (Cube.constDiagram n (BoxMap.Wedge PUnit.{w + 1} k) BoxMap.Wedge.base) R.diagram),
        (∀ a, φ.toFun v a = BoxMap.Wedge.incl k x a) → ∀ z,
          τ m v hv z x = 0 ↔ CubePlus.restrictCohomologyOfStrictMap S M φ
            (Cube.isConvex_singleton v) (k + m) z = 0) ∧
      ∀ (m : ℕ) (w : Cube n) (hw : w.weight = m + 1) (c : Fin n) (hc : w.vertex c = true)
        (z : CubePlus.restrictCohomology S M R.diagram
          {(⟨update w.vertex c false⟩ : Cube n)} (Cube.isConvex_singleton _) (k + m)),
        τ (m + 1) w hw (CubePlus.vertexConnecting S M R.hasCofibreSequences_diagram
            ⟨update w.vertex c false⟩ w (k + m) z) =
          sg (update w.vertex c false) c •
            (F.map (CubeCochain.edge w c)).pullback S M
              (τ m ⟨update w.vertex c false⟩ (CubeCochain.weight_update_false hw hc) z) := by
  have := compactSpace_wedge F k
  have hK : ∀ v : Cube n, CubePlus.HasCofibreSequences
      (Cube.constDiagram n (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) BoxMap.Wedge.base) := fun v =>
    CubePlus.hasCofibreSequences _ fun _ => BoxMap.Wedge.cofibred_singleton_base
  obtain ⟨E, hE0, hE⟩ := R.exists_linearEquiv_cohomology_wedge_coneFun_sphere S M
  choose θ hθ hθ0 using fun v : Cube n => CubePlus.exists_constVertexEquiv S M
    (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨v⟩).carrier k) (hK v) k sg h1 hanti
  -- the comparison with the identity diagram of the wedge at a vertex
  have hL := fun (v : Cube n) (q : ℕ) =>
    CubePlus.bijective_restrictCohomologyOfStrictMap_coneStrictMapOn S M R.diagram v q
  obtain ⟨τ, hτ⟩ : ∃ τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
      (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) (k + m) ≃ₗ[S]
        ((F.obj ⟨v⟩).carrier → M)),
      ∀ m v hv x, τ m v hv x = E v ((θ v m v.vertex hv).symm
        ((LinearEquiv.ofBijective _ (hL v (k + m))).symm x)) :=
    ⟨fun m v hv => (LinearEquiv.ofBijective _ (hL v (k + m))).symm.trans
      ((θ v m v.vertex hv).symm.trans (E v)), fun _ _ _ _ => rfl⟩
  -- the formula for an edge from the vertex `s` to the vertex `t`
  have key : ∀ (m : ℕ) (s t : Fin n → Bool) (c : Fin n) (hs : (Cube.mk s).weight = m)
      (ht : (Cube.mk t).weight = m + 1), s c = false → t = update s c true →
      ∀ (f : (⟨Cube.mk t⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨Cube.mk s⟩)
        (z : CubePlus.restrictCohomology S M R.diagram {Cube.mk s}
          (Cube.isConvex_singleton (Cube.mk s)) (k + m)),
        τ (m + 1) (Cube.mk t) ht (CubePlus.vertexConnecting S M R.hasCofibreSequences_diagram
            (Cube.mk s) (Cube.mk t) (k + m) z) =
          sg s c • (F.map f).pullback S M (τ m (Cube.mk s) hs z) := by
    intro m s t c hs ht hsc hst f z
    have htr := Cube.isCofibreTriple_pair hs ht
    have hS' : ∀ x ∈ ({Cube.mk s, Cube.mk t} : Set (Cube n)),
        ∀ y ∈ ({Cube.mk s, Cube.mk t} : Set (Cube n)), Nonempty (x ⟶ y) → x ≠ y →
        y = Cube.mk s := by
      rintro x hx y hy ⟨g⟩ hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · have := Cube.weight_le_of_hom g
        omega
      · rfl
      · exact absurd rfl hxy
    -- the class `z` in the coordinates of the lower vertex
    obtain ⟨y, hy⟩ : ∃ y, θ (Cube.mk s) m s hs y =
        (LinearEquiv.ofBijective _ (hL (Cube.mk s) (k + m))).symm z :=
      ⟨(θ (Cube.mk s) m s hs).symm _, LinearEquiv.apply_symm_apply _ _⟩
    have hz : z = CubePlus.restrictCohomologyOfStrictMap S M
        (Cube.coneStrictMapOn R.diagram (Cube.mk s) {Cube.mk s}
          (Cube.isConvex_singleton (Cube.mk s)) fun _ _ _ hy _ _ => hy)
        (Cube.isConvex_singleton (Cube.mk s)) (k + m) (θ (Cube.mk s) m s hs y) := by
      rw [hy]
      exact ((LinearEquiv.ofBijective _ (hL (Cube.mk s) (k + m))).apply_symm_apply z).symm
    have hτs : τ m (Cube.mk s) hs z = E (Cube.mk s) y := by
      rw [hτ, ← hy, LinearEquiv.symm_apply_apply]
    -- the maps of the morphisms to `s`, on the two ends of the edge
    obtain ⟨φ, hφ⟩ : ∃ φ : StrictMapOn ({Cube.mk s, Cube.mk t} : Set (Cube n)) R.diagram
        (Cube.constDiagram n (BoxMap.Wedge (F.obj ⟨Cube.mk s⟩).carrier k) BoxMap.Wedge.base),
        φ = Cube.coneStrictMapOn R.diagram (Cube.mk s) {Cube.mk s, Cube.mk t} htr.isConvex hS' :=
      ⟨_, rfl⟩
    have h2 := CubePlus.restrictConnecting_restrictCohomologyOfStrictMap S M
      R.hasCofibreSequences_diagram (hK (Cube.mk s)) htr φ (k + m) (θ (Cube.mk s) m s hs y)
    have h2l : CubePlus.restrictCohomologyOfStrictMap S M (φ.mono htr.subset_left)
        htr.isConvex_left (k + m) (θ (Cube.mk s) m s hs y) = z := by
      rw [hz, hφ]
      rfl
    rw [h2l] at h2
    have h3 : CubePlus.restrictConnecting S M (hK (Cube.mk s)) htr (k + m)
        (θ (Cube.mk s) m s hs y) = sg s c • θ (Cube.mk s) (m + 1) t ht y :=
      (congrArg (fun κ => κ (θ (Cube.mk s) m s hs y))
        (CubePlus.vertexConnecting_of_isCofibreTriple S M (hK (Cube.mk s)) htr (k + m))).symm.trans
        (hθ (Cube.mk s) m s t c hs ht hsc hst y)
    rw [h3] at h2
    -- on the upper vertex they are the map of the edge after the maps of the morphisms to `t`
    have h4 := CubePlus.restrictCohomologyOfStrictMap_comp S M
      ((Cube.constDiagramMap n (Cube.coneFun R.diagram (Cube.mk s) (Cube.mk t))
        (Cube.coneFun_base R.diagram (Cube.mk s) (Cube.mk t))).on {Cube.mk t})
      (Cube.coneStrictMapOn R.diagram (Cube.mk t) {Cube.mk t}
        (Cube.isConvex_singleton (Cube.mk t)) fun _ _ _ hy _ _ => hy)
      (φ.mono htr.subset_right) (Cube.isConvex_singleton (Cube.mk t))
      (fun v hv a => by
        obtain rfl : v = Cube.mk t := hv
        rw [hφ]
        exact (congrArg (Cube.coneFun R.diagram (Cube.mk s) (Cube.mk t))
          (Cube.coneFun_self R.diagram (Cube.mk t) a)).symm)
      (k + m + 1) (sg s c • θ (Cube.mk s) (m + 1) t ht y)
    have h5 := CubePlus.restrictCohomologyOfStrictMap_constVertexEquiv S M (hK (Cube.mk t))
      (hK (Cube.mk s)) k sg h1 (θ (Cube.mk t)) (θ (Cube.mk s)) (hθ (Cube.mk t))
      (hθ (Cube.mk s)) (hθ0 (Cube.mk t)) (hθ0 (Cube.mk s))
      (Cube.coneFun R.diagram (Cube.mk s) (Cube.mk t))
      (Cube.coneFun_base R.diagram (Cube.mk s) (Cube.mk t)) (m + 1) t ht y
    rw [hτs, ← hE f y, hτ]
    refine (congrArg (E (Cube.mk t)) ?_).trans (map_zsmul _ _ _)
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, map_zsmul, ← h5, ← map_zsmul,
      CubePlus.vertexConnecting_of_isCofibreTriple S M R.hasCofibreSequences_diagram htr, h2]
    exact h4
  refine ⟨τ, fun m v hv x φ hφ z => ?_, fun m w hw c hc z => ?_⟩
  · obtain ⟨θp, hθp, hθp0⟩ := CubePlus.exists_constVertexEquiv S M
      (BoxMap.Wedge.base : BoxMap.Wedge PUnit.{w + 1} k)
      (CubePlus.hasCofibreSequences _ fun _ => BoxMap.Wedge.cofibred_singleton_base) k sg h1 hanti
    obtain ⟨y, rfl⟩ : ∃ y, CubePlus.restrictCohomologyOfStrictMap S M
        (Cube.coneStrictMapOn R.diagram v {v} (Cube.isConvex_singleton v) fun _ _ _ hy _ _ => hy)
        (Cube.isConvex_singleton v) (k + m) (θ v m v.vertex hv y) = z := by
      obtain ⟨z', rfl⟩ := (hL v (k + m)).2 z
      exact ⟨(θ v m v.vertex hv).symm z', congrArg _ (LinearEquiv.apply_symm_apply _ _)⟩
    have h5 := CubePlus.restrictCohomologyOfStrictMap_coneStrictMapOn_constVertexEquiv S M
      R.diagram k sg h1 v hv (hK v) _ θp (θ v) hθp (hθ v) hθp0 (hθ0 v) φ
      (BoxMap.Wedge.incl k x) (BoxMap.Wedge.incl_base k x) hφ y
    rw [hτ, LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.symm_apply_apply, hE0, h5,
      LinearEquiv.map_eq_zero_iff]
    rfl
  obtain ⟨t⟩ := w
  exact key m (update t c false) t c (CubeCochain.weight_update_false hw hc) hw
    (update_self c false t) (by rw [update_idem, update_eq_self_iff.2 hc.symm])
    (CubeCochain.edge ⟨t⟩ c) z

/-- The isomorphisms of `Burnside.SpatialRefinement.exists_vertexEquiv_sphere`, without their
values on the spheres. -/
theorem exists_vertexEquiv (R : SpatialRefinement F k)
    (sg : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (update s c true) c' = -(sg s c' * sg (update s c' true) c)) :
    ∃ τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
        (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) (k + m) ≃ₗ[S]
          ((F.obj ⟨v⟩).carrier → M)),
      ∀ (m : ℕ) (w : Cube n) (hw : w.weight = m + 1) (c : Fin n) (hc : w.vertex c = true)
        (z : CubePlus.restrictCohomology S M R.diagram
          {(⟨update w.vertex c false⟩ : Cube n)} (Cube.isConvex_singleton _) (k + m)),
        τ (m + 1) w hw (CubePlus.vertexConnecting S M R.hasCofibreSequences_diagram
            ⟨update w.vertex c false⟩ w (k + m) z) =
          sg (update w.vertex c false) c •
            (F.map (CubeCochain.edge w c)).pullback S M
              (τ m ⟨update w.vertex c false⟩ (CubeCochain.weight_update_false hw hc) z) :=
  (R.exists_vertexEquiv_sphere S M sg h1 hanti).imp fun _ h => h.2

end SpatialRefinement

end Burnside
