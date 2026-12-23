import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Charts

/-!
# Affine loci among special points

Let `p : W → Y` be points of `Y` of a special kind, such that every point has an edge, invertible
on rings, to a special one, compatibly with edges on rings.  Parts of `W` that are stable along
edges, have initial points, cover the points with values in fields and are cut out near every
prime by one function give an affine loci cover of `Y`.  For the classical points of a prestack
this carries loci of sections from the classical truncation to the prestack.

See more: Stacks Project, Tag 01PS.

## Main results

* `DerivedGeometry.exists_isAffineLociCover_of_map`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y W : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type*}

/-- **Loci of special points give an affine loci cover.** -/
theorem exists_isAffineLociCover_of_map (p : W ⟶ Y) (d : Y _⦋0⦌ → W _⦋0⦌)
    (a : ∀ x, SSet.Edge x (p.app _ (d x))) [∀ x, IsIso (pointMap π q (a x))]
    (hsquare : ∀ {x y : Y _⦋0⦌} (e : SSet.Edge x y), ∃ e' : SSet.Edge (d x) (d y),
      pointMap π q e ≫ pointMap π q (a y) = pointMap π q (a x) ≫ pointMap π q (e'.map p))
    (hself : ∀ w, ∃ e : SSet.Edge w (d (p.app _ w)),
      pointMap π q (e.map p) = pointMap π q (a (p.app _ w)))
    (P : ι → Set (W _⦋0⦌)) (hedge : ∀ i {w w'}, SSet.Edge w w' → w ∈ P i → w' ∈ P i)
    (hinit : ∀ i, ∃ v : (fullSubcomplex W (P i) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v)
    (hcover : ∀ w, IsField (pointRing π q (p.app _ w)) → ∃ i, w ∈ P i)
    (hlocus : ∀ w i (𝔭 : PrimeSpectrum (pointRing π q (p.app _ w))),
      ∃ c r : pointRing π q (p.app _ w), c ∉ 𝔭.asIdeal ∧ ∀ (w' : W _⦋0⦌) (e : SSet.Edge w w'),
        IsUnit ((pointMap π q (e.map p)).hom c) →
          (w' ∈ P i ↔ IsUnit ((pointMap π q (e.map p)).hom r))) :
    ∃ (Q : ι → Set (Y _⦋0⦌)) (z : ι → Y _⦋0⦌)
      (φ : ∀ i x, x ∈ Q i → (pointRing π q (z i) ⟶ pointRing π q x)),
      IsAffineLociCover π q Q z φ := by
  choose v hv using hinit
  let o := fun i => (v i).1
  have ho : ∀ i, o i ∈ P i := fun i => (vertex_mem_fullSubcomplex_iff _).1 (v i).2
  let f : ∀ i w, w ∈ P i → SSet.Edge (o i) w := fun i w hw =>
    ((hv i).nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩).some.map
      (fullSubcomplex W (P i)).ι
  -- the maps out of the initial points are unique on rings and natural
  have hf : ∀ i {w w' : W _⦋0⦌} (hw : w ∈ P i) (hw' : w' ∈ P i) (e : SSet.Edge w w'),
      pointMap π (p ≫ q) (f i w hw) ≫ pointMap π (p ≫ q) e =
        pointMap π (p ≫ q) (f i w' hw') := by
    intro i w w' hw hw' e
    obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex
      (x := (⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩ :
        (fullSubcomplex W (P i) : SSet.{u + 1}) _⦋0⦌))
      (y := ⟨w', (vertex_mem_fullSubcomplex_iff _).2 hw'⟩) e
    refine (congrArg (fun g => pointMap π (p ≫ q) (f i w hw) ≫ pointMap π (p ≫ q) g)
      he'.symm).trans ?_
    exact pointMap_comp_of_isStronglyInitial π ((fullSubcomplex W (P i)).ι ≫ p ≫ q) (hv i)
      ((hv i).nonempty_edge _).some e' ((hv i).nonempty_edge _).some
  have huniq : ∀ i {w : W _⦋0⦌} (hw : w ∈ P i) (e : SSet.Edge (o i) w),
      pointMap π (p ≫ q) e = pointMap π (p ≫ q) (f i w hw) := by
    intro i w hw e
    obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex (x := v i)
      (y := ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩) e
    have h := pointMap_comp_of_isStronglyInitial π ((fullSubcomplex W (P i)).ι ≫ p ≫ q) (hv i)
      (SSet.Edge.id (v i)) e' ((hv i).nonempty_edge _).some
    rw [pointMap_edge_id, Category.id_comp] at h
    exact (congrArg (fun g => pointMap π (p ≫ q) g) he'.symm).trans h
  have hmem : ∀ i, d (p.app _ (o i)) ∈ P i := fun i => hedge i (hself (o i)).choose (ho i)
  refine ⟨fun i => {x | d x ∈ P i}, fun i => p.app _ (o i),
    fun i x hx => pointMap π q ((f i (d x) hx).map p) ≫ inv (pointMap π q (a x)), ?_⟩
  refine
    { mem_of_edge := fun i {x y} e hx => hedge i (hsquare e).choose hx
      mem := hmem
      map_self := fun i h => ?_
      map_natural := fun i {x y} e hx hy => ?_
      exists_edge := fun i x hx => ⟨p.app _ (d x), a x, (f i (d x) hx).map p, inferInstance,
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
      cover := fun x hx => ?_
      locus := fun x i 𝔭 => ?_ }
  · obtain ⟨e, he⟩ := hself (o i)
    rw [IsIso.comp_inv_eq, Category.id_comp, ← he]
    exact (huniq i h e).symm
  · obtain ⟨e', he'⟩ := hsquare e
    rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc, he', IsIso.inv_hom_id_assoc]
    exact hf i hx hy e'
  · exact hcover (d x) ((RingEquiv.ofBijective (pointMap π q (a x)).hom.toRingHom
      (ConcreteCategory.bijective_of_isIso (pointMap π q (a x)))).symm.toMulEquiv.isField hx)
  · let θ := (inv (pointMap π q (a x))).hom.toRingHom
    obtain ⟨c, r, hc, hcr⟩ := hlocus (d x) i (PrimeSpectrum.comap θ 𝔭)
    refine ⟨θ c, θ r, hc, fun y e hy => ?_⟩
    obtain ⟨e', he'⟩ := hsquare e
    have key : ∀ b, IsUnit ((pointMap π q e).hom (θ b)) ↔
        IsUnit ((pointMap π q (e'.map p)).hom b) := by
      intro b
      have h : inv (pointMap π q (a x)) ≫ pointMap π q e ≫ pointMap π q (a y) =
          pointMap π q (e'.map p) := by rw [he', IsIso.inv_hom_id_assoc]
      rw [← h]
      refine ⟨fun hb => hb.map (pointMap π q (a y)).hom, fun hb => ?_⟩
      have h' : inv (pointMap π q (a x)) ≫ pointMap π q e =
          (inv (pointMap π q (a x)) ≫ pointMap π q e ≫ pointMap π q (a y)) ≫
            inv (pointMap π q (a y)) := by simp
      exact (congrArg (fun g => IsUnit (g.hom b)) h').mpr
        (hb.map (inv (pointMap π q (a y))).hom)
    replace hy := (key c).1 hy
    exact (hcr (d y) e' hy).trans (key r).symm

end DerivedGeometry

end
