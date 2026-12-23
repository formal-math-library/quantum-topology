import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.SmoothPoints.EdgeMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapsToRings
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affines that are the spectrum of the values of a point

A point of an affine over a prestack with values in a ring `F` factors through the affine `Spec F`,
and the maps to `Spec F` are given by the values.

## Main definitions and results

* `DerivedGeometry.Prestack.IsValuePoint ε`: the affine is `Spec F` through `ε`;
* `DerivedGeometry.Prestack.exists_isValuePoint`: existence;
* `DerivedGeometry.Prestack.IsValuePoint.exists_edge`,
  `DerivedGeometry.Prestack.IsValuePoint.edgeClass_eq`: the maps to it.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

section Conjugate

variable {A B C F : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing F] [Algebra k A]
  [Algebra k B] [Algebra k C] [Algebra k F] {R S T : CommAlgCat.{u} k} (e : A ≃ₐ[k] R)
  (e' : B ≃ₐ[k] S) (f : A →ₐ[k] B)

/-- A map of algebras, through equivalences of its source and target. -/
private def conj : R ⟶ S := CommAlgCat.ofHom (e'.toAlgHom.comp (f.comp e.symm.toAlgHom))

private theorem conj_apply (r : A) : (conj e e' f).hom (e r) = e' (f r) :=
  congrArg (fun s => e' (f s)) (e.symm_apply_apply r)

private theorem eq_conj_iff (g : R ⟶ S) : g = conj e e' f ↔ ∀ r, g.hom (e r) = e' (f r) := by
  refine ⟨fun h r => by rw [h, conj_apply], fun h => CommAlgCat.hom_ext (AlgHom.ext fun s => ?_)⟩
  obtain ⟨r, rfl⟩ := e.surjective s
  rw [h, conj_apply]

private theorem comp_conj {e'' : C ≃ₐ[k] T} {g : T ⟶ R} {g' : T ⟶ S} {φ : C → A} {ψ : C → B}
    (hφ : ∀ r, g.hom (e'' r) = e (φ r)) (hψ : ∀ r, g'.hom (e'' r) = e' (ψ r))
    (h : ∀ r, f (φ r) = ψ r) : g ≫ conj e e' f = g' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun s => ?_)
  obtain ⟨r, rfl⟩ := e''.surjective s
  exact (congrArg (conj e e' f).hom (hφ r)).trans ((conj_apply e e' f _).trans
    ((congrArg e' (h r)).trans (hψ r).symm))

private theorem exists_bijective (β : S ≅ .of k F) (g : R ⟶ S) (α : A →ₐ[k] F)
    (h : g ≫ β.hom = CommAlgCat.ofHom (α.comp e.symm.toAlgHom)) :
    ∃ ε : B →+* F, Function.Bijective ε ∧ ∀ r s, g.hom (e r) = e' s → α r = ε s :=
  ⟨(e'.trans (CommAlgCat.algEquivOfIso β)).toRingEquiv,
    (e'.trans (CommAlgCat.algEquivOfIso β)).bijective, fun r _ hs =>
      (congrArg α (e.symm_apply_apply r)).symm.trans
        ((congrArg (fun f => f.hom (e r)) h).symm.trans (congrArg β.hom.hom hs))⟩

private theorem comp_symm_trans {D : Type*} [Category* D] {x y z t : D} {f : x ⟶ z} {e : x ⟶ y}
    {i : y ≅ z} {r : y ≅ t} {a : x ⟶ t} (h : e ≫ i.hom = f) (he : e ≫ r.hom = a) :
    f ≫ (i.symm ≪≫ r).hom = a := by
  rw [← h, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, he]

end Conjugate

variable [Algebra ℚ k] {Y : Prestack k} {w x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- Edges of dg points are homotopic when they are so as edges of points. -/
private theorem edgeClass_eq_of_map {t t' : Edge x y}
    (h : edgeClass (t.map (dgPoints.point Y)) = edgeClass (t'.map (dgPoints.point Y))) :
    edgeClass t = edgeClass t' := by
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y)
  exact (hoFunctor.map (dgPoints.point Y)).toFunctor.map_injective h

/-- A triangle of points is one of dg points. -/
private theorem nonempty_compStruct_of_map {a : Edge w y} {t : Edge y x} {c : Edge w x}
    (h : Nonempty (Edge.CompStruct (a.map (dgPoints.point Y)) (t.map (dgPoints.point Y))
      (c.map (dgPoints.point Y)))) : Nonempty (Edge.CompStruct a t c) := by
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨d, hd⟩ := InfinityCat.exists_compStruct a t
  have hdc : edgeClass d = edgeClass c := edgeClass_eq_of_map
    (((TwoCells.nonempty_compStruct_iff _ _ _).1
      (hd.map fun s => s.map (dgPoints.point Y))).symm.trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 h))
  exact (TwoCells.nonempty_compStruct_iff a t c).2
    (((TwoCells.nonempty_compStruct_iff a t d).1 hd).trans hdc)

/-- Along an edge the rings of the points map as `H₀` does. -/
private theorem pointMap_apply (e : Edge x y)
    (r : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) :
    (pointMap (animatedAlgebras.piZero k) Y.proj (e.map (dgPoints.point Y))).hom
        (dgPoints.pointRingEquiv x r) =
      dgPoints.pointRingEquiv y (zeroHomologyMap (edgeMap e) r) :=
  dgPoints.pointMap_pointRingEquiv e (algebraEdge_edgeMap e).symm r

/-- The map of rings of an edge is a given one exactly when its map of `H₀` is. -/
private theorem pointMap_eq_iff {e : Edge x y}
    (f : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k]
      zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1) :
    pointMap (animatedAlgebras.piZero k) Y.proj (e.map (dgPoints.point Y)) =
      conj (dgPoints.pointRingEquiv x) (dgPoints.pointRingEquiv y) f ↔
        ∀ r, zeroHomologyMap (edgeMap e) r = f r :=
  (eq_conj_iff (dgPoints.pointRingEquiv x) (dgPoints.pointRingEquiv y) f _).trans
    (forall_congr' fun r => by
      rw [pointMap_apply e r, (dgPoints.pointRingEquiv y).injective.eq_iff])

/-- The affine of a dg point is `Spec F` through the values `ε`. -/
structure IsValuePoint {F : Type u} [CommRing F]
    (ε : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* F) : Prop where
  /-- The functions are `F`. -/
  bijective : Function.Bijective ε
  /-- The algebra is an ordinary one. -/
  isDiscrete : ∃ (R : CommAlgCat.{u} k)
    (j : Edge (Y.proj.app _ ((dgPoints.point Y).app _ x)) (discreteVertex R)), IsInvertibleEdge j

variable {K F : Type u} [CommRing K] [CommRing F]
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K} {δ : K →+* F}
  {η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →+* F}
  {ε : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* F} {a : Edge w y}
  {c : Edge w x}

/-- **A point with values in `F` is a map to `Spec F`.** -/
theorem IsValuePoint.exists_edge (hx : IsValuePoint ε) (ha : CarriesEvaluation a δ ev η)
    (hc : CarriesEvaluation c δ ev ε) :
    ∃ t : Edge y x, Nonempty (Edge.CompStruct a t c) ∧ CarriesEvaluation t (RingHom.id F) η ε := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  have h (r) : η (zeroHomologyMap (edgeMap a) r) = ε (zeroHomologyMap (edgeMap c) r) :=
    (ha r).symm.trans (hc r)
  let e := RingEquiv.ofBijective ε hx.bijective
  let f : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k]
      zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 :=
    { e.symm.toRingHom.comp η with
      commutes' := fun r => e.injective ((e.apply_symm_apply _).trans (by
        rw [← (zeroHomologyMap (edgeMap a)).commutes, ← (zeroHomologyMap (edgeMap c)).commutes]
        exact h _)) }
  obtain ⟨R, j, hj⟩ := hx.isDiscrete
  have hf : pointMap (animatedAlgebras.piZero k) Y.proj (a.map (dgPoints.point Y)) ≫
        conj (dgPoints.pointRingEquiv y) (dgPoints.pointRingEquiv x) f =
      pointMap (animatedAlgebras.piZero k) Y.proj (c.map (dgPoints.point Y)) :=
    comp_conj _ _ _ (pointMap_apply a) (pointMap_apply c)
      fun r => (congrArg e.symm (h r)).trans (e.symm_apply_apply _)
  obtain ⟨t₀, ht₀, hf₀⟩ := exists_edge_of_pointMap_comp Y.2 hj (a.map (dgPoints.point Y))
    (c.map (dgPoints.point Y)) _ hf
  obtain ⟨t, ht⟩ := (isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).exists_edge_lift t₀
      (Edge.id ((dgPoints.point Y).app _ x))
  have htt : edgeClass (t.map (dgPoints.point Y)) = edgeClass t₀ :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ht).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have hf : pointMap (animatedAlgebras.piZero k) Y.proj (t.map (dgPoints.point Y)) = conj _ _ f :=
    (pointRingFunctor_map_homMk _ _ _).symm.trans
      ((congrArg (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map htt).trans
        ((pointRingFunctor_map_homMk _ _ _).trans hf₀))
  refine ⟨t, nonempty_compStruct_of_map ((TwoCells.nonempty_compStruct_iff _ _ _).2
    ((congrArg (_ ≫ ·) htt).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 ht₀))), fun r => ?_⟩
  rw [(pointMap_eq_iff f).1 hf r]
  exact (e.apply_symm_apply _).symm

/-- **The map is unique.** -/
theorem IsValuePoint.edgeClass_eq (hx : IsValuePoint ε) {t t' : Edge y x}
    (ht : Nonempty (Edge.CompStruct a t c)) (ht' : Nonempty (Edge.CompStruct a t' c))
    (h : CarriesEvaluation t (RingHom.id F) η ε) (h' : CarriesEvaluation t' (RingHom.id F) η ε) :
    edgeClass t = edgeClass t' := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨R, j, hj⟩ := hx.isDiscrete
  refine edgeClass_eq_of_map (edgeClass_eq_of_pointMap_eq Y.2 hj
    (ht.map fun s => s.map (dgPoints.point Y)) (ht'.map fun s => s.map (dgPoints.point Y)) ?_)
  exact ((pointMap_eq_iff (zeroHomologyMap (edgeMap t))).2 fun _ => rfl).trans
    ((pointMap_eq_iff (zeroHomologyMap (edgeMap t))).2 fun r =>
      hx.bijective.1 ((h' r).symm.trans (h r))).symm

/-- **A point with values in `K` gives the affine `Spec F` for each `K`-algebra `F`.** -/
theorem exists_isValuePoint
    (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) (δ : K →+* F) :
    ∃ (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (c : Edge w x)
      (ε : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* F),
        IsValuePoint ε ∧ CarriesEvaluation c δ ev ε := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let _ : Algebra k F := ((δ.comp ev).comp
    (algebraMap k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1))).toAlgebra
  let α : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] F :=
    { δ.comp ev with commutes' := fun _ => rfl }
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint (R := .of k F) Y.2 ((dgPoints.point Y).app _ w)
    (CommAlgCat.ofHom (α.comp (dgPoints.pointRingEquiv w).symm.toAlgHom))
  obtain ⟨x, i, hi⟩ := exists_dgPoint_model hT z
  obtain ⟨i', hi', -⟩ := exists_inverse_edge hi
  obtain ⟨c, hc⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_lift e i
  have hiso : IsIso (edgeClass i) := (SSet.isInvertibleEdge_iff_isIso_homMk i).1
    ((InfinityCat.isInvertibleEdge_iff_edge i).1 hi)
  obtain ⟨ε, hε, hε'⟩ := exists_bijective (dgPoints.pointRingEquiv w) (dgPoints.pointRingEquiv x)
    (((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).mapIso (asIso (edgeClass i))).symm ≪≫
      DiscretePoint.ringIso ⟨z, _, hz⟩)
    (pointMap (animatedAlgebras.piZero k) Y.proj (c.map (dgPoints.point Y))) α
    (comp_symm_trans ((congrArg (_ ≫ ·) (pointRingFunctor_map_homMk _ _ i)).trans
      (hc.elim fun s => AffineOpenPoints.pointMap_comp _ _ s)) he)
  refine ⟨x, c, ε, ⟨hε, .of k F, ?_⟩, fun r => hε' r _ (pointMap_apply c r)⟩
  rw [← hz]
  exact ⟨i'.map Y.proj, hi'.map _⟩

end DerivedGeometry.Prestack

end
