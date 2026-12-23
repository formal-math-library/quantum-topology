import Canon.Lemmas.DerivedGeometry.AffineMorphism.SliceEdges
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothSource
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The fibre product of two affines over a prestack

When the points of the prestack have no automorphisms, the fibre product of two affines is a part of
their product, so its diagonal is affine.

Let `x` and `a` be functions on the two affines.  An affine smooth over the fibre product, on which
they agree, is flat over every affine with a map to it; so its base change to one on which `x - a`
is a non-zero-divisor is empty.

## Main definitions and results

* `DerivedGeometry.affineFibreProduct y z`: the fibre product of the affines of two points.
* `DerivedGeometry.affineFibreProduct.hasAffineDiagonal`: its diagonal.
* `DerivedGeometry.affineFibreProduct.subsingleton`: emptiness of the base change.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits (pullback)
open DerivedGeometry.pointFibreProduct (pointArrow)
open SSet.Truncated.HomotopyCategory (homMk)
open scoped nonZeroDivisors

noncomputable section

/-- A flat map that kills a non-zero-divisor is a map to zero. -/
theorem RingHom.Flat.subsingleton {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Flat) {r : R} (hr : r ∈ R⁰) (h : f r = 0) : Subsingleton S := by
  algebraize [f]
  have h' (s : S) : r • s = 0 := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, h, zero_mul]
  exact ⟨fun a b ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors hr ((h' a).trans (h' b).symm)⟩

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **An affine smooth over a prestack on which a function vanishes** has an empty base change to
the affines on which the function is a non-zero-divisor. -/
theorem IsNaturalElement.subsingleton {X : SSet.{u + 1}} [Quasicategory X]
    {p : X ⟶ animatedAlgebras k} {r : ∀ x, pointRing (animatedAlgebras.piZero k) p x}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) p r) {w c v : X _⦋0⦌}
    (hw : IsAffineMorphismWith p {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const w : Δ[0] ⟶ X)))
    (hw₀ : r w = 0) (hv : r v ∈ (pointRing (animatedAlgebras.piZero k) p v)⁰) (e : Edge v c)
    (e' : Edge w c) : Subsingleton (pointRing (animatedAlgebras.piZero k) p c) := by
  obtain ⟨z₀, f, f', t, hf, -⟩ := exists_initial_edges p _ hw e e'
  have hflat : (pointMap (animatedAlgebras.piZero k) p f).hom.toRingHom.Flat :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Flat)
      (f.map (p ≫ animatedAlgebras.piZero k)) hf.1.1
  have : Subsingleton (pointRing (animatedAlgebras.piZero k) p z₀) :=
    hflat.subsingleton hv ((hr f).trans ((hr f').symm.trans ((congrArg _ hw₀).trans (map_zero _))))
  exact (pointMap (animatedAlgebras.piZero k) p t).hom.toRingHom.codomain_trivial

/-- Every map from an animated algebra to zero is smooth. -/
theorem animatedAlgebras.isSmooth_of_subsingleton {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B)
    [Subsingleton (pointRing (animatedAlgebras.piZero k) (𝟙 _) B)] :
    animatedAlgebras.IsSmooth e.edge :=
  IsSmooth.of_smooth_cover (ι := Empty) (z := Empty.elim) (l := fun i ↦ i.elim)
    (c := fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun p ↦ (p.2.ne_top (Subsingleton.elim _ _)).elim) fun i ↦ i.elim

/-- An affine prestack has affine diagonal. -/
theorem hasAffineDiagonal_of_exists_isStronglyInitial {Y : SSet.{u + 1}}
    {q : Y ⟶ animatedAlgebras k} (hq : leftFibrations q) (h : ∃ y : Y _⦋0⦌, IsStronglyInitial y) :
    HasAffineDiagonal q := by
  have := animatedAlgebras.quasicategory k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  exact (hasAffineDiagonal_iff hq).2 (isAffineMorphism_diagonal_of_affine
    FurtherNotions.hasPushouts_animatedAlgebras hid hq (isAffineMorphism_of_isStronglyInitial
      FurtherNotions.hasPushouts_animatedAlgebras _ hid (by rwa [Category.comp_id]) h
        ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩))

variable {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B}

/-- The fibre product of the affines of two points. -/
abbrev affineFibreProduct (y z : Y _⦋0⦌) : SSet.{u + 1} :=
  (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) z : SSet.{u + 1})

namespace affineFibreProduct

/-- The projection of the fibre product of two affines to the base. -/
abbrev proj (q : Y ⟶ B) (y z : Y _⦋0⦌) : affineFibreProduct y z ⟶ B :=
  (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) z).ι ≫
    fst _ _ ≫ altSlice.forget (SSet.const y : Δ[0] ⟶ Y) ≫ q

variable [Quasicategory Y] {y z : Y _⦋0⦌} {x : pointRing π q y} {a : pointRing π q z}

/-- The fibre product of two affines is a prestack. -/
theorem leftFibrations_proj (hq : leftFibrations q) (y z : Y _⦋0⦌) :
    leftFibrations (proj q y z) := by
  have h : proj q y z = (Subcomplex.ι _ ≫ fst _ _) ≫
    altSlice.forget (SSet.const y : Δ[0] ⟶ Y) ≫ q := (Category.assoc _ _ _).symm
  rw [h]
  exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
      (isPullback_fibreProduct _ _).flip (altSlice.leftFibrations_forget _))
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) hq)

omit [Quasicategory Y] in
/-- **The fibre product of two affines has affine diagonal** if the points of the prestack have no
automorphisms. -/
theorem hasAffineDiagonal {q : Y ⟶ animatedAlgebras k} (hq : IsDiscreteLeftFibration q)
    (y z : Y _⦋0⦌) : HasAffineDiagonal (proj q y z) := by
  have := animatedAlgebras.quasicategory k
  have hql := hq.leftFibrations
  have := quasicategory_of_leftFibrations hql
  let t (x : Y _⦋0⦌) := altSlice.forget (SSet.const x : Δ[0] ⟶ Y)
  have ht (x : Y _⦋0⦌) : leftFibrations (t x ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ (altSlice.leftFibrations_forget _)
      hql
  have ht' (x : Y _⦋0⦌) : HasAffineDiagonal (t x ≫ q) :=
    hasAffineDiagonal_of_exists_isStronglyInitial (ht x)
      ⟨_, HomInitial.isStronglyInitial_identity x⟩
  have hP := leftFibrations.fst_comp_pullback (ht y) (ht z)
  have := quasicategory_of_leftFibrations hP
  -- the inclusion in the product is a base change of the diagonal
  let m := pullback.map (t y) (t z) (t y ≫ q) (t z ≫ q) (𝟙 _) (𝟙 _) q (Category.id_comp _).symm
    (Category.id_comp _).symm
  have sq : IsPullback _ m (pullback.diagonal q) _ :=
    Limits.pullback_map_diagonal_isPullback (t y) (t z) q
  have : Mono m := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _) sq
    (MorphismProperty.monomorphisms.infer_property _)
  let e := (isPullback_fibreProduct (t y) (t z)).isoPullback
  have hm : leftFibrations (e.hom ≫ m) := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.of_isIso _ _) (MorphismProperty.of_isPullback
      (P := leftHornInclusions.{u + 1}.rlp) sq ((hq.pullback_fst q).leftFibrations_of_comp
        (pullback.diagonal_fst _) (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)))
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hm)
  have h := isAffineMorphism_diagonal_comp hm hP
    (isAffineMorphism_of_iso (asIso (pullback.diagonal (e.hom ≫ m))))
    ((hasAffineDiagonal_iff hP).1 ((ht' y).pullback (ht y) (ht z) (ht' z)))
  rw [show proj q y z = (e.hom ≫ m) ≫ pullback.fst _ _ ≫ t y ≫ q by
    rw [Category.assoc, Limits.pullback.lift_fst_assoc, Category.comp_id,
      IsPullback.isoPullback_hom_fst_assoc, Category.assoc]
    rfl]
  exact (hasAffineDiagonal_iff (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    hm hP)).2 h

omit [Quasicategory Y] in
/-- An empty affine over the fibre product is smooth over the second affine. -/
theorem isSmooth_edge {q : Y ⟶ animatedAlgebras k} {w : (affineFibreProduct y z) _⦋0⦌}
    (h : Subsingleton (pointRing (animatedAlgebras.piZero k) (proj q y z) w)) :
    animatedAlgebras.IsSmooth (q.app _ (pointFibreProduct.edge w)) :=
  have : Subsingleton (pointRing (animatedAlgebras.piZero k) (𝟙 _)
    (q.app _ ((altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ w.1.1))) := h
  animatedAlgebras.isSmooth_of_subsingleton ((pointArrow w).map q)

/-- The difference of functions on two affines is a function on their fibre product. -/
theorem isNaturalElement_sub (x : pointRing π q y) (a : pointRing π q z) :
    IsNaturalElement π (proj q y z) fun v ↦
      (pointMap π q (slicePointEdge v.1.1)).hom x - (pointMap π q (pointArrow v)).hom a :=
  fun {v v'} e ↦ by
    let F := pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) z
    obtain ⟨t₁⟩ := nonempty_compStruct_slicePointEdge (e.map (F.ι ≫ fst _ _))
    obtain ⟨t₂⟩ := nonempty_compStruct_slicePointEdge (e.map (F.ι ≫ snd _ _))
    let t₃ : Edge.CompStruct (pointArrow v) (forgetEdge (e.map (F.ι ≫ fst _ _))) (pointArrow v') :=
      t₂.ofEq rfl e.edge.2.symm rfl
    have h₁ := congrArg (fun m ↦ m.hom x) (nerve.homEquiv_comp (t₁.map (q ≫ π)))
    have h₃ := congrArg (fun m ↦ m.hom a) (nerve.homEquiv_comp (t₃.map (q ≫ π)))
    exact (map_sub _ _ _).trans (congrArg₂ (· - ·) h₁ h₃)

/-- Functions on two affines that agree at a point of the fibre product agree at the points under
it. -/
theorem eq_of_edge {w c : (affineFibreProduct y z) _⦋0⦌} (e : Edge w c)
    (h : (pointMap π q (slicePointEdge w.1.1)).hom x = (pointMap π q (pointArrow w)).hom a) :
    (pointMap π q (slicePointEdge c.1.1)).hom x = (pointMap π q (pointArrow c)).hom a :=
  sub_eq_zero.1 ((isNaturalElement_sub x a e).symm.trans
    ((congrArg _ (sub_eq_zero.2 h)).trans (map_zero _)))

omit [Quasicategory Y] in
/-- Arrows from two points to one give a point of the fibre product of their affines. -/
theorem exists_of_edges {v : Y _⦋0⦌} (e₁ : Edge y v) (e₂ : Edge z v) :
    ∃ w : (affineFibreProduct y z) _⦋0⦌,
      (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ w.1.1 = v ∧
        (slicePointEdge w.1.1).edge = e₁.edge ∧ (pointArrow w).edge = e₂.edge := by
  obtain ⟨x₁, h₁, hx₁⟩ := exists_slicePointEdge_eq e₁
  obtain ⟨x₂, h₂, hx₂⟩ := exists_slicePointEdge_eq e₂
  exact ⟨⟨(x₁, x₂), h₁.trans h₂.symm⟩, h₁, hx₁, hx₂⟩

/-- **An affine smooth over the fibre product of two affines** on which functions `x` and `a` of
these agree has an empty base change to the affines on which `x - a` is a non-zero-divisor. -/
theorem subsingleton {q : Y ⟶ animatedAlgebras k} (hq : leftFibrations q)
    {x : pointRing (animatedAlgebras.piZero k) q y} {a : pointRing (animatedAlgebras.piZero k) q z}
    {w c : (affineFibreProduct y z) _⦋0⦌}
    (hw : IsAffineMorphismWith (proj q y z) {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const w : Δ[0] ⟶ affineFibreProduct y z))) (e' : Edge w c)
    (h : (pointMap (animatedAlgebras.piZero k) q (slicePointEdge w.1.1)).hom x =
      (pointMap (animatedAlgebras.piZero k) q (pointArrow w)).hom a)
    {v : Y _⦋0⦌} {e₁ : Edge y v} {e₂ : Edge z v}
    {ε : Edge v ((altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ c.1.1)}
    (h₁ : homMk e₁.toTruncated ≫ homMk ε.toTruncated = homMk (slicePointEdge c.1.1).toTruncated)
    (h₂ : homMk e₂.toTruncated ≫ homMk ε.toTruncated = homMk (pointArrow c).toTruncated)
    (h₃ : (pointMap (animatedAlgebras.piZero k) q e₁).hom x -
      (pointMap (animatedAlgebras.piZero k) q e₂).hom a ∈
        (pointRing (animatedAlgebras.piZero k) q v)⁰) :
    Subsingleton (pointRing (animatedAlgebras.piZero k) (proj q y z) c) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (leftFibrations_proj hq y z)
  have hr : IsNaturalElement (animatedAlgebras.piZero k) (proj q y z) _ := isNaturalElement_sub x a
  obtain ⟨v, rfl, hv₁, hv₂⟩ := exists_of_edges e₁ e₂
  obtain rfl : slicePointEdge v.1.1 = e₁ := Edge.ext hv₁
  obtain rfl : pointArrow v = e₂ := Edge.ext hv₂
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h₁
  obtain ⟨l, hl⟩ := exists_edge_of_compStruct_slicePointEdge t
  obtain rfl : l.map (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) = ε := Edge.ext hl
  obtain ⟨e, -⟩ := pointFibreProduct.exists_edge_over (c := v) (c' := c) l h₂
  exact hr.subsingleton hw (sub_eq_zero.2 h) (v := v) h₃ e e'

end affineFibreProduct

end DerivedGeometry
