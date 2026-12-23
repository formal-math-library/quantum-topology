import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ClosedSubscheme
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.TwistedScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Closed subsets of a scheme inside a functor on algebras

Let a closed subfunctor `B` of a functor `F` be represented by a scheme `Y`.  Closed subschemes of
`Y` are closed subfunctors of `F`, so the closed subsets of `Y` give closed sets of `k`-points of
`F`.  If `Y` is locally of finite type over an algebraically closed field and `B` is the reduced
closure of a set of points, then `Y` is reduced, and irreducible when the set is.

## Main results

* `AlgebraicGeometry.exists_isClosedSubfunctor_range`: closed subschemes as closed subfunctors.
* `AlgebraicGeometry.exists_isClosedSubfunctor_mem_iff`: closed subsets as closed subfunctors.
* `AlgebraicGeometry.isReduced_of_iso_pointsClosure`: the reduced closure is reduced.
* `AlgebraicGeometry.irreducibleSpace_of_iso_pointsClosure`: and irreducible if the set is.
-/

noncomputable section

universe u w

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

section General

variable {k : Type u} [CommRing k]

/-- Factorisation through a closed immersion is decided by an ideal on every affine point. -/
theorem exists_ideal_factors_iff {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {A : CommRingCat.{u}} (g : Spec A ⟶ Y) :
    ∃ I : Ideal A, ∀ (B : CommRingCat.{u}) (f : A ⟶ B),
      (∃ h, h ≫ i = Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1
    (inferInstance : IsClosedImmersion (pullback.snd i g))
  refine ⟨I, fun B f => ⟨fun ⟨h, hh⟩ a ha => ?_, fun h => ?_⟩⟩
  · obtain ⟨q, hq⟩ : ∃ q, Spec.map q = pullback.lift h (Spec.map f) hh ≫ e.hom :=
      ⟨_, Spec.map_preimage _⟩
    have hf : f = CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ q := Spec.map_injective (by
      rw [Spec.map_comp, hq, Category.assoc, ← he, pullback.lift_snd])
    rw [RingHom.mem_ker, hf, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · let q : CommRingCat.of (A ⧸ I) ⟶ B := CommRingCat.ofHom (Ideal.Quotient.lift I f.hom h)
    have hl : (Spec.map q ≫ e.inv) ≫ pullback.snd i g = Spec.map f := by
      rw [he, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
      rfl
    exact ⟨(Spec.map q ≫ e.inv) ≫ pullback.fst i g, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hl]⟩

/-- The points of a closed subscheme form a closed subfunctor of the points of the scheme. -/
theorem exists_isClosedSubfunctor_range {X Y : Over (Spec (CommRingCat.of k))} (i : X ⟶ Y)
    [IsClosedImmersion i.left] :
    ∃ Z : Subfunctor (schemePointsUlift.{u, w} Y), IsClosedSubfunctor Z ∧
      ∀ R y, y ∈ Z.obj R ↔ ∃ x : (schemePointsUlift.{u, w} X).obj R, x.down ≫ i = y.down := by
  refine ⟨{ obj := fun R => {y | ∃ x : (schemePointsUlift.{u, w} X).obj R, x.down ≫ i = y.down}
            map := fun {R S} φ y ⟨x, hx⟩ => ⟨(schemePointsUlift.{u, w} X).map φ x, ?_⟩ },
    fun R y => ?_, fun R y => Iff.rfl⟩
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hx)
  obtain ⟨I, hI⟩ := exists_ideal_factors_iff i.left (A := CommRingCat.of R) y.down.left
  refine ⟨I, fun S φ => ?_⟩
  refine Iff.trans ?_ ((hI (CommRingCat.of S) (CommRingCat.ofHom φ.hom.toRingHom)).trans
    ⟨fun h a ha => h ha, fun h a ha => h a ha⟩)
  refine ⟨fun ⟨x, hx⟩ => ⟨x.down.left, congrArg (fun m => m.left) hx⟩, fun ⟨h, hh⟩ => ?_⟩
  refine ⟨schemePoint h ?_, Over.OverMorphism.ext hh⟩
  exact ((congrArg (h ≫ ·) (Over.w i)).symm.trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ Y.hom) hh).trans
      ((Over.w ((schemePointsUlift.{u, w} Y).map φ y).down).trans (algSpecObj_hom S)))

/-- A closed subfunctor of a closed subfunctor is closed. -/
theorem IsClosedSubfunctor.exists_image {F : CommAlgCat.{u} k ⥤ Type w}
    {G : CommAlgCat.{u} k ⥤ Type w} {B : Subfunctor F} (hB : IsClosedSubfunctor B)
    (e : G ≅ B.toFunctor) {Z : Subfunctor G} (hZ : IsClosedSubfunctor Z) :
    ∃ W : Subfunctor F, IsClosedSubfunctor W ∧
      ∀ R x, x ∈ W.obj R ↔ ∃ z ∈ Z.obj R, (e.hom.app R z).1 = x := by
  have hnat : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) z,
      (e.hom.app S (G.map φ z)).1 = F.map φ (e.hom.app R z).1 := fun φ z =>
    congrArg Subtype.val (NatTrans.naturality_apply e.hom φ z)
  refine ⟨{ obj := fun R => {x | ∃ z ∈ Z.obj R, (e.hom.app R z).1 = x}
            map := fun {R S} φ x ⟨z, hz, hzx⟩ => ⟨G.map φ z, Z.map φ hz,
              (hnat φ z).trans (congrArg (F.map φ) hzx)⟩ },
    fun R x => ?_, fun R x => Iff.rfl⟩
  obtain ⟨I, hI⟩ := hB R x
  let π : R ⟶ CommAlgCat.of k (R ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  have hπ : F.map π x ∈ B.obj _ := (hI _ π).2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
  obtain ⟨z, hz⟩ := ((isIso_iff_bijective _).1 (inferInstance :
    IsIso (e.hom.app (CommAlgCat.of k (R ⧸ I))))).2 ⟨_, hπ⟩
  replace hz : (e.hom.app _ z).1 = F.map π x := congrArg Subtype.val hz
  obtain ⟨J, hJ⟩ := hZ _ z
  refine ⟨J.comap (Ideal.Quotient.mk I), fun S φ => ?_⟩
  have hfac : ∀ (h : ∀ a ∈ I, φ a = 0), π ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ.hom h) = φ :=
    fun h => CommAlgCat.hom_ext (AlgHom.ext fun a => rfl)
  constructor
  · rintro ⟨z', hz', hzx⟩
    have hI' : ∀ a ∈ I, φ a = 0 := (hI S φ).1 (hzx ▸ (e.hom.app S z').2)
    let ψ := CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ.hom hI')
    have : z' = G.map ψ z := by
      refine ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app S))).1 (Subtype.ext ?_)
      rw [hzx, hnat, hz, ← Functor.map_comp_apply, hfac hI']
    intro a ha
    exact (hJ S ψ).1 (this ▸ hz') _ ha
  · intro h
    have hI' : ∀ a ∈ I, φ a = 0 := fun a ha => h a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact J.zero_mem)
    let ψ := CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ.hom hI')
    refine ⟨G.map ψ z, (hJ S ψ).2 fun b hb => ?_, by rw [hnat, hz, ← Functor.map_comp_apply, hfac]⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact h a hb

end General

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The point of the scheme of a rational point. -/
abbrev rationalImage {Y : Over (Spec (CommRingCat.of k))}
    (y : (schemePointsUlift.{u, w} Y).obj (CommAlgCat.of k k)) : Y.left :=
  y.down.left (IsLocalRing.closedPoint k)

omit [IsAlgClosed k] in
theorem rationalPoint_comp {Y : Over (Spec (CommRingCat.of k))}
    (y : (schemePointsUlift.{u, w} Y).obj (CommAlgCat.of k k)) :
    y.down.left ≫ Y.hom = 𝟙 _ :=
  ((Over.w y.down).trans (algSpecObj_hom _)).trans (Spec.map_id _)

variable {X Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom]

/-- A rational point is determined by the point of the scheme. -/
theorem rationalImage_injective :
    Function.Injective (rationalImage.{u, w} (Y := Y)) := fun y y' h =>
  ULift.down_injective (Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq Y.hom (rationalPoint_comp y) (rationalPoint_comp y') h))

/-- Rational points hit closed points, and all of them. -/
theorem range_rationalImage :
    Set.range (rationalImage.{u, w} (Y := Y)) = closedPoints Y.left := by
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, rfl⟩
    exact (pointEquivClosedPoint Y.hom ⟨y.down.left, rationalPoint_comp y⟩).2
  · refine ⟨schemePoint (R := CommAlgCat.of k k)
      (pointOfClosedPoint Y.hom z (mem_closedPoints_iff.1 hz))
      ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm), ?_⟩
    exact pointOfClosedPoint_apply Y.hom z (mem_closedPoints_iff.1 hz) _

omit [IsAlgClosed k] [LocallyOfFiniteType Y.hom] in
theorem rationalImage_map (f : X ⟶ Y) (x : (schemePointsUlift.{u, w} X).obj (CommAlgCat.of k k)) :
    rationalImage ((schemePointsMap.{u, w} f).app _ x) = f.left (rationalImage x) :=
  rfl

/-- A proper map hits a rational point if it hits the point of the scheme under it. -/
theorem exists_rationalPoint_of_mem_range (f : X ⟶ Y) [IsProper f.left]
    {y : (schemePointsUlift.{u, w} Y).obj (CommAlgCat.of k k)}
    (hy : rationalImage y ∈ Set.range f.left) :
    ∃ x, (schemePointsMap.{u, w} f).app (CommAlgCat.of k k) x = y := by
  have : LocallyOfFiniteType X.hom :=
    Over.w f ▸ inferInstanceAs (LocallyOfFiniteType (f.left ≫ Y.hom))
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hcl : IsClosed ({rationalImage y} : Set Y.left) :=
    mem_closedPoints_iff.1 (range_rationalImage.{u, w}.le ⟨y, rfl⟩)
  obtain ⟨x, hxy, hx⟩ := nonempty_inter_closedPoints (Z := f.left ⁻¹' {rationalImage y}) hy
    (hcl.preimage f.left.continuous).isLocallyClosed
  obtain ⟨x', rfl⟩ := range_rationalImage.{u, w}.ge hx
  exact ⟨x', rationalImage_injective ((rationalImage_map f x').trans hxy)⟩

variable {F : CommAlgCat.{u} k ⥤ Type (max u w)}

/-- The rational points over a closed subset of the scheme are the rational points of a closed
subfunctor, which consists of points of the reduced closed subscheme. -/
theorem exists_isClosedSubfunctor_mem_iff {B : Subfunctor F} (hB : IsClosedSubfunctor B)
    (e : schemePointsUlift.{u, w} Y ≅ B.toFunctor) {Z : Set Y.left} (hZ : IsClosed Z) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (i : X ⟶ Y) (W : Subfunctor F),
      IsClosedImmersion i.left ∧ IsReduced X.left ∧ Set.range i.left = Z ∧ IsClosedSubfunctor W ∧
      (∀ R y, (e.hom.app R y).1 ∈ W.obj R ↔ ∃ x, (schemePointsMap.{u, w} i).app R x = y) ∧
      ∀ y, (e.hom.app (CommAlgCat.of k k) y).1 ∈ W.obj _ ↔ rationalImage y ∈ Z := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Y.left) ⟨Z, hZ⟩
  let i : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hrange : Set.range i.left = Z := by
    show Set.range I.subschemeι = Z
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨V, hV, hV'⟩ := exists_isClosedSubfunctor_range.{u, w} i
  obtain ⟨W, hW, hW'⟩ := hB.exists_image e hV
  have hmem : ∀ R y, (e.hom.app R y).1 ∈ W.obj R ↔
      ∃ x, (schemePointsMap.{u, w} i).app R x = y := fun R y => by
    rw [hW' R]
    refine ⟨fun ⟨z, hz, hzy⟩ => ?_,
      fun ⟨x, hx⟩ => ⟨y, (hV' R y).2 ⟨x, congrArg ULift.down hx⟩, rfl⟩⟩
    obtain rfl := ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app R))).1
      (Subtype.ext hzy)
    obtain ⟨x, hx⟩ := (hV' R z).1 hz
    exact ⟨x, ULift.down_injective hx⟩
  refine ⟨_, i, W, inferInstance, Scheme.isReduced_subscheme_vanishingIdeal _, hrange, hW, hmem,
    fun y => (hmem _ y).trans ⟨fun ⟨x, hx⟩ => ?_, fun hy => ?_⟩⟩
  · rw [← hrange, ← hx, rationalImage_map]
    exact Set.mem_range_self _
  · exact exists_rationalPoint_of_mem_range i (hrange.symm ▸ hy)

variable {s : Set (F.obj (CommAlgCat.of k k))}
  (e : schemePointsUlift.{u, w} Y ≅ (pointsClosure F s).toFunctor)

include e in
/-- A closed set of the scheme that contains the points of `s` is everything, and its reduced
subscheme is the scheme. -/
theorem eq_univ_and_isReduced_of_iso_pointsClosure {Z : Set Y.left} (hZ : IsClosed Z)
    (hs : ∀ y, (e.hom.app (CommAlgCat.of k k) y).1 ∈ s → rationalImage y ∈ Z) :
    Z = Set.univ ∧ IsReduced Y.left := by
  obtain ⟨X, i, W, hi, hred, hrange, hW, hmem, hmem'⟩ :=
    exists_isClosedSubfunctor_mem_iff (isClosedSubfunctor_pointsClosure s) e hZ
  have hle : pointsClosure F s ≤ W := pointsClosure_le hW fun a ha => by
    obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (e.hom.app (CommAlgCat.of k k)))).2 ⟨a, subset_pointsClosure s ha⟩
    replace hy : (e.hom.app _ y).1 = a := congrArg Subtype.val hy
    subst hy
    exact (hmem' y).2 (hs y ha)
  -- every affine open factors through the closed subscheme
  let 𝒰 := Y.left.affineOpenCover
  have hsec : ∀ j : 𝒰.I₀, ∃ h, h ≫ i.left = 𝒰.f j := fun j => by
    let g := 𝒰.f j
    let _ : Algebra k (𝒰.X j) := (Spec.preimage (g ≫ Y.hom)).hom.toAlgebra
    let R : CommAlgCat.{u} k := CommAlgCat.of k (𝒰.X j)
    have hg : g ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
      (Spec.map_preimage (g ≫ Y.hom)).symm
    let y := schemePoint.{u, w} (R := R) g hg
    obtain ⟨x, hx⟩ := (hmem R y).1 (hle R (e.hom.app R y).2)
    exact ⟨x.down.left, congrArg (fun m => m.down.left) hx⟩
  choose h hh using hsec
  let h' : ∀ j : 𝒰.openCover.I₀, 𝒰.openCover.X j ⟶ X.left := h
  have hh' : ∀ j, h' j ≫ i.left = 𝒰.openCover.f j := hh
  let σ := 𝒰.openCover.glueMorphisms h' fun a b => (cancel_mono i.left).1 (by
    rw [Category.assoc, Category.assoc, hh', hh']
    exact pullback.condition)
  have hσ : σ ≫ i.left = 𝟙 _ := 𝒰.openCover.hom_ext _ _ fun j => by
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ i.left) (Scheme.Cover.ι_glueMorphisms _ h' _ j)).trans (hh' j)
  have : IsIso i.left := ⟨σ, (cancel_mono i.left).1 (by rw [Category.assoc, hσ, Category.id_comp,
    Category.comp_id]), hσ⟩
  refine ⟨?_, isReduced_of_isOpenImmersion (inv i.left)⟩
  rw [← hrange, Set.eq_univ_iff_forall]
  exact i.left.homeomorph.surjective

include e in
/-- A scheme representing the reduced closure of a set of rational points is reduced. -/
theorem isReduced_of_iso_pointsClosure : IsReduced Y.left :=
  (eq_univ_and_isReduced_of_iso_pointsClosure e isClosed_univ fun _ _ => trivial).2

include e in
/-- A scheme representing the reduced closure of an irreducible set of rational points is
irreducible. -/
theorem irreducibleSpace_of_iso_pointsClosure
    (hs : @IsIrreducible _ (zariskiTopologyPoints F) s) : IrreducibleSpace Y.left := by
  obtain ⟨a, ha⟩ := hs.1
  obtain ⟨y, -⟩ := ((isIso_iff_bijective _).1 (inferInstance :
    IsIso (e.hom.app (CommAlgCat.of k k)))).2 ⟨a, subset_pointsClosure s ha⟩
  have : Nonempty Y.left := ⟨rationalImage y⟩
  refine { toPreirreducibleSpace := ⟨isPreirreducible_iff_isClosed_union_isClosed.2
    fun z₁ z₂ h₁ h₂ h => ?_⟩, toNonempty := inferInstance }
  obtain ⟨_, _, W₁, -, -, -, hW₁, -, hm₁⟩ :=
    exists_isClosedSubfunctor_mem_iff (isClosedSubfunctor_pointsClosure s) e h₁
  obtain ⟨_, _, W₂, -, -, -, hW₂, -, hm₂⟩ :=
    exists_isClosedSubfunctor_mem_iff (isClosedSubfunctor_pointsClosure s) e h₂
  refine ((@isPreirreducible_iff_isClosed_union_isClosed _ (zariskiTopologyPoints F) s).1 hs.2 _ _
    (isClosed_zariskiTopologyPoints_iff.2 ⟨W₁, hW₁, rfl⟩)
    (isClosed_zariskiTopologyPoints_iff.2 ⟨W₂, hW₂, rfl⟩) fun a ha => ?_).imp
    (fun hsub =>
      (eq_univ_and_isReduced_of_iso_pointsClosure e h₁ fun y hy => (hm₁ y).1 (hsub hy)).1.ge)
    (fun hsub =>
      (eq_univ_and_isReduced_of_iso_pointsClosure e h₂ fun y hy => (hm₂ y).1 (hsub hy)).1.ge)
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 (inferInstance :
    IsIso (e.hom.app (CommAlgCat.of k k)))).2 ⟨a, subset_pointsClosure s ha⟩
  replace hy : (e.hom.app _ y).1 = a := congrArg Subtype.val hy
  subst hy
  exact (h (Set.mem_univ (rationalImage y))).imp (hm₁ y).2 (hm₂ y).2

end AlgClosed

end AlgebraicGeometry
