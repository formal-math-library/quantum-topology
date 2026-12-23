import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.ClassicalLanglands.BunBorel.Sanity
import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointWeight
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.SemidirectPoint
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRootDet.InducedLift
import Canon.Lemmas.ClassicalLanglands.SquareRootDet.RestrictionLink
import Canon.Lemmas.FurtherNotions.DetCohomology.BunMultiplicative
import Canon.Lemmas.FurtherNotions.DetCohomology.GLTwoProjectiveLine
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant.TrivialBundle
import Canon.Lemmas.FurtherNotions.SquareRootDet.Fibre

/-!
# Tests for the determinant bundles of the square root theorem

Over the curve `Spec k` a translation of the trivial bundle acts on these lines by the inverse of the
determinant of its action on the representation, to the power given by the rank of the twist. So
`det_G` is moved for a group that is not unimodular and fixed for a commutative one, its restriction
to the torus of `GL₂` is fixed and the line of `n` is moved. The restriction agrees with `det_G` at the induced bundle. In the
fibre at a torus bundle the automorphisms keep the fixed bundle, and the unipotent radical gives
automorphisms seen on `Bun_G`. For a reductive group its arrows are those of `Bun_{N,F}`, so the
induced torsors add nothing to it.

On the projective line, where there is cohomology in degree one, the lines are computed for `GL₂`,
with a square root of the canonical bundle as the twist. On every smooth projective curve the
formulas (1.3), (1.4) and (1.5) of the source hold.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  ClassicalLanglands ClassicalLanglands.Bun WithConv HopfAlgebra
open scoped TensorProduct

namespace ClassicalLanglands.SquareRootDetSanity

section General

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- For a commutative group translations fix `det_G` at a point. -/
theorem detAdjoint_translate_eq_of_cocomm [Coalgebra.IsCocomm k H]
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    (g : WithConv (H →ₐ[k] k)) :
    (detAdjoint H (pointCurve k)).map (translate g) =
      (detAdjoint H (pointCurve k)).map (𝟙 (pointFamily k H)) :=
  normalisedDet_map_translate_eq _ g (by
    rw [pointOp_of_coact_eq AdjointComoduleSanity.adjointComodule_cocommutative]
    exact LinearMap.det_id)

variable [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- On a curve `det_G` has invertible values and comparison isomorphisms. -/
theorem detAdjoint_curve
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    Scheme.Modules.IsLocallyFreeOfRank 1 ((detAdjoint H C).obj b) ∧
      IsIso ((detAdjoint H C).map φ) :=
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.IsInvertible.isVectorBundle fun _ =>
      ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  ⟨(isLineBundle_normalisedDet _ hO).isLocallyFree b,
    inferInstanceAs (IsIso ((normalisedDet _ _).map φ))⟩

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X)

/-- On a curve the restriction of `det_G` and the line of `n`, for a vector bundle `θ`, have
invertible values and comparison isomorphisms. -/
theorem detRestriction_radicalDet_curve {θ : C.left.Modules} (hθ : θ.IsVectorBundle)
    {a b : Bun C P.torusGroup} (φ : a ⟶ b) :
    (Scheme.Modules.IsLocallyFreeOfRank 1 ((P.detRestriction C).obj b) ∧
      IsIso ((P.detRestriction C).map φ)) ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 ((P.radicalDet C θ).obj b) ∧
      IsIso ((P.radicalDet C θ).map φ) :=
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.IsInvertible.isVectorBundle fun _ =>
      ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  ⟨⟨(isLineBundle_normalisedDet _ hO).isLocallyFree b,
    inferInstanceAs (IsIso ((normalisedDet _ _).map φ))⟩,
    (isLineBundle_normalisedDet _ hθ).isLocallyFree b,
    inferInstanceAs (IsIso ((normalisedDet _ _).map φ))⟩

end General

/-- The torsor `E` is induced from the torsor `F` along the homomorphism of groups given by `ϕ`:
there is an equivariant map from `F` to `E`. -/
def IsInduced {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
    [HopfAlgebra k K] (ϕ : H →ₐ[k] K) {Y : Over (Spec (CommRingCat.of k))}
    (F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) Y)
    (E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) : Prop :=
  ∃ h : F.tot ⟶ E.tot, h ≫ E.proj = F.proj ∧
    F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec ϕ) ≫ E.act

section Link

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}

/-- **The restriction is `det_G` at the induced bundle**: for a `T`-bundle and a `G`-bundle with
an equivariant map between them, the two values are isomorphic. -/
theorem detRestriction_iso_detAdjoint {S : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor P.torusGroup (C ⊗ S)} {F : SchemeTorsor P.ambientGroup (C ⊗ S)}
    (q : E.tot ⟶ F.tot) (hq : q ≫ F.proj = E.proj)
    (he : E.act ≫ q = lift (fst E.tot P.torusGroup ≫ q)
      (snd E.tot P.torusGroup ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) ≫
        F.act) :
    Nonempty ((detAdjoint H C).obj ⟨S, F⟩ ≅ (P.detRestriction C).obj ⟨S, E⟩) :=
  P.nonempty_detAdjoint_iso_detRestriction ⟨S, E⟩ F q hq he

/-- The restriction at a `T`-bundle is `det_G` at the `G`-bundle induced from it. -/
theorem detRestriction_iso_of_isInduced {S : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor P.torusGroup (C ⊗ S)} {F : SchemeTorsor P.ambientGroup (C ⊗ S)}
    (h : IsInduced (P.torus : H →ₐ[k] AddMonoidAlgebra k X) E F) :
    Nonempty ((detAdjoint H C).obj ⟨S, F⟩ ≅ (P.detRestriction C).obj ⟨S, E⟩) :=
  let ⟨_, hq, he⟩ := h
  detRestriction_iso_detAdjoint _ hq he

/-- The trivial bundles are an instance: the two lines agree there. -/
theorem detRestriction_iso_detAdjoint_trivial [Flat P.torusGroup.hom]
    [LocallyOfFinitePresentation P.torusGroup.hom] [Flat P.ambientGroup.hom]
    [LocallyOfFinitePresentation P.ambientGroup.hom] (S : Over (Spec (CommRingCat.of k))) :
    Nonempty ((detAdjoint H C).obj (BunSanity.trivialFamily S) ≅
      (P.detRestriction C).obj (BunSanity.trivialFamily S)) :=
  P.nonempty_detAdjoint_iso_detRestriction_trivial S

/-- A point of the torus fixes the restriction exactly when its image in `G` fixes `det_G`. -/
theorem detRestriction_translate_iff [Flat P.torusGroup.hom]
    [LocallyOfFinitePresentation P.torusGroup.hom] [Flat P.ambientGroup.hom]
    [LocallyOfFinitePresentation P.ambientGroup.hom] (s : Multiplicative X →* k) :
    (P.detRestriction (pointCurve k)).map
        (translate (toConv (AddMonoidAlgebra.lift k k X s))) =
      (P.detRestriction (pointCurve k)).map (𝟙 (pointFamily k (AddMonoidAlgebra k X))) ↔
    (detAdjoint H (pointCurve k)).map (translate (toConv (P.torusPoint s))) =
      (detAdjoint H (pointCurve k)).map (𝟙 (pointFamily k H)) := by
  have key : ∀ {B : Type u} [CommRing B] [HopfAlgebra k B]
      [Flat ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))).hom]
      [LocallyOfFinitePresentation ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))).hom]
      (V : FDComod.{u, u} k B) (g : WithConv (B →ₐ[k] k)),
      (normalisedDet V (pointModule k)).map (translate g) =
        (normalisedDet V (pointModule k)).map (𝟙 (pointFamily k B)) ↔
      LinearMap.det (pointOp V g) = 1 := fun V g =>
    ⟨fun h => by_contra fun hne => normalisedDet_map_translate_ne V g hne h,
      normalisedDet_map_translate_eq V g⟩
  refine (key _ _).trans ?_
  rw [pointOp_restrict]
  exact (key (adjointComodule k H) (toConv (P.torusPoint s))).symm

end Link

section Examples

variable (k : Type) [Field k] [IsAlgClosed k]

open HopfAlgebra.GLTwoBorelTorus in
/-- For `GL₂` the restriction of `det_G` is fixed by translations: the roots sum to zero. -/
theorem detRestriction_glTwo_translate_eq [Flat (glTwo k).torusGroup.hom]
    [LocallyOfFinitePresentation (glTwo k).torusGroup.hom]
    (s : Multiplicative (ℤ × ℤ) →* k) :
    ((glTwo k).detRestriction (pointCurve k)).map
        (translate (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s))) =
      ((glTwo k).detRestriction (pointCurve k)).map
        (𝟙 (pointFamily k (AddMonoidAlgebra k (ℤ × ℤ)))) :=
  normalisedDet_map_translate_eq _ _ (det_pointOp_adjoint s)

open HopfAlgebra.GLTwoBorelTorus in
/-- For `GL₂` the line of `n`, with trivial twist, is moved by a translation. -/
theorem radicalDet_glTwo_translate_ne [CharZero k] [Flat (glTwo k).torusGroup.hom]
    [LocallyOfFinitePresentation (glTwo k).torusGroup.hom] :
    ∃ s : Multiplicative (ℤ × ℤ) →* k,
      ((glTwo k).radicalDet (pointCurve k) (pointModule k)).map
          (translate (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s))) ≠
        ((glTwo k).radicalDet (pointCurve k) (pointModule k)).map
          (𝟙 (pointFamily k (AddMonoidAlgebra k (ℤ × ℤ)))) := by
  let u : kˣ := Units.mk0 (2 : k) two_ne_zero
  refine ⟨(Units.coeHom k).comp
    { toFun := fun p => u ^ p.toAdd.1
      map_one' := by simp
      map_mul' := fun p q => by simp [zpow_add] }, normalisedDet_map_translate_ne _ _ ?_⟩
  rw [det_pointOp_radicalComodule]
  simp [u]

open HopfAlgebra.GLTwoBorelTorus in
/-- With zero twist translations fix the line of `n`. -/
theorem radicalDet_zero_twist [Flat (glTwo k).torusGroup.hom]
    [LocallyOfFinitePresentation (glTwo k).torusGroup.hom] {θ : (pointCurve k).left.Modules}
    (hθ : IsZero θ) (g : WithConv (AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] k)) :
    ((glTwo k).radicalDet (pointCurve k) θ).map (translate g) =
      ((glTwo k).radicalDet (pointCurve k) θ).map
        (𝟙 (pointFamily k (AddMonoidAlgebra k (ℤ × ℤ)))) := by
  have h : twistedBundleMap (glTwo k).radicalComodule θ (translate g) =
      twistedBundleMap (glTwo k).radicalComodule θ
        (𝟙 (pointFamily k (AddMonoidAlgebra k (ℤ × ℤ)))) :=
    (isZero_twistedBundle (pointFamily k _) _ (isZero_perfectTwist hθ)).eq_of_tgt _ _
  exact congrArg (fun z => Scheme.Modules.tensorPullback _ _ _ ≫ Scheme.Modules.tensorMap
    (AlgebraicGeometry.detBaseChange _ _ ≫ AlgebraicGeometry.detCohomologyHom z) _) h

/-- Over the curve `Spec k` the automorphism `g` of the trivial `G`-bundle acts on the module `L` by
multiplication with `c`. -/
def ActsBy {k : Type} [Field k] {H : Type} [CommRing H] [HopfAlgebra k H]
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    (L : StackModule (Bun.toBase (C := pointCurve k)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    (g : WithConv (H →ₐ[k] k)) (c : k) : Prop :=
  L.map (translate g) = L.map (𝟙 (pointFamily k H)) ≫
    Scheme.Modules.scale _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)

open HopfAlgebra.GLTwoBorelTorus in
/-- **The weight of `R`.** For `GL₂` and a module `θ` of rank `r` on the curve `Spec k`, a point `s`
of the torus acts on `R` at the trivial bundle by `α(s)⁻ʳ`, where `α = (1, -1)` is the root of
`n`. -/
theorem radicalDet_weight [Flat (glTwo k).torusGroup.hom]
    [LocallyOfFinitePresentation (glTwo k).torusGroup.hom] {θ : (pointCurve k).left.Modules} {r : ℕ}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank r θ) (s : Multiplicative (ℤ × ℤ) →* k) {c : k} :
    ActsBy ((glTwo k).radicalDet (pointCurve k) θ) (toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s)) c ↔
      s (Multiplicative.ofAdd (1, -1)) ^ r * c = 1 := by
  rw [← det_pointOp_radicalComodule]
  exact normalisedDet_map_translate_iff hθ _ _

open HopfAlgebra.SemidirectWeights in
/-- **The weight of `det_G`.** For the group of triples with roots `1` and `2` on the curve `Spec k`,
a point `s` of the torus acts on `det_G` at the trivial bundle by `s⁻³`, the inverse of its
determinant on the Lie algebra. -/
theorem detAdjoint_weight [CharZero k]
    [Flat ((Spec (CommRingCat.of (CoordRing k ![1, 2]))).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation
      ((Spec (CommRingCat.of (CoordRing k ![1, 2]))).asOver (Spec (CommRingCat.of k))).hom]
    (s : Multiplicative ℤ →* k) {c : k} :
    ActsBy (detAdjoint (CoordRing k ![1, 2]) (pointCurve k))
        (toConv ((borelTorus k (w := ![1, 2]) (by decide)).torusPoint s)) c ↔
      s (Multiplicative.ofAdd 3) * c = 1 := by
  have h := normalisedDet_map_translate_iff (isLocallyFreeOfRank_pointModule k)
    (adjointComodule k (CoordRing k ![1, 2]))
    (toConv ((borelTorus k (w := ![1, 2]) (by decide)).torusPoint s)) (c := c)
  rw [det_pointOp_adjoint, Fin.prod_univ_two, ← map_mul, pow_one] at h
  exact h

open HopfAlgebra.SemidirectWeights in
/-- **The weight of the restriction.** For the same group `s` acts by `s⁻³` on the restriction of
`det_G` to the torus as well. -/
theorem detRestriction_weight [CharZero k]
    [Flat (borelTorus k (w := ![1, 2]) (by decide)).torusGroup.hom]
    [LocallyOfFinitePresentation (borelTorus k (w := ![1, 2]) (by decide)).torusGroup.hom]
    (s : Multiplicative ℤ →* k) {c : k} :
    ActsBy ((borelTorus k (w := ![1, 2]) (by decide)).detRestriction (pointCurve k))
        (toConv (AddMonoidAlgebra.lift k k ℤ s)) c ↔
      s (Multiplicative.ofAdd 3) * c = 1 := by
  have h := normalisedDet_map_translate_iff (isLocallyFreeOfRank_pointModule k)
    ((adjointComodule k (CoordRing k ![1, 2])).restrict
      (borelTorus k (w := ![1, 2]) (by decide)).torus.toCoalgHom)
    (toConv (AddMonoidAlgebra.lift k k ℤ s)) (c := c)
  rw [pointOp_restrict] at h
  refine h.trans ?_
  have e := det_pointOp_adjoint (k := k) (w := ![1, 2]) (by decide) s
  rw [Fin.prod_univ_two, ← map_mul] at e
  rw [pow_one]
  exact iff_of_eq (congrArg (· * c = 1) e)

open HopfAlgebra.SemidirectWeights in
/-- For the group of triples with roots `1` and `2`, which is not unimodular, a translation moves
`det_G` and its restriction to the torus. -/
theorem detAdjoint_detRestriction_translate_ne [CharZero k]
    [Flat ((Spec (CommRingCat.of (CoordRing k ![1, 2]))).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation
      ((Spec (CommRingCat.of (CoordRing k ![1, 2]))).asOver (Spec (CommRingCat.of k))).hom]
    [Flat (borelTorus k (w := ![1, 2]) (by decide)).torusGroup.hom]
    [LocallyOfFinitePresentation (borelTorus k (w := ![1, 2]) (by decide)).torusGroup.hom] :
    ∃ s : Multiplicative ℤ →* k,
      (detAdjoint (CoordRing k ![1, 2]) (pointCurve k)).map
          (translate (toConv ((borelTorus k (w := ![1, 2]) (by decide)).torusPoint s))) ≠
        (detAdjoint (CoordRing k ![1, 2]) (pointCurve k)).map
          (𝟙 (pointFamily k (CoordRing k ![1, 2]))) ∧
      ((borelTorus k (w := ![1, 2]) (by decide)).detRestriction (pointCurve k)).map
          (translate (toConv (AddMonoidAlgebra.lift k k ℤ s))) ≠
        ((borelTorus k (w := ![1, 2]) (by decide)).detRestriction (pointCurve k)).map
          (𝟙 (pointFamily k (AddMonoidAlgebra k ℤ))) := by
  let u : kˣ := Units.mk0 (2 : k) two_ne_zero
  refine ⟨(Units.coeHom k).comp
    { toFun := fun p => u ^ p.toAdd
      map_one' := by simp
      map_mul' := fun p q => by simp [zpow_add] }, ?_⟩
  refine (and_iff_left_of_imp fun h e => h ((detRestriction_translate_iff _).1 e)).2
    (normalisedDet_map_translate_ne _ _ ?_)
  rw [det_pointOp_adjoint]
  simp [u, Fin.prod_univ_two]
  norm_num

end Examples

section Fibre

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}

omit [Algebra.FiniteType k H] in
/-- An object of the fibre has a map from its `B`-bundle inducing the fixed `T`-bundle, and its
endomorphisms keep that map. -/
theorem exists_toFixed (F : SchemeTorsor P.torusGroup C) (x : P.BunFibreInduced F) :
    ∃ h : x.fst.bundle.torsor.tot ⟶ F.tot,
      BorelTorus.InducesTorusTorsor (fst C x.fst.bundle.base) x.fst.bundle.torsor F h ∧
        ∀ f : x ⟶ x, f.fst.bundle.map.hom ≫ h = h := by
  obtain ⟨a, b, i⟩ := x
  let φ : a.bundle ⟶ b.bundle := i.hom
  refine ⟨φ.map.hom ≫ b.toFixed, ⟨?_, ?_, ?_⟩, fun f => ?_⟩
  · rw [Category.assoc, b.induces.comp_proj, reassoc_of% φ.map.isPullback.w, whiskerLeft_fst]
  · have h := lift (fst a.bundle.torsor.tot P.torusGroup ≫ φ.map.hom)
      (snd a.bundle.torsor.tot P.torusGroup) ≫= b.induces.torus_equivariant
    rw [reassoc_of% φ.map.act_hom]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
      Category.assoc] at h ⊢
    exact h
  · have h := lift (fst a.bundle.torsor.tot P.radicalGroup ≫ φ.map.hom)
      (snd a.bundle.torsor.tot P.radicalGroup) ≫= b.induces.radical_invariant
    rw [reassoc_of% φ.map.act_hom]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc,
      Category.assoc] at h ⊢
    exact h
  · have hw : f.fst.bundle ≫ φ = φ ≫ f.snd.bundle := f.w
    have hm : f.fst.bundle.map.hom ≫ φ.map.hom = φ.map.hom ≫ f.snd.bundle.map.hom :=
      congrArg (fun m => m.map.hom) hw
    rw [reassoc_of% hm, f.snd.hom_toFixed]

/-- **The induced torsors add nothing**: for a reductive group an arrow of `Bun_{N,F}` lifts in
one way to the objects that carry induced torsors. -/
theorem existsUnique_arrow_lift [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {F : SchemeTorsor P.torusGroup C} {x y : P.BunFibreInduced F}
    (ψ : x.snd ⟶ y.snd) : ∃! f : x ⟶ y, f.snd = ψ := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  exact BorelTorus.existsUnique_bunFibreInduced_lift hinj hr ψ

/-- **The fibre misses nothing**: every object of `Bun_{N,F}` lies under one with induced
torsors. -/
theorem exists_fibreInduced [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {F : SchemeTorsor P.torusGroup C} (y : P.BunFixedTorus C F) :
    ∃ x : P.BunFibreInduced F, x.snd = y :=
  BorelTorus.exists_bunFibreInduced_snd_eq hG y

end Fibre

section MultiplicativeGroup

open ClassicalLanglands.MultiplicativeGroup

variable {k : Type} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}

/-- For the multiplicative group `B → T → B` is the identity. -/
theorem borelInclusion_torusInclusion :
    (borelTorus k).borelInclusion ≫ (borelTorus k).torusInclusion = 𝟙 _ := by
  refine Over.OverMorphism.ext ((Spec.map_comp _ _).symm.trans ?_)
  refine Eq.trans (congrArg Spec.map ?_) (Spec.map_id _)
  exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun c => rfl))

/-- For the multiplicative group an automorphism over the identity of a Borel bundle that keeps
the fixed torus bundle is the identity. -/
theorem fixedTorus_bundle_eq_id {F : SchemeTorsor (borelTorus k).torusGroup C}
    (b : (borelTorus k).BunFixedTorus C F) (f : b ⟶ b) (hb : f.bundle.base = 𝟙 _) :
    f.bundle = 𝟙 b.bundle := by
  have he : f.bundle.map.hom ≫ b.bundle.torsor.proj = 𝟙 _ ≫ b.bundle.torsor.proj := by
    rw [f.bundle.map.isPullback.w, hb, MonoidalCategory.whiskerLeft_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let m := b.bundle.torsor.isPullback.lift f.bundle.map.hom (𝟙 b.bundle.torsor.tot) he
  have h₁ : m ≫ b.bundle.torsor.act = f.bundle.map.hom := b.bundle.torsor.isPullback.lift_fst _ _ _
  have h₂ : m ≫ fst b.bundle.torsor.tot (borelTorus k).borelGroup = 𝟙 b.bundle.torsor.tot :=
    b.bundle.torsor.isPullback.lift_snd _ _ _
  let t : b.bundle.torsor.tot ⟶ (borelTorus k).torusGroup :=
    (m ≫ snd b.bundle.torsor.tot (borelTorus k).borelGroup) ≫ (borelTorus k).borelInclusion
  have hm : lift (𝟙 b.bundle.torsor.tot) (t ≫ (borelTorus k).torusInclusion) = m := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (lift_fst _ _).trans h₂.symm
    · refine (lift_snd _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg ((m ≫ snd _ _) ≫ ·) borelInclusion_torusInclusion).trans (Category.comp_id _)
  have h₃ : lift b.toFixed t ≫ F.act = b.toFixed := by
    have h := lift (𝟙 b.bundle.torsor.tot) t ≫= b.induces.torus_equivariant
    simp only [comp_lift_assoc, lift_fst_assoc, Category.id_comp, lift_fst, lift_snd_assoc,
      lift_snd] at h
    rw [hm, reassoc_of% h₁, f.hom_toFixed] at h
    exact h.symm
  have h₄ : lift b.toFixed t =
      lift b.toFixed (1 : b.bundle.torsor.tot ⟶ (borelTorus k).torusGroup) :=
    F.isPullback.hom_ext (h₃.trans (F.action.act_one_point b.toFixed).symm)
      ((lift_fst _ _).trans (lift_fst _ _).symm)
  have ht : t = 1 := by simpa using h₄ =≫ snd _ _
  have h₅ : t ≫ (borelTorus k).torusInclusion = 1 := by
    have : IsMonHom (borelTorus k).borelInclusion :=
      BunBorelSanity.isMonHom_specMap (k := k) (A := AddMonoidAlgebra k ℤ)
        (B := AddMonoidAlgebra k ℤ ⧸ (borelTorus k).borel)
        (Bialgebra.Quotient.mkBialgHom (borelTorus k).borel)
    have h1 : (1 : b.bundle.torsor.tot ⟶ (borelTorus k).borelGroup) ≫
          (borelTorus k).borelInclusion =
        (1 : b.bundle.torsor.tot ⟶ (borelTorus k).torusGroup) := MonObj.one_comp _
    rw [ht, ← h1]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) borelInclusion_torusInclusion).trans (Category.comp_id _))
  refine Bun.Hom.ext' hb ?_
  show f.bundle.map.hom = 𝟙 b.bundle.torsor.tot
  rw [← h₁, ← hm, h₅]
  exact b.bundle.torsor.action.act_one_point _

/-- For the multiplicative group, whose unipotent radical is trivial, the automorphisms of an
object of the fibre over the identity are seen as identities on `Bun_G`. -/
theorem toBunGroup_automorphism_eq_id (F : SchemeTorsor (borelTorus k).torusGroup C)
    (x : (borelTorus k).BunFibreInduced F) (f : x ⟶ x)
    (hf : ((BorelTorus.BunFibreInduced.toBunGroup (borelTorus k) F).map f).base = 𝟙 _) :
    (BorelTorus.BunFibreInduced.toBunGroup (borelTorus k) F).map f = 𝟙 _ := by
  have hb : f.fst.bundle.base = 𝟙 _ := f.fst.group_base.symm.trans hf
  let φ : x.fst.bundle ⟶ x.snd.bundle := x.iso.hom
  have : IsIso φ := inferInstanceAs (IsIso x.iso.hom)
  have hw : f.fst.bundle ≫ φ = φ ≫ f.snd.bundle := f.w
  have hb' : f.snd.bundle.base = 𝟙 _ := by
    have h : IsIso φ.base := inferInstanceAs (IsIso (Bun.toBase.map φ))
    rw [← cancel_epi φ.base, Category.comp_id]
    exact (congrArg Bun.Hom.base hw).symm.trans
      ((congrArg (· ≫ φ.base) hb).trans (Category.id_comp _))
  rw [fixedTorus_bundle_eq_id x.snd f.snd hb', Category.comp_id] at hw
  have h1 : f.fst.bundle = 𝟙 _ := (cancel_mono φ).1 (hw.trans (Category.id_comp φ).symm)
  have h2 : f.fst = 𝟙 x.fst := BunBorelSanity.hom_ext_of_bundle (k := k) f.fst (𝟙 x.fst) h1
  exact congrArg (fun m : x.fst ⟶ x.fst => m.group) h2

end MultiplicativeGroup

namespace GLTwoFibre

open HopfAlgebra.BorelTorusSanity HopfAlgebra.BunBorelSanity HopfPoint

variable (k : Type) [Field k] [IsAlgClosed k] [Flat (glTwo k).ambientGroup.hom]
  [LocallyOfFinitePresentation (glTwo k).ambientGroup.hom]

/-- The trivial bundles form an object of the fibre at the trivial torus bundle. -/
def example₀ (C S : Over (Spec (CommRingCat.of k))) :
    (glTwo k).BunFibreInduced (SchemeTorsor.trivial (glTwo k).torusGroup C) :=
  ⟨trivialInduced k C S, trivialFixedTorus k C S, Iso.refl _⟩

/-- A map of test schemes gives a map of the trivial objects. -/
def exampleMap {C S' S : Over (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    example₀ k C S' ⟶ example₀ k C S :=
  ⟨trivialInducedMap k g, ⟨BunSanity.trivialFamilyMap g, by
    show lift (fst (C ⊗ S') (glTwo k).borelGroup ≫ (C ◁ g)) (snd _ _) ≫
        lift (fst (C ⊗ S) _ ≫ fst C S) (snd (C ⊗ S) _ ≫ projHom k) =
      lift (fst (C ⊗ S') _ ≫ fst C S') (snd (C ⊗ S') _ ≫ projHom k)
    apply CartesianMonoidalCategory.hom_ext <;> simp⟩,
    (Category.comp_id (BunSanity.trivialFamilyMap g : (BunSanity.trivialFamily S' :
      Bun C (glTwo k).borelGroup) ⟶ _)).trans (Category.id_comp _).symm⟩

/-- Its image on `Bun_G` is the trivial family. -/
theorem toBunGroup_obj (C S : Over (Spec (CommRingCat.of k))) :
    (BorelTorus.BunFibreInduced.toBunGroup (glTwo k) _).obj (example₀ k C S) =
      BunSanity.trivialFamily S :=
  rfl

/-- On maps of test schemes it is the map of trivial families. -/
theorem toBunGroup_map {C S' S : Over (Spec (CommRingCat.of k))} (g : S' ⟶ S) :
    (BorelTorus.BunFibreInduced.toBunGroup (glTwo k) _).map (exampleMap k (C := C) g) =
      (BunSanity.trivialFamilyMap g :
        (BunSanity.trivialFamily S' : Bun C (glTwo k).ambientGroup) ⟶ BunSanity.trivialFamily S) :=
  rfl

/-- Left multiplication by a non-trivial point of the torus is no automorphism in the fibre. -/
theorem hom_ne_leftMul (C S : Over (Spec (CommRingCat.of k)))
    (t : C ⊗ S ⟶ (glTwo k).torusGroup) (ht : t ≠ 1) (f : example₀ k C S ⟶ example₀ k C S) :
    f.fst.bundle.map.hom ≠ (leftMul (P := glTwo k) (t ≫ (glTwo k).torusInclusion)).hom := by
  have hw : f.fst.bundle = f.snd.bundle :=
    ((Category.comp_id f.fst.bundle).symm.trans f.w).trans (Category.id_comp f.snd.bundle)
  rw [hw]
  exact fixedTorus_hom_ne_leftMul k C S t ht f.snd

end GLTwoFibre

/-- The translation by a point other than the unit is not the identity. -/
theorem translate_ne_id {k : Type} [Field k] {H : Type} [CommRing H] [HopfAlgebra k H]
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    {g : WithConv (H →ₐ[k] k)} (hg : g ≠ 1) : translate g ≠ 𝟙 (pointFamily k H) := fun h => by
  refine hg (Spec.mapMulEquiv.injective ?_)
  rw [map_one]
  have h0 : (translate g).map.hom = 𝟙 (pointFamily k H).torsor.tot :=
    congrArg (fun m : pointFamily k H ⟶ pointFamily k H => m.map.hom) h
  let pr := snd (pointCurve k ⊗ Bun.pointBase k)
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
  have h1 : lift (pointSection k) 1 ≫ ((fst _ _ ≫ Bun.constantPoint g) * pr) = 1 :=
    ((congrArg (lift (pointSection k) 1 ≫ ·) (lift_snd _ _).symm).trans
      (congrArg (fun m => lift (pointSection k) 1 ≫ m ≫ pr) h0)).trans
      ((congrArg (lift (pointSection k) 1 ≫ ·) (Category.id_comp pr)).trans (lift_snd _ _))
  simpa [pr, pointSection, Bun.constantPoint, MonObj.comp_mul] using h1

/-- Composition of a point with a map of algebras, as morphisms of schemes. -/
theorem mapMulEquiv_comp {k : Type} [Field k] {A B : Type} [CommRing A] [Bialgebra k A]
    [CommRing B] [Bialgebra k B] (g : A →ₐ[k] k) (f : B →ₐ[k] A) :
    Spec.mapMulEquiv (toConv (g.comp f)) =
      Spec.mapMulEquiv (toConv g) ≫
        (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of k)) :=
  Over.OverMorphism.ext ((congrArg Spec.map (CommRingCat.ofHom_comp f.toRingHom g.toRingHom)).trans
    (Spec.map_comp _ _))

namespace GLTwoFibre

open HopfAlgebra.BorelTorusSanity HopfAlgebra.BunBorelSanity HopfPoint

variable (k : Type) [Field k] [IsAlgClosed k] [Flat (glTwo k).ambientGroup.hom]
  [LocallyOfFinitePresentation (glTwo k).ambientGroup.hom]

/-- A point of `N` translates the trivial objects by an automorphism. -/
theorem exists_translateAutomorphism (gN : (G k ⧸ (glTwo k).radical) →ₐ[k] k) :
    ∃ f : example₀ k (pointCurve k) (Bun.pointBase k) ⟶ example₀ k (pointCurve k) (Bun.pointBase k),
      (BorelTorus.BunFibreInduced.toBunGroup (glTwo k) _).map f =
        translate (toConv ((gN.comp
          (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1)).comp
            (Ideal.Quotient.mkₐ k (glTwo k).borel))) := by
  let gB := gN.comp (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1)
  have hB : Spec.mapMulEquiv (toConv gB) =
      Spec.mapMulEquiv (toConv gN) ≫ (glTwo k).radicalInclusion := mapMulEquiv_comp gN _
  have hG : Spec.mapMulEquiv (toConv (gB.comp (Ideal.Quotient.mkₐ k (glTwo k).borel))) =
      Spec.mapMulEquiv (toConv gB) ≫ (glTwo k).borelInclusion := mapMulEquiv_comp gB _
  have := isMonHom_borelMap (glTwo k) (projection k)
  have : IsMonHom (glTwo k).borelInclusion := isMonHom_specMap (k := k) (A := G k)
    (B := G k ⧸ (glTwo k).borel) (Bialgebra.Quotient.mkBialgHom (glTwo k).borel)
  have hT : Bun.constantPoint (toConv gB) ≫ projHom k = 1 := by
    simp [Bun.constantPoint, hB, radicalInclusion_projHom]
  have hI : Bun.constantPoint (toConv gB) ≫ (glTwo k).borelInclusion =
      Bun.constantPoint (toConv (gB.comp (Ideal.Quotient.mkₐ k (glTwo k).borel))) := by
    simp [Bun.constantPoint, hG]
  let T := BunSanity.trivialFamily (C := pointCurve k) (G := (glTwo k).torusGroup) (Bun.pointBase k)
  let fI : trivialInduced k (pointCurve k) (Bun.pointBase k) ⟶
      trivialInduced k (pointCurve k) (Bun.pointBase k) :=
    { bundle := translate (toConv gB)
      torus := 𝟙 T
      group := translate (toConv (gB.comp (Ideal.Quotient.mkₐ k (glTwo k).borel)))
      torus_base := rfl
      group_base := rfl
      hom_toTorus := by
        show lift (fst (pointCurve k ⊗ Bun.pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
            ((fst _ _ ≫ Bun.constantPoint (toConv gB)) * snd _ _) ≫
            lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ projHom k) =
          lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ projHom k) ≫ 𝟙 _
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp, hT]
      hom_toGroup := by
        show lift (fst (pointCurve k ⊗ Bun.pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
            ((fst _ _ ≫ Bun.constantPoint (toConv gB)) * snd _ _) ≫
            lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ (glTwo k).borelInclusion) =
          lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ (glTwo k).borelInclusion) ≫
            lift (fst (pointCurve k ⊗ Bun.pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
              ((fst _ _ ≫ Bun.constantPoint
                (toConv (gB.comp (Ideal.Quotient.mkₐ k (glTwo k).borel)))) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp, hI] }
  let fF : trivialFixedTorus k (pointCurve k) (Bun.pointBase k) ⟶
      trivialFixedTorus k (pointCurve k) (Bun.pointBase k) := ⟨translate (toConv gB), by
    show lift (fst (pointCurve k ⊗ Bun.pointBase k) _ ≫ (pointCurve k ◁ 𝟙 _))
        ((fst _ _ ≫ Bun.constantPoint (toConv gB)) * snd _ _) ≫
        lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ projHom k) =
      lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ projHom k)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp, hT]⟩
  exact ⟨⟨fI, fF, (Category.comp_id (translate (toConv gB))).trans
    (Category.id_comp (translate (toConv gB))).symm⟩, rfl⟩

end GLTwoFibre

open HopfAlgebra.BorelTorusSanity HopfPoint in
/-- For `GL₂` the unipotent radical gives automorphisms in the fibre that are seen on `Bun_G`. -/
theorem exists_automorphism (k : Type) [Field k] [IsAlgClosed k] :
    ∃ (P : BorelTorus k (k ⊗[k] GLTwo k) (ℤ × ℤ))
      (F : SchemeTorsor P.torusGroup (pointCurve k)) (x : P.BunFibreInduced F) (f : x ⟶ x),
      ((BorelTorus.BunFibreInduced.toBunGroup P F).map f).base = 𝟙 _ ∧
        (BorelTorus.BunFibreInduced.toBunGroup P F).map f ≠ 𝟙 _ := by
  have := locallyOfFinitePresentation_asOver (k := k) (H := G k)
  let M : Fin 2 → Fin 2 → k := fun i j => if i = 1 ∧ j = 0 then 0 else 1
  let gG : G k →ₐ[k] k := Algebra.TensorProduct.lift (Algebra.ofId k k)
    (GLTwo.lift M (by simp [M])) fun _ _ => Commute.all _ _
  have hx : ∀ i j, gG ((1 : k) ⊗ₜ[k] GLTwo.x i j) = M i j := fun i j => by simp [gG]
  have hN : ∀ a ∈ (glTwo k).radical, gG a = 0 := fun a ha => by
    refine (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_) :
      upperUnipotent k ≤ RingHom.ker gG) ha
    rintro _ (rfl | rfl | rfl) <;>
      simp [TensorProduct.tmul_sub, hx, M, ← Algebra.TensorProduct.one_def]
  obtain ⟨f, hf⟩ := GLTwoFibre.exists_translateAutomorphism k
    (Ideal.Quotient.liftₐ _ gG hN)
  refine ⟨glTwo k, _, GLTwoFibre.example₀ k (pointCurve k) (Bun.pointBase k), f,
    (congrArg Bun.Hom.base hf).trans rfl, fun h => translate_ne_id ?_ (hf.symm.trans h)⟩
  intro h1
  have h2 : gG ((1 : k) ⊗ₜ[k] GLTwo.x 0 1) = 0 :=
    (congrArg (fun g : WithConv (G k →ₐ[k] k) => g.ofConv ((1 : k) ⊗ₜ[k] GLTwo.x 0 1)) h1).trans
      (by simp [AlgHom.convOne_def, GLTwo.counit_x])
  simp [hx, M] at h2

/-! ### Values on the projective line -/

section ProjectiveLine

open HopfAlgebra.GLTwoBorelTorus
open Scheme (LineClass)

variable {k : Type} [Field k] [IsAlgClosed k] {S : Over (Spec (.of k))}
  {θ : (projectiveLine k).left.Modules}

/-- On `ℙ¹ × S`, the line bundle of the root of `n` at the family `F` of torus bundles of `GL₂` is
`θ⁻ⁿ ⊠ N`, for a line bundle `N` on `S` of class `c`. -/
def HasRootLine (hθ : θ.IsInvertible) (c : S.left.LineClass) (n : ℤ)
    (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)) : Prop :=
  ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
    LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c * LineClass.pullback
      (pullback.fst (projectiveLine k).hom S.hom) (LineClass.mk θ hθ) ^ (-n)

variable [CharZero k] {hθ : θ.IsInvertible}
  (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom))

include hω

/-- **`det_G` on the projective line.** Let `θ` be a square root of the canonical bundle and `c` the
class of a line bundle `N` on a base. There is a family `E` of `GL₂`-bundles, induced from a family
`F` of torus bundles with root line `θ⁻ⁿ ⊠ N`, at which `det_G` is `N²ⁿ`. There `Lie GL₂` becomes
`O² ⊕ O(n) ⊠ N ⊕ O(-n) ⊠ N⁻¹`; for `n ≥ 2` the last summand has cohomology in degree one, and the
determinant of the cohomology in degree zero is `Nⁿ⁺¹`. -/
theorem exists_detAdjoint_projectiveLine (c : S.left.LineClass) (n : ℤ) :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S))
      (E : SchemeTorsor (glTwo k).ambientGroup (projectiveLine k ⊗ S)), HasRootLine hθ c n F ∧
      (∃ h : F.tot ⟶ E.tot, h ≫ E.proj = F.proj ∧ F.act ≫ h = lift (fst _ _ ≫ h)
        (snd _ _ ≫ algHomEquivSpec ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫
          E.act) ∧
      ∃ hD, LineClass.mk ((detAdjoint (G k) (projectiveLine k)).obj ⟨S, E⟩) hD = c ^ (2 * n) := by
  obtain ⟨F, hF⟩ := FurtherNotions.exists_rootLine (hθ := hθ) c n
  obtain ⟨E, h, hp, ha⟩ := FurtherNotions.exists_induced_glTwo F
  exact ⟨F, E, hF, ⟨h, hp, ha⟩, FurtherNotions.mk_adjoint_glTwo_projectiveLine hω hF hp ha⟩

/-- At every `GL₂`-bundle `E` induced from a family of torus bundles with root line `θ⁻ⁿ ⊠ N` the
value of `det_G` is `N²ⁿ`. -/
theorem detAdjoint_projectiveLine {c : S.left.LineClass} {n : ℤ}
    {F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)} (hF : HasRootLine hθ c n F)
    {E : SchemeTorsor (glTwo k).ambientGroup (projectiveLine k ⊗ S)}
    (hE : IsInduced ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) F E) :
    ∃ hD, LineClass.mk ((detAdjoint (G k) (projectiveLine k)).obj ⟨S, E⟩) hD = c ^ (2 * n) :=
  let ⟨_, hp, ha⟩ := hE
  FurtherNotions.mk_adjoint_glTwo_projectiveLine hω hF hp ha

/-- **`R` on the projective line.** For a square root `θ` of the canonical bundle, `R` is `Nⁿ` at
every family `F` of torus bundles of `GL₂` with root line `θ⁻ⁿ ⊠ N`: half the exponent of `det_G`.
-/
theorem radicalDet_projectiveLine {c : S.left.LineClass} {n : ℤ}
    {F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)} (hF : HasRootLine hθ c n F) :
    ∃ hD, LineClass.mk (((glTwo k).radicalDet (projectiveLine k) θ).obj ⟨S, F⟩) hD = c ^ n := by
  obtain ⟨hD, hd⟩ := FurtherNotions.mk_radical_glTwo_projectiveLine hω hF hθ (zpow_one _).symm
  exact ⟨hD, hd.trans (by rw [add_sub_cancel_right])⟩

end ProjectiveLine

/-! ### The formulas of the source -/

section Source

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The value of `det_G` at `P` is the determinant of cohomology of `ad P`, divided by that of
`ad P₀` for the trivial bundle `P₀`. -/
theorem detAdjoint_obj_iso
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Nonempty ((detAdjoint H C).obj P ≅
      Scheme.Modules.tensorObj (detCohomology C.hom P.base P.torsor.adjointBundle)
        ((Scheme.Modules.pullback P.base.hom).obj (Scheme.Modules.dual
          (detCohomology C.hom (trivialPoint C _).base
            (trivialPoint C ((Spec (CommRingCat.of H)).asOver
              (Spec (CommRingCat.of k)))).torsor.adjointBundle)))) :=
  FurtherNotions.NormalisedDet.nonempty_adjoint_iso P

/-- **Normalisation.** At a family of bundles with a section, such as the trivial bundle, `det_G` is
the trivial line. The constant factor changes `P ↦ D(g_P)` only up to isomorphism. -/
theorem detAdjoint_normalised :
    (∀ {P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
        {σ : C ⊗ P.base ⟶ P.torsor.tot}, σ ≫ P.torsor.proj = 𝟙 _ →
      Nonempty ((detAdjoint H C).obj P ≅ Scheme.Modules.structureModule P.base.left)) ∧
      Nonempty (detAdjoint H C ≅
        detCohomologyModule (adjointComodule k H) (Scheme.Modules.structureModule C.left)) :=
  have hO := (Scheme.Modules.isInvertible_unit C.left).isVectorBundle
  ⟨fun hσ ↦ FurtherNotions.NormalisedDet.nonempty_value_iso_of_section hσ hO _,
    FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule hO _⟩

/-- **Formula (1.3).** Let `Lie G` be, under a homomorphism `M → G`, the sum of `Lie M` and two
representations `n`, `n'`. At a `G`-bundle `E` induced from an `M`-bundle `F` the line `det_G` is
`det_M` at `F` times the normalised determinants of cohomology of `n_F` and `n'_F`. -/
theorem detAdjoint_induced {K : Type u} [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    {ϕ : H →ₐc[k] K} {n n' : FDComod.{u, u} k K}
    (e : (adjointComodule k H).restrict ϕ.toCoalgHom ≅
      FDComod.prod (adjointComodule k K) (FDComod.prod n n')) {S : Over (Spec (.of k))}
    {F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    {h : F.tot ⟶ E.tot} (hproj : h ≫ E.proj = F.proj)
    (hact : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec (ϕ : H →ₐ[k] K)) ≫ E.act) :
    Nonempty ((detAdjoint H C).obj ⟨S, E⟩ ≅ ((detAdjoint K C).tensor
      ((normalisedDet n (Scheme.Modules.structureModule C.left)).tensor
        (normalisedDet n' (Scheme.Modules.structureModule C.left)))).obj ⟨S, F⟩) :=
  FurtherNotions.nonempty_normalisedDet_induced_iso ϕ hproj hact
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle e

/-- Formula (1.3) at an induced bundle: `det_G` at `E` is `det_M` at `F` times the determinants of
`n_F` and `n'_F`. -/
theorem detAdjoint_of_isInduced {K : Type u} [CommRing K] [HopfAlgebra k K]
    [Algebra.FiniteType k K] {ϕ : H →ₐc[k] K} {n n' : FDComod.{u, u} k K}
    (e : (adjointComodule k H).restrict ϕ.toCoalgHom ≅
      FDComod.prod (adjointComodule k K) (FDComod.prod n n')) {S : Over (Spec (.of k))}
    {F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    (h : IsInduced (ϕ : H →ₐ[k] K) F E) :
    Nonempty ((detAdjoint H C).obj ⟨S, E⟩ ≅ ((detAdjoint K C).tensor
      ((normalisedDet n (Scheme.Modules.structureModule C.left)).tensor
        (normalisedDet n' (Scheme.Modules.structureModule C.left)))).obj ⟨S, F⟩) :=
  let ⟨_, hproj, hact⟩ := h
  detAdjoint_induced e hproj hact

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)

include hG

/-- **`det_G` is constant along `Bun_{N,F}`**: its pullback there is the constant line with fibre
the value at `F` of its restriction to `Bun_T`. -/
theorem detAdjoint_fibre_iso (F : SchemeTorsor P.torusGroup C) :
    Nonempty ((detAdjoint H C).pullback (BorelTorus.BunFibreInduced.toBunGroup P F) ≅
      StackModule.const _ ((P.detRestriction C).obj (ofTorsor F))) :=
  FurtherNotions.nonempty_detAdjoint_fibre_iso hG P C F

/-- **The square root of the source.** For a square root `θ` of the canonical bundle the lines (1.4)
of `n` and (1.5) of its dual agree, and their product is the restriction of `det_G`. -/
theorem radicalDet_squareRoot {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    Nonempty (P.radicalDet C θ ≅ normalisedDet P.radicalComodule.dual θ) ∧
      Nonempty ((P.radicalDet C θ).tensor (P.radicalDet C θ) ≅ P.detRestriction C) := by
  obtain ⟨e⟩ := FurtherNotions.NormalisedDet.nonempty_dual_iso hθ P.radicalComodule hω
  obtain ⟨t⟩ := FurtherNotions.NormalisedDet.nonempty_tensor_dual_iso hθ P.radicalComodule
  obtain ⟨i⟩ := FurtherNotions.nonempty_normalisedDet_adjoint_restrict_iso (C := C) P hG
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle
  exact ⟨⟨e.symm⟩, ⟨StackModule.tensorIsoOfIso (Iso.refl _) e.symm ≪≫ t.symm ≪≫ i.symm⟩⟩

end Source

end ClassicalLanglands.SquareRootDetSanity

end
