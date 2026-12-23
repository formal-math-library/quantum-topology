import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.TorsorPoints
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TorsorsOfPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.NaturalFamilies
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorLineClass
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# Torsors on a scheme and its maps to a classifying stack

A torsor of the multiplicative group on a scheme gives torsors over the points of the scheme and so
a map from these points to the classifying stack.  If the scheme is separated, every such map comes
from a torsor, and torsors that give homotopic maps are isomorphic.

## Main definitions

* `torsorMap ψ P`: the class of the map that the torsor `P` gives.

## Main results

* `DerivedGeometry.TorsorValues.isWeakEquivalence_fibre`: the fibres of the classifying stack.
* `exists_torsorMap_eq`: every map comes from a torsor.
* `nonempty_mapOver_of_torsorMap_eq`: the torsor is determined.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry SatakeTheory.DerivedFoundations DerivedGeometry.ClassicalPrestack
  AlgebraicGeometry DerivedGeometry.TorsorValues

open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

noncomputable section

namespace DerivedGeometry.TorsorValues

section

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **The fibres of the classifying stack over ordinary algebras are the groupoids of torsors.** -/
theorem isWeakEquivalence_fibre (hη : IsClassifyingStack k H η)
    (ψ : (torsors k H).animatedPoints ⟶ Z.obj)
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left) (A : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence
      (pullback.map (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
        Z.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  have hP := (torsors k H).leftFibrations_pointsProjection
  have hQ : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints hη.1
  have := hP.innerFibration
  have := hQ.innerFibration
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u + 1} 0
  let a : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) := SSet.const (nerveEquiv.symm A)
  have ha : a ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) :=
    SSet.const_comp _ _
  have sq := IsPullback.of_hasPullback Z.obj.hom (SSet.const (X := Δ[0])
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)))
  have hcl := isPullback_classicalPoints (Y := Z.obj)
  let i := hcl.lift (pullback.fst Z.obj.hom _) (pullback.snd _ (SSet.const (X := Δ[0])
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≫ a)
    (by rw [Category.assoc, ha]; exact pullback.condition)
  have sq' : IsPullback i (pullback.snd _ _) (classicalPointsProjection Z.obj) a :=
    IsPullback.of_right (by rw [hcl.lift_fst, ha]; exact sq) (hcl.lift_snd _ _ _) hcl
  have := InfinityCat.kanComplex_fibre_of_leftFibration hP (nerveEquiv.symm A)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hη.1
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  refine (SSet.isEquivalence_iff_isWeakEquivalence _).1
    ((isEquivalenceOver_torsors hη ψ hψ).isEquivalence_baseChange
      (IsPullback.of_hasPullback _ a) sq' ?_ ?_)
  · refine hcl.hom_ext ?_ ?_
    · rw [Category.assoc, hcl.lift_fst]
      exact (pullback.lift_fst _ _ _).trans ((congrArg (pullback.fst _ a ≫ ·)
        (toClassicalPoints_inclusion ψ).symm).trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, hcl.lift_snd]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans ?_)
      exact pullback.condition.symm.trans ((congrArg (pullback.fst _ a ≫ ·)
        (toClassicalPoints_projection ψ).symm).trans (Category.assoc _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K : Type (u + 1)} [Category.{u} K] {D : K ⥤ CommAlgCat.{u} k}
  {G₀ G₁ : K ⥤ LocallyTrivialTorsor k H} {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D}

/-- Maps of sections of torsors are isomorphisms. -/
theorem isGroupoid_sections : IsGroupoid (Sections H D) := ⟨fun {s t} f => by
  have hi : ∀ z, IsIso (f.app.app z) := fun z => by
    let g := AsSmall.down.map (f.app.app z)
    have : IsIso ((torsors k H).p.map g) := by
      have : IsIso ((torsors k H).smallProjection.map (f.app.app z)) := by
        rw [f.w z]
        infer_instance
      exact inferInstanceAs (IsIso (AsSmall.down.map
        ((torsors k H).smallProjection.map (f.app.app z))))
    have := (torsors k H).isStronglyCocartesian g
    have : IsIso g := Functor.IsStronglyCocartesian.isIso_of_base_isIso (torsors k H).p
      ((torsors k H).p.map g) g
    exact inferInstanceAs (IsIso (AsSmall.up.map g))
  have := NatIso.isIso_of_isIso_app f.app
  refine ⟨⟨inv f.app, fun z => ?_⟩, SectionCat.Hom.ext (IsIso.hom_inv_id _),
    SectionCat.Hom.ext (IsIso.inv_hom_id _)⟩
  rw [NatIso.isIso_inv_app, Functor.map_inv]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [f.w z, eqToHom_trans, eqToHom_refl]⟩

end DerivedGeometry.TorsorValues

namespace LanglandsSpectral.RankOne.LineBundleMaps

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Infinite k]
  [Algebra.Smooth k H] {Y : Over (Spec (CommRingCat.of k))}
  {P P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- **A map of the torsors at the points over the algebras comes from a map of torsors.** -/
theorem exists_mapOver_of_natTrans (θ : pointTorsors P ⟶ pointTorsors P')
    (hθ : ∀ a, (θ.app a).base = 𝟙 _) : Nonempty (MapOver (𝟙 Y) P' P) := by
  let a : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (_ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P'.tot), SchemePoint Y :=
    fun T _ _ w => ⟨CommAlgCat.of k T, w ≫ P'.proj⟩
  have hid : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P'.tot),
      algHomEquivSpec (AlgHom.id k T) ≫ affinePoint (a T w) = w ≫ P'.proj := fun w =>
    (congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)
  choose χ hχ hχι using fun (T : Type u) (i : CommRing T) (j : Algebra k T)
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P'.tot) =>
    (pointRestriction P' (a T w)).exists_point_eq w (hid w)
  let φ : ∀ b : SchemePoint Y, HopfAlgebra.AffineTorsor.Hom (AlgHom.id k b.1)
      (pointRestriction P b).torsor (pointRestriction P' b).torsor := fun b =>
    ⟨(θ.app b).map.toAlgHom, (θ.app b).map.isEquivariant, fun s =>
      ((θ.app b).map.map_algebraMap s).trans (congrArg
        (algebraMap _ (pointRestriction P' b).torsor.A)
          (congrArg (fun g : b.1 ⟶ b.1 => g.hom s) (hθ b)))⟩
  -- the value at a point does not depend on the piece through which it is read
  have key : ∀ (b : SchemePoint Y) (T : Type u) [CommRing T] [Algebra k T]
      (ω : (pointRestriction P' b).torsor.A →ₐ[k] T)
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P'.tot)
      (_ : algHomEquivSpec ω ≫ (pointRestriction P' b).point = w),
      algHomEquivSpec (χ T _ _ w) ≫ algHomEquivSpec (φ (a T w)).toAlgHom ≫
        (pointRestriction P (a T w)).point =
      algHomEquivSpec ω ≫ algHomEquivSpec (φ b).toAlgHom ≫ (pointRestriction P b).point := by
    intro b T _ _ ω w hω
    let f : b ⟶ a T w := ⟨CommAlgCat.ofHom
      (ω.comp (IsScalarTower.toAlgHom k b.1 (pointRestriction P' b).torsor.A)), by
        change algHomEquivSpec (ω.comp _) ≫ affinePoint b = w ≫ P'.proj
        rw [algHomEquivSpec_comp_assoc, ← (pointRestriction P' b).point_proj, ← hω,
          Category.assoc]⟩
    have h₁ : (χ T _ _ w).comp (existsUnique_pointHom P' f).exists.choose.toAlgHom = ω := by
      refine (pointRestriction P' b).point_ext ?_ ?_
      · rw [algHomEquivSpec_comp_assoc, (existsUnique_pointHom P' f).exists.choose_spec, hχ, hω]
      · refine AlgHom.ext fun s => ?_
        refine (congrArg (χ T _ _ w)
          ((existsUnique_pointHom P' f).exists.choose.map_algebraMap s)).trans ?_
        exact DFunLike.congr_fun (hχι T _ _ w) (f.1.hom s)
    have h₂ : (θ.app (a T w)).map.toAlgHom.comp
        (existsUnique_pointHom P f).exists.choose.toAlgHom =
        (existsUnique_pointHom P' f).exists.choose.toAlgHom.comp (θ.app b).map.toAlgHom :=
      congrArg (fun z => z.map.toAlgHom) (θ.naturality f)
    rw [← (existsUnique_pointHom P f).exists.choose_spec, ← algHomEquivSpec_comp_assoc,
      ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine congrArg (algHomEquivSpec · ≫ _) ?_
    rw [AlgHom.comp_assoc]
    refine (congrArg (χ T _ _ w).comp h₂).trans ?_
    rw [← AlgHom.comp_assoc, h₁]
  obtain ⟨q, hq⟩ := exists_hom_affinePoints (W := P'.tot) (Z := P.tot)
    (fun T i j w => algHomEquivSpec (χ T i j w) ≫ algHomEquivSpec (φ (a T w)).toAlgHom ≫
      (pointRestriction P (a T w)).point) fun {T T'} _ _ _ _ ψ w => by
    refine Eq.trans ?_ (key (a T w) T' (ψ.comp (χ T _ _ w)) (algHomEquivSpec ψ ≫ w)
      (by rw [algHomEquivSpec_comp_assoc, hχ])).symm
    rw [algHomEquivSpec_comp_assoc]
  have hproj : q ≫ P.proj = P'.proj ≫ 𝟙 Y := hom_ext_affinePoints fun T _ _ w => by
    rw [← Category.assoc, hq, Category.assoc, Category.assoc,
      (pointRestriction P (a T w)).point_proj_map (pointRestriction P' (a T w)) (φ (a T w))
        (f := 𝟙 Y) ((Category.comp_id _).trans ((congrArg (· ≫ _) algHomEquivSpec_id).trans
          (Category.id_comp _)).symm), ← Category.assoc, hχ]
  have hact : P'.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act := by
    refine hom_ext_affinePoints fun T _ _ w => ?_
    obtain ⟨ω, hω, hω'⟩ := (pointRestriction P (a T (w ≫ fst _ _))).exists_act_point
      (pointRestriction P' (a T (w ≫ fst _ _))) (φ _) (χ T _ _ (w ≫ fst _ _)) (w ≫ snd _ _)
    have e : w ≫ P'.act = lift (w ≫ fst _ _) (w ≫ snd _ _) ≫ P'.act := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [← Category.assoc, hq, key _ T ω (w ≫ P'.act) (by rw [hω, hχ, e]), hω', ← hq,
      comp_lift_assoc, Category.assoc]
  exact ⟨⟨q, SchemeTorsor.isPullback_of_equivariant q hproj hact, hact⟩⟩

end

variable {k : Type u} [Field k] [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)]
  {Z : Prestack k} (ψ : (torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj)
  {Y Y' : Over (Spec (CommRingCat.of k))}

/-- The algebras of the points of a scheme. -/
abbrev pointAlgebras (Y : Over (Spec (CommRingCat.of k))) : SchemePoint Y ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y)

/-- The homotopy class of the map of a scheme to the classifying stack that a torsor gives. -/
abbrev torsorMap (P : SchemeTorsor (multiplicativeGroup k) Y) :
    π₀ (mapOver (nerveMap (pointAlgebras Y) ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom) :=
  π₀.mk (TorsorValues.point ψ (pointTorsors P) (pointTorsors_forget P))

/-- Maps of torsors give equal classes. -/
theorem torsorMap_eq_of_mapOver {h : Y' ⟶ Y} {P : SchemeTorsor (multiplicativeGroup k) Y}
    {P' : SchemeTorsor (multiplicativeGroup k) Y'} (m : MapOver h P' P) :
    mapπ₀ (mapOver.precomp (nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map h))) (Category.assoc _ _ _).symm Z.obj.hom)
      (torsorMap ψ P) = torsorMap ψ P' := by
  obtain ⟨θ, hθ⟩ := exists_pointTorsors_natTrans m
  have hover : IsOverId (D := pointAlgebras Y') rfl (pointTorsors_forget P') θ := fun z =>
    (NatTrans.congr_app hθ z).trans rfl
  exact π₀.sound (arrow ψ hover)

variable (hfib : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
  (pullback.map (torsors k (LaurentPolynomial k)).pointsProjection
    (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
    Z.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
    ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hfib in
/-- **Every map of a separated scheme to the classifying stack is that of a torsor.** -/
theorem exists_torsorMap_eq [IsSeparated Y.hom]
    (x : π₀ (mapOver (nerveMap (pointAlgebras Y) ≫ animatedAlgebras.ofAlgebraFunctor k)
      Z.obj.hom)) : ∃ P, torsorMap ψ P = x := by
  obtain ⟨t, rfl⟩ := (isWeakEquivalence_toMapOver (pointAlgebras Y) ψ hfib).bijective_mapπ₀.2 x
  obtain ⟨t, rfl⟩ := π₀.mk_surjective t
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
  let G : SchemePoint Y ⥤ LocallyTrivialTorsor k (LaurentPolynomial k) :=
    AsSmall.up ⋙ s.toFunctor ⋙ AsSmall.down
  have hG : G ⋙ LocallyTrivialTorsor.forget k _ = pointAlgebras Y :=
    congrArg (fun T => AsSmall.up ⋙ T ⋙ AsSmall.down) s.comp_eq
  obtain ⟨P, θ, hθ⟩ := exists_pointTorsors_iso G hG
  refine ⟨P, ?_⟩
  rw [mapπ₀_mk, show (toMapOver (pointAlgebras Y) ψ).app (op ⦋0⦌) (nerveEquiv.symm s) =
    TorsorValues.point ψ G hG from toMapOver_ofFunctor ψ G hG]
  exact π₀.sound (arrow ψ (h₀ := pointTorsors_forget P) (h₁ := hG) hθ)

include hfib in
/-- **Torsors that give the same map to the classifying stack are isomorphic.** -/
theorem nonempty_mapOver_of_torsorMap_eq {P P' : SchemeTorsor (multiplicativeGroup k) Y}
    (h : torsorMap ψ P = torsorMap ψ P') : Nonempty (MapOver (𝟙 Y) P' P) := by
  have h' : π₀.mk (X := nerve (Sections _ (pointAlgebras Y)))
        (nerveEquiv.symm (ofFunctor (pointTorsors P) (pointTorsors_forget P))) =
      π₀.mk (nerveEquiv.symm (ofFunctor (pointTorsors P') (pointTorsors_forget P'))) := by
    refine (isWeakEquivalence_toMapOver (pointAlgebras Y) ψ hfib).bijective_mapπ₀.1 ?_
    rw [mapπ₀_mk, mapπ₀_mk, toMapOver_ofFunctor, toMapOver_ofFunctor]
    exact h
  have := isGroupoid_sections (H := LaurentPolynomial k) (D := pointAlgebras Y)
  let _ : Groupoid (Sections (LaurentPolynomial k) (pointAlgebras Y)) := .ofIsGroupoid
  have := HigherCat.kanComplex_nerve_of_groupoid (Sections (LaurentPolynomial k) (pointAlgebras Y))
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h'
  let f := nerve.homEquiv e
  let θ : pointTorsors P ⟶ pointTorsors P' :=
    { app := fun a => downSmall.{u}.map (f.app.app (upSmall.{u}.obj a))
      naturality := fun _ _ g => congrArg downSmall.{u}.map (f.app.naturality (upSmall.{u}.map g)) }
  exact exists_mapOver_of_natTrans θ fun a =>
    congrArg downSmall.{u}.map (f.w (upSmall.{u}.obj a))

end LanglandsSpectral.RankOne.LineBundleMaps

end
