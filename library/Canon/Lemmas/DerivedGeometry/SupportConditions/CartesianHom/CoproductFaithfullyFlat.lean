import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelDiagram
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Coproducts with an atlas are faithfully flat

When dg algebras model animated algebras and one affine covers a prestack, a smooth map `l ⟶ b`
of affines smooth over the prestack through which every pair of smooth maps out of `l` and the
covering affine factors — as for the coproduct of the two in dg points — induces a faithfully flat
map on `H₀`: it is flat, and every prime of `l` is seen by such a pair, hence by `l ⟶ b`.

## Main results

* `DerivedGeometry.Prestack.faithfullyFlat_zeroHomologyMap_of_factors`: faithful flatness.
* `DerivedGeometry.Prestack.faithfullyFlat_zeroHomologyMap_of_coproduct`: for a coproduct.
* `DerivedGeometry.Prestack.isJointlySurjective_levels`: the levels of an atlas cover.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

open tuplePower (Index InjectiveIndex SmallIndex injectiveMaps pointIndex)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **A smooth map through which the pairs with an atlas factor is faithfully flat on `H₀`.** -/
theorem faithfullyFlat_zeroHomologyMap_of_factors (hT : InfinityCat.IsEquivalence (toAnimated k))
    {u₀ l b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun _ : PUnit.{u + 2} => (dgPoints.point Y).app _ u₀.1)
    (e : SSet.Edge l b)
    (hfac : ∀ z (f : SSet.Edge l z) (_ : SSet.Edge u₀ z), ∃ h : SSet.Edge b.1 z.1,
      Nonempty (SSet.Edge.CompStruct (e.map (smoothPoints Y).ι) h (f.map (smoothPoints Y).ι)))
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ l)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ b)).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge) :
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom.FaithfullyFlat := by
  have hs := (e.edge.2 (𝟙 ⦋1⦌)).2.2
  rw [op_id, Functor.map_id_apply] at hs
  have hflat : animatedAlgebras.IsFlat ((toAnimated k).app _ (algebraEdge φ).edge) := by
    rw [hφ]
    exact e.edge.1.2 ▸ hs.1
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨(isFlatMap_of_isFlat φ hflat).flat_zeroHomologyMap, fun p => ?_⟩
  obtain ⟨m, hm⟩ := exists_primeMap (R := algebraOf ((smoothPoints.algebra Y).app _ l))
    (l.1.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm))
  obtain ⟨z, f, g, hp⟩ := exists_smooth_pair hT (fun _ : PUnit.{u + 2} => u₀) l hsurj
  obtain ⟨i, hi⟩ := hp (m p)
  obtain ⟨h, ⟨c⟩⟩ := hfac (z i) (f i) (g i)
  exact hm _ φ _ (((e.map (smoothPoints Y).ι).map (dgPoints.point Y)).map Y.proj)
    ((e.edge.1.2 : _ = _).trans (congrArg ((toAnimated k).app _) hφ.symm)) p
    (seenPrimes_subset_of_comp (animatedAlgebras.piZero k)
      ((c.map (dgPoints.point Y)).map Y.proj) hi)

/-- **The map to a coproduct with an atlas is faithfully flat on `H₀`**, the coproduct being one
in the homotopy category of dg points. -/
theorem faithfullyFlat_zeroHomologyMap_of_coproduct
    [Quasicategory (dgPoints Y : SSet.{u + 1})] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {u₀ l b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun _ : PUnit.{u + 2} => (dgPoints.point Y).app _ u₀.1)
    (e : SSet.Edge l b) (d : SSet.Edge u₀.1 b.1)
    (hcop : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p : hoObj l.1 ⟶ hoObj z)
      (p' : hoObj u₀.1 ⟶ hoObj z), ∃ t : hoObj b.1 ⟶ hoObj z,
        edgeClass (e.map (smoothPoints Y).ι) ≫ t = p ∧ edgeClass d ≫ t = p')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ l)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ b)).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge) :
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom.FaithfullyFlat := by
  refine faithfullyFlat_zeroHomologyMap_of_factors hT hsurj e (fun z f g => ?_) φ hφ
  obtain ⟨t, ht, -⟩ := hcop z.1 (edgeClass (f.map (smoothPoints Y).ι))
    (edgeClass (g.map (smoothPoints Y).ι))
  obtain ⟨h, rfl⟩ := TwoCells.exists_homMk_eq t
  exact ⟨h, (TwoCells.nonempty_compStruct_iff _ _ _).2 ht⟩

omit [Algebra ℚ k] in
/-- Points that map to a jointly surjective point are jointly surjective. -/
theorem isJointlySurjective_of_edge [Quasicategory Y.points] {a a' : Y.points _⦋0⦌}
    (h : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun _ : PUnit.{u + 2} => a)
    (e : SSet.Edge a' a) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun _ : PUnit.{u + 2} => a' := by
  intro y p
  obtain ⟨i, z, f, g, hp⟩ := h y p
  obtain ⟨g', -⟩ := InfinityCat.exists_compStruct e g
  exact ⟨i, z, f, g', hp⟩

omit [Algebra ℚ k] in
/-- **Every level of an atlas by one affine covers the prestack.** -/
theorem isJointlySurjective_levels {y₀ : Y.points _⦋0⦌}
    (hy : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => y₀)
    {c : ∀ S : Index, ((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).obj
      (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c S))
    {L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points}
    {j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
    (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
      (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y))
    (S : FintypeCat.{0}) [Nonempty S] :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun _ : PUnit.{u + 2} =>
      (dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S))).1 := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨H, h₀, h₁, -⟩ := hj.symm
  let Q : Index := ⟨S, inferInstance⟩
  let d := componentEdge H h₀ h₁ (nerveEquiv.symm (pointIndex S))
  have hd : L.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj Q : SmallIndex.{u})) =
      ((tuplePower.image _).app (op S)).app _ (c Q) := hL (AsSmall.up.obj Q)
  let v : ((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).obj (op S)) _⦋0⦌ :=
    ⟨(y₀, fun _ => altSlice.coconeVertexOf (p := (const y₀ : Δ[0] ⟶ Y.points)) (const y₀) y₀
      (comp_const _ _) (comp_const _ _)), fun _ => SSet.yonedaEquiv_const y₀⟩
  obtain ⟨l⟩ := (hc Q).nonempty_edge v
  obtain ⟨r, -⟩ := InfinityCat.exists_compStruct (d.ofEq rfl hd)
    (l.map ((tuplePower.image _).app (op S)))
  exact isJointlySurjective_of_edge hy.2 r

end DerivedGeometry.Prestack

end
