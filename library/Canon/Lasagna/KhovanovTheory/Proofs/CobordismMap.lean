/-
Khovanov homology of drawn links and the maps of cobordisms, up to sign.
-/
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PresentingMovies
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lasagna.KhovanovTheory.Proofs.KhPart
import Canon.Lemmas.BarNatan.MovieMapDegree

/-!
# Maps of cobordisms on Khovanov homology

The movies that present a cobordism between drawn links, or one isotopic to it, have one map on
Khovanov homology up to a sign for all degrees together.  So the map of one of them is the map of
the cobordism: up to signs it depends only on the isotopy class, is the identity for products and
goes over stacks, and it raises the quantum degree by the Euler characteristic.

## Main definitions

* `Lasagna.DrawnRecord.khMap`: the map of a cobordism.

## Main results

* `Lasagna.DrawnRecord.exists_sign_khMap`: it is the map of every presenting movie.
* `Lasagna.DrawnRecord.exists_sign_khMap_of_cylinder`,
  `Lasagna.DrawnRecord.exists_sign_khMap_of_stack`: the laws of a functor up to sign.
* `Lasagna.DrawnRecord.map_khMap_khPart_le`: the degree.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Lasagna

/-- Chain maps with one class up to homotopy and sign have one map on homology up to a sign. -/
theorem exists_sign_homology_map {K L : Kom (Mat_ (Cob3l 0))} {f g : K ⟶ L}
    (h : (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map f) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map g)) :
    ∃ ε : ℤˣ, ∀ r, (homology khFunctor r).map ((KomH.quotient (Mat_ (Cob3l 0))).map f) =
      (ε : ℤ) • (homology khFunctor r).map ((KomH.quotient (Mat_ (Cob3l 0))).map g) := by
  rcases homology_map_eq_or_eq_neg h with h | h
  · exact ⟨1, fun r => (h r).trans (one_zsmul _).symm⟩
  · exact ⟨-1, fun r => (h r).trans (neg_one_zsmul _).symm⟩

namespace DrawnRecord

variable {X Y Z : DrawnRecord}

/-- **Every cobordism between drawn links is presented by a movie** of diagrams. -/
theorem exists_movie (S : Knot.LinkCobordism X.link Y.link) :
    ∃ (m : Movie X.diagram Y.diagram)
      (J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents X.frame J Y.frame S ∧ m.HasPlaneFrames J :=
  exists_movie_represents X.frame Y.frame ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows')
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 Y.shows') S

variable (so : StateOrders)

/-- **The map of Khovanov homology of a cobordism** between drawn links, that of a movie presenting
it.  Another movie may have the opposite map. -/
def khMap (X Y : DrawnRecord) (S : Knot.LinkCobordism X.link Y.link) (r : ℤ) :
    khTotal so X.diagram r ⟶ khTotal so Y.diagram r :=
  (exists_movie S).choose.homologyMap khFunctor so r

/-- **The map is that of every movie** that presents an isotopic cobordism, up to one sign. -/
theorem exists_sign_khMap {S S' : Knot.LinkCobordism X.link Y.link}
    {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S') (hS : S'.IsotopicB S) :
    ∃ ε : ℤˣ, ∀ r, khMap so X Y S r = (ε : ℤ) • m.homologyMap khFunctor so r :=
  let ⟨_, hn, _⟩ := (exists_movie S).choose_spec
  exists_sign_homology_map (isFunctorialUpToSign_of_readings hasReadings so _ _ _ _ _ _ _ _ _ _
    hS.symm hn hm)

/-- Isotopic cobordisms have one map up to a sign. -/
theorem exists_sign_khMap_of_isotopicB {S S' : Knot.LinkCobordism X.link Y.link}
    (h : S.IsotopicB S') :
    ∃ ε : ℤˣ, ∀ r, khMap so X Y S r = (ε : ℤ) • khMap so X Y S' r :=
  let ⟨_, hn, _⟩ := (exists_movie S').choose_spec
  exists_sign_khMap so hn h.symm

/-- A product has the identity up to a sign. -/
theorem exists_sign_khMap_of_cylinder {S : Knot.LinkCobordism X.link X.link}
    (h : (Knot.LinkCobordism.cylinder X.link).IsotopicB S) :
    ∃ ε : ℤˣ, ∀ r, khMap so X X S r = (ε : ℤ) • 𝟙 _ := by
  obtain ⟨J, hm, -⟩ := (exists_movie S).choose_spec
  have e := (functorialClauses_of_readings hasReadings so).2.1 _ _ _ _ _ hm (Quot.sound h).symm
  rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id] at e
  obtain ⟨ε, hε⟩ := exists_sign_homology_map e
  refine ⟨ε, fun r => (hε r).trans (congrArg ((ε : ℤ) • ·) ?_)⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- A stack has the composite up to a sign. -/
theorem exists_sign_khMap_of_stack {S : Knot.LinkCobordism X.link Y.link}
    {T : Knot.LinkCobordism Y.link Z.link} {U : Knot.LinkCobordism X.link Z.link}
    (h : (S.stack T).IsotopicB U) : ∃ ε : ℤˣ, ∀ r,
      khMap so X Z U r = (ε : ℤ) • (khMap so X Y S r ≫ khMap so Y Z T r) := by
  obtain ⟨J, hm, -⟩ := (exists_movie S).choose_spec
  obtain ⟨J', hm', -⟩ := (exists_movie T).choose_spec
  obtain ⟨J'', hm'', -⟩ := (exists_movie U).choose_spec
  have e := (functorialClauses_of_readings hasReadings so).2.2 _ _ _ _ _ _ S T U _ _ _ _ _ _ hm hm'
    hm'' (Quot.sound h).symm
  rw [← Functor.map_comp, ← Functor.map_comp] at e
  obtain ⟨ε, hε⟩ := exists_sign_homology_map e
  refine ⟨ε, fun r => (hε r).trans (congrArg ((ε : ℤ) • ·) ?_)⟩
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- Cobordisms that cancel have maps that cancel up to a sign. -/
theorem exists_sign_khMap_comp {S : Knot.LinkCobordism X.link Y.link}
    {T : Knot.LinkCobordism Y.link X.link}
    (h : (Knot.LinkCobordism.cylinder X.link).IsotopicB (S.stack T)) :
    ∃ ε : ℤˣ, ∀ r, (ε : ℤ) • (khMap so X Y S r ≫ khMap so Y X T r) = 𝟙 _ := by
  obtain ⟨ε, hε⟩ := exists_sign_khMap_of_cylinder so h
  obtain ⟨δ, hδ⟩ := exists_sign_khMap_of_stack so (X := X) (Z := X) (.refl (S.stack T))
  refine ⟨ε * δ, fun r => ?_⟩
  rw [Units.val_mul, mul_smul, ← hδ, hε, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul]

/-- Cobordisms that are inverse to each other have isomorphisms for maps. -/
theorem isIso_khMap {S : Knot.LinkCobordism X.link Y.link} {T : Knot.LinkCobordism Y.link X.link}
    (h : (Knot.LinkCobordism.cylinder X.link).IsotopicB (S.stack T))
    (h' : (Knot.LinkCobordism.cylinder Y.link).IsotopicB (T.stack S)) (r : ℤ) :
    IsIso (khMap so X Y S r) := by
  obtain ⟨ε, hε⟩ := exists_sign_khMap_comp so h
  obtain ⟨δ, hδ⟩ := exists_sign_khMap_comp so h'
  have : IsSplitEpi (khMap so X Y S r) :=
    .mk' ⟨(δ : ℤ) • khMap so Y X T r, (Preadditive.zsmul_comp _ _ _).trans (hδ r)⟩
  have : Mono (khMap so X Y S r) :=
    mono_of_mono_fac (h := 𝟙 _) ((Preadditive.comp_zsmul _ _ (ε : ℤ)).trans (hε r))
  exact isIso_of_mono_of_isSplitEpi _

/-- The quantum degree is raised by the Euler characteristic. -/
theorem map_khMap_khPart_le (S : Knot.LinkCobordism X.link Y.link) (r j : ℤ) :
    (khPart so X.diagram r j).map (khMap so X Y S r).hom ≤
      khPart so Y.diagram r (j + AlgebraicTopology.eulerCharacteristic S.surface) := by
  obtain ⟨J, hm, -⟩ := (exists_movie S).choose_spec
  rw [← (exists_movie S).choose.eulerDegree_eq_eulerCharacteristic_of_represents X.frame J Y.frame S
    hm]
  exact (exists_movie S).choose.khovanovHomologyPart_map_le so r j

end DrawnRecord

end Lasagna

end
