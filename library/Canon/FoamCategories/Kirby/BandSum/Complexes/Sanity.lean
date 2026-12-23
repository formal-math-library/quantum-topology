/-
Tests of the complexes of colours and of satellites.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour.Sanity
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Canon.FoamCategories.Kirby.LocalMove.Sanity
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Canon.Lemmas.KhovanovStudies.CompletedColours
import Canon.Lemmas.KhovanovStudies.SatelliteShifts
import Canon.Lemmas.KhovanovStudies.SatelliteTerms
import Canon.Lemmas.KhovanovStudies.SatelliteTwoTerm
import Canon.Lemmas.StatementNotions.KirbyComplexColours.CellColours
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Tests for complexes of colours and of satellites

* A complex of colours may have a differential and terms in several degrees; it is bounded, also
  below; the identity of a circle-free term, as a complex, is a zero object, though its terms are
  not zero, and likewise for a strand among satellites; the direct summands of annular objects
  embed fully and faithfully among the filtered colimits of such complexes.
* Complexes of satellites may be nonzero and are bounded on both sides: a strand in every degree,
  or in every degree up to zero, is none, but any one degree may carry one, and any finite set of
  degrees may carry terms at once, for colours too; those in one degree alone are Bar-Natan's
  homotopy category.
* Every framed tangle has satellites of colours among the complexes of satellites: circle-free
  terms in chosen degrees give its satellite in their total degree, and on one component the
  colour `c² → c⁰` gives the two-strand cable joined to the tangle without that component.
* Up to homotopy a strand placed in a degree maps nonzero to a complex of satellites from finitely
  many degrees only.
* An additive functor to bigraded vector spaces, such as Khovanov homology, applies term by term.
* Bounded complexes over the completed annular category embed fully and faithfully among the
  filtered colimits of complexes of colours.
-/

noncomputable section

namespace FoamCat.ComplexColourTest

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents CellColours

variable (k : Type) [CommRing k]

/-- A colour may have a nonzero differential. -/
theorem arrow_d_ne_zero [Nontrivial k] : (arrow k).obj.as.d 0 1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h ⟨0, rfl⟩) ⟨1, rfl⟩
  change (if (0 : ℤ) + 1 = 1 ∧ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 𝟙 (unit k) else 0) = 0 at h1
  rw [if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact id_unit_ne_zero k h1

/-- So some complex of colours has a nonzero differential. -/
theorem exists_differential [Nontrivial k] : ∃ X : ComplexColour k, X.complex.d 0 1 ≠ 0 :=
  ⟨arrow k, arrow_d_ne_zero k⟩

/-- The identity of an object, as a complex in degrees zero and one, is a zero object of the
homotopy category of bounded complexes. -/
theorem exists_isZero_bounded {V : Type 1} [Category.{0} V] [Preadditive V] [HasZeroObject V]
    (M : V) : ∃ X : BoundedHomotopyCategory V, IsZero X ∧ Nonempty (X.obj.as.X 0 ≅ M) := by
  let D : CochainComplex V ℤ :=
    HomologicalComplex.double (𝟙 M) (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let e₀ : D.X 0 ≅ M := HomologicalComplex.doubleXIso₀ _ _
  let e₁ : D.X 1 ≅ M := HomologicalComplex.doubleXIso₁ _ _ (by decide)
  have hd : D.d 0 1 = e₀.hom ≫ 𝟙 M ≫ e₁.inv := HomologicalComplex.double_d _ _ (by decide)
  have hD : D.IsBounded := (Set.toFinite ({0, 1} : Set ℤ)).subset fun p hp => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hp (HomologicalComplex.isZero_double_X _ _ p h.1 h.2)
  let h : Homotopy (𝟙 D) 0 :=
    { hom := fun i j => if hij : i = 1 ∧ j = 0 then
          eqToHom (congrArg D.X hij.1) ≫ e₁.hom ≫ e₀.inv ≫ eqToHom (congrArg D.X hij.2.symm)
        else 0
      zero := fun i j hij => dif_neg fun e => hij (by obtain ⟨rfl, rfl⟩ := e; rfl)
      comm := fun p => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
        by_cases h0 : p = 0
        · subst h0
          simp [hd]
        · by_cases h1 : p = 1
          · subst h1
            simp [hd]
          · exact (HomologicalComplex.isZero_double_X _ _ p h0 h1).eq_of_src _ _ }
  have hz : IsZero ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj D) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      HomotopyCategory.eq_of_homotopy _ _ h, Functor.map_zero]
  exact ⟨⟨⟨D⟩, hD⟩, ⟨fun Y => ⟨⟨⟨InducedCategory.homMk (hz.to_ Y.obj)⟩,
      fun f => InducedCategory.hom_ext (hz.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨InducedCategory.homMk (hz.from_ Y.obj)⟩,
      fun f => InducedCategory.hom_ext (hz.eq_of_tgt _ _)⟩⟩⟩, ⟨e₀⟩⟩

/-- A contractible complex of nonzero terms is zero: maps count up to homotopy. -/
theorem exists_contractible [Nontrivial k] :
    ∃ X : ComplexColour k, IsZero X ∧ ¬ IsZero (X.complex.X 0) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := exists_isZero_bounded ((Mat_.embedding _).obj (unit k))
  exact ⟨X, hX, fun h0 =>
    not_isZero_of_index k (M := (Mat_.embedding _).obj (unit k)) PUnit.unit rfl (h0.of_iso e.symm)⟩

/-- A complex of colours has only finitely many nonzero terms. -/
theorem finite_degrees (X : ComplexColour k) :
    {p : ℤ | ¬ IsZero (X.complex.X p)}.Finite :=
  X.property

/-- Idempotents split among ind-objects. -/
theorem ind_isIdempotentComplete {C : Type 1} [Category.{0} C] : IsIdempotentComplete (Ind C) := by
  refine ⟨fun Z q hq => ?_⟩
  let D : ℕ ⥤ Ind C := Functor.ofSequence (X := fun _ => Z) fun _ => q
  let ι : ∀ n, Z ⟶ colimit D := fun n => colimit.ι D n
  have hD : ∀ n, q ≫ ι (n + 1) = ι n := fun n =>
    (congrArg (fun f => f ≫ colimit.ι D (n + 1))
      (Functor.ofSequence_map_homOfLE_succ (X := fun _ => Z) (fun _ => q) n)).symm.trans
      (colimit.w D (homOfLE (Nat.le_succ n)))
  have hpre : ∀ n, q ≫ ι n = ι n := fun n => by
    rw [← hD n, ← Category.assoc, hq]
  have h0 : ∀ n, ι n = ι 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact ((hpre (n + 1)).symm.trans (hD n)).trans ih
  refine ⟨colimit D, colimit.desc D ⟨Z, NatTrans.ofSequence (fun _ => q) fun n => ?_⟩,
    ι 0, colimit.hom_ext fun n => ?_, colimit.ι_desc _ 0⟩
  · exact (congrArg (· ≫ q) (Functor.ofSequence_map_homOfLE_succ (X := fun _ => Z)
      (fun _ => q) n)).trans (hq.trans (Category.comp_id q).symm)
  · exact (colimit.ι_desc_assoc _ n _).trans
      (((hpre 0).trans (h0 n).symm).trans (Category.comp_id _).symm)

/-- Colours that are direct summands of annular objects are colours among the ind-objects of
complexes, with the same maps and extending annular objects in degree zero. -/
theorem exists_karoubi_embedding :
    ∃ F : Karoubi (AnnularBarNatan k) ⥤ Ind (ComplexColour k), F.Full ∧ F.Faithful ∧
      Nonempty (toKaroubi _ ⋙ F ≅ ComplexColour.inDegreeZero k ⋙ Ind.yoneda) := by
  have := ind_isIdempotentComplete (C := ComplexColour k)
  have := inDegreeZero_full k
  have := inDegreeZero_faithful k
  let G := ComplexColour.inDegreeZero k ⋙ Ind.yoneda
  let H := (functorExtension₂ _ _).obj G
  have : H.Faithful := ⟨fun {P Q} f g h => Karoubi.hom_ext_iff.2 (G.map_injective
    (congrArg Karoubi.Hom.f h))⟩
  have : H.Full := ⟨fun {P Q} h => by
    let c : G.obj P.X ⟶ G.obj Q.X := h.f
    have hc : G.map P.p ≫ c ≫ G.map Q.p = c := h.comm
    exact ⟨⟨G.preimage c, G.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, G.map_preimage]
      exact hc)⟩, Karoubi.hom_ext_iff.2 (G.map_preimage c)⟩⟩
  let K := (toKaroubiEquivalence (Ind (ComplexColour k))).inverse
  exact ⟨H ⋙ K, inferInstance, inferInstance,
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app G) K ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G (toKaroubiEquivalence (Ind (ComplexColour k))).unitIso.symm ≪≫
      Functor.rightUnitor _⟩⟩

/-- One copy of `A` in every degree up to zero, without differential. -/
def lowerRay {E : Type*} [Category E] [Preadditive E] (A : E) : CochainComplex (Mat_ E) ℤ where
  X p := { ι := PLift (p ≤ 0), fintype := Fintype.ofFinite _, X := fun _ => A }
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- A circle-free term in every degree up to zero is no complex of colours. -/
theorem complexColour_not_ray [Nontrivial k] (X : ComplexColour k) :
    X.complex ≠ lowerRay (ShiftedDottedTL.obj k 0 0) := by
  intro hX
  have h : {p : ℤ | ¬ IsZero (X.complex.X p)}.Finite := finite_degrees k X
  rw [hX] at h
  exact Set.Iic_infinite (0 : ℤ) (h.subset fun p hp =>
    not_isZero_of_index k (M := (lowerRay (unit k)).X p) ⟨hp⟩ rfl)

/-- Complexes of satellites are bounded complexes of formal sums. -/
theorem satelliteComplex_finite (n : ℕ) (X : SatelliteComplex k n) :
    {p : ℤ | ¬ IsZero (X.complex.X p)}.Finite :=
  X.property

/-- One straight strand as a formal sum of one satellite. -/
abbrev strandSum : Mat_ (TangleHomotopyCategory k (1 + 1)) :=
  (Mat_.embedding _).obj (towerObj k 1 [LocalMove.Sanity.straightStage 0 0] rfl)

/-- The straight strand is not zero as a formal sum. -/
theorem not_isZero_strandSum [Nontrivial k] : ¬ IsZero (strandSum k) := fun h => by
  refine LocalMove.Sanity.straight_ne_zero (k := k) 1 0 0 ?_
  rw [IsZero.iff_id_eq_zero]
  refine (Mat_.embedding _).map_injective ?_
  rw [Functor.map_zero, CategoryTheory.Functor.map_id]
  exact h.eq_of_src _ _

/-- The straight strand in every degree, without differential. -/
def endlessStrands : CochainComplex (Mat_ (TangleHomotopyCategory k (1 + 1))) ℤ where
  X _ := strandSum k
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- A straight strand is a nonzero complex of satellites, but in every degree it is none. -/
theorem satelliteComplex_strands [Nontrivial k] :
    (∃ X : SatelliteComplex k (1 + 1), ¬ IsZero (X.obj.as.X 0)) ∧
      ∀ X : SatelliteComplex k (1 + 1), X.obj.as ≠ endlessStrands k := by
  have hM := not_isZero_strandSum k
  refine ⟨⟨⟨⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (strandSum k)⟩,
    (Set.finite_singleton (0 : ℤ)).subset fun p hp => not_not.1 fun h =>
      hp (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p h)⟩,
    fun h => hM (h.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm)⟩,
    fun X hX => ?_⟩
  have h : {p : ℤ | ¬ IsZero (X.obj.as.X p)}.Finite := X.property
  rw [hX] at h
  exact Set.infinite_univ (h.subset fun p _ => hM)

/-- A straight strand in every degree up to zero is no complex of satellites. -/
theorem satelliteComplex_not_ray : ∀ (k : Type) [CommRing k] [Nontrivial k]
    (X : SatelliteComplex k (1 + 1)),
    X.complex ≠ lowerRay (towerObj k 1 [((0, 0, []) : TowerStage)] rfl) := by
  intro k _ _ X hX
  have h : {p : ℤ | ¬ IsZero (X.complex.X p)}.Finite := satelliteComplex_finite k (1 + 1) X
  rw [hX] at h
  refine Set.Iic_infinite (0 : ℤ) (h.subset fun p hp hz =>
    LocalMove.Sanity.straight_ne_zero (k := k) 1 0 0 ((IsZero.iff_id_eq_zero _).2 ?_))
  exact (Mat_.id_apply_self ((lowerRay (towerObj k 1 [((0, 0, []) : TowerStage)] rfl)).X p)
    ⟨hp⟩).symm.trans (congrFun (congrFun ((IsZero.iff_id_eq_zero _).1 hz) ⟨hp⟩) ⟨hp⟩)

/-- The satellites of colours lie among the complexes of satellites: every framed tangle has a
satellite functor, applied term by term, and circle-free terms in the degrees `p j` go to its
satellite in the degree `∑ j, p j`. -/
theorem satelliteComplex_of_colours : ∀ (k : Type) [Field k] [CharZero k] {r : ℕ}
    {u v : List Bool} (T : FramedTangle r u v),
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
      (Θ : (Fin r → ComplexColour k) ⥤ SatelliteComplex k (u.length + v.length)),
      IsSatelliteFunctor T Φ ∧ IsTermwiseExtension Φ Θ ∧ ∀ p : Fin r → ℤ,
        Nonempty ((Θ.obj fun j => single k (p j)).obj ≅
          (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single _ (ComplexShape.up ℤ) (∑ j, p j)).obj
              ((Mat_.embedding _).obj (Φ.obj fun _ => unit k)))) := by
  intro k _ _ r u v T
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor k T
  obtain ⟨Θ, -, hΘ, -⟩ := exists_extensions_satellite k T Φ hΦ
  exact ⟨Φ, Θ, hΦ, hΘ, termwiseExtension_single k Φ Θ hΘ⟩

/-- The satellite of the colour of two strands: on a tangle with one closed component, `c²` joined
to `c⁰` by the annulus goes to the cable by two strands in degree zero and the tangle without the
component in degree one, joined by the value of the annulus. -/
theorem satelliteComplex_of_twoStrandColour : ∀ (k : Type) [Field k] [CharZero k]
    {u v : List Bool} (T : FramedTangle 1 u v),
    ∃ (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
      (X : ComplexColour k)
      (Θ : (Fin 1 → ComplexColour k) ⥤ SatelliteComplex k (u.length + v.length)),
      IsSatelliteFunctor T Φ ∧ IsTermwiseExtension Φ Θ ∧
      X.complex = HomologicalComplex.double
        ((Mat_.embedding _).map (ShiftedDottedTL.gen (k := k) (n := 2) (m := 0) (t := 0) (s := 0)
          .cap 0 0 rfl rfl rfl))
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) ∧
      Nonempty ((Θ.obj fun _ => X).obj ≅ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double
          ((Mat_.embedding _).map (Φ.map (X := fun _ => ShiftedDottedTL.obj k 0 2)
            (Y := fun _ => ShiftedDottedTL.obj k 0 0)
            fun _ => ShiftedDottedTL.gen (k := k) .cap 0 0 rfl rfl rfl))
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) := by
  intro k _ _ u v T
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor k T
  obtain ⟨X, Θ, hΘ, hX, hi⟩ := KhovanovStudies.TwoTerm.exists_satellite_cap T Φ hΦ
  exact ⟨Φ, X, Θ, hΦ, hΘ, hX, hi⟩

/-- Up to homotopy a straight strand placed in a degree maps nonzero to a complex of satellites
from finitely many degrees only. -/
theorem satelliteComplex_hom_degrees : ∀ (k : Type) [CommRing k] [Nontrivial k]
    (X : SatelliteComplex k (1 + 1)),
    {d : ℤ | ∃ f : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj
        ((Mat_.embedding (TangleHomotopyCategory k (1 + 1))).obj
          (towerObj k 1 [((0, 0, []) : TowerStage)] rfl))) ⟶ X.obj,
      f ≠ 0}.Finite :=
  fun _ _ _ X => KhovanovStudies.finite_hom_single X _

/-- A strand joined to itself by the identity is a zero complex of satellites with nonzero
terms: there too maps count up to homotopy. -/
theorem satelliteComplex_contractible [Nontrivial k] :
    ∃ X : SatelliteComplex k (1 + 1), IsZero X ∧ ¬ IsZero (X.complex.X 0) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := exists_isZero_bounded (strandSum k)
  exact ⟨X, hX, fun h0 => not_isZero_strandSum k (h0.of_iso e.symm)⟩

/-- A straight strand is no zero object of the complexes of satellites. -/
theorem satelliteComplex_not_isZero [Nontrivial k] :
    ∃ X : SatelliteComplex k (1 + 1), ¬ IsZero X := by
  let X : SatelliteComplex k (1 + 1) :=
    ⟨⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (strandSum k)⟩,
      (Set.finite_singleton (0 : ℤ)).subset fun p hp => not_not.1 fun h =>
        hp (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p h)⟩
  refine ⟨X, fun h => not_isZero_strandSum k ((IsZero.iff_id_eq_zero _).2 ?_)⟩
  let S := HomologicalComplex.single (Mat_ (TangleHomotopyCategory k (1 + 1))) (ComplexShape.up ℤ) 0
  have h0 : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (S.map (𝟙 (strandSum k))) =
      (HomotopyCategory.quotient _ _).map (S.map 0) := by
    have := congrArg (fun m : X ⟶ X => m.hom) (h.eq_of_src (𝟙 X)
      ⟨(HomotopyCategory.quotient _ _).map (S.map 0)⟩)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact this
  have hH := (HomotopyCategory.homotopyOfEq _ _ h0).comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hH
  simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, zero_add, S,
    HomologicalComplex.single_map_f_self] at hH
  refine (IsZero.iff_id_eq_zero _).1 (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (strandSum k)).symm)
  simpa using hH

/-- Any degree, negative or positive, may carry a strand. -/
theorem satelliteComplex_any_degree [Nontrivial k] (p : ℤ) :
    ∃ X : SatelliteComplex k (1 + 1), ¬ IsZero (X.complex.X p) :=
  ⟨⟨⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj (strandSum k)⟩,
    (Set.finite_singleton p).subset fun q hq => not_not.1 fun h =>
      hq (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p _ q h)⟩,
    fun h => not_isZero_strandSum k
      (h.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p _).symm)⟩

/-- A complex of satellites may carry strands in any finite set of degrees at once. -/
theorem satelliteComplex_degrees [Nontrivial k] (S : Finset ℤ) :
    ∃ X : SatelliteComplex k (1 + 1), ∀ p : ℤ, ¬ IsZero (X.complex.X p) ↔ p ∈ S :=
  KhovanovStudies.exists_bounded_nonzero_terms (not_isZero_strandSum k) S

/-- A colour may have terms in any finite set of degrees, negative ones among them. -/
theorem complexColour_degrees [Nontrivial k] (S : Finset ℤ) :
    ∃ X : ComplexColour k, ∀ p : ℤ, ¬ IsZero (X.complex.X p) ↔ p ∈ S :=
  KhovanovStudies.exists_bounded_nonzero_terms (fun h =>
    not_isZero_of_index k (M := (Mat_.embedding _).obj (unit k)) PUnit.unit rfl h) S

/-- Bar-Natan's homotopy category is that of the complexes of satellites in any one degree: maps
and isomorphisms are the same there, and no object but zero becomes zero. -/
theorem satelliteComplex_inDegree (n : ℕ) (d : ℤ) :
    ∃ I : TangleHomotopyCategory k n ⥤ SatelliteComplex k n, I.Full ∧ I.Faithful ∧
      ∀ M, Nonempty ((I.obj M).complex.X d ≅ (Mat_.embedding _).obj M) ∧
        ∀ p : ℤ, p ≠ d → IsZero ((I.obj M).complex.X p) :=
  let ⟨I, hF, hI, hX, _⟩ := KhovanovStudies.exists_fullyFaithful_inDegree k n d
  ⟨I, hF, hI, hX⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- An additive functor to bigraded vector spaces, as Khovanov homology is, applied term by term
takes complexes of satellites to bounded complexes of bigraded spaces up to homotopy: in each
degree the sum of the values at the satellites there. -/
theorem satelliteComplex_termwise_bigraded : ∀ (k : Type) [Field k] (n : ℕ)
    (F : TangleHomotopyCategory k n ⥤ (Discrete (ℤ × ℤ) ⥤ ModuleCat.{0} k)) [F.Additive],
    ∃ G : SatelliteComplex k n ⥤
        BoundedHomotopyCategory ((Discrete (ℤ × ℤ) ⥤ ModuleCat.{0} k)),
      ∀ (X : SatelliteComplex k n) (p : ℤ),
        Nonempty ((G.obj X).obj.as.X p ≅ ⨁ fun i => F.obj ((X.complex.X p).X i)) :=
  fun _ _ _ F _ => KhovanovStudies.exists_termwise_of_additive F

/-- Completing before complexes are formed adds no colour among the filtered colimits: bounded
complexes over the completed category lie there, with the same maps. -/
theorem exists_completed_embedding :
    ∃ F : BoundedHomotopyCategory (Karoubi (AnnularBarNatan k)) ⥤ Ind (ComplexColour k),
      F.Full ∧ F.Faithful :=
  let ⟨F, hF, hI, _⟩ := KhovanovStudies.exists_fullyFaithful_ind_completedColour (k := k)
  ⟨F, hF, hI⟩

end FoamCat.ComplexColourTest

end
