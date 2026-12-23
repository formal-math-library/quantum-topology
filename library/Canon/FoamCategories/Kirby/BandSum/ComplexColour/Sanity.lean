/-
Tests of colours that are complexes and of their satellites formed term by term.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.KhovanovStudies.TermwiseOneVariable
import Canon.Lemmas.StatementNotions.KirbyComplexColours.CellColours
import Canon.Lemmas.StatementNotions.KirbyComplexColours.IndExtensions
import Canon.Lemmas.StatementNotions.KirbyComplexColours.Termwise

/-!
# Tests for complexes of colours

* The annular objects are complexes of colours in degree zero, faithfully.
* The terms of a tuple of complexes add their degrees: one circle in each of the degrees `p j`
  gives one term, in the degree `∑ j, p j`, where the functor is given back.
* The differential of the second complex gets the sign of the degree in the first, that of the
  first none, with the identity of the second; identities give identities.
* For one complex the places of total degree `n` are those in degree `n` and the differential is
  the value at the differential, without sign.
* A termwise extension is determined up to natural isomorphism by the functor it extends, and
  the zero functor is none of a functor that keeps a circle.
* The evaluation, and every satellite functor of a framed tangle, has a termwise extension and
  this one an extension to ind-objects; the constant functor, which is not linear, has none,
  and exactly the functors additive in each variable have one, over a nontrivial ring.
* One circle-free term in each place goes to the value there, in the sum of their degrees; a
  complex that is zero up to homotopy goes to zero.
* Maps between objects in degree zero are those of the annular category, and the evaluation,
  applied term by term, gives back every complex.
* For one colour, applying an additive functor term by term is the induced functor of homotopy
  categories, on chain maps as well as on complexes.
* The evaluation, and each projection, extends itself to ind-objects, and the constant functor
  at the empty sum is no extension of it; in one variable an extension of `Θ` sends a colimit to
  the colimit of `Θ`; every functor has one extension up to natural isomorphism.
-/

noncomputable section

namespace FoamCat.ComplexColourTest

open CategoryTheory CategoryTheory.Limits CellColours

variable (k : Type) [CommRing k]

attribute [local instance] KhovanovStudies.Termwise.additive_mapMat

/-- One circle-free term in each degree `p j` gives terms only in the degree `∑ j, p j`. -/
theorem termIndex_single [Nontrivial k] {r : ℕ} (p : Fin r → ℤ) (n : ℤ) :
    Nonempty (TermIndex (fun j => single k (p j)) n) ↔ n = ∑ j, p j := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ => ((z j).2.2).symm
  · rintro rfl
    exact ⟨⟨fun j => ⟨⟨p j, not_isZero_of_index k (M := (single k (p j)).obj.as.X (p j))
      ⟨(), rfl⟩ rfl⟩, ⟨(), rfl⟩⟩, rfl⟩⟩

/-- Tuples with one tensor power in each place give back the functor: there is one term, and it
is the value at these tensor powers. -/
theorem termObj_single [Nontrivial k] {r : ℕ} {E : Type*} [Category E] [Preadditive E]
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ E) (p : Fin r → ℤ) (n : ℤ)
    (z w : TermIndex (fun j => single k (p j)) n) :
    z = w ∧ (termObj Φ (fun j => single k (p j)) n).X z = Φ.obj fun _ => unit k := by
  refine ⟨Subtype.ext (funext fun j => ?_), rfl⟩
  suffices key : ∀ a b : (Σ q : {q : ℤ // ¬ IsZero ((single k (p j)).obj.as.X q)},
      ((single k (p j)).obj.as.X q).ι), a = b from key _ _
  rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩
  obtain rfl : p j = a := hx
  obtain rfl : p j = b := hy
  rfl

/-- In degree zero an annular object is itself, and in the other degrees nothing is added. -/
theorem inDegreeZero_terms (M : AnnularBarNatan k) :
    Nonempty (((ComplexColour.inDegreeZero k).obj M).obj.as.X 0 ≅ M) ∧
      ∀ p : ℤ, p ≠ 0 → IsZero (((ComplexColour.inDegreeZero k).obj M).obj.as.X p) :=
  ⟨⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M⟩,
    fun p hp => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp⟩

/-- Placed in degree zero, different maps stay different up to homotopy. -/
theorem inDegreeZero_faithful : (ComplexColour.inDegreeZero k).Faithful := by
  refine ⟨fun {M N} f g h => ?_⟩
  have h' : (HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map f) =
      (HomotopyCategory.quotient _ _).map ((HomologicalComplex.single _ _ 0).map g) :=
    congrArg (fun m : (ComplexColour.inDegreeZero k).obj M ⟶ (ComplexColour.inDegreeZero k).obj N =>
      m.hom) h
  have hH := (HomotopyCategory.homotopyOfEq _ _ h').comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hH
  simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, zero_add,
    HomologicalComplex.single_map_f_self] at hH
  simpa using hH

/-- The first complex in degree one, the second with a differential. -/
abbrev _root_.FoamCat.IsTermwiseExtension.signPair : Fin 2 → ComplexColour k :=
  ![single k 1, arrow k]

/-- The differential of the second factor, the degree of the first being `1`, is `-d`. -/
theorem termDiff_second_sign [Nontrivial k] (z : TermIndex (IsTermwiseExtension.signPair k) 1)
    (w : TermIndex (IsTermwiseExtension.signPair k) (1 + 1)) :
    termDiff (Pi.eval (fun _ : Fin 2 => ShiftedDottedTL k) 1)
        (IsTermwiseExtension.signPair k) 1 z w =
      - ((IsTermwiseExtension.signPair k 1).obj.as.d (z.1 1).1 (w.1 1).1) (z.1 1).2 (w.1 1).2 := by
  have hz : ((z.1 0).1 : ℤ) = 1 := (z.1 0).2.2.symm
  have hw : ((w.1 0).1 : ℤ) = 1 := (w.1 0).2.2.symm
  have hne : z.1 1 ≠ w.1 1 := by
    intro h
    have h1 := z.2
    have h2 := w.2
    rw [Fin.sum_univ_two, hz] at h1
    rw [Fin.sum_univ_two, hw, ← h] at h2
    omega
  have h0 : (∑ j : Fin 2 with j < (0 : Fin 2), ((z.1 j).1 : ℤ)) = 0 := by simp
  have h1 : (∑ j : Fin 2 with j < (1 : Fin 2), ((z.1 j).1 : ℤ)) = 1 := by
    rw [show (Finset.univ.filter fun j : Fin 2 => j < 1) = {0} by decide, Finset.sum_singleton]
    exact hz
  simp only [termDiff]
  refine (Fin.sum_univ_two _).trans ?_
  erw [h0, h1]
  simp only [Pi.eval_map, Fin.isValue, one_ne_zero, termUnit, dif_neg hne]
  simp
  exact (congrArg₂ (fun a b => a + b) (one_zsmul _) (neg_one_zsmul _)).trans (zero_add _)

/-- The first complex with a differential, the second in degree one. -/
abbrev _root_.FoamCat.IsTermwiseExtension.signPair' : Fin 2 → ComplexColour k :=
  ![arrow k, single k 1]

/-- The differential of the first factor has no sign, whatever the degree of the second, which
gets its identity. -/
theorem termDiff_first_sign [Nontrivial k] (z : TermIndex (IsTermwiseExtension.signPair' k) 1)
    (w : TermIndex (IsTermwiseExtension.signPair' k) (1 + 1)) :
    ∃ h, termDiff (Pi.eval (fun _ : Fin 2 => ShiftedDottedTL k) 1)
        (IsTermwiseExtension.signPair' k) 1 z w =
      eqToHom h := by
  have hzw : z.1 1 = w.1 1 := by
    suffices key : ∀ a b : (Σ q : {q : ℤ // ¬ IsZero ((single k 1).obj.as.X q)},
        ((single k 1).obj.as.X q).ι), a = b from key _ _
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩
    obtain rfl : 1 = a := hx
    obtain rfl : 1 = b := hy
    rfl
  refine ⟨congrArg (fun y : (Σ p : {p : ℤ //
      ¬ IsZero ((IsTermwiseExtension.signPair' k 1).obj.as.X p)},
    ((IsTermwiseExtension.signPair' k 1).obj.as.X p).ι) =>
      ((IsTermwiseExtension.signPair' k 1).obj.as.X y.1).X y.2) hzw, ?_⟩
  have hd :
      ((IsTermwiseExtension.signPair' k 1).obj.as.d (z.1 1).1 (w.1 1).1) (z.1 1).2 (w.1 1).2 = 0 :=
    if_neg fun e => e.2.1
  have h0 : (∑ j : Fin 2 with j < (0 : Fin 2), ((z.1 j).1 : ℤ)) = 0 := by simp
  simp only [termDiff]
  refine (Fin.sum_univ_two _).trans ?_
  erw [h0]
  simp only [Pi.eval_map, Fin.isValue, one_ne_zero, termUnit, dif_pos hzw]
  simp
  refine (congrArg₂ (fun a b => a + b) (one_zsmul _) ?_).trans (add_zero _)
  exact (congrArg _ hd).trans (zsmul_zero _)

/-- One complex gives back the application degree by degree: the places of total degree `n` lie
in its degree `n`, and the differential is the value at its differential. -/
theorem termDiff_one {E : Type*} [Category E] [Preadditive E]
    (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ E) (X : Fin 1 → ComplexColour k) (n : ℤ)
    (z : TermIndex X n) (w : TermIndex X (n + 1)) :
    ((z.1 0).1 : ℤ) = n ∧ termDiff Φ X n z w =
      Φ.map fun j => ((X j).obj.as.d (z.1 j).1 (w.1 j).1) (z.1 j).2 (w.1 j).2 := by
  refine ⟨(Fin.sum_univ_one _).symm.trans z.2, ?_⟩
  have h0 : (∑ j : Fin 1 with j < (0 : Fin 1), ((z.1 j).1 : ℤ)) = 0 := by simp
  simp only [termDiff]
  refine (Fin.sum_univ_one _).trans ?_
  erw [h0]
  refine (one_zsmul _).trans (congrArg Φ.map (funext fun j => ?_))
  exact if_pos (Subsingleton.elim j 0)

/-- The identities go to identities, whatever the degrees. -/
theorem termMap_id {r : ℕ} (X : Fin r → ComplexColour k) (n : ℤ) (z : TermIndex X n) (j : Fin r) :
    termMap (Pi.eval (fun _ : Fin r => ShiftedDottedTL k) j) (fun l => 𝟙 (X l).obj.as) n z z =
      𝟙 (termTuple z j) := by
  refine (dif_pos rfl).trans ?_
  exact (congrFun (congrFun (Category.comp_id _) (z.1 j).2) (z.1 j).2).trans
    (Mat_.id_apply_self _ _)

/-- A termwise extension is determined by the functor that it extends. -/
theorem termwiseExtension_unique {r : ℕ} {E : Type*} [Category E] [Preadditive E]
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ E)
    (Θ Θ' : (Fin r → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E))
    (h : IsTermwiseExtension Φ Θ) (h' : IsTermwiseExtension Φ Θ') : Nonempty (Θ ≅ Θ') := by
  obtain ⟨C, hC, e, hd, hf⟩ := h
  obtain ⟨C', hC', e', hd', hf'⟩ := h'
  let c : ∀ X, C X ≅ C' X := fun X =>
    HomologicalComplex.Hom.isoOfComponents (fun n => eqToIso ((hC X n).trans (hC' X n).symm))
      fun n m hnm => by
        obtain rfl : n + 1 = m := hnm
        have h1 := (hd X n).trans (hd' X n).symm
        simp only [eqToIso.hom]
        rw [← cancel_epi (eqToHom (hC X n).symm), ← cancel_mono (eqToHom (hC' X (n + 1)))]
        simpa using h1.symm
  refine ⟨NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (e X ≪≫ (HomotopyCategory.quotient _ _).mapIso (c X) ≪≫ (e' X).symm)) fun {X Y} F => ?_⟩
  have hF : ∀ j, ∃ f : (X j).obj.as ⟶ (Y j).obj.as, F j = ObjectProperty.homMk
      ((HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map f) := by
    intro j
    obtain ⟨f, hf⟩ :=
      (HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map_surjective (F j).hom
    exact ⟨f, InducedCategory.hom_ext hf.symm⟩
  choose f hf₀ using hF
  obtain rfl : F = fun j => ObjectProperty.homMk
      ((HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map (f j)) := funext hf₀
  obtain ⟨g, hg, hΘ⟩ := hf X Y f
  obtain ⟨g', hg', hΘ'⟩ := hf' X Y f
  have hcg : g ≫ (c Y).hom = (c X).hom ≫ g' := by
    ext n : 1
    have h1 := (hg n).trans (hg' n).symm
    simp only [c, HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
      eqToIso.hom]
    rw [← cancel_epi (eqToHom (hC X n).symm), ← cancel_mono (eqToHom (hC' Y n))]
    simpa using h1
  refine InducedCategory.hom_ext ?_
  change (Θ.map _).hom ≫ ((e Y).hom ≫ (HomotopyCategory.quotient _ _).map (c Y).hom ≫ (e' Y).inv) =
    ((e X).hom ≫ (HomotopyCategory.quotient _ _).map (c X).hom ≫ (e' X).inv) ≫ (Θ'.map _).hom
  rw [hΘ, hΘ']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, hcg, Functor.map_comp_assoc]

/-- A functor extended by complexes keeps the circles: the constant functor at the empty sum is no
termwise extension of the identity. -/
theorem not_isTermwiseExtension_zero [Nontrivial k]
    (Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ (ShiftedDottedTL k)))
    (hΘ : IsZero (Θ.obj fun _ => single k 0).obj) :
    ¬ IsTermwiseExtension (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) Θ := by
  rintro ⟨C, hC, e, hd, -⟩
  let X : Fin 1 → ComplexColour k := fun _ => single k 0
  have h0 := (IsZero.iff_id_eq_zero _).1 (hΘ.of_iso (e X).symm)
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zero (HomotopyCategory.quotient _ _)] at h0
  obtain ⟨H⟩ : Nonempty (Homotopy (𝟙 (C X)) 0) := ⟨HomotopyCategory.homotopyOfEq _ _ h0⟩
  have hempty : ∀ n : ℤ, n ≠ 0 → IsZero ((C X).X n) := fun n hn => by
    have : IsEmpty (TermIndex X n) := ⟨fun z => hn (by
      have hz := z.2
      rw [Fin.sum_univ_one] at hz
      exact hz.symm.trans (z.1 0).2.2.symm)⟩
    rw [hC X n, IsZero.iff_id_eq_zero]
    exact funext fun a => isEmptyElim (show TermIndex X n from a)
  have h2 := H.comm 0
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    (hempty 1 (by decide)).eq_of_tgt ((C X).d 0 1) 0,
    (hempty (-1) (by decide)).eq_of_src ((C X).d (-1) 0) 0] at h2
  simp at h2
  have h3 : IsZero (termObj (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) X 0) := by
    rw [← hC X 0, IsZero.iff_id_eq_zero]
    exact h2
  obtain ⟨z⟩ := (termIndex_single k (fun _ : Fin 1 => (0 : ℤ)) 0).2 (by simp)
  have h4 := congrFun (congrFun ((IsZero.iff_id_eq_zero _).1 h3) z) z
  exact id_unit_ne_zero k ((Mat_.id_apply_self
    (termObj (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) X 0) z).symm.trans h4)

/-- The evaluation at one complex is applied term by term, and a circle-free term stays nonzero. -/
theorem exists_isTermwiseExtension_eval [Nontrivial k] :
    ∃ Θ, IsTermwiseExtension (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) Θ ∧
      ¬ IsZero (Θ.obj fun _ => single k 0).obj := by
  have hΦ : AdditiveInEach (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) := by
    intro A B f i g h
    obtain rfl := Subsingleton.elim i 0
    simp
    rfl
  exact ⟨_, KirbyComplexes.isTermwiseExtension_totalFunctor hΦ, fun h =>
    not_isTermwiseExtension_zero k _ h (KirbyComplexes.isTermwiseExtension_totalFunctor hΦ)⟩

/-- The satellite functors are applied to complexes and to their filtered colimits. -/
theorem exists_extensions_satellite {r : ℕ} {u v : List Bool} (T : FramedTangle r u v)
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
    (hΦ : IsSatelliteFunctor T Φ) :
    ∃ (Θ : (Fin r → ComplexColour k) ⥤ SatelliteComplex k (u.length + v.length))
      (Ψ : (Fin r → Ind (ComplexColour k)) ⥤ Ind (SatelliteComplex k (u.length + v.length))),
      IsTermwiseExtension Φ Θ ∧ IsIndExtension Θ Ψ := by
  have hA : AdditiveInEach Φ := additiveInEach_of_lines fun i Y => (hΦ.1 i Y).1
  let Θ : (Fin r → ComplexColour k) ⥤ SatelliteComplex k (u.length + v.length) :=
    KirbyComplexes.totalFunctor hA
  obtain ⟨Ψ, hΨ⟩ := KirbyComplexes.exists_isIndExtension Θ
  exact ⟨Θ, Ψ, KirbyComplexes.isTermwiseExtension_totalFunctor hA, hΨ⟩

/-- One circle-free term in each of the degrees `0`, `1` and `2`, without differential. -/
def threeCells : ComplexColour k :=
  ⟨⟨cellComplex k (Fin 3) (fun a => (a : ℕ)) (fun _ => False) (fun _ => False) fun _ h => h.1⟩,
    isBounded_cellComplex k (Fin 3) (fun a => (a : ℕ)) (fun _ => False) (fun _ => False)
      fun _ h => h.1⟩

/-- A functor that is not linear, the constant one at a circle-free term, is applied to no
complexes term by term: the differentials would not square to zero. -/
theorem not_isTermwiseExtension_const [Nontrivial k] :
    ¬ ∃ Θ, IsTermwiseExtension
      ((Functor.const (Fin 1 → ShiftedDottedTL k)).obj (unit k)) Θ := by
  rintro ⟨Θ, C, hC, e, hd, -⟩
  let Φ := (Functor.const (Fin 1 → ShiftedDottedTL k)).obj (unit k)
  let X : Fin 1 → ComplexColour k := fun _ => threeCells k
  let place : ∀ (a : Fin 3) (n : ℤ), ((a : ℕ) : ℤ) = n → TermIndex X n := fun a n h =>
    ⟨fun _ => ⟨⟨(a : ℕ), not_isZero_of_index k (M := (threeCells k).obj.as.X (a : ℕ))
      ⟨a, rfl⟩ rfl⟩, ⟨a, rfl⟩⟩, (Fin.sum_univ_one _).trans h⟩
  have hentry : ∀ (n : ℤ) (z : TermIndex X n) (w : TermIndex X (n + 1)),
      termDiff Φ X n z w = 𝟙 (unit k) := fun n z w => by
    have h0 : (∑ j : Fin 1 with j < (0 : Fin 1), ((z.1 j).1 : ℤ)) = 0 := by simp
    simp only [termDiff]
    refine (Fin.sum_univ_one _).trans ?_
    erw [h0]
    exact one_zsmul _
  have hsq : termDiff Φ X 0 ≫ termDiff Φ X (0 + 1) = 0 := by
    rw [← hd X 0, ← hd X (0 + 1)]
    simp [HomologicalComplex.d_comp_d_assoc]
  have h1 := congrFun (congrFun hsq (place 0 0 rfl)) (place 2 (0 + 1 + 1) rfl)
  have hone : ∀ w : TermIndex X (0 + 1), w = place 1 (0 + 1) rfl := fun w => by
    obtain ⟨w, hw⟩ := w
    refine Subtype.ext (funext fun j => ?_)
    obtain rfl := Subsingleton.elim j 0
    rw [Fin.sum_univ_one] at hw
    show w 0 = _
    revert hw
    generalize w 0 = y
    obtain ⟨⟨q, hq⟩, ⟨a, ha⟩⟩ := y
    rintro (rfl : q = 0 + 1)
    obtain rfl : a = 1 := Fin.ext (by simpa using ha)
    rfl
  refine id_unit_ne_zero k (Eq.trans ?_ ((Mat_.comp_apply _ _ _ _).symm.trans h1))
  refine Eq.symm ((Finset.sum_eq_single (place 1 (0 + 1) rfl) (fun w _ hw => absurd (hone w) hw)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
  exact (congrArg₂ (fun (a b : unit k ⟶ unit k) => a ≫ b) (hentry _ _ _) (hentry _ _ _)).trans
    (Category.id_comp _)

/-- The functor is given back: one circle-free term in each place goes to its value at them, in
the sum of their degrees. -/
theorem termwiseExtension_single [Nontrivial k] {r : ℕ} {E : Type*} [Category E] [Preadditive E]
    [HasZeroObject (Mat_ E)] (Φ : (Fin r → ShiftedDottedTL k) ⥤ E)
    (Θ : (Fin r → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E))
    (h : IsTermwiseExtension Φ Θ) (p : Fin r → ℤ) :
    Nonempty ((Θ.obj fun j => single k (p j)).obj ≅
      (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (Mat_ E) (ComplexShape.up ℤ) (∑ j, p j)).obj
          ((Mat_.embedding E).obj (Φ.obj fun _ => unit k)))) := by
  obtain ⟨C, hC, e, -, -⟩ := h
  let X : Fin r → ComplexColour k := fun j => single k (p j)
  let N : ℤ := ∑ j, p j
  let M : Mat_ E := (Mat_.embedding E).obj (Φ.obj fun _ => unit k)
  have hz : ∀ n, n ≠ N → IsZero ((C X).X n) := fun n hn => by
    rw [hC X n, IsZero.iff_id_eq_zero]
    exact funext fun z => absurd ((termIndex_single k p n).1 ⟨z⟩) hn
  obtain ⟨z₀⟩ := (termIndex_single k p N).2 rfl
  let i : termObj Φ X N ≅ M :=
    { hom := fun z _ => eqToHom (termObj_single k Φ p N z z).2
      inv := fun _ z => eqToHom (termObj_single k Φ p N z z).2.symm
      hom_inv_id := funext fun z => funext fun w => by
        obtain rfl := (termObj_single k Φ p N z w).1
        refine (Mat_.comp_apply _ _ z z).trans ((Finset.sum_eq_single (PUnit.unit : M.ι)
          (fun a _ ha => absurd rfl ha) fun h => absurd (Finset.mem_univ _) h).trans ?_)
        exact (eqToHom_trans _ _).trans (Mat_.id_apply_self (termObj Φ X N) z).symm
      inv_hom_id := funext fun a => funext fun b => by
        refine (Finset.sum_eq_single z₀
          (fun z _ hz => absurd (termObj_single k Φ p N z z₀).1 hz)
          fun h => absurd (Finset.mem_univ _) h).trans ?_
        exact (eqToHom_trans _ _).trans (Mat_.id_apply_self M a).symm }
  let j : (C X).X N ≅ M := eqToIso (hC X N) ≪≫ i
  refine ⟨e X ≪≫ (HomotopyCategory.quotient _ _).mapIso
    (HomologicalComplex.Hom.isoOfComponents (fun n => if hn : n = N then
      eqToIso (congrArg (C X).X hn) ≪≫ j ≪≫
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) N M n hn).symm
      else (hz n hn).iso (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) N M n hn))
      fun n m hnm => ?_)⟩
  rcases eq_or_ne n N with rfl | hn
  · have hm : m ≠ N := fun h' => by
      have h'' : N + 1 = m := hnm
      omega
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) N M m hm).eq_of_tgt _ _
  · exact (hz n hn).eq_of_src _ _

/-- Homotopies are respected: a complex that is zero up to homotopy, though its terms need not be,
goes to zero. -/
theorem termwiseExtension_isZero
    (Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ (ShiftedDottedTL k)))
    (h : IsTermwiseExtension (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) Θ)
    (X : ComplexColour k) (hX : IsZero X) : IsZero (Θ.obj fun _ => X).obj := by
  obtain ⟨C, hC, e, -, hf⟩ := h
  let Y : Fin 1 → ComplexColour k := fun _ => X
  obtain ⟨g, hg, hΘ⟩ := hf Y Y fun _ => 0
  have hg0 : g = 0 := by
    ext n : 1
    have h1 : termMap (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0)
        (fun j : Fin 1 => (0 : (Y j).obj.as ⟶ (Y j).obj.as)) n = 0 := by
      funext z w
      simp only [termMap, Pi.eval_map]
      by_cases hzw : ((z.1 0).1 : ℤ) = (w.1 0).1
      · exact (dif_pos hzw).trans ((Mat_.comp_apply _ _ _ _).trans
          (Finset.sum_eq_zero fun a _ => zero_comp))
      · exact dif_neg hzw
    rw [← cancel_epi (eqToHom (hC Y n).symm), ← cancel_mono (eqToHom (hC Y n))]
    simpa using (hg n).trans h1
  have hid : (fun _ => ObjectProperty.homMk
      ((HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map 0) : Y ⟶ Y) = 𝟙 Y :=
    funext fun _ => hX.eq_of_src _ _
  rw [hid, hg0, Functor.map_zero, zero_comp, comp_zero, CategoryTheory.Functor.map_id] at hΘ
  exact (IsZero.iff_id_eq_zero _).2 hΘ

/-- Evaluation extends itself to ind-objects. -/
theorem isIndExtension_eval {C : Type 1} [Category.{0} C] :
    IsIndExtension (Pi.eval (fun _ : Fin 1 => C) 0) (Pi.eval (fun _ : Fin 1 => Ind C) 0) where
  preservesFilteredColimits i X := by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (colourInsertSelfIso 0 X).symm⟩
  restriction := ⟨Iso.refl _⟩

/-- In one variable the extension is the source's: the value at the colimit of a filtered system
is the colimit of the values. -/
theorem isIndExtension_colimit {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (Θ : (Fin 1 → C) ⥤ D) (Ψ : (Fin 1 → Ind C) ⥤ Ind D) (h : IsIndExtension Θ Ψ)
    {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ C) :
    Nonempty (Ψ.obj (fun _ => colimit (F ⋙ Ind.yoneda)) ≅
      colimit (F ⋙ Functor.pi' (fun _ : Fin 1 => 𝟭 C) ⋙ Θ ⋙ Ind.yoneda)) := by
  obtain ⟨e⟩ := h.restriction
  let none' : {j : Fin 1 // j ≠ 0} → Ind C := fun j => absurd (Subsingleton.elim j.1 0) j.2
  let G := Prod.sectR none' (Ind C) ⋙ colourInsert 0 ⋙ Ψ
  have : PreservesFilteredColimitsOfSize.{0, 0} G := h.preservesFilteredColimits 0 none'
  let α : Prod.sectR none' (Ind C) ⋙ colourInsert 0 ≅
      Functor.pi' (fun _ : Fin 1 => 𝟭 (Ind C)) :=
    NatIso.pi' fun j => by
      obtain rfl := Subsingleton.elim j 0
      exact colourInsertSelfIso 0 none' ≪≫ (Functor.pi'CompEval (fun _ : Fin 1 => 𝟭 (Ind C)) 0).symm
  let i : G ≅ Functor.pi' (fun _ : Fin 1 => 𝟭 (Ind C)) ⋙ Ψ := Functor.isoWhiskerRight α Ψ
  exact ⟨((i.app _).symm ≪≫ preservesColimitIso G (F ⋙ Ind.yoneda)) ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (F ⋙ Ind.yoneda) i ≪≫
      Functor.isoWhiskerLeft (F ⋙ Functor.pi' (fun _ : Fin 1 => 𝟭 C)) e)⟩

/-- Every functor extends to ind-objects, in only one way up to natural isomorphism. -/
theorem isIndExtension_exists_unique {C D : Type 1} [Category.{0} C] [Category.{0} D] {r : ℕ}
    (Θ : (Fin r → C) ⥤ D) :
    (∃ Ψ, IsIndExtension Θ Ψ) ∧
      ∀ Ψ Ψ', IsIndExtension Θ Ψ → IsIndExtension Θ Ψ' → Nonempty (Ψ ≅ Ψ') :=
  ⟨KirbyComplexes.exists_isIndExtension Θ, fun _ _ h h' => h.restriction.elim fun e =>
    h'.restriction.elim fun e' => KirbyComplexes.nonempty_iso_of_piYoneda
      h.preservesFilteredColimits h'.preservesFilteredColimits (e ≪≫ e'.symm)⟩

/-- The constant functor at the empty sum is no extension of the evaluation. -/
theorem not_isIndExtension_zero [Nontrivial k] :
    ¬ IsIndExtension (Pi.eval (fun _ : Fin 1 => AnnularBarNatan k) 0)
      ((Functor.const (Fin 1 → Ind (AnnularBarNatan k))).obj
        (Ind.yoneda.obj ⟨PEmpty, PEmpty.elim⟩)) := by
  intro h
  obtain ⟨e⟩ := h.restriction
  let M : AnnularBarNatan k := (Mat_.embedding _).obj (unit k)
  let Z : AnnularBarNatan k := ⟨PEmpty, PEmpty.elim⟩
  let e' : Z ≅ M := Ind.yoneda.preimageIso (e.app fun _ => M)
  have hZ : IsZero Z := (IsZero.iff_id_eq_zero _).2 (funext fun a => PEmpty.elim a)
  exact not_isZero_of_index k (M := M) PUnit.unit rfl (hZ.of_iso e'.symm)

open scoped Classical in
/-- Whether an ind-object of `ℕ` lies above every number. -/
def isUnbounded : Ind ℕ ⥤ Bool where
  obj X := decide (∀ n : ℕ, Nonempty (Ind.yoneda.obj n ⟶ X))
  map {X Y} f := homOfLE (by
    by_cases h : ∀ n : ℕ, Nonempty (Ind.yoneda.obj n ⟶ X)
    · have h' : ∀ n : ℕ, Nonempty (Ind.yoneda.obj n ⟶ Y) := fun n => (h n).map (· ≫ f)
      simp [h, h']
    · simp [h])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A functor of ind-objects that is false on every number and true on their colimit. -/
def jumpFunctor : (Fin 1 → Ind ℕ) ⥤ Ind Bool :=
  Pi.eval (fun _ : Fin 1 => Ind ℕ) 0 ⋙ isUnbounded ⋙ Ind.yoneda

/-- A functor that jumps at a colimit extends nothing: filtered colimits must be preserved. -/
theorem not_isIndExtension_jump :
    ¬ IsIndExtension ((Functor.const (Fin 1 → ℕ)).obj false) jumpFunctor := by
  classical
  intro h
  let X : {j : Fin 1 // j ≠ 0} → Ind ℕ := fun j => absurd (Subsingleton.elim j.1 0) j.2
  let F := Prod.sectR X (Ind ℕ) ⋙ colourInsert 0 ⋙ jumpFunctor
  have : PreservesFilteredColimitsOfSize.{0, 0} F := h.preservesFilteredColimits 0 X
  let e : F ≅ isUnbounded ⋙ Ind.yoneda :=
    Functor.isoWhiskerRight (colourInsertSelfIso 0 X) (isUnbounded ⋙ Ind.yoneda)
  have hb : ∀ n : ℕ, isUnbounded.obj ((Ind.yoneda (C := ℕ)).obj n) = false := fun n => by
    refine decide_eq_false fun hn => ?_
    obtain ⟨f⟩ := hn (n + 1)
    have := leOfHom (Ind.yoneda.preimage f)
    omega
  have ht : isUnbounded.obj (colimit (Ind.yoneda (C := ℕ))) = true :=
    decide_eq_true fun n => ⟨colimit.ι (Ind.yoneda (C := ℕ)) n⟩
  let s : Cocone (Ind.yoneda (C := ℕ) ⋙ F) :=
    { pt := Ind.yoneda.obj false
      ι := { app := fun n => e.hom.app _ ≫ Ind.yoneda.map (eqToHom (hb n))
             naturality := fun a b g => by
              obtain ⟨u, hu⟩ := Ind.yoneda.map_surjective
                ((e.app (Ind.yoneda.obj a)).inv ≫ F.map (Ind.yoneda.map g) ≫
                  e.hom.app _ ≫ Ind.yoneda.map (eqToHom (hb b)))
              rw [Subsingleton.elim u (eqToHom (hb a))] at hu
              simp [hu] } }
  have f := (e.app _).inv ≫ (isColimitOfPreserves F (colimit.isColimit _)).desc s
  have := leOfHom (Ind.yoneda.preimage f)
  exact absurd (ht.symm.le.trans this) (by decide)

/-- Placed in degree zero, every map up to homotopy comes from a map of annular objects. -/
theorem inDegreeZero_full : (ComplexColour.inDegreeZero k).Full := by
  refine ⟨fun {M N} φ => ?_⟩
  obtain ⟨g, hg⟩ :=
    (HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map_surjective φ.hom
  obtain ⟨f, hf⟩ :=
    (HomologicalComplex.single (AnnularBarNatan k) (ComplexShape.up ℤ) 0).map_surjective g
  exact ⟨f, InducedCategory.hom_ext (by rw [← hg, ← hf]; rfl)⟩

/-- A map of annular objects is itself in degree zero. -/
theorem inDegreeZero_map {M N : AnnularBarNatan k} (f : M ⟶ N) :
    ∃ g : ((ComplexColour.inDegreeZero k).obj M).obj.as ⟶
        ((ComplexColour.inDegreeZero k).obj N).obj.as,
      ((ComplexColour.inDegreeZero k).map f).hom =
        (HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map g ∧
      g.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv :=
  ⟨(HomologicalComplex.single _ _ 0).map f, rfl, HomologicalComplex.single_map_f_self _ _ f⟩

/-- A nonzero object stays nonzero. -/
theorem not_isZero_inDegreeZero [Nontrivial k] :
    ¬ IsZero ((ComplexColour.inDegreeZero k).obj ((Mat_.embedding _).obj (unit k))) := by
  intro h
  have := inDegreeZero_faithful k
  let M : AnnularBarNatan k := (Mat_.embedding _).obj (unit k)
  have h0 : (𝟙 M : M ⟶ M) = 0 := (ComplexColour.inDegreeZero k).map_injective (h.eq_of_src _ _)
  exact not_isZero_of_index k (M := M) PUnit.unit rfl ((IsZero.iff_id_eq_zero _).2 h0)

/-- In every number of variables each projection extends itself. -/
theorem isIndExtension_proj {C : Type 1} [Category.{0} C] {r : ℕ} (j : Fin r) :
    IsIndExtension (Pi.eval (fun _ : Fin r => C) j) (Pi.eval (fun _ : Fin r => Ind C) j) where
  preservesFilteredColimits i X := by
    refine ⟨fun J _ _ => ?_⟩
    by_cases h : j = i
    · subst h
      exact preservesColimitsOfShape_of_natIso (colourInsertSelfIso j X).symm
    · have := IsFiltered.isConnected J
      have : PreservesColimitsOfShape J ((Functor.const (Ind C)).obj (X ⟨j, h⟩)) :=
        ⟨fun {K} => ⟨fun {c} _ => ⟨IsColimit.ofIsoColimit (isColimitConstCocone J (X ⟨j, h⟩))
          (Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _))⟩⟩⟩
      exact preservesColimitsOfShape_of_natIso (colourInsertOtherIso i X j h).symm
  restriction := ⟨Iso.refl _⟩

/-- For one colour, applying an additive functor term by term is the induced functor of homotopy
categories: a complex goes to the complex of the values, a chain map to that of its values. -/
theorem termwiseExtension_one_variable {E : Type*} [Category.{0} E] [Preadditive E]
    (F : ShiftedDottedTL k ⥤ E) [F.Additive]
    {Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)}
    (h : IsTermwiseExtension (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0 ⋙ F) Θ) :
    Nonempty (Θ ⋙ ObjectProperty.ι _ ≅ Pi.eval (fun _ : Fin 1 => ComplexColour k) 0 ⋙
      ObjectProperty.ι _ ⋙ F.mapMat_.mapHomotopyCategory (ComplexShape.up ℤ)) :=
  KhovanovStudies.Termwise.nonempty_iso_mapHomotopyCategory F h

/-- The evaluation applied term by term gives back every complex: the differentials keep their
direction and sign. -/
theorem termwiseExtension_eval_obj
    (Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ (ShiftedDottedTL k)))
    (h : IsTermwiseExtension (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) Θ)
    (X : Fin 1 → ComplexColour k) : Nonempty ((Θ.obj X).obj ≅ (X 0).obj) := by
  obtain ⟨e⟩ := termwiseExtension_one_variable k (𝟭 (ShiftedDottedTL k)) h
  let D := (X 0).obj.as
  exact ⟨e.app X ≪≫ (HomotopyCategory.quotient _ _).mapIso
    (HomologicalComplex.Hom.isoOfComponents (C₁ := ((𝟭 (ShiftedDottedTL k)).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj D) (C₂ := D) (fun n => Iso.refl (D.X n))
      fun p q _ => (Category.id_comp (D.d p q)).trans (Category.comp_id (D.d p q)).symm)⟩

/-- No shifted tensor power is zero: the polynomial representation sees its identity. -/
theorem id_power_ne_zero [Nontrivial k] (A : ShiftedDottedTL k) : 𝟙 A ≠ 0 := by
  intro h
  have h0 : 𝟙 A.1 = 0 := congrArg Subtype.val h
  have h1 := (CategoryTheory.Functor.map_id (DottedTL.pol k) A.1).symm.trans
    ((congrArg (DottedTL.pol k).map h0).trans ((DottedTL.pol k).map_zero _ _))
  have key : ∀ x : List Unit,
      Nontrivial ↥(PresentedBicategory.wordObj (C := ModuleCat.{0} k) (DottedTL.polModel (k := k)).map x
        (ModuleCat.of k k)) := by
    intro x
    induction x with
    | nil => exact inferInstanceAs (Nontrivial k)
    | cons a x ih => exact @Function.nontrivial Bool _ _ ih
  obtain ⟨v, hv⟩ := @exists_ne _ (key A.1.1) 0
  exact hv (congrArg (fun g => (ModuleCat.Hom.hom g) v) h1)

/-- An annular object in degree zero, its summands indexed by themselves. -/
def degreeZero (M : AnnularBarNatan k) : ComplexColour k :=
  ⟨⟨{ X := fun p => ⟨PLift (p = 0) × M.ι, fun a => M.X a.2⟩
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => zero_comp }⟩,
    (Set.finite_singleton (0 : ℤ)).subset fun p hp => by
      by_contra h
      exact hp ((IsZero.iff_id_eq_zero _).2 (funext fun a => absurd a.1.down h))⟩

variable {k}

/-- A termwise extension forces additivity in each variable: a sum of two maps factors through two
copies of the source, and the extension respects that composite. -/
theorem additiveInEach_of_isTermwiseExtension [Nontrivial k] {r : ℕ} {E : Type*} [Category E]
    [Preadditive E] {Φ : (Fin r → ShiftedDottedTL k) ⥤ E}
    {Θ : (Fin r → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)}
    (hΘ : IsTermwiseExtension Φ Θ) : AdditiveInEach Φ := by
  classical
  obtain ⟨C, hC, e, -, hmap⟩ := hΘ
  intro A B f i g₁ g₂
  let both : Fin r → AnnularBarNatan k := fun j =>
    ⟨{b : Bool // j = i ∨ b = true}, fun _ => A j⟩
  let X : Fin r → ComplexColour k := fun j => degreeZero k ((Mat_.embedding _).obj (A j))
  let P : Fin r → ComplexColour k := fun j => degreeZero k (both j)
  let Y : Fin r → ComplexColour k := fun j => degreeZero k ((Mat_.embedding _).obj (B j))
  let out : ∀ j, Bool → (A j ⟶ B j) := fun j b =>
    if b then Function.update f i g₁ j else Function.update f i g₂ j
  let φ : ∀ j, (X j).obj.as ⟶ (P j).obj.as := fun j =>
    { f := fun _ => fun _ _ => 𝟙 (A j)
      comm' := fun _ _ _ => comp_zero.trans zero_comp.symm }
  let ψ : ∀ j, (P j).obj.as ⟶ (Y j).obj.as := fun j =>
    { f := fun _ => fun a _ => out j a.2.1
      comm' := fun _ _ _ => comp_zero.trans zero_comp.symm }
  obtain ⟨g, hg, hΘg⟩ := hmap X P φ
  obtain ⟨g', hg', hΘg'⟩ := hmap P Y ψ
  obtain ⟨g'', hg'', hΘg''⟩ := hmap X Y fun j => φ j ≫ ψ j
  let aφ : X ⟶ P := fun j => ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (φ j))
  let aψ : P ⟶ Y := fun j => ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (ψ j))
  let aφψ : X ⟶ Y := fun j =>
    ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (φ j ≫ ψ j))
  change (Θ.map aφ).hom = _ at hΘg
  change (Θ.map aψ).hom = _ at hΘg'
  change (Θ.map aφψ).hom = _ at hΘg''
  have hmk : aφψ = aφ ≫ aψ := funext fun j => ObjectProperty.hom_ext _
    ((HomotopyCategory.quotient _ _).map_comp (φ j) (ψ j))
  rw [hmk, Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, hΘg, hΘg'] at hΘg''
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left] at hΘg''
  rw [← Functor.map_comp_assoc, Iso.cancel_iso_inv_right] at hΘg''
  have hempty : ∀ n : ℤ, n ≠ 0 → ∀ Z : Fin r → AnnularBarNatan k,
      IsZero ((C fun j => degreeZero k (Z j)).X n) := fun n hn Z => by
    rw [hC, IsZero.iff_id_eq_zero]
    exact funext fun (z : TermIndex (fun j => degreeZero k (Z j)) n) => absurd
      (z.2.symm.trans (Finset.sum_eq_zero fun j _ => (z.1 j).2.1.down)) hn
  have hH := (HomotopyCategory.homotopyOfEq _ _ hΘg'').comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    (hempty 1 (by decide) _).eq_of_tgt ((C X).d 0 1) 0,
    (hempty (-1) (by decide) _).eq_of_src ((C Y).d (-1) 0) 0] at hH
  simp only [zero_comp, comp_zero, zero_add] at hH
  have hterm : termMap Φ φ 0 ≫ termMap Φ ψ 0 = termMap Φ (fun j => φ j ≫ ψ j) 0 := by
    rw [← hg 0, ← hg' 0, ← hg'' 0]
    simp only [HomologicalComplex.comp_f] at hH
    simp [reassoc_of% hH]
  have hne : ∀ (M : AnnularBarNatan k) (a : M.ι), ¬ IsZero ((degreeZero k M).obj.as.X 0) :=
    fun M a h => id_power_ne_zero k (M.X a) ((Mat_.id_apply_self ((degreeZero k M).obj.as.X 0)
      ((⟨rfl⟩, a) : PLift ((0 : ℤ) = 0) × M.ι)).symm.trans
        (congrFun (congrFun ((IsZero.iff_id_eq_zero _).1 h) (⟨rfl⟩, a)) (⟨rfl⟩, a)))
  let zX : TermIndex X 0 := ⟨fun j =>
    ⟨⟨0, hne ((Mat_.embedding _).obj (A j)) PUnit.unit⟩, (⟨rfl⟩, PUnit.unit)⟩, by simp⟩
  let zY : TermIndex Y 0 := ⟨fun j =>
    ⟨⟨0, hne ((Mat_.embedding _).obj (B j)) PUnit.unit⟩, (⟨rfl⟩, PUnit.unit)⟩, by simp⟩
  let zP : Bool → TermIndex P 0 := fun b => ⟨fun j =>
    ⟨⟨0, hne (both j) ⟨true, Or.inr rfl⟩⟩, (⟨rfl⟩,
      if h : j = i then ⟨b, Or.inl h⟩ else ⟨true, Or.inr rfl⟩)⟩, by simp⟩
  have h := congrFun (congrFun hterm zX) zY
  replace h := (Mat_.comp_apply (termMap Φ φ 0) (termMap Φ ψ 0) zX zY).symm.trans h
  have hcover : ∀ z : TermIndex P 0, z = zP ((z.1 i).2.2.1) := fun z => by
    refine Subtype.ext (funext fun j => ?_)
    have key : ∀ (y : Σ p : {p : ℤ // ¬ IsZero ((P j).obj.as.X p)}, ((P j).obj.as.X p).ι) (b : Bool),
        (j = i → y.2.2.1 = b) → y = ⟨⟨0, hne (both j) ⟨true, Or.inr rfl⟩⟩, (⟨rfl⟩,
          if h : j = i then ⟨b, Or.inl h⟩ else ⟨true, Or.inr rfl⟩)⟩ := by
      rintro ⟨⟨p, hp⟩, ⟨⟨rfl : p = 0⟩, ⟨c, hc⟩⟩⟩ b hb
      by_cases hji : j = i
      · obtain rfl : c = b := hb hji
        simp [hji]
      · obtain rfl : c = true := hc.resolve_left hji
        simp [hji]
    exact key (z.1 j) _ fun hji => by subst hji; rfl
  have hbij : Function.Bijective zP := ⟨fun b b' hbb => by
    have := congrArg (fun z : TermIndex P 0 => (z.1 i).2.2.1) hbb
    simpa [zP] using this, fun z => ⟨_, (hcover z).symm⟩⟩
  replace h := (((Fintype.sum_bool _).symm.trans
    (Fintype.sum_bijective zP hbij _ _ fun _ => rfl))).trans h
  have hcomp : ∀ {M N : AnnularBarNatan k} (u : M ⟶ N) (a : M.ι) (b : N.ι),
      (u ≫ 𝟙 N) a b = u a b := fun u a b => by rw [Category.comp_id]
  have hentry : ∀ b : Bool, termMap Φ φ 0 zX (zP b) ≫ termMap Φ ψ 0 (zP b) zY =
      Φ.map (Function.update f i (if b then g₁ else g₂)) := fun b => by
    refine (Φ.map_comp _ _).symm.trans (congrArg Φ.map (funext fun j => ?_))
    change ((φ j).f 0 ≫ 𝟙 _) (zX.1 j).2 ((zP b).1 j).2 ≫
      ((ψ j).f 0 ≫ 𝟙 _) ((zP b).1 j).2 (zY.1 j).2 = _
    rw [hcomp, hcomp]
    change 𝟙 (A j) ≫ out j (((zP b).1 j).2.2.1) = _
    by_cases hji : j = i
    · subst hji
      cases b <;> simp [zP, out]
    · simp [zP, out, hji]
  have hsum : termMap Φ (fun j => φ j ≫ ψ j) 0 zX zY =
      Φ.map (Function.update f i (g₁ + g₂)) := by
    refine congrArg Φ.map (funext fun j => ?_)
    refine (dif_pos rfl).trans ?_
    refine (hcomp _ _ _).trans ?_
    refine (Mat_.comp_apply _ _ _ _).trans ?_
    change ∑ a : PLift ((0 : ℤ) = 0) × {b : Bool // j = i ∨ b = true}, 𝟙 (A j) ≫ out j a.2.1 = _
    simp only [Category.id_comp, out]
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ (⟨rfl⟩ : PLift ((0 : ℤ) = 0))]
    by_cases hji : j = i
    · subst hji
      rw [← Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b => Or.inl rfl).symm (fun b : Bool =>
        if b then g₁ else g₂) _ (fun b => by cases b <;> simp)]
      simp
    · rw [Fintype.sum_eq_single (⟨true, Or.inr rfl⟩ : {b : Bool // j = i ∨ b = true})
        fun a ha => absurd (Subtype.ext (a.2.resolve_left hji)) ha]
      simp [hji]
  rw [hentry, hentry, hsum] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h.symm

/-- Over a nontrivial ring the functors that are applied to complexes term by term are exactly
those additive in each variable. -/
theorem exists_isTermwiseExtension_iff [Nontrivial k] {r : ℕ} {E : Type*} [Category E]
    [Preadditive E] (Φ : (Fin r → ShiftedDottedTL k) ⥤ E) :
    (∃ Θ, IsTermwiseExtension Φ Θ) ↔ AdditiveInEach Φ :=
  ⟨fun ⟨_, h⟩ => additiveInEach_of_isTermwiseExtension h,
    fun h => ⟨_, KirbyComplexes.isTermwiseExtension_totalFunctor h⟩⟩

end FoamCat.ComplexColourTest

end
