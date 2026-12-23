/-
Tests for Khovanov homology of cables as a functor and for Kirby-coloured Khovanov homology.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.FoamCategories.Kirby.CablingTuples
import Canon.Lemmas.FoamCategories.Kirby.PolFunctor
import Canon.Lemmas.FoamCategories.Kirby.SplitLinkHomology
import Canon.FoamCategories.Kirby.KirbyColour.Sanity
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Systems
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.UnknotRanks
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value
import Canon.Lemmas.FoamCategories.Kirby.UnknotCabling
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Choices
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Extension
import Canon.Lemmas.KhovanovStudies.CrossinglessRanks
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.KhovanovStudies.KirbyShift.Orientation
import Canon.Lemmas.KhovanovStudies.UnknotCable
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.FurtherNotions.AlternatingFraming
import Canon.Lemmas.FurtherNotions.Models.Discs.UnknotDots
import Canon.Lemmas.FurtherNotions.SublinkValue
import Canon.Lemmas.FurtherNotions.UnknotHomology
import Canon.Models.FurtherNotions.ColouredUnique.Change

/-!
# Tests for Kirby-coloured Khovanov homology

* The degrees: a shift raises `q` by its sum, adding a pair keeps them, a dot raises `q` by `2`, a
  regrading is added on its parity class only.
* One parallel of each component is the cable `L(1, 0)` of lasagna skein theory, framed alike.
* Neighbouring parallels run against each other: the framing number of a cable is the quadratic form
  of the linking matrix at the parities of the numbers of parallels.
* A cup and the cap at the same places make a circle, with the cap one place further a zigzag, and a
  dot slides along a cup; so do their images under a cabling functor.
* For the link without components the functor exists and the coloured homology is the homology of
  the empty link, so a zero space is not it in a theory that does not vanish; the zero functor is
  not a functor of cables in such a theory; the theory whose diagrams multiply labels has none
  for a link with a component.  A functor of cables extends to colours among bigraded
  spaces, such as the polynomial representation, which keeps its ranks.
* On the round unknot every cabling functor of `gl₂` homology has the graded ranks of the
  polynomial representation, `q^t (q + q⁻¹)^m`; the zero functor is none.  Along every tube of
  framing zero about an unknot it is isomorphic to this representation, with the cups, the caps and
  the dots, so a coloured unknot has the value of the representation at its colour.
* For an algebra of `gl₂` Khovanov–Rozansky homology the values are Khovanov homology of diagrams
  of the cables.
* In every cabling functor a birth followed by the death of the same parallels is twice the
  identity, by the death of a new and an old parallel the identity; two handles on one parallel give
  zero, and after a birth the handles on the two new parallels act alike.
* A functor of tuples of shifted tensor powers extends additively to tuples of objects of the
  annular Bar-Natan category.
* Only Khovanov homology has a cabling in Khovanov homology: for the link without components the
  theory of rank one has a functor of cables, but not such a cabling.
* The tensor product of two polynomial representations is multilinear in two variables; a morphism
  with one component zero goes to zero, one with a component multiplied by a scalar to the multiple;
  a constant functor with a non-zero value is not multilinear.
* The graded polynomial representation has the degrees of the cables of an unknot.
* The coloured homology has one summand for each parity of the components.
* With every component in the sublink that keeps one strand the coloured homology is the homology
  of the link itself, as a framed link.
* Every multilinear functor has a value at the colours; on the one with the graded ranks of the
  cables of an unknot of framing zero the Kirby colour has rank two in bidegree `(0, 0)`, one for
  each half, and none in `(0, 1)`, where a single strand keeps its line.
* The cabling functor and the coloured homology for `gl₂` homology are the regraded ones without a
  regrading; one strand on every component gives the link itself; the shift to degrees without
  orientations is half the framing number of a cable, does not change when all components are
  reversed and changes by twice a linking number when one of two is.
* The homology of a coloured link is unique: every cabling functor along every tube that presents
  the link, extended to colours in any way, computes it, and so for satellites.
* Coloured by symmetric powers a link has the invariants of symmetric groups on the homology of its
  cables; for the unknot of framing zero these have the ranks of quantum integers, and a half of the
  Kirby colour has one line in each of the bidegrees `(0, 0)`, `(0, -2)` and so on.
* The Kirby-coloured homology `Kh(L₁ ∪ L₂^ω)` is computed by every cabling functor, is the sum of
  the homologies coloured by the halves, has the ranks of quantum integers for the unknot of framing
  zero, and is that of the empty link, not zero, for a link without components.
* In renormalized degrees the summand of a parity is moved by half the framing number of its cables;
  where all framings and linking numbers are zero it is `Kh(L₁ ∪ L₂^ω)`.
* Without a sublink every parity occurs; with every component in the sublink only the odd one, and
  the satellite has the renormalized homology of the link itself.  Reversing a set of components
  moves the shift by twice their linking number with the rest, and two orientations of one link
  differ by half the difference of their framing numbers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold TensorProduct Matrix

namespace FoamCat.KirbyColour.ColouredHomologySanity

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A shift `t` raises `q` by its sum and keeps the homological degree. -/
theorem cableDegree_shift (t : Fin n → ℤ) (m : Fin n → ℕ) (h q : ℤ) :
    cableDegree t m (h, q + ∑ i, t i) = (h, q) := by
  simp [cableDegree]

/-- A regrading is added to the degrees: what lay over `p` lies over `p + d`. -/
theorem cableDegree_regrade (t : Fin n → ℤ) (m : Fin n → ℕ) (p c : ℤ × ℤ) :
    cableDegree t m (p + c) (fun _ => c) = cableDegree t m p := by
  simp [cableDegree]

/-- A regrading moves the cables of its parity class and no others: of one component with the
value `(1, -1)` on the odd class, three parallels move and two do not. -/
theorem cableDegree_parity :
    cableDegree (n := 1) 0 (fun _ => 3) (1, -1) (fun a => if a 0 = 1 then (1, -1) else 0) = 0 ∧
      cableDegree (n := 1) 0 (fun _ => 2) (1, -1) (fun a => if a 0 = 1 then (1, -1) else 0) =
        (1, -1) := by
  decide

/-- Adding a pair of parallels keeps the degrees, so births and deaths have degree zero. -/
theorem cableDegree_addPair (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (p : ℤ × ℤ)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) : cableDegree t (addPair m i) p d = cableDegree t m p d := by
  have h : (fun l => (addPair m i l : ZMod 2)) = fun l => (m l : ZMod 2) := funext fun l => by
    refine (ZMod.natCast_eq_natCast_iff' _ _ _).2 ?_
    by_cases hl : l = i
    · subst hl; simp [addPair]
    · simp [addPair, hl]
  simp only [cableDegree, h]

/-- Lowering a shift by `2`, as a dot does, raises the degree `q` of the cable by `2`. -/
theorem cableDegree_dot (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (p : ℤ × ℤ)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    cableDegree (t - Pi.single i 2) m p d =
      ((cableDegree t m p d).1, (cableDegree t m p d).2 + 2) := by
  simp [cableDegree, Finset.sum_sub_distrib]
  ring

/-- **Shifts raise the quantum degree** by their sum. -/
theorem shiftedDegree_add (t : Fin n → ℤ) (h q : ℤ) :
    shiftedDegree t (h, q + ∑ i, t i) = (h, q) := by
  simp [shiftedDegree]

/-- A dot, which lowers a shift by `2`, raises the quantum degree of the cable by `2`. -/
theorem shiftedDegree_dot (t : Fin n → ℤ) (i : Fin n) (p : ℤ × ℤ) :
    shiftedDegree (t - Pi.single i 2) p = shiftedDegree t p + (0, 2) := by
  simp [shiftedDegree, Finset.sum_sub_distrib]
  ring

/-- **One parallel of each component is the cable `L(1, 0)`**: the same curves with the same
directions and the same fields. -/
theorem framedCable_one_eq_cable (T : Knot.Tube L) :
    framedCable T (fun _ => 1) = Lasagna.cable T.toSphere (fun _ => 1, fun _ => 0) := by
  let e : Parallel (fun _ : Fin n => 1) →
      Lasagna.Strand ((fun _ : Fin n => 1), fun _ : Fin n => 0) := fun a => ⟨a.1, .inl 0⟩
  have he : Function.Surjective e := fun b => by
    obtain ⟨l, x | x⟩ := b
    · exact ⟨⟨l, 0⟩, by simp [e, Subsingleton.elim x 0]⟩
    · exact x.elim0
  have hcurve : ∀ j, (alternatingCable T fun _ => 1).toSphere j =
      Lasagna.strandCurve T.toSphere (e ((Fintype.equivFin _).symm j)) := fun j => by
    funext t
    obtain ⟨a, rfl⟩ := (Fintype.equivFin (Parallel fun _ : Fin n => 1)).surjective j
    simp [alternatingCable, parallelCurve, Lasagna.strandCurve, e, Lasagna.Strand.point,
      Lasagna.Strand.direction, parallelSign, Knot.Tube.toSphere]
  apply Lasagna.OrientedFramedLink.ext
  · ext v
    constructor
    · rintro ⟨j, t, c, hc, rfl⟩
      rw [hcurve]
      exact ⟨_, t, c, hc, rfl⟩
    · rintro ⟨b, t, c, hc, rfl⟩
      obtain ⟨a, rfl⟩ := he b
      refine ⟨Fintype.equivFin _ a, t, c, hc, ?_⟩
      rw [hcurve, Equiv.symm_apply_apply]
  · ext v
    constructor
    · rintro ⟨j, t, rfl⟩
      refine ⟨e ((Fintype.equivFin _).symm j), t, ?_⟩
      obtain ⟨a, rfl⟩ := (Fintype.equivFin (Parallel fun _ : Fin n => 1)).surjective j
      simp [e, Lasagna.Strand.point, parallelSign]
    · rintro ⟨b, t, rfl⟩
      obtain ⟨a, rfl⟩ := he b
      refine ⟨Fintype.equivFin _ a, t, ?_⟩
      simp [e, Lasagna.Strand.point, parallelSign]

/-- **Neighbouring parallels run against each other**: the framing number of the cable is the value
of the quadratic form of the linking matrix at the parities of the numbers of parallels, so two
parallels of a knot have framing number zero, whatever its framing. -/
theorem framingNumber_framedCable (T : Knot.Tube L) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = f i) (m : Fin n → ℕ) :
    Lasagna.GlTwo.framingNumber (framedCable T m) = (fun i => ((m i % 2 : ℕ) : ℤ)) ⬝ᵥ
      (L.toSphere.linkingMatrix f *ᵥ fun i => ((m i % 2 : ℕ) : ℤ)) :=
  FurtherNotions.KirbyColour.framingNumber_framedCable T hf m

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- A cup and the cap at the same places make a circle, which is twice the identity. -/
theorem cupAt_capAt_self (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i) :
    cupAt (k := k) t m i j hj i ≫ capAt t m i j hj i = (2 : k) • 𝟙 (powers k t m i) := by
  simp only [cupAt, capAt, dif_pos]
  exact Subtype.ext (DottedTL.cup_cap_self rfl rfl (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod, addPair]; omega) (by simp [DottedTLGen.dom, addPair]; omega)
    (by simp [DottedTLGen.cod]; omega))

/-- **The places count**: a cup and the cap one place further make a zigzag, the identity; so in
every cabling functor the birth of two parallels followed by the death of the next two is the
identity. -/
theorem cupAt_capAt_next (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j + 1 ≤ m i) :
    cupAt (k := k) t m i j (by omega) ≫ capAt t m i (j + 1) hj = 𝟙 (powers k t m) ∧
    ∀ (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) (Φ : MultilinearFunctor k n),
      IsKhovanovCablingFunctor A T Φ → ∀ p, Φ.toFunctor.map (cupAt t m i j (by omega)) p ≫
        Φ.toFunctor.map (capAt t m i (j + 1) hj) p = 𝟙 _ := by
  have key : cupAt (k := k) t m i j (by omega) ≫ capAt t m i (j + 1) hj = 𝟙 (powers k t m) := by
    funext l
    show cupAt (k := k) t m i j (by omega) l ≫ capAt t m i (j + 1) hj l = 𝟙 _
    by_cases hl : l = i
    · subst hl
      simp only [cupAt, capAt, dif_pos]
      exact Subtype.ext (DottedTL.cup_cap_left rfl (by omega) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod, addPair]; omega) (by simp [DottedTLGen.dom, addPair]; omega)
        (by simp [DottedTLGen.cod]; omega))
    · simp only [cupAt, capAt, dif_neg hl, eqToHom_trans, eqToHom_refl]
  refine ⟨key, fun A T Φ _ p => ?_⟩
  have h := congrFun (congrArg Φ.toFunctor.map key) p
  rwa [Φ.toFunctor.map_comp, Φ.toFunctor.map_id] at h

/-- **A dot slides along a cup**: it may lie on either of the two new strands; so in every cabling
functor the dots on two parallels that were born together agree. -/
theorem cupAt_dotAt (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i)
    (h₀ : j < addPair m i i) (h₁ : j + 1 < addPair m i i) :
    cupAt (k := k) t m i j hj ≫ dotAt t (addPair m i) ⟨i, j, h₀⟩ =
      cupAt t m i j hj ≫ dotAt t (addPair m i) ⟨i, j + 1, h₁⟩ ∧
    ∀ (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) (Φ : MultilinearFunctor k n),
      IsKhovanovCablingFunctor A T Φ → ∀ p, Φ.toFunctor.map (cupAt t m i j hj) p ≫
        Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, j, h₀⟩) p =
      Φ.toFunctor.map (cupAt t m i j hj) p ≫
        Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, j + 1, h₁⟩) p := by
  have key : cupAt (k := k) t m i j hj ≫ dotAt t (addPair m i) ⟨i, j, h₀⟩ =
      cupAt t m i j hj ≫ dotAt t (addPair m i) ⟨i, j + 1, h₁⟩ := by
    funext l
    show cupAt t m i j hj l ≫ dotAt t (addPair m i) ⟨i, j, h₀⟩ l =
      cupAt t m i j hj l ≫ dotAt t (addPair m i) ⟨i, j + 1, h₁⟩ l
    by_cases hl : l = i
    · subst hl
      simp only [cupAt, dotAt, dif_pos]
      apply Subtype.ext
      exact DottedTL.dot_slide_cup (a := j) (b := m l - j) (n := m l) (m := addPair m l l)
        (a₁ := j) (b₁ := addPair m l l - 1 - j) (a₂ := j + 1)
        (b₂ := addPair m l l - 1 - (j + 1)) rfl (by simp [addPair]; omega) rfl
        (by simp [addPair]) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod, addPair]; omega)
    · simp only [cupAt, dotAt, dif_neg hl]
  refine ⟨key, fun A T Φ _ p => ?_⟩
  have h := congrFun (congrArg Φ.toFunctor.map key) p
  rwa [Φ.toFunctor.map_comp, Φ.toFunctor.map_comp] at h

/-- The tube of a link without components. -/
def emptyTube (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) : Knot.Tube K where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_injective' i := i.elim0
  injective' i := i.elim0
  core' i := i.elim0

/-- The value of the functor of a link without components. -/
def emptyValue (A : Lasagna.Theory.{0} k 2)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} (T : Knot.Tube K) :
    GradedObject (ℤ × ℤ) (ModuleCat.{0} k) := fun p => A.space (framedCable T Fin.elim0) p

/-- The functor of a link without components, as a multilinear one. -/
def emptyFunctor (A : Lasagna.Theory.{0} k 2)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} (T : Knot.Tube K) :
    MultilinearFunctor k 0 where
  toFunctor := (Functor.const (Fin 0 → ShiftedDottedTL k)).obj (emptyValue A T)
  map_smul_add i := i.elim0

/-- The functor of a link without components. -/
theorem isCablingFunctor_empty (A : Lasagna.Theory.{0} k 2)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} (T : Knot.Tube K) :
    IsCablingFunctor A T (emptyFunctor A T) where
  exists_cableIso := by
    have h : ∀ (t : Fin 0 → ℤ) (m : Fin 0 → ℕ) (p : ℤ × ℤ),
        Nonempty (emptyValue A T p ≃ₗ[k] A.space (framedCable T m) (cableDegree t m p)) := by
      intro t m p
      obtain rfl : m = Fin.elim0 := Subsingleton.elim _ _
      rw [show cableDegree t Fin.elim0 p = p by simp [cableDegree]]
      exact ⟨LinearEquiv.refl _ _⟩
    exact ⟨fun t m p => (h t m p).some, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
      fun _ _ a => a.1.elim0⟩

omit [CharZero k] in
/-- The constant functor extends a functor of tuples of length zero. -/
theorem isColourExtension_const {D : Type 1} [Category.{0} D] (X : D) :
    IsColourExtension ((Functor.const (Fin 0 → ShiftedDottedTL k)).obj X)
      ((Functor.const (Fin 0 → AnnularColour k)).obj X) where
  preservesFiniteCoproducts i := i.elim0
  preservesFilteredColimits i := i.elim0
  restriction := ⟨NatIso.ofComponents (fun _ => Iso.refl _) (by simp)⟩

omit [CharZero k] in
/-- The polynomial representation extends to colours with values in bigraded spaces, and there a
single strand shifted by `t` still has its two lines at `(0, t ± 1)`. -/
theorem exists_extension_unknot (t : ℤ) :
    ∃ Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      IsColourExtension (unknotFunctor (k := k)).toFunctor Ψ ∧
      ∀ p : ℤ × ℤ, (Module.finrank k
          (Ψ.obj (fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k t 1)) p) : ℤ) =
        if p = (0, t + 1) ∨ p = (0, t - 1) then 1 else 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear (unknotFunctor (k := k))
  obtain ⟨e⟩ := hΨ.restriction
  refine ⟨Ψ, hΨ, fun ⟨i, j⟩ => ?_⟩
  have := ((GradedObject.eval (i, j)).mapIso
    (e.app (powers k (fun _ => t) fun _ => 1))).toLinearEquiv.finrank_eq
  refine (congrArg (Nat.cast (R := ℤ)) this).trans ?_
  refine (finrank_unknotFunctor (K := k) t 1 (i, j)).trans ?_
  simp only [pow_one, mul_add, ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, LaurentPolynomial.T_apply]
  grind

/-- Every link of the sphere that comes from a link of space without components has a coloured
homology: the homology of the empty link. -/
theorem exists_isKirbyColouredKhR_empty (A : Lasagna.Theory.{0} k 2)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    IsKirbyColouredKhR A ⟨K.toSphere, Fin.elim0⟩ (emptyValue A (emptyTube K)) := by
  refine ⟨K, emptyTube K, ⟨fun _ => K.toSphere, fun i => i.elim0, rfl, rfl⟩, fun i => i.elim0,
    _, isCablingFunctor_empty A _, _, isColourExtension_const _, fun p => ⟨Iso.refl _⟩⟩

/-- Conversely any coloured homology of a link without components is, in the same bidegree, the
homology of the empty link: no degree is shifted and no choice matters. -/
theorem isKirbyColouredKhR_empty_unique {A : Lasagna.Theory.{0} k 2}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} (hH : IsKirbyColouredKhR A L H)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (p : ℤ × ℤ) :
    Nonempty (H p ≅ emptyValue A (emptyTube K) p) := by
  obtain ⟨K', T, -, -, Φ, hΦ, Ψ, hΨ, hp⟩ := hH
  obtain rfl : K = K' := Knot.Link.ext fun i => i.elim0
  obtain rfl : T = emptyTube K := by
    cases T; simp only [emptyTube, Knot.Tube.mk.injEq]; funext i; exact i.elim0
  obtain ⟨r⟩ := hΨ.restriction
  obtain ⟨η, -, -, -⟩ := hΦ.exists_cableIso
  obtain ⟨i⟩ := hp p
  have hc : (fun i : Fin 0 => if i ∈ (∅ : Finset (Fin 0)) then
      (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) =
      fun i => (colourEmbedding k).obj (powers k 0 Fin.elim0 i) := funext fun i => i.elim0
  let e := (GradedObject.eval p).mapIso
    (Ψ.mapIso (eqToIso hc) ≪≫ r.app (powers k 0 Fin.elim0))
  have η' : Φ.toFunctor.obj (powers k 0 Fin.elim0) p ≃ₗ[k] emptyValue A (emptyTube K) p := by
    have := η 0 Fin.elim0 p
    rw [show cableDegree (0 : Fin 0 → ℤ) Fin.elim0 p = p by simp [cableDegree]]
      at this
    exact this
  exact ⟨i ≪≫ e ≪≫ η'.toModuleIso⟩

/-- The zero bigraded space. -/
def zeroValue : GradedObject (ℤ × ℤ) (ModuleCat.{0} k) := fun _ => ModuleCat.of k PUnit

/-- The functor that is zero. -/
def zeroFunctor : MultilinearFunctor k n where
  toFunctor := (Functor.const (Fin n → ShiftedDottedTL k)).obj zeroValue
  map_smul_add _ _ _ _ _ _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- In the theory of rank one in every bidegree the zero functor is no cabling functor. -/
theorem not_isCablingFunctor_zero (T : Knot.Tube L) (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    ¬ IsCablingFunctor (Lasagna.ShiftedTheory.shiftedTheory k 2) T zeroFunctor d := by
  intro h
  obtain ⟨η, -⟩ := h.exists_cableIso
  let f : PUnit.{1} ≃ₗ[k] k := η 0 0 0
  exact zero_ne_one (f.symm.injective (Subsingleton.elim (f.symm 0) (f.symm 1)))

/-- In that theory zero is not the coloured homology of the empty link. -/
theorem not_isKirbyColouredKhR_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsKirbyColouredKhR (Lasagna.ShiftedTheory.shiftedTheory k 2) ⟨K.toSphere, Fin.elim0⟩
      zeroValue := by
  intro h
  obtain ⟨i⟩ := isKirbyColouredKhR_empty_unique h K 0
  let f : PUnit.{1} ≃ₗ[k] k := i.toLinearEquiv
  exact zero_ne_one (f.symm.injective (Subsingleton.elim (f.symm 0) (f.symm 1)))

/-- The shell diagrams over births of two neighbouring parallels. -/
def birthShells (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    Set (Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))) :=
  {E | ∃ S, IsPairBirth T m i j S ∧ E.IsShellOver S}

/-- The shell diagrams over deaths of two neighbouring parallels. -/
def deathShells (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    Set (Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m)) :=
  {E | ∃ S, IsPairDeath T m i j S ∧ E.IsShellOver S}

/-- The shell diagrams over cylinders with a handle on one parallel. -/
def handleShells (T : Knot.Tube L) (m : Fin n → ℕ) (a : Parallel m) :
    Set (Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)) :=
  {E | ∃ S, IsHandledCylinder T m a S ∧ E.IsShellOver S}

/-- In every cabling functor an annulus born and killed at one place, a torus, gives twice the
identity. -/
theorem birth_death_eq_two {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    (hj : j ≤ m i) :
    ∃ E ∈ birthShells T m i j, ∃ E' ∈ deathShells T m i j,
      ∀ p, ∀ v : A.space (framedCable T m) (cableDegree t m p d),
        ∃ y : A.space (framedCable T (addPair m i)) (cableDegree t (addPair m i) p d),
          IsShellImage E v y ∧ IsShellImage E' y ((2 : k) • v) := by
  obtain ⟨η, hb, hd, -⟩ := hΦ.exists_cableIso
  obtain ⟨S, E, hS, hE, hEp⟩ := hb t m i j hj
  obtain ⟨S', E', hS', hE', hEp'⟩ := hd t m i j hj
  refine ⟨E, ⟨S, hS, hE⟩, E', ⟨S', hS', hE'⟩, fun p v => ?_⟩
  obtain ⟨x, rfl⟩ := (η t m p).surjective v
  refine ⟨_, hEp p x, ?_⟩
  have h2 := congrArg (fun f => f.hom x) (Φ.map_cupAt_capAt t m i j hj p)
  rw [Φ.toFunctor.map_comp] at h2
  have h := hEp' p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom x)
  simp only [GradedObject.categoryOfGradedObjects_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at h2
  rw [h2] at h
  simpa using h

/-- In every cabling functor an annulus born at the places `j`, `j + 1` and killed with its other
neighbour, at the places `j + 1`, `j + 2`, gives the identity: it can be straightened. -/
theorem birth_death_next {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    (hj : j + 1 ≤ m i) :
    ∃ E ∈ birthShells T m i j, ∃ E' ∈ deathShells T m i (j + 1),
      ∀ p, ∀ v : A.space (framedCable T m) (cableDegree t m p d),
        ∃ y : A.space (framedCable T (addPair m i)) (cableDegree t (addPair m i) p d),
          IsShellImage E v y ∧ IsShellImage E' y v := by
  obtain ⟨η, hb, hd, -⟩ := hΦ.exists_cableIso
  obtain ⟨S, E, hS, hE, hEp⟩ := hb t m i j (by omega)
  obtain ⟨S', E', hS', hE', hEp'⟩ := hd t m i (j + 1) hj
  refine ⟨E, ⟨S, hS, hE⟩, E', ⟨S', hS', hE'⟩, fun p v => ?_⟩
  obtain ⟨x, rfl⟩ := (η t m p).surjective v
  refine ⟨_, hEp p x, ?_⟩
  have h2 := congrArg (fun f => (Φ.toFunctor.map f p).hom x)
    (cupAt_capAt_next (L := L) (k := k) t m i j hj).1
  rw [Φ.toFunctor.map_comp, Φ.toFunctor.map_id] at h2
  have h := hEp' p ((Φ.toFunctor.map (cupAt t m i j (by omega)) p).hom x)
  simp only [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h2
  rwa [h2] at h

/-- In every cabling functor two handles on one parallel give zero, as two dots do. -/
theorem handle_handle_eq_zero {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) (t : Fin n → ℤ) (m : Fin n → ℕ) (a : Parallel m) :
    ∃ E ∈ handleShells T m a, ∃ E' ∈ handleShells T m a,
      ∀ p, ∀ v : A.space (framedCable T m) (cableDegree t m p d),
        ∃ y : A.space (framedCable T m) (cableDegree (t - Pi.single a.1 2) m p d),
          IsShellImage E v y ∧ IsShellImage E' y (0 : A.space (framedCable T m)
            (cableDegree (t - Pi.single a.1 2 - Pi.single a.1 2) m p d)) := by
  obtain ⟨η, -, -, hd⟩ := hΦ.exists_cableIso
  obtain ⟨S, E, hS, hE, hEp⟩ := hd t m a
  obtain ⟨S', E', hS', hE', hEp'⟩ := hd (t - Pi.single a.1 2) m a
  refine ⟨E, ⟨S, hS, hE⟩, E', ⟨S', hS', hE'⟩, fun p v => ?_⟩
  obtain ⟨x, rfl⟩ := (η t m p).surjective v
  refine ⟨_, hEp p x, ?_⟩
  have h2 := congrArg (fun f => f.hom x) (Φ.map_dotAt_dotAt t m a p)
  rw [Φ.toFunctor.map_comp] at h2
  have h := hEp' p ((2 : k) • (Φ.toFunctor.map (dotAt t m a) p).hom x)
  simp only [GradedObject.categoryOfGradedObjects_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  simp only [map_smul, h2, smul_zero, map_zero] at h
  simpa using h

/-- In every cabling functor the handles on the two parallels of a born annulus act alike, as a dot
slides along a cup. -/
theorem birth_handles_eq {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    (hj : j ≤ m i) :
    ∃ (h₀ : j < addPair m i i) (h₁ : j + 1 < addPair m i i), ∃ E ∈ birthShells T m i j,
      ∃ E₀ ∈ handleShells T (addPair m i) ⟨i, j, h₀⟩,
      ∃ E₁ ∈ handleShells T (addPair m i) ⟨i, j + 1, h₁⟩,
      ∀ p, ∀ v : A.space (framedCable T m) (cableDegree t m p d),
        ∃ y : A.space (framedCable T (addPair m i)) (cableDegree t (addPair m i) p d),
        ∃ z : A.space (framedCable T (addPair m i))
          (cableDegree (t - Pi.single i 2) (addPair m i) p d),
          IsShellImage E v y ∧ IsShellImage E₀ y z ∧ IsShellImage E₁ y z := by
  have h₀ : j < addPair m i i := by simp [addPair]; omega
  have h₁ : j + 1 < addPair m i i := by simp [addPair]; omega
  obtain ⟨η, hb, -, hd⟩ := hΦ.exists_cableIso
  obtain ⟨S, E, hS, hE, hEp⟩ := hb t m i j hj
  obtain ⟨S₀, E₀, hS₀, hE₀, hEp₀⟩ := hd t (addPair m i) ⟨i, j, h₀⟩
  obtain ⟨S₁, E₁, hS₁, hE₁, hEp₁⟩ := hd t (addPair m i) ⟨i, j + 1, h₁⟩
  refine ⟨h₀, h₁, E, ⟨S, hS, hE⟩, E₀, ⟨S₀, hS₀, hE₀⟩, E₁, ⟨S₁, hS₁, hE₁⟩, fun p v => ?_⟩
  obtain ⟨x, rfl⟩ := (η t m p).surjective v
  refine ⟨_, _, hEp p x, hEp₀ p _, ?_⟩
  have h2 := congrArg (fun f => (Φ.toFunctor.map f p).hom x)
    (cupAt_dotAt (L := L) (k := k) t m i j hj h₀ h₁).1
  rw [Φ.toFunctor.map_comp, Φ.toFunctor.map_comp] at h2
  have h := hEp₁ p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom x)
  simp only [GradedObject.categoryOfGradedObjects_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at h2
  rw [← h2] at h
  exact h

/-- In every cabling functor the shifts raise the quantum degree by their sum. -/
theorem cabling_shift {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsCablingFunctor A T Φ) (t : Fin n → ℤ) (m : Fin n → ℕ)
    (h q : ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k t m) (h, q + ∑ i, t i) ≃ₗ[k]
      Φ.toFunctor.obj (powers k 0 m) (h, q)) := by
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  have e := η t m (h, q + ∑ i, t i)
  rw [cableDegree_shift t m h q] at e
  have e₀ := η 0 m (h, q)
  rw [show cableDegree (0 : Fin n → ℤ) m (h, q) = (h, q) by simp [cableDegree]] at e₀
  exact ⟨e.trans e₀.symm⟩

/-- Without a regrading the values are the homologies of the framed cables, shifted. -/
theorem cabling_value {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsCablingFunctor A T Φ) (m : Fin n → ℕ) (p : ℤ × ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k 0 m) p ≃ₗ[k] A.space (framedCable T m) p) := by
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  have e := η 0 m p
  rw [show cableDegree (0 : Fin n → ℤ) m p = p by simp [cableDegree]] at e
  exact ⟨e⟩

/-- For an algebra of `gl₂` Khovanov–Rozansky homology the values are Khovanov homology: where the
framed cable is the mirror image of the vertically framed link of a diagram `D`, it is
`H^{h, -q-w}(D)` with coefficients `k`. -/
theorem cabling_value_khRTwo {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo) {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsCablingFunctor A T Φ) (m : Fin n → ℕ)
    (so : Lasagna.StateOrders) {D : BarNatan.OrientedTangleDiagram []} {F : Knot.Frame D.toCode}
    (hF : D.IsPlaneRecord F) (hK : Lasagna.IsVerticalMirror (framedCable T m) F.link)
    (p : ℤ × ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k 0 m) p ≃ₗ[k]
      (Lasagna.khRTwoPart so D p).baseChange k) := by
  obtain ⟨e₁⟩ := cabling_value hΦ m p
  obtain ⟨e, -⟩ := hA.shellLaw so
  exact ⟨e₁.trans (e D F hF _ hK p)⟩

/-- Two cabling functors of one tube have the same values, bidegree by bidegree. -/
theorem cabling_obj_unique {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ Φ' : MultilinearFunctor k n} (hΦ : IsCablingFunctor A T Φ) (hΦ' : IsCablingFunctor A T Φ')
    (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] Φ'.toFunctor.obj (powers k t m) p) :=
  let ⟨η, _⟩ := hΦ.exists_cableIso
  let ⟨η', _⟩ := hΦ'.exists_cableIso
  ⟨(η t m p).trans (η' t m p).symm⟩

/-- The notion sees the local relations: the theory of rank one in every bidegree, whose diagrams
multiply labels, has no cabling functor of a link with a component, as a torus is twice the
identity. -/
theorem not_exists_isCablingFunctor_shifted (T : Knot.Tube L) (i : Fin n)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    ¬ ∃ Φ, IsCablingFunctor (Lasagna.ShiftedTheory.shiftedTheory k 2) T Φ d := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨E, -, E', -, h⟩ := birth_death_eq_two hΦ 0 0 i 0 (Nat.zero_le _)
  obtain ⟨y, h₁, h₂⟩ := h 0 (1 : k)
  have e₁ := (Lasagna.ShiftedTheory.eq_of_of_eq k h₁).1
  have e₂ := (Lasagna.ShiftedTheory.eq_of_of_eq k h₂).1
  simp only [Lasagna.ShiftedTheory.shiftedTheory] at e₁ e₂
  have hone : ∀ q : ℤ × ℤ, Lasagna.ShiftedTheory.AtMostOneOdd fun _ : Unit => q :=
    fun _ _ _ _ _ => rfl
  erw [Lasagna.ShiftedTheory.oddFreeProduct_apply, if_pos (hone _)] at e₁ e₂
  simp at e₁ e₂
  subst e₁
  have e₃ : (1 : k) = (2 : k) * 1 := (Finset.prod_singleton _ _).symm.trans e₂
  norm_num at e₃

omit [CharZero k] in
/-- No multilinear functor of at least one variable is constant with a value that is not zero. -/
theorem not_multilinear_const (i : Fin n) (V : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (p : ℤ × ℤ)
    (v : V p) (hv : v ≠ 0) :
    ¬ ∃ Φ : MultilinearFunctor k n,
      Φ.toFunctor = (Functor.const (Fin n → ShiftedDottedTL k)).obj V := by
  rintro ⟨⟨G, hG⟩, rfl⟩
  have h2 := congrArg (fun f => f.hom v)
    (hG i (fun _ => ShiftedDottedTL.obj k 0 0) (1 : k) (𝟙 (ShiftedDottedTL.obj k 0 0)) (𝟙 _) p)
  have h3 : v = (1 : k) • v + v := h2
  exact hv (by simpa using h3)

omit [CharZero k] in
/-- In every multilinear functor a morphism with one component zero goes to zero. -/
theorem map_eq_zero_of_component {Φ : MultilinearFunctor k n} {P Q : Fin n → ShiftedDottedTL k}
    (i : Fin n) (f : P ⟶ Q) (hi : f i = 0) (p : ℤ × ℤ) : Φ.toFunctor.map f p = 0 :=
  Φ.map_zero_component i f hi p

omit [CharZero k] in
/-- In every multilinear functor a morphism with one component multiplied by a scalar goes to the
multiple: additivity in each variable is not enough. -/
theorem map_smul_component {Φ : MultilinearFunctor k n} {P Q : Fin n → ShiftedDottedTL k}
    (i : Fin n) (c : k) (f : P ⟶ Q) (p : ℤ × ℤ) :
    Φ.toFunctor.map (fun l => if l = i then c • f l else f l) p = c • Φ.toFunctor.map f p := by
  let e : Q ⟶ Q := fun l => if l = i then c • 𝟙 (Q l) else 𝟙 (Q l)
  have hfe : (fun l => if l = i then c • f l else f l : P ⟶ Q) = f ≫ e := by
    funext l
    show _ = f l ≫ e l
    by_cases hl : l = i <;> simp [e, hl]
  rw [hfe, Φ.toFunctor.map_comp]
  show Φ.toFunctor.map f p ≫ Φ.toFunctor.map e p = _
  rw [Φ.map_scalar i c e (by simp [e]) (fun l hl => by simp [e, hl]) p, Linear.comp_smul,
    Category.comp_id]

/-- The tensor product of two copies of the polynomial representation. -/
def pairValue (X : Fin 2 → ShiftedDottedTL k) : GradedObject (ℤ × ℤ) (ModuleCat.{0} k) :=
  fun _ => ModuleCat.of k ((DottedTL.pol k).obj (X 0).1 ⊗[k] (DottedTL.pol k).obj (X 1).1)

/-- The tensor product of two copies of the polynomial representation as a functor of pairs. -/
def pairFunctor : MultilinearFunctor k 2 where
  toFunctor :=
    { obj := pairValue
      map := fun f _ => ModuleCat.ofHom (TensorProduct.map ((DottedTL.pol k).map (f 0).1).hom
        ((DottedTL.pol k).map (f 1).1).hom)
      map_id := fun X => funext fun _ => ModuleCat.hom_ext (by
        change TensorProduct.map ((DottedTL.pol k).map (𝟙 _)).hom
          ((DottedTL.pol k).map (𝟙 _)).hom = LinearMap.id
        simp)
      map_comp := fun f g => funext fun _ => ModuleCat.hom_ext (by
        change TensorProduct.map ((DottedTL.pol k).map (_ ≫ _)).hom
          ((DottedTL.pol k).map (_ ≫ _)).hom = _
        rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
          TensorProduct.map_comp]
        rfl) }
  map_smul_add i X A B c f g p := by
    refine ModuleCat.hom_ext ?_
    let P : ShiftedDottedTL k ⥤ ModuleCat.{0} k :=
      { obj := fun Z => (DottedTL.pol k).obj Z.1, map := fun u => (DottedTL.pol k).map u.1,
        map_id := fun _ => (DottedTL.pol k).map_id _,
        map_comp := fun _ _ => (DottedTL.pol k).map_comp _ _ }
    have hP : (P.map (c • f + g)).hom = c • (P.map f).hom + (P.map g).hom := by
      change ((DottedTL.pol k).map (c • f + g).1).hom = _
      rw [show (c • f + g).1 = c • f.1 + g.1 from rfl, Functor.map_add, Functor.map_smul]
      rfl
    fin_cases i
    · let W := ((P.map (𝟙 (X ⟨1, by decide⟩))).hom)
      exact (congrArg (fun u => TensorProduct.map u W) hP).trans
        ((TensorProduct.map_add_left _ _ W).trans
          (congrArg (· + _) (TensorProduct.map_smul_left c _ W)))
    · let W := ((P.map (𝟙 (X ⟨0, by decide⟩))).hom)
      exact (congrArg (fun u => TensorProduct.map W u) hP).trans
        ((TensorProduct.map_add_right W _ _).trans
          (congrArg (· + _) (TensorProduct.map_smul_right c W _)))

omit [CharZero k] in
/-- The functor of two variables is not zero: on one strand each it has a space of dimension
four. -/
theorem pairFunctor_one :
    Module.finrank k ((pairFunctor (k := k)).toFunctor.obj (powers k 0 fun _ => 1) (0, 0)) = 4 := by
  change Module.finrank k ((Bool → k) ⊗[k] (Bool → k)) = 4
  simp

omit [CharZero k] in
/-- **The degrees of the unknot**: the polynomial representation at one parallel shifted by `t` has
its two lines at `(0, t ± 1)`, over the degrees `(0, ± 1)` of the unknot. -/
theorem unknot_normalisation (t : ℤ) :
    (∀ e : ℤ, cableDegree (n := 1) (fun _ => t) (fun _ => 1) (0, t + e) = (0, e)) ∧
    ∀ p : ℤ × ℤ, (Module.finrank k ((unknotFunctor (k := k)).toFunctor.obj
        (powers k (fun _ => t) fun _ => 1) p) : ℤ) =
      if p = (0, t + 1) ∨ p = (0, t - 1) then 1 else 0 := by
  refine ⟨fun e => by simp [cableDegree], fun ⟨i, j⟩ => ?_⟩
  rw [finrank_unknotFunctor (K := k) t 1 (i, j)]
  simp only [pow_one, mul_add, ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, LaurentPolynomial.T_apply]
  grind

/-- **With all components keeping one strand it is the homology of the link itself**, framed by
its tube: the cable `L(1, 0)`. -/
theorem isKirbyColouredKhR_univ {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsKirbyColouredKhR A L' H Finset.univ) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
      K.toSphere.IsotopicB L'.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) ∧
      ∀ p, Nonempty (H p ≅ A.space (Lasagna.cable T.toSphere (fun _ => 1, fun _ => 0)) p) := by
  obtain ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, hp⟩ := hH
  obtain ⟨r⟩ := hΨ.restriction
  refine ⟨K, T, hK, hf, fun p => ?_⟩
  have hc : (fun i : Fin n => if i ∈ Finset.univ then
      (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) =
      fun i => (colourEmbedding k).obj (powers k 0 (fun _ => 1) i) :=
    funext fun i => if_pos (Finset.mem_univ i)
  obtain ⟨i⟩ := hp p
  obtain ⟨e⟩ := cabling_value hΦ (fun _ => 1) p
  rw [← framedCable_one_eq_cable]
  exact ⟨i ≪≫ (GradedObject.eval p).mapIso (Ψ.mapIso (eqToIso hc) ≪≫
    r.app (powers k 0 fun _ => 1)) ≪≫ e.toModuleIso⟩

/-- Only the isomorphism class in each bidegree matters. -/
theorem isKirbyColouredKhR_congr {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsKirbyColouredKhR A L' H L₁) (e : ∀ p, Nonempty (H p ≅ H' p)) :
    IsKirbyColouredKhR A L' H' L₁ := by
  obtain ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, hp⟩ := hH
  exact ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, fun p => ⟨(e p).some.symm ≪≫ (hp p).some⟩⟩

/-- Links of the sphere that are isotopic and have the same framings have the same coloured
homology. -/
theorem isKirbyColouredKhR_of_isotopic {A : Lasagna.Theory.{0} k 2}
    {L' L'' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsKirbyColouredKhR A L' H L₁) (h : L'.toLink.IsotopicB L''.toLink)
    (hfr : L'.framing = L''.framing) : IsKirbyColouredKhR A L'' H L₁ := by
  obtain ⟨K, T, hK, hf, Φ, h'⟩ := hH
  exact ⟨K, T, hK.trans h, fun i => (hf i).trans (congrFun hfr i), Φ, h'⟩

/-- **Both halves of the Kirby colour on every component**: in each bidegree the coloured
homology is the product, over the parities of the components, of the colimits of the symmetrised
homologies of the cables with that parity. -/
theorem isKirbyColouredKhR_parities {A : Lasagna.Theory.{0} k 2}
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    IsKirbyColouredKhR A L' H (d := d) ↔
      ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K)
        (Φ : MultilinearFunctor k n),
        K.toSphere.IsotopicB L'.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) ∧
        IsCablingFunctor A T Φ d ∧ ∀ p, Nonempty (H p ≅ ModuleCat.of k (∀ a : Fin n → Fin 2,
          ↑(colimit (symmetrizedSystem Φ p fun l => (a l).val)))) :=
  isKirbyColouredKhR_iff_colimit

/-- One colour varies and the others stay, before and after a functor. -/
theorem nonempty_insert_iso {C D : Type*} [Category C] [Category D] (G : C ⥤ D) (i : Fin n)
    (X : {j : Fin n // j ≠ i} → C) :
    Nonempty (Prod.sectR X C ⋙ colourInsert i ⋙ Functor.pi (fun _ : Fin n => G) ≅
      G ⋙ Prod.sectR (fun j => G.obj (X j)) D ⋙ colourInsert i) := by
  refine ⟨NatIso.pi' fun j => ?_⟩
  by_cases h : j = i
  · refine eqToIso (congrArg (fun F => Prod.sectR X C ⋙ F ⋙ G) (dif_pos h)) ≪≫ ?_ ≪≫
      (eqToIso (congrArg (fun F => G ⋙ Prod.sectR (fun j => G.obj (X j)) D ⋙ F) (dif_pos h))).symm
    refine NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_
    exact (Category.comp_id (G.map f)).trans (Category.id_comp (G.map f)).symm
  · refine eqToIso (congrArg (fun F => Prod.sectR X C ⋙ F ⋙ G) (dif_neg h)) ≪≫ ?_ ≪≫
      (eqToIso (congrArg (fun F => G ⋙ Prod.sectR (fun j => G.obj (X j)) D ⋙ F) (dif_neg h))).symm
    refine NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_
    refine (Category.comp_id (G.map (𝟙 (X ⟨j, h⟩)))).trans ?_
    exact (G.map_id _).trans (Category.id_comp (𝟙 (G.obj (X ⟨j, h⟩)))).symm

omit [CharZero k] in
/-- **Tuples of shifted tensor powers are enough**: a multilinear functor extends to tuples of
objects of the annular Bar-Natan category, additively in each variable. -/
theorem exists_annularBarNatan_extension (Φ : MultilinearFunctor k n) :
    ∃ Ψ : (Fin n → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      (∀ (i : Fin n) (X : {j : Fin n // j ≠ i} → AnnularBarNatan k),
        PreservesFiniteCoproducts (Prod.sectR X (AnnularBarNatan k) ⋙ colourInsert i ⋙ Ψ)) ∧
      Nonempty (Functor.pi (fun _ : Fin n => Mat_.embedding (ShiftedDottedTL k)) ⋙ Ψ ≅
        Φ.toFunctor) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  let G : AnnularBarNatan k ⥤ AnnularColour k :=
    Idempotents.toKaroubi (AnnularBarNatan k) ⋙ Ind.yoneda
  have hG : PreservesFiniteCoproducts G := by
    have : PreservesFiniteCoproducts (Idempotents.toKaroubi (AnnularBarNatan k)) := inferInstance
    infer_instance
  refine ⟨Functor.pi (fun _ => G) ⋙ Ψ, fun i X => ?_, hΨ.restriction⟩
  obtain ⟨e⟩ := nonempty_insert_iso G i X
  have := hΨ.preservesFiniteCoproducts i fun j => G.obj (X j)
  have h : PreservesFiniteCoproducts ((G ⋙ Prod.sectR (fun j => G.obj (X j)) (AnnularColour k) ⋙
    colourInsert i) ⋙ Ψ) := inferInstanceAs (PreservesFiniteCoproducts
      (G ⋙ Prod.sectR (fun j => G.obj (X j)) (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
  exact ⟨fun m => have := h.preserves m
    preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight e Ψ).symm⟩

/-- **The value at the colours exists**: every multilinear functor has one at every split. -/
theorem exists_isKirbyValue (Φ : MultilinearFunctor k n) (L₁ : Finset (Fin n)) :
    ∃ H, IsKirbyValue Φ H L₁ :=
  let ⟨_, hΨ⟩ := exists_isColourExtension_multilinear Φ
  ⟨_, _, hΨ, fun _ => ⟨Iso.refl _⟩⟩

/-- **The unknot of framing `0`**: some functor of one variable has the graded ranks
`q^t (q + q⁻¹)^m` of its cables, and on it the Kirby colour has rank two in bidegree `(0, 0)`,
where the even half alone has rank one; a component in the sublink keeps its line at `(0, 1)`,
where the Kirby colour has nothing. -/
theorem exists_kirbyValue_ranks :
    ∃ Φ : MultilinearFunctor k 1,
      (∀ (t : ℤ) (m : ℕ) (p : ℤ × ℤ), (Module.finrank k
          (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p) : ℤ) =
        if p.1 = 0 then ((LaurentPolynomial.T t : LaurentPolynomial ℤ) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ m).coeff p.2 else 0) ∧
      ∀ Ψ, IsColourExtension Φ.toFunctor Ψ →
        Module.finrank k (Ψ.obj (fun _ => kirbyColourPart k 0) (0, 0)) = 1 ∧
        Module.finrank k (Ψ.obj (fun _ => kirbyColour k) (0, 1)) = 0 ∧
        ∀ H, (IsKirbyValue Φ H → Module.finrank k (H (0, 0)) = 2) ∧
          (IsKirbyValue Φ H Finset.univ → Module.finrank k (H (0, 1)) = 1) := by
  refine ⟨unknotFunctor, fun t m p => finrank_unknotFunctor t m p, fun Ψ hΨ => ?_⟩
  obtain ⟨-, h₁, h₀⟩ := finrank_kirbyValue_unknot hΨ
  refine ⟨h₀, h₁, fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨Ψ', hΨ', hp⟩
    simp only [Finset.notMem_empty, ↓reduceIte] at hp
    exact (hp (0, 0)).some.toLinearEquiv.finrank_eq.trans (finrank_kirbyValue_unknot hΨ').1
  · rintro ⟨Ψ', hΨ', hp⟩
    simp only [Finset.mem_univ, ↓reduceIte] at hp
    obtain ⟨e⟩ := hΨ'.restriction
    refine (hp (0, 1)).some.toLinearEquiv.finrank_eq.trans ?_
    refine ((GradedObject.eval (0, 1)).mapIso
      (e.app (powers k (fun _ => 0) fun _ => 1))).toLinearEquiv.finrank_eq.trans ?_
    exact_mod_cast (unknot_normalisation (k := k) 0).2 (0, 1)

/-! ### The homology of coloured links in `gl₂` homology -/

omit [CharZero k] in
/-- The degrees of the cabling functor are those without a regrading. -/
theorem cableDegree_zero (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ) :
    cableDegree t m p = (p.1, p.2 - ∑ i, t i) := by simp [cableDegree]

/-- The cabling functor of `gl₂` homology is that of the algebra without a regrading. -/
theorem isKhovanovCablingFunctor_iff {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} :
    IsKhovanovCablingFunctor A T Φ ↔ IsFoamKhRAlgebra A ∧ IsCablingFunctor A T Φ := by
  have key : ∀ D D' : (Fin n → ℤ) → (Fin n → ℕ) → ℤ × ℤ → ℤ × ℤ, D = D' →
      (∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (D t m p),
        IsCableIso A T Φ η) →
      ∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (D' t m p),
        IsCableIso A T Φ η := by
    rintro D _ rfl h
    exact h
  have e : (fun t m p => cableDegree t m p) =
      fun (t : Fin n → ℤ) (_ : Fin n → ℕ) (p : ℤ × ℤ) => (p.1, p.2 - ∑ i, t i) :=
    funext fun t => funext fun m => funext fun p => cableDegree_zero t m p
  exact ⟨fun h => ⟨h.isFoamKhRAlgebra, ⟨key _ _ e.symm h.exists_cableIso⟩⟩,
    fun h => ⟨h.1, key _ _ e h.2.exists_cableIso⟩⟩

/-- A shift raises `q` by its sum and keeps `h`. -/
theorem khovanovCabling_shift {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsKhovanovCablingFunctor A T Φ) (t : Fin n → ℤ)
    (m : Fin n → ℕ) (h q : ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k t m) (h, q + ∑ i, t i) ≃ₗ[k]
      A.space (framedCable T m) (h, q)) := by
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  have e := η t m (h, q + ∑ i, t i)
  rw [shiftedDegree_add] at e
  exact ⟨e⟩

/-- The theory of rank one in every bidegree is no fix of Khovanov–Rozansky homology, so nothing
is a cabling functor for it. -/
theorem not_isKhovanovCablingFunctor_shifted (T : Knot.Tube L) (Φ : MultilinearFunctor k n) :
    ¬ IsKhovanovCablingFunctor (Lasagna.ShiftedTheory.shiftedTheory k 2) T Φ := fun h => by
  have h1 : ∀ y : k, y = 0 := fun y =>
    (Lasagna.Theory.exists_isDot_and_spans_of_isFoamKhRAlgebra two_pos h.isFoamKhRAlgebra).2
      (1, 0) y (by simp)
  exact one_ne_zero (h1 1)

/-- **The link homology must be Khovanov homology**: along a link without components the theory of
rank one has a functor of cables, which is no cabling in Khovanov homology. -/
theorem exists_isCablingFunctor_not_isKhovanovCablingFunctor
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} (T : Knot.Tube K) :
    ∃ Φ, IsCablingFunctor (Lasagna.ShiftedTheory.shiftedTheory k 2) T Φ ∧
      ¬ IsKhovanovCablingFunctor (Lasagna.ShiftedTheory.shiftedTheory k 2) T Φ :=
  ⟨emptyFunctor _ T, isCablingFunctor_empty _ T, not_isKhovanovCablingFunctor_shifted T _⟩

/-- **Every tube computes it**: where a coloured link has a homology, this is, bidegree by bidegree,
the value of every cabling functor along every tube that presents the link, extended to colours. -/
theorem isColouredKhR_iff_value {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X : Fin n → AnnularColour k} {H₀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (h₀ : IsColouredKhR A L' X H₀) {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube K} (hK : K.toSphere.IsotopicB L'.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) {Φ : MultilinearFunctor k n}
    (hΦ : IsKhovanovCablingFunctor A T Φ)
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) :
    IsColouredKhR A L' X H ↔ ∀ p, Nonempty (H p ≅ Ψ.obj X p) := by
  have key : ∀ {H₁ : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}, IsColouredKhR A L' X H₁ →
      ∀ p, Nonempty (H₁ p ≅ Ψ.obj X p) := by
    rintro H₁ ⟨K', T', hK', hf', Φ', Ψ', -, hΦ', hΨ', hp⟩ p
    have h := isKhovanovCablingFunctor_iff.2 ⟨hΦ.isFoamKhRAlgebra,
      (isKhovanovCablingFunctor_iff.1 hΦ).2.of_linkingNumber_eq
        (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hK'.symm)) fun i => (hf i).trans (hf' i).symm⟩
    obtain ⟨e⟩ := KhovanovStudies.nonempty_iso_value_of_actsByCobordisms h hΦ' hΨ hΨ' X p
    exact ⟨(hp p).some ≪≫ e.symm⟩
  refine ⟨key, fun hp => ?_⟩
  have h := key h₀
  obtain ⟨K', T', hK', hf', Φ', Ψ', hΦ', hc, hΨ', hp'⟩ := h₀
  exact ⟨K', T', hK', hf', Φ', Ψ', hΦ', hc, hΨ', fun p =>
    ⟨(hp p).some ≪≫ (h p).some.symm ≪≫ (hp' p).some⟩⟩

/-- **The homology of a coloured link is unique**: no choice of a tube, of a cabling functor or of
its extension to colours matters. -/
theorem isColouredKhR_unique {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X : Fin n → AnnularColour k} {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L' X H) (hH' : IsColouredKhR A L' X H') (p : ℤ × ℤ) :
    Nonempty (H p ≅ H' p) := by
  obtain ⟨K, T, hK, hf, Φ, Ψ, hΦ, -, hΨ, hp⟩ := id hH
  exact ⟨(hp p).some ≪≫ ((isColouredKhR_iff_value hH hK hf hΦ hΨ).1 hH' p).some.symm⟩

/-- At the colours of a split link it is the coloured homology without a regrading: one strand on
the components in `L₁` and the Kirby colour on the others. -/
theorem isKirbyColouredKhR_of_isColouredKhR {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsColouredKhR A L' (fun i => if i ∈ L₁ then
      (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) H) :
    IsKirbyColouredKhR A L' H L₁ := by
  obtain ⟨K, T, hK, hf, Φ, Ψ, hΦ, -, hΨ, hp⟩ := hH
  exact ⟨K, T, hK, hf, Φ, (isKhovanovCablingFunctor_iff.1 hΦ).2, Ψ, hΨ, hp⟩

/-- With the Kirby colour on every component it is the Kirby-coloured Khovanov homology. -/
theorem isColouredKhR_kirby_iff {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H H₀ : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (h₀ : IsColouredKhR A L' (fun _ => kirbyColour k) H₀) :
    IsColouredKhR A L' (fun _ => kirbyColour k) H ↔ IsKirbyColouredKhR A L' H := by
  refine ⟨fun hH => isKirbyColouredKhR_of_isColouredKhR (L₁ := ∅) (by simpa using hH), ?_⟩
  rintro ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, hp⟩
  obtain ⟨_, _, -, -, _, _, hA, -⟩ := id h₀
  exact (isColouredKhR_iff_value h₀ hK hf
    (isKhovanovCablingFunctor_iff.2 ⟨hA.isFoamKhRAlgebra, hΦ⟩) hΨ).2 (by simpa using hp)

/-- With one strand on every component it is the homology of the link itself, framed by a tube
that gives the framings. -/
theorem isColouredKhR_strands {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L' (fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)) H) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
      K.toSphere.IsotopicB L'.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) ∧
      ∀ p, Nonempty (H p ≅ A.space (Lasagna.cable T.toSphere (fun _ => 1, fun _ => 0)) p) :=
  isKirbyColouredKhR_univ
    (isKirbyColouredKhR_of_isColouredKhR (L₁ := Finset.univ) (by simpa using hH))

/-- A link without components has, in every colour, the homology of the empty link. -/
theorem isColouredKhR_empty_iff {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (X : Fin 0 → AnnularColour k)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :
    IsColouredKhR A ⟨K.toSphere, Fin.elim0⟩ X H ↔
      ∀ p, Nonempty (H p ≅ emptyValue A (emptyTube K) p) := by
  obtain rfl : X = fun _ => kirbyColour k := funext fun i => i.elim0
  have hΦ := isKhovanovCablingFunctor_iff.2 ⟨hA, isCablingFunctor_empty A (emptyTube K)⟩
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  refine ⟨fun h => isKirbyColouredKhR_empty_unique
    (isKirbyColouredKhR_of_isColouredKhR (L₁ := ∅) (by simpa using h)) K, fun h => ?_⟩
  exact ⟨K, emptyTube K, ⟨fun _ => K.toSphere, fun i => i.elim0, rfl, rfl⟩, fun i => i.elim0,
    _, _, hΦ, ⟨η, fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ a => a.1.elim0⟩,
    isColourExtension_const _, h⟩

/-- **The link without components, in any theory**: a constant functor acts by the cobordisms
exactly if its value is the homology of the empty link, and only this space is the coloured
homology. -/
theorem actsByCobordisms_empty_iff (A : Lasagna.Theory.{0} k 2)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :
    (ActsByCobordisms A (emptyTube K) ⟨(Functor.const _).obj H, fun i => i.elim0⟩ ↔
      ∀ p, Nonempty (H p ≃ₗ[k] emptyValue A (emptyTube K) p)) ∧
    ∀ X, IsColouredKhR A ⟨K.toSphere, Fin.elim0⟩ X H →
      ∀ p, Nonempty (H p ≃ₗ[k] emptyValue A (emptyTube K) p) := by
  refine ⟨⟨fun ⟨η, _⟩ p => ?_, fun h => ?_⟩, fun X h p => ?_⟩
  · have e := η Fin.elim0 Fin.elim0 p
    rw [show (p.1, p.2 - ∑ i, (Fin.elim0 : Fin 0 → ℤ) i) = p by simp] at e
    exact ⟨e⟩
  · have h' : ∀ (t : Fin 0 → ℤ) (m : Fin 0 → ℕ) (p : ℤ × ℤ),
        Nonempty (H p ≃ₗ[k] A.space (framedCable (emptyTube K) m) (p.1, p.2 - ∑ i, t i)) := by
      intro t m p
      obtain rfl : m = Fin.elim0 := Subsingleton.elim _ _
      rw [show (p.1, p.2 - ∑ i, t i) = p by simp]
      exact h p
    exact ⟨fun t m p => (h' t m p).some, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
      fun _ _ a => a.1.elim0⟩
  · have hA : IsFoamKhRAlgebra A := by
      obtain ⟨K', T, -, -, Φ, Ψ, hΦ, -⟩ := h
      exact hΦ.isFoamKhRAlgebra
    exact ((isColouredKhR_empty_iff hA K X H).1 h p).map Iso.toLinearEquiv

omit [CharZero k] in
/-- A cable without parallels is the empty link. -/
theorem framedCable_eq_empty (T : Knot.Tube L) {m : Fin n → ℕ} (hm : m = 0) :
    framedCable T m = Lasagna.emptySphereLink := by
  subst hm
  refine Lasagna.OrientedFramedLink.ext ?_ ?_ <;>
    refine (Set.eq_empty_iff_forall_notMem.2 ?_).trans rfl <;>
    rintro v ⟨i, -⟩ <;> exact ((Fintype.equivFin (Parallel (0 : Fin n → ℕ))).symm i).2.elim0

/-- Without parallels every cabling functor has the homology of the empty link, one line in the
bidegree `(0, 0)`. -/
theorem finrank_khovanovCabling_empty {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsKhovanovCablingFunctor A T Φ) (p : ℤ × ℤ) :
    Module.finrank k (Φ.toFunctor.obj (powers k 0 0) p) = if p = (0, 0) then 1 else 0 := by
  obtain ⟨e⟩ := cabling_value (isKhovanovCablingFunctor_iff.1 hΦ).2 0 p
  rw [e.finrank_eq, framedCable_eq_empty T rfl]
  exact KhovanovStudies.EmptyLink.finrank_space hΦ.isFoamKhRAlgebra p

/-- The functor that is zero is no cabling functor along any tube: its value without parallels
would be the line of the empty link. -/
theorem not_isKhovanovCablingFunctor_zero (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) :
    ¬ IsKhovanovCablingFunctor A T (zeroFunctor (k := k)) := fun h => by
  have h1 := finrank_khovanovCabling_empty h (0, 0)
  have h0 : Module.finrank k (zeroValue (k := k) (0, 0)) = 0 :=
    Module.finrank_zero_of_subsingleton (M := PUnit.{1})
  exact zero_ne_one (h0.symm.trans (h1.trans (if_pos rfl)))

omit [CharZero k] in
/-- The homology of the empty cable is not zero. -/
theorem nontrivial_emptyValue {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    Nontrivial (emptyValue A (emptyTube K) (0, 0)) := by
  change Nontrivial (A.space (framedCable (emptyTube K) Fin.elim0) (0, 0))
  rw [framedCable_eq_empty _ (Subsingleton.elim _ _)]
  refine Module.nontrivial_of_finrank_pos (R := k) ?_
  have h := KhovanovStudies.EmptyLink.finrank_space hA (0, 0)
  rw [if_pos rfl] at h
  exact h.symm ▸ one_pos

/-- Zero is not the coloured homology of the empty link. -/
theorem not_isColouredKhR_zero {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (X : Fin 0 → AnnularColour k) :
    ¬ IsColouredKhR A ⟨K.toSphere, Fin.elim0⟩ X zeroValue := fun hH => by
  obtain ⟨i⟩ := (isColouredKhR_empty_iff hA K X zeroValue).1 hH (0, 0)
  obtain ⟨x, y, hxy⟩ := nontrivial_emptyValue hA K
  exact hxy (i.toLinearEquiv.symm.injective
    (@Subsingleton.elim PUnit.{1} inferInstance _ _))

/-- The theory of rank one, whose diagrams multiply labels, has no homology of coloured links. -/
theorem not_isColouredKhR_shifted
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (X : Fin n → AnnularColour k) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :
    ¬ IsColouredKhR (Lasagna.ShiftedTheory.shiftedTheory k 2) L' X H :=
  fun ⟨_, T, _, _, Φ, _, hΦ, _⟩ => not_isKhovanovCablingFunctor_shifted T Φ hΦ

omit [CharZero k] in
attribute [local instance] PrTensorLemmas.gradedObjectPreadditive in
/-- The choice of an extension is harmless: extensions to colours of isomorphic cabling functors
have isomorphic values at every tuple of colours, bidegree by bidegree. -/
theorem colouredValue_unique {Φ Φ' : MultilinearFunctor k n}
    {Ψ Ψ' : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (hΨ' : IsColourExtension Φ'.toFunctor Ψ')
    (e : Φ.toFunctor ≅ Φ'.toFunctor) (X : Fin n → AnnularColour k) (p : ℤ × ℤ) :
    Nonempty (Ψ.obj X p ≅ Ψ'.obj X p) := by
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := KhovanovStudies.nonempty_iso_of_isColourExtension hΨ hΨ' e
  exact ⟨(GradedObject.eval p).mapIso (β.app X)⟩

/-- **The values are the homology of foams**: where the framed cable is the vertically framed link
of a drawn diagram, the functor takes its tuple to the `gl₂` homology of that diagram. -/
theorem khovanovCabling_value {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ : MultilinearFunctor k n} (hΦ : IsKhovanovCablingFunctor A T Φ) (m : Fin n → ℕ)
    {X : DrawnLink} (hK : Lasagna.IsVerticalLink (framedCable T m) X.link) (p : ℤ × ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k 0 m) p ≃ₗ[k]
      KhR.part 2 k X.diagram (framedDegree 2 X p)) := by
  obtain ⟨e⟩ := cabling_value (isKhovanovCablingFunctor_iff.1 hΦ).2 m p
  obtain ⟨f, -⟩ := hΦ.isFoamKhRAlgebra
  exact ⟨e.trans (f X _ hK p)⟩

/-- The algebra of foam homology plays no role for the values: where a framed cable has a diagram,
the cabling functors of two such algebras take its tuple to isomorphic spaces. -/
theorem khovanovCabling_fixes {A A' : Lasagna.Theory.{0} k 2} {T : Knot.Tube L}
    {Φ Φ' : MultilinearFunctor k n} (hΦ : IsKhovanovCablingFunctor A T Φ)
    (hΦ' : IsKhovanovCablingFunctor A' T Φ') (m : Fin n → ℕ)
    {X : DrawnLink} (hK : Lasagna.IsVerticalLink (framedCable T m) X.link) (p : ℤ × ℤ) :
    Nonempty (Φ.toFunctor.obj (powers k 0 m) p ≃ₗ[k] Φ'.toFunctor.obj (powers k 0 m) p) :=
  let ⟨e⟩ := khovanovCabling_value hΦ m hK p
  let ⟨e'⟩ := khovanovCabling_value hΦ' m hK p
  ⟨e.trans e'.symm⟩

/-- Coloured by shifted tensor powers of the circle a link has the homology of the alternately
oriented framed cable with as many parallels, raised in `q` by the shifts, along any tube that
presents the link. -/
theorem isColouredKhR_cables {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {t : Fin n → ℤ} {m : Fin n → ℕ}
    (hH : IsColouredKhR A L' (fun i => (colourEmbedding k).obj (powers k t m i)) H)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube K)
    (hK : K.toSphere.IsotopicB L'.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) (h q : ℤ) :
    Nonempty (H (h, q + ∑ i, t i) ≅ A.space (framedCable T m) (h, q)) := by
  obtain ⟨K', T', hK', hf', Φ, Ψ, hΦ, -, hΨ, hp⟩ := hH
  obtain ⟨r⟩ := hΨ.restriction
  obtain ⟨e⟩ := khovanovCabling_shift hΦ t m h q
  obtain ⟨e'⟩ := FurtherNotions.KirbyColour.nonempty_space_framedCable_equiv A
    (Knot.Link.isotopic_toSphere_iff.1 (hK'.trans hK.symm)) T' T
    (fun i => (hf' i).trans (hf i).symm) m (h, q)
  exact ⟨(hp _).some ≪≫ (GradedObject.eval _).mapIso (r.app (powers k t m)) ≪≫
    (e.trans e').toModuleIso⟩

/-- **Coloured by symmetric powers** a link has the invariants of symmetric groups: on the homology
of the cable with `m i` parallels of the `i`-th component the permutations of parallels act, a
neighbouring transposition by the identity minus a death followed by a birth, and the homology
coloured by the powers `q^(t i) Sym^(m i)` is what they fix. -/
theorem isColouredKhR_symmetric {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {t : Fin n → ℤ} {m : Fin n → ℕ}
    (hH : IsColouredKhR A L' (fun i => Ind.yoneda.obj (symPower k (t i) (m i))) H)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K}
    (hK : K.toSphere.IsotopicB L'.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) {Φ : MultilinearFunctor k n}
    (hΦ : IsKhovanovCablingFunctor A T Φ) (p : ℤ × ℤ) :
    ∃ ρ : ∀ m : Fin n → ℕ, Representation k (∀ i, Equiv.Perm (Fin (m i)))
        (Φ.toFunctor.obj (powers k t m) p),
      (∀ m i j, ∀ hj : j ≤ m i, ∀ x, ρ (addPair m i) (Pi.mulSingle i (Equiv.swap
          ⟨j, by simp [addPair]; omega⟩ ⟨j + 1, by simp [addPair]; omega⟩)) x =
        x - (Φ.toFunctor.map (cupAt t m i j hj) p).hom
          ((Φ.toFunctor.map (capAt t m i j hj) p).hom x)) ∧
      Nonempty (H p ≃ₗ[k] (ρ m).invariants) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  obtain ⟨e⟩ := (isColouredKhR_iff_value hH hK hf hΦ hΨ).1 hH p
  obtain ⟨e'⟩ := FurtherNotions.KirbyColour.nonempty_symColoured_equiv hΨ p t m
  exact ⟨fun m => FurtherNotions.KirbyColour.cableAction Φ p t m, fun m i j hj x =>
    FurtherNotions.KirbyColour.cableAction_swap Φ p t m i j hj x, ⟨e.toLinearEquiv.trans e'⟩⟩

/-- **The unknot of framing `0` coloured by a symmetric power** `q^t Sym^m` has the graded rank
`q^t [m + 1]`, the sum of `q^(t + m - 2 r)` for `r` from `0` to `m`, in homological degree `0`. -/
theorem isColouredKhR_unknot_symmetric {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {t : ℤ} {m : ℕ}
    (hH : IsColouredKhR A L' (fun _ => Ind.yoneda.obj (symPower k t m)) H)
    (hL : L'.toLink.IsotopicB Knot.unknot.toSphere) (hf : L'.framing 0 = 0) (p : ℤ × ℤ) :
    (Module.finrank k (H p) : ℤ) = if p.1 = 0 then (∑ r ∈ Finset.range (m + 1),
      LaurentPolynomial.T (2 * (r : ℤ) - m + t) : LaurentPolynomial ℤ).coeff p.2 else 0 := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hp⟩ := FurtherNotions.KirbyColour.exists_hasUnknotRanks hA hH hL hf
  rw [(hp p).some.toLinearEquiv.finrank_eq]
  exact FurtherNotions.KirbyColour.finrank_symColoured hΦ hΨ p t m

/-- **The cables of an unknot of framing `0`**: along every tube of framing `0` about an unknot
every cabling functor of `gl₂` homology is isomorphic to the polynomial representation, with the
cups, the caps and the dots. -/
theorem khovanovCabling_unknot_iso {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Knot.Tube K}
    (hK : K.IsotopicB Knot.unknot) (hT : (T.corePair 0).linkingNumber 0 1 = 0)
    {Φ : MultilinearFunctor k 1} (hΦ : IsKhovanovCablingFunctor A T Φ) :
    Nonempty (Φ.toFunctor ≅ (unknotFunctor (k := k)).toFunctor) := by
  have hr := FurtherNotions.KirbyColour.hasUnknotRanks_of_isKhovanovCablingFunctor hA hK hT hΦ
  have hΦ' : IsKhovanovCablingFunctor A HandledUnknot.unknotTube Φ :=
    isKhovanovCablingFunctor_iff.2 ⟨hΦ.isFoamKhRAlgebra,
      (isKhovanovCablingFunctor_iff.1 hΦ).2.of_linkingNumber_eq hK fun i => by
        rw [FurtherNotions.KirbyColour.linkingNumber_corePair_unknotTube, Subsingleton.elim i 0, hT]⟩
  exact FurtherNotions.KirbyColour.nonempty_iso_unknotFunctor hr
    fun _ _ _ v hd => FurtherNotions.eq_zero_of_dotAt hA hΦ' hr hd.ne v

/-- **The coloured unknot of framing `0`** has, in every colour, the value at this colour of the
polynomial representation. -/
theorem isColouredKhR_unknot {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {X : Fin 1 → AnnularColour k} {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L' X H) (hL : L'.toLink.IsotopicB Knot.unknot.toSphere)
    (hf : L'.framing 0 = 0) {Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension (unknotFunctor (k := k)).toFunctor Ψ) (p : ℤ × ℤ) :
    Nonempty (H p ≅ Ψ.obj X p) := by
  obtain ⟨K, T, hK, hT, Φ, Ψ', hΦ, -, hΨ', hp⟩ := hH
  obtain ⟨e⟩ := khovanovCabling_unknot_iso hA (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hL))
    ((hT 0).trans hf) hΦ
  exact ⟨(hp p).some ≪≫ (colouredValue_unique hΨ' hΨ e X p).some⟩

/-- **The polynomial representation at a half of the Kirby colour** has one line in each
of the bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)` and so on, and nothing else. -/
theorem finrank_pol_half {Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension (unknotFunctor (k := k)).toFunctor Ψ) (a : ℕ) (p : ℤ × ℤ) :
    Module.finrank k (Ψ.obj (fun _ => kirbyColourPart k a) p) =
      if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 1 else 0 :=
  FurtherNotions.KirbyColour.finrank_half_unknot hΨ a p

/-- **The unknot of framing `0` coloured by a half of the Kirby colour** has exactly these lines. -/
theorem isColouredKhR_unknot_half {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {a : ℕ}
    (hH : IsColouredKhR A L' (fun _ => kirbyColourPart k a) H)
    (hL : L'.toLink.IsotopicB Knot.unknot.toSphere) (hf : L'.framing 0 = 0) (p : ℤ × ℤ) :
    Module.finrank k (H p) = if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 1 else 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear (unknotFunctor (k := k))
  exact (isColouredKhR_unknot hA hH hL hf hΨ p).some.toLinearEquiv.finrank_eq.trans
    (finrank_pol_half hΨ a p)

/-- Isotopic links with the same framings have the same coloured homology. -/
theorem isColouredKhR_of_isotopic {A : Lasagna.Theory.{0} k 2}
    {L' L'' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X : Fin n → AnnularColour k} {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L' X H) (h : L'.toLink.IsotopicB L''.toLink)
    (hfr : L'.framing = L''.framing) : IsColouredKhR A L'' X H := by
  obtain ⟨K, T, hK, hf, h'⟩ := hH
  exact ⟨K, T, hK.trans h, fun i => (hf i).trans (congrFun hfr i), h'⟩

omit [CharZero k] in
/-- The shift is antidiagonal: what is added to `h` is taken from `q`. -/
theorem orientationShift_antidiagonal
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : Fin n → ℤ) : (orientationShift L' x).1 + (orientationShift L' x).2 = 0 :=
  add_neg_cancel _

/-- The shift is half the framing number, exactly, of the cable with `a i` parallels along and
`b i` against the `i`-th component. -/
theorem orientationShift_framingNumber
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L'.toLink} (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L'.framing i)
    (a b : Fin n → ℕ) :
    (orientationShift L' fun i => (a i : ℤ) - b i).1 =
      (Lasagna.GlTwo.framingNumber (Lasagna.cable T (a, b)) : ℚ) / 2 := by
  rw [Lasagna.GlTwo.framingNumber_cable T hT]
  rfl

/-- Gives the notion back: without a class it is the shift of the link itself, half the framing
number of the link, one parallel along each component, up in `h` and down in `q`. -/
theorem orientationShift_default
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L'.toLink} (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L'.framing i) :
    orientationShift L' = ((Lasagna.GlTwo.framingNumber (Lasagna.cable T (1, 0)) : ℚ) / 2,
      -((Lasagna.GlTwo.framingNumber (Lasagna.cable T (1, 0)) : ℚ) / 2)) := by
  rw [Lasagna.GlTwo.framingNumber_cable T hT]
  simp [orientationShift, Pi.one_def]

omit [CharZero k] in
/-- Reversing all components keeps the shift. -/
theorem orientationShift_neg
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : Fin n → ℤ) : orientationShift L' (-x) = orientationShift L' x := by
  simp [orientationShift, Matrix.mulVec_neg]

omit [CharZero k] in
/-- A knot with framing `f` moves the odd class by `(f/2, -f/2)`, half an integer for odd `f`, and
the even class by nothing. -/
theorem orientationShift_knot
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    orientationShift L' ![1] = ((L'.framing 0 : ℚ) / 2, -((L'.framing 0 : ℚ) / 2)) ∧
      orientationShift L' ![0] = (0, 0) := by
  constructor <;>
    simp [orientationShift, Knot.Link.linkingMatrix, Matrix.mulVec, dotProduct]

omit [CharZero k] in
/-- Of two components the class with one parallel on each is moved by half the sum of the
framings and the linking number; reversing one of them moves it by twice the linking number. -/
theorem orientationShift_pair
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    (orientationShift L' ![1, 1]).1 = ((L'.framing 0 : ℚ) + L'.framing 1) / 2 +
        L'.toLink.sphereLinkingNumber 0 1 ∧
      (orientationShift L' ![1, 1]).1 - (orientationShift L' ![1, -1]).1 =
        2 * L'.toLink.sphereLinkingNumber 0 1 := by
  have hs : L'.toLink.sphereLinkingNumber 1 0 = L'.toLink.sphereLinkingNumber 0 1 := by
    simpa [Knot.Link.linkingMatrix] using
      (Knot.Link.linkingMatrix_isSymm L'.toLink L'.framing).apply (0 : Fin 2) 1
  simp [orientationShift, Knot.Link.linkingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hs]
  constructor <;> ring

omit [CharZero k] in
/-- Reversing the components in `S` moves the shift by twice the linking number of the reversed and
the other components, half the change of the writhe. -/
theorem orientationShift_reverse
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Finset (Fin n)) :
    (orientationShift L' 1).1 - (orientationShift L' fun l => if l ∈ S then -1 else 1).1 =
      2 * ((∑ i ∈ S, ∑ j ∈ Sᶜ, L'.toLink.linkingMatrix L'.framing i j : ℤ) : ℚ) := by
  have hsymm := (Knot.Link.linkingMatrix_isSymm L'.toLink L'.framing).apply
  set M := L'.toLink.linkingMatrix L'.framing with hM
  let χ : Fin n → ℤ := fun l => if l ∈ S then 1 else 0
  have hy : (fun l => if l ∈ S then (-1 : ℤ) else 1) = 1 - (2 : ℤ) • χ := funext fun l => by
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, χ]
    split_ifs <;> ring
  have hMT : Mᵀ = M := Matrix.ext fun i j => hsymm i j
  have hsw : ∀ x y : Fin n → ℤ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hχ : ∀ y : Fin n → ℤ, χ ⬝ᵥ (M *ᵥ y) = ∑ i ∈ S, ∑ j, M i j * y j := fun y => by
    simp [χ, dotProduct, Matrix.mulVec, Finset.sum_ite_mem]
  have hpair : ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j = χ ⬝ᵥ (M *ᵥ 1) - χ ⬝ᵥ (M *ᵥ χ) := by
    rw [hχ, hχ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [χ, Finset.sum_ite_mem, ← Finset.sum_compl_add_sum S (fun j => M i j)]
  have key : (1 : Fin n → ℤ) ⬝ᵥ (M *ᵥ 1) -
      (fun l => if l ∈ S then -1 else 1) ⬝ᵥ (M *ᵥ fun l => if l ∈ S then -1 else 1) =
        4 * ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j := by
    rw [hy, hpair]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsw 1 χ]
    ring
  simp only [orientationShift, ← hM]
  rw [← sub_div, ← Int.cast_sub, key]
  push_cast
  ring

omit [CharZero k] in
/-- Between two orientations of one link the shift changes by half the difference of the framing
numbers, up in `h` and down in `q`, so it gives back the shift under a change of orientation. -/
theorem orientationShift_two_orientations
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) :
    let w : ℤ := 1 ⬝ᵥ (L'.toLink.linkingMatrix L'.framing *ᵥ 1)
    let w' : ℤ := 1 ⬝ᵥ ((L'.toLink.reorient ε).linkingMatrix L'.framing *ᵥ 1)
    orientationShift L' 1 - orientationShift ⟨L'.toLink.reorient ε, L'.framing⟩ 1 =
      ((((w - w' : ℤ) : ℚ) / 2), -(((w - w' : ℤ) : ℚ) / 2)) :=
  KhovanovStudies.KirbyShift.orientationShift_sub_orientationShift L' ε 1

/-- Without a sublink every parity occurs. -/
theorem isSublinkParity_empty (a : Fin n → Fin 2) :
    IsSublinkParity (∅ : Finset (Fin n)) a :=
  fun _ h => absurd h (by simp)

/-- With every component in the sublink only the parity of the link itself occurs, one parallel of
each component along it. -/
theorem isSublinkParity_univ_iff (a : Fin n → Fin 2) :
    IsSublinkParity Finset.univ a ↔ a = fun _ => 1 :=
  ⟨fun h => funext fun l => h l (Finset.mem_univ l), fun h l _ => congrFun h l⟩

omit [CharZero k] in
/-- **Half the framing number is added to `h` and taken from `q`**: if both summands of a knot of
framing `1` are a line in bidegree zero, the sum has a line at `(1/2, -1/2)`, and one at zero unless
the knot keeps one strand. -/
theorem finrank_isRenormalizedSum
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hf : L'.framing 0 = 1) {L₁ : Finset (Fin 1)} {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedSum L' (fun _ p => ModuleCat.of k (PLift (p = 0) → k)) H L₁) :
    Module.finrank k (H (1 / 2, -(1 / 2))) = 1 ∧
      Module.finrank k (H (0, 0)) = if L₁ = ∅ then 1 else 0 := by
  have hs : ∀ a : Fin 1 → Fin 2, orientationShift L' (fun l => ((a l).val : ℤ)) =
      ((((a 0).val : ℤ) : ℚ) / 2, -((((a 0).val : ℤ) : ℚ) / 2)) := fun a => by
    obtain ⟨b, rfl⟩ : ∃ b, a = ![b] := ⟨a 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
    have hb : (fun l => (((![b] : Fin 1 → Fin 2) l).val : ℤ)) = ![(b.val : ℤ)] :=
      funext fun l => by rw [Subsingleton.elim l 0]; rfl
    rw [hb]
    obtain ⟨h1, h0⟩ := orientationShift_knot L'
    fin_cases b
    · simpa using h0
    · simpa [hf] using h1
  let J (P : ℚ × ℚ) := {b : Fin 2 // IsSublinkParity L₁ ![b] ∧
    (((b.val : ℤ) : ℚ) / 2, -(((b.val : ℤ) : ℚ) / 2)) = P}
  have key : ∀ P : ℚ × ℚ, Module.finrank k (H P) = Nat.card (J P) := fun P => by
    classical
    let I := {i : (Fin 1 → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧
      (Prod.map Int.cast Int.cast i.2 : ℚ × ℚ) +
        orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P}
    have h0 : (Prod.map Int.cast Int.cast (0 : ℤ × ℤ) : ℚ × ℚ) = 0 :=
      Prod.ext Int.cast_zero Int.cast_zero
    let E : J P ≃ Σ i : I, PLift (i.1.2 = 0) := Equiv.ofBijective
      (fun b => ⟨⟨(![b.1], 0), b.2.1, by rw [h0, zero_add, hs]; exact b.2.2⟩, ⟨rfl⟩⟩)
      ⟨fun b c h => Subtype.ext (congrArg (fun i : Σ i : I, PLift (i.1.2 = 0) => i.1.1.1 0) h), by
        rintro ⟨⟨⟨a, p⟩, h⟩, ⟨hp⟩⟩
        obtain rfl : p = 0 := hp
        obtain ⟨b, rfl⟩ : ∃ b, a = ![b] := ⟨a 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
        exact ⟨⟨b, h.1, by have := h.2; rwa [h0, zero_add, hs] at this⟩, rfl⟩⟩
    have e : H P ≃ₗ[k] (Σ i : I, PLift (i.1.2 = 0)) → k :=
      (hH P).some.trans (LinearEquiv.piCurry k fun (i : I) (_ : PLift (i.1.2 = 0)) => k).symm
    rw [(e.trans (LinearEquiv.funCongrLeft k k E)).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have h1 : ∀ b : Fin 2, IsSublinkParity L₁ ![b] ↔ L₁ = ∅ ∨ b = 1 := fun b =>
    ⟨fun h => L₁.eq_empty_or_nonempty.imp_right fun ⟨l, hl⟩ => by
      simpa [Subsingleton.elim l 0] using h l hl, by
      rintro (rfl | rfl) l hl
      · exact absurd hl (Finset.notMem_empty l)
      · rw [Subsingleton.elim l 0]; rfl⟩
  rw [key, key]
  refine ⟨Nat.card_eq_one_iff_exists.2 ⟨⟨1, (h1 1).2 (Or.inr rfl), by simp⟩, ?_⟩, ?_⟩
  · rintro ⟨b, -, hb⟩
    refine Subtype.ext ?_
    fin_cases b
    · simp at hb
    · rfl
  · split_ifs with h
    · refine Nat.card_eq_one_iff_exists.2 ⟨⟨0, (h1 0).2 (Or.inl h), by simp⟩, ?_⟩
      rintro ⟨b, -, hb⟩
      refine Subtype.ext ?_
      fin_cases b
      · rfl
      · simp at hb
    · refine Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨b, hb, hb'⟩ => ?_⟩)
      obtain rfl := ((h1 b).1 hb).resolve_left h
      simp at hb'

/-- The colours of the satellite on the unknot of framing `0`: with the component in the sublink
its line lies at `(0, 1)`, not at `(0, 0)`, where the even half has rank one. -/
theorem sublinkLabels_ranks :
    ∃ Φ : MultilinearFunctor k 1,
      Module.finrank k (Φ.toFunctor.obj (powers k (fun _ => 0) fun _ => 1) (0, 0)) = 0 ∧
      ∀ Ψ, IsColourExtension Φ.toFunctor Ψ →
        Module.finrank k (Ψ.obj (sublinkLabels k Finset.univ ![0]) (0, 0)) = 0 ∧
        Module.finrank k (Ψ.obj (sublinkLabels k ∅ ![0]) (0, 0)) = 1 := by
  have h0 : Module.finrank k ((unknotFunctor (k := k)).toFunctor.obj
      (powers k (fun _ => 0) fun _ => 1) (0, 0)) = 0 := by
    exact_mod_cast ((unknot_normalisation (k := k) 0).2 (0, 0)).trans (if_neg (by simp))
  refine ⟨unknotFunctor, h0, fun Ψ hΨ => ⟨?_, ?_⟩⟩
  · obtain ⟨e⟩ := hΨ.restriction
    have hc : sublinkLabels k (Finset.univ : Finset (Fin 1)) ![0] =
        fun i => (colourEmbedding k).obj (powers k (fun _ => 0) (fun _ => 1) i) :=
      (Finset.piecewise_univ _ _).trans rfl
    rw [hc]
    exact (((GradedObject.eval (0, 0)).mapIso
      (e.app (powers k (fun _ => 0) fun _ => 1))).toLinearEquiv.finrank_eq).trans h0
  · have hc : sublinkLabels k (∅ : Finset (Fin 1)) ![0] = fun _ => kirbyColourPart k 0 :=
      (Finset.piecewise_empty _ _).trans (funext fun i => by fin_cases i; rfl)
    rw [hc]
    exact (finrank_kirbyValue_unknot hΨ).2.2

/-- The halves are told apart: the empty configuration has two different maps to the label of an
even component outside the sublink, while to `ω_1` it has at most one. -/
theorem sublinkLabels_even :
    (∃ u v : Ind.yoneda.obj ((kirbySystem k 0).obj 0) ⟶
        sublinkLabels k (∅ : Finset (Fin 1)) ![0] 0, u ≠ v) ∧
      ∀ u v : Ind.yoneda.obj ((kirbySystem k 0).obj 0) ⟶ kirbyColourPart k 1, u = v := by
  have hc : sublinkLabels k (∅ : Finset (Fin 1)) ![0] 0 = kirbyColourPart k 0 :=
    Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_empty _)
  refine ⟨?_, Sanity.hom_stage_eq k 0 1 0 (by omega)⟩
  rw [hc]
  exact exists_ne_kirbyColourPart k 0

/-! ### The Kirby-coloured homology of a split link -/

/-- **Every tube computes it**: where it exists, the Kirby-coloured homology is the value at one
strand on `L₁` and the Kirby colour elsewhere of every cabling functor along every tube that
presents the link. -/
theorem isKirbySatelliteKhR_iff_value {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H₀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (h₀ : IsKirbySatelliteKhR A L' H₀ L₁) {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube K} (hK : K.toSphere.IsotopicB L'.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) {Φ : MultilinearFunctor k n}
    (hΦ : IsKhovanovCablingFunctor A T Φ) :
    IsKirbySatelliteKhR A L' H L₁ ↔ IsKirbyValue Φ H L₁ := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  refine ⟨fun h => ⟨Ψ, hΨ, (isColouredKhR_iff_value h₀ hK hf hΦ hΨ).1 h⟩, ?_⟩
  rintro ⟨Ψ', hΨ', hp⟩
  exact (isColouredKhR_iff_value h₀ hK hf hΦ hΨ').2 hp

/-- The Kirby-coloured homology is unique. -/
theorem isKirbySatelliteKhR_unique {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsKirbySatelliteKhR A L' H L₁) (hH' : IsKirbySatelliteKhR A L' H' L₁) (p : ℤ × ℤ) :
    Nonempty (H p ≅ H' p) :=
  isColouredKhR_unique hH hH' p

/-- It is the Kirby-coloured homology of the theory `A` in the degrees of framed cables. -/
theorem isKirbySatelliteKhR_isKirbyColouredKhR {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsKirbySatelliteKhR A L' H L₁) : IsKirbyColouredKhR A L' H L₁ :=
  isKirbyColouredKhR_of_isColouredKhR hH

/-- **The two notions agree** for functorial `gl₂` homology: where the link has Kirby-coloured
homology, a space is this homology exactly when it is the Kirby-coloured homology of the theory `A`
without a regrading. -/
theorem isKirbySatelliteKhR_iff_isKirbyColouredKhR {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H₀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (h₀ : IsKirbySatelliteKhR A L' H₀ L₁) :
    IsKirbySatelliteKhR A L' H L₁ ↔ IsKirbyColouredKhR A L' H L₁ := by
  refine ⟨isKirbySatelliteKhR_isKirbyColouredKhR, ?_⟩
  rintro ⟨K, T, hK, hf, Φ, hΦ, hv⟩
  obtain ⟨_, _, -, -, _, _, hA, -⟩ := id h₀
  exact (isKirbySatelliteKhR_iff_value h₀ hK hf
    (isKhovanovCablingFunctor_iff.2 ⟨hA.isFoamKhRAlgebra, hΦ⟩)).2 hv

/-- **The sum over the parities**: in each bidegree the homology is the sum, over the parities of
the numbers of parallels, odd on `L₁`, of the homologies coloured by one strand on `L₁` and the
halves of the Kirby colour of these parities elsewhere. -/
theorem isKirbySatelliteKhR_parities {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsKirbySatelliteKhR A L' H L₁) :
    ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      (∀ a, IsColouredKhR A L' (sublinkLabels k L₁ a) (G a)) ∧
      ∀ p, Nonempty (H p ≃ₗ[k] ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) → G a.1 p)) :=
  hH.exists_parities

/-- With every component in the sublink it is the homology of the link itself, framed by a tube that
gives the framings. -/
theorem isKirbySatelliteKhR_univ {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} (hH : IsKirbySatelliteKhR A L' H Finset.univ) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
      K.toSphere.IsotopicB L'.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) ∧
      ∀ p, Nonempty (H p ≅ A.space (Lasagna.cable T.toSphere (fun _ => 1, fun _ => 0)) p) :=
  isKirbyColouredKhR_univ (isKirbyColouredKhR_of_isColouredKhR hH)

/-- **The unknot of framing `0`** has Kirby-coloured homology of rank two in the bidegree `(0, 0)`
and none in `(0, 1)`; with the component in the sublink it has a line in `(0, 1)` and none in
`(0, 0)`. -/
theorem isKirbySatelliteKhR_unknot {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L'.toLink.IsotopicB Knot.unknot.toSphere) (hf : L'.framing 0 = 0)
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} (hH : IsKirbySatelliteKhR A L' H)
    (hH' : IsKirbySatelliteKhR A L' H' Finset.univ) :
    (Module.finrank k (H (0, 0)) = 2 ∧ Module.finrank k (H (0, 1)) = 0) ∧
      Module.finrank k (H' (0, 0)) = 0 ∧ Module.finrank k (H' (0, 1)) = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear (unknotFunctor (k := k))
  obtain ⟨h₂, h₀, -⟩ := finrank_kirbyValue_unknot hΨ
  have e := isColouredKhR_unknot hA hH hL hf hΨ
  simp only [Finset.notMem_empty, ↓reduceIte] at e
  exact ⟨⟨(e _).some.toLinearEquiv.finrank_eq.trans h₂,
    (e _).some.toLinearEquiv.finrank_eq.trans h₀⟩, by simp [hH'.finrank_unknot hA hL hf],
    by simp [hH'.finrank_unknot hA hL hf]⟩

/-- A link without components has, as its Kirby-coloured homology, that of the empty link. -/
theorem isKirbySatelliteKhR_empty_iff {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :
    IsKirbySatelliteKhR A ⟨K.toSphere, Fin.elim0⟩ H ↔
      ∀ p, Nonempty (H p ≅ emptyValue A (emptyTube K) p) :=
  isColouredKhR_empty_iff hA K _ H

/-- Zero is not the Kirby-coloured homology of the link without components. -/
theorem not_isKirbySatelliteKhR_zero {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsKirbySatelliteKhR A ⟨K.toSphere, Fin.elim0⟩ zeroValue :=
  not_isColouredKhR_zero hA K _

/-- The theory of rank one in every bidegree gives no Kirby-coloured homology to any link. -/
theorem not_isKirbySatelliteKhR_shifted
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (L₁ : Finset (Fin n)) :
    ¬ IsKirbySatelliteKhR (Lasagna.ShiftedTheory.shiftedTheory k 2) L' H L₁ :=
  not_isColouredKhR_shifted L' _ H

/-! ### The renormalized homology of the satellite -/

/-- Without a sublink the homologies coloured by halves are summed over all parities. -/
theorem isRenormalizedKirbyKhR_iff {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} :
    IsRenormalizedKirbyKhR A L' H ↔
      ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
        (∀ a, IsColouredKhR A L' (fun l => kirbyColourPart k (a l).val) (G a)) ∧
        ∀ P : ℚ × ℚ, Nonempty (H P ≃ₗ[k]
          ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) // Prod.map Int.cast Int.cast i.2 +
            orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P}) → G i.1.1 i.1.2)) := by
  unfold IsRenormalizedKirbyKhR sublinkLabels
  simp only [Finset.piecewise_empty]
  refine exists_congr fun G => and_congr_right fun _ => forall_congr' fun P => ?_
  let c : {i : (Fin n → Fin 2) × (ℤ × ℤ) //
      Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P} ≃
      {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity (∅ : Finset (Fin n)) i.1 ∧
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P} :=
    Equiv.subtypeEquivRight fun i => (and_iff_right (isSublinkParity_empty i.1)).symm
  exact ⟨fun ⟨e⟩ => ⟨e.trans (LinearEquiv.piCongrLeft k (fun i => G i.1.1 i.1.2) c).symm⟩,
    fun ⟨e⟩ => ⟨e.trans (LinearEquiv.piCongrLeft k (fun i => G i.1.1 i.1.2) c)⟩⟩

/-- **Every tube computes the satellite**: where the satellite has a homology, this is the sum over
the parities of the values of any cabling functor along any tube that presents the link. -/
theorem isRenormalizedKirbyKhR_iff_value {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H₀ H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (h₀ : IsRenormalizedKirbyKhR A L' H₀ L₁)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K}
    (hK : K.toSphere.IsotopicB L'.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L'.framing i) {Φ : MultilinearFunctor k n}
    (hΦ : IsKhovanovCablingFunctor A T Φ)
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) :
    IsRenormalizedKirbyKhR A L' H L₁ ↔
      IsRenormalizedSum L' (fun a => Ψ.obj (sublinkLabels k L₁ a)) H L₁ := by
  refine ⟨fun ⟨G, hG, hH⟩ P => ?_, fun h => ?_⟩
  · exact ⟨(hH P).some.trans (LinearEquiv.piCongrRight fun i =>
      ((isColouredKhR_iff_value (hG i.1.1) hK hf hΦ hΨ).1 (hG i.1.1) i.1.2).some.toLinearEquiv)⟩
  · obtain ⟨G, hG, -⟩ := h₀
    exact ⟨fun a => Ψ.obj (sublinkLabels k L₁ a), fun a =>
      (isColouredKhR_iff_value (hG a) hK hf hΦ hΨ).2 fun _ => ⟨Iso.refl _⟩, h⟩

/-- The renormalized homology of a satellite is unique. -/
theorem isRenormalizedKirbyKhR_unique {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsRenormalizedKirbyKhR A L' H L₁) (hH' : IsRenormalizedKirbyKhR A L' H' L₁) (P : ℚ × ℚ) :
    Nonempty (H P ≃ₗ[k] H' P) := by
  obtain ⟨G, hG, -⟩ := id hH
  obtain ⟨K, T, hK, hf, Φ, Ψ, hΦ, -, hΨ, -⟩ := hG 0
  exact ⟨((isRenormalizedKirbyKhR_iff_value hH hK hf hΦ hΨ).1 hH P).some.trans
    ((isRenormalizedKirbyKhR_iff_value hH hK hf hΦ hΨ).1 hH' P).some.symm⟩

/-- With every component in the sublink it is the renormalized homology of the link itself: the
homology of the link in the bidegree `p` is what lies at `p` moved by half the framing number of
the link, and there is nothing else. -/
theorem isRenormalizedKirbyKhR_univ {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A L' H Finset.univ) :
    ∃ G : GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      IsColouredKhR A L' (fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)) G ∧
      (∀ p : ℤ × ℤ, Nonempty (H (Prod.map Int.cast Int.cast p + orientationShift L' 1) ≃ₗ[k] G p)) ∧
      ∀ P : ℚ × ℚ, (∀ p : ℤ × ℤ, Prod.map Int.cast Int.cast p + orientationShift L' 1 ≠ P) →
        Subsingleton (H P) := by
  obtain ⟨G, hG, hH⟩ := hH
  have hc : (fun l : Fin n => ((((fun _ => 1) : Fin n → Fin 2) l).val : ℤ)) = 1 := rfl
  unfold sublinkLabels at hG
  refine ⟨G fun _ => 1, by simpa using hG fun _ => 1, fun p => ?_, fun P hP => ?_⟩
  · let : Unique {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity Finset.univ i.1 ∧
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) =
          Prod.map Int.cast Int.cast p + orientationShift L' 1} :=
      { default := ⟨(fun _ => 1, p), (isSublinkParity_univ_iff _).2 rfl, by rw [← hc]⟩
        uniq := by
          rintro ⟨⟨a, p'⟩, ha, hp⟩
          obtain rfl := (isSublinkParity_univ_iff a).1 ha
          obtain rfl : p' = p :=
            Prod.map_injective.2 ⟨Int.cast_injective, Int.cast_injective⟩
              (add_right_cancel (hc ▸ hp))
          rfl }
    exact ⟨(hH _).some.trans (LinearEquiv.piUnique k _)⟩
  · have : IsEmpty {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity Finset.univ i.1 ∧
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P} :=
      ⟨fun ⟨⟨a, p⟩, ha, hp⟩ => by
        obtain rfl := (isSublinkParity_univ_iff a).1 ha
        exact hP p (hc ▸ hp)⟩
    exact (hH P).some.toEquiv.subsingleton

/-- The satellite has no homology outside the pairs of half-integers. -/
theorem isRenormalizedKirbyKhR_subsingleton {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A L' H) {P : ℚ × ℚ}
    (hP : ∀ m : ℤ, 2 * P.1 ≠ m) : Subsingleton (H P) := by
  obtain ⟨G, -, hH⟩ := isRenormalizedKirbyKhR_iff.1 hH
  have : IsEmpty {i : (Fin n → Fin 2) × (ℤ × ℤ) //
      Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P} :=
    ⟨fun ⟨⟨a, p⟩, h⟩ => hP _ (by
      have h₁ : (p.1 : ℚ) + (orientationShift L' fun l => ((a l).val : ℤ)).1 = P.1 :=
        congrArg Prod.fst h
      rw [← h₁, orientationShift, mul_add, mul_div_cancel₀ _ (two_ne_zero' ℚ)]
      norm_cast)⟩
  exact (hH P).some.toEquiv.subsingleton

/-- The two halves do not meet for a knot with odd framing `f`: in a bidegree of integers the
satellite is the even half, in the bidegree moved by `(f/2, -f/2)` it is the odd half. -/
theorem isRenormalizedKirbyKhR_knot {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A L' H) {m : ℤ}
    (hf : L'.framing 0 = 2 * m + 1) :
    ∃ H₀ H₁ : GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      IsColouredKhR A L' (fun _ => kirbyColourPart k 0) H₀ ∧
      IsColouredKhR A L' (fun _ => kirbyColourPart k 1) H₁ ∧
      ∀ h q : ℤ, Nonempty (H ((h : ℚ), (q : ℚ)) ≃ₗ[k] H₀ (h, q)) ∧
        Nonempty (H ((h : ℚ) + (m + 1 / 2), (q : ℚ) - (m + 1 / 2)) ≃ₗ[k] H₁ (h, q)) := by
  obtain ⟨G, hG, hH⟩ := isRenormalizedKirbyKhR_iff.1 hH
  refine ⟨G ![0], G ![1], ?_, ?_, fun h q => ?_⟩
  · simpa [funext_iff, Fin.forall_fin_one] using hG ![0]
  · simpa [funext_iff, Fin.forall_fin_one] using hG ![1]
  obtain ⟨h₁, h₀⟩ := orientationShift_knot L'
  have hs : ∀ b : Fin 2, (orientationShift L' fun l => (((![b] : Fin 1 → Fin 2) l).val : ℤ)) =
      (((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2), -(((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2))) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show (fun l => (((![0] : Fin 1 → Fin 2) l).val : ℤ)) = ![0] by ext i; fin_cases i; rfl]
      simpa using h₀
    · rw [show (fun l => (((![1] : Fin 1 → Fin 2) l).val : ℤ)) = ![1] by ext i; fin_cases i; rfl]
      simpa [hf] using h₁
  have one : ∀ (b : Fin 2) (P : ℚ × ℚ),
      P = ((h : ℚ) + ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2),
        (q : ℚ) - ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2)) →
      Nonempty (H P ≃ₗ[k] G ![b] (h, q)) := by
    rintro b P rfl
    let i₀ : {i : (Fin 1 → Fin 2) × (ℤ × ℤ) //
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) =
          ((h : ℚ) + ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2),
            (q : ℚ) - ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2))} :=
      ⟨(![b], (h, q)), by rw [hs]; ext <;> simp [sub_eq_add_neg]⟩
    let : Unique {i : (Fin 1 → Fin 2) × (ℤ × ℤ) //
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) =
          ((h : ℚ) + ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2),
            (q : ℚ) - ((b.val : ℤ) : ℚ) * ((2 * m + 1) / 2))} :=
      { default := i₀
        uniq := by
          rintro ⟨⟨a, x, y⟩, hi⟩
          obtain ⟨c, rfl⟩ : ∃ c : Fin 2, a = ![c] := ⟨a 0, by ext i; fin_cases i; rfl⟩
          simp only [hs, Prod.map_apply, Prod.mk_add_mk, Prod.mk.injEq] at hi
          obtain rfl : c = b := by
            have hx : (2 * x + (c.val : ℤ) * (2 * m + 1) : ℤ) = 2 * h + (b.val : ℤ) * (2 * m + 1) :=
              by
                have := hi.1
                field_simp at this
                exact_mod_cast (by linarith : (2 * (x : ℚ) + ((c.val : ℤ) : ℚ) * (2 * m + 1)) =
                  2 * h + ((b.val : ℤ) : ℚ) * (2 * m + 1))
            fin_cases b <;> fin_cases c <;> simp at hx ⊢ <;> omega
          obtain rfl : x = h := by exact_mod_cast (add_right_cancel hi.1 : (x : ℚ) = h)
          obtain rfl : y = q := by
            exact_mod_cast (by linarith [hi.2] : (y : ℚ) = q)
          rfl }
    exact ⟨(hH _).some.trans (LinearEquiv.piUnique k _)⟩
  exact ⟨one 0 _ (by simp), one 1 _ (by simp; ring)⟩

/-- Only an algebra of foam homology gives a homology to a satellite. -/
theorem isFoamKhRAlgebra_of_isRenormalizedKirbyKhR {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    (hH : IsRenormalizedKirbyKhR A L' H L₁) : IsFoamKhRAlgebra A := by
  obtain ⟨G, hG, -⟩ := hH
  obtain ⟨K, T, -, -, Φ, Ψ, hΦ, -⟩ := hG fun _ => 0
  exact hΦ.isFoamKhRAlgebra

/-- The theory of rank one in every bidegree gives no satellite homology to any link. -/
theorem not_isRenormalizedKirbyKhR_shifted
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)) :
    ¬ IsRenormalizedKirbyKhR (Lasagna.ShiftedTheory.shiftedTheory k 2) L' H := fun ⟨G, hG, _⟩ =>
  not_isColouredKhR_shifted L' _ (G 0) (hG 0)

/-- The summands of a bidegree of integers, where no parity is moved: one for each parity. -/
def unmovedSummands
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hM : L'.toLink.linkingMatrix L'.framing = 0) (L₁ : Finset (Fin n)) (p : ℤ × ℤ) :
    {a : Fin n → Fin 2 // IsSublinkParity L₁ a} ≃
    {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧ Prod.map Int.cast Int.cast i.2 +
      orientationShift L' (fun l => ((i.1 l).val : ℤ)) = Prod.map Int.cast Int.cast p} where
  toFun a := ⟨(a.1, p), a.2, by simp [orientationShift, hM]⟩
  invFun i := ⟨i.1.1, i.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, p'⟩, ha, h⟩
    obtain rfl : p' = p := Prod.map_injective.2 ⟨Int.cast_injective, Int.cast_injective⟩ (by
      simpa [orientationShift, hM, Prod.mk_zero_zero] using h)
    rfl

/-- Where no parity is moved, the summands of a bidegree of integers make up the value at one strand
on `L₁` and the Kirby colour elsewhere. -/
theorem nonempty_unmovedSum_equiv
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hM : L'.toLink.linkingMatrix L'.framing = 0) {Φ : MultilinearFunctor k n}
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (L₁ : Finset (Fin n)) (p : ℤ × ℤ) :
    Nonempty (Ψ.obj (fun l => if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)
        else kirbyColour k) p ≃ₗ[k]
      ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧
        Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) =
          Prod.map Int.cast Int.cast p}) → Ψ.obj (sublinkLabels k L₁ i.1.1) i.1.2)) := by
  obtain ⟨e⟩ := FurtherNotions.KirbyColour.nonempty_sublinkValue_equiv hΨ p L₁
  let V : {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧
      Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) =
        Prod.map Int.cast Int.cast p} → ModuleCat.{0} k :=
    fun i => Ψ.obj (sublinkLabels k L₁ i.1.1) i.1.2
  exact ⟨e.trans (LinearEquiv.piCongrLeft k (fun i => V i) (unmovedSummands hM L₁ p))⟩

/-- **Without framings and linking**, as for an unlink of framings zero, nothing is moved: the
renormalized homology is the Kirby-coloured homology, in the bidegrees of integers. -/
theorem isRenormalizedKirbyKhR_unmoved {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hM : L'.toLink.linkingMatrix L'.framing = 0) {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    {L₁ : Finset (Fin n)} (hH : IsRenormalizedKirbyKhR A L' H L₁) :
    ∃ H₀ : GradedObject (ℤ × ℤ) (ModuleCat.{0} k), IsKirbySatelliteKhR A L' H₀ L₁ ∧
      ∀ p : ℤ × ℤ, Nonempty (H (Prod.map Int.cast Int.cast p) ≃ₗ[k] H₀ p) := by
  obtain ⟨G, hG, -⟩ := id hH
  obtain ⟨K, T, hK, hf, Φ, Ψ, hΦ, hc, hΨ, -⟩ := hG 0
  have h := (isRenormalizedKirbyKhR_iff_value hH hK hf hΦ hΨ).1 hH
  exact ⟨_, ⟨K, T, hK, hf, Φ, Ψ, hΦ, hc, hΨ, fun _ => ⟨Iso.refl _⟩⟩, fun p =>
    ⟨(h _).some.trans (nonempty_unmovedSum_equiv hM hΨ L₁ p).some.symm⟩⟩

/-- The satellite of a link without components is the empty link, in the bidegrees of integers. -/
theorem isRenormalizedKirbyKhR_empty {A : Lasagna.Theory.{0} k 2}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A ⟨K.toSphere, Fin.elim0⟩ H) (p : ℤ × ℤ) :
    Nonempty (H (Prod.map Int.cast Int.cast p) ≃ₗ[k] emptyValue A (emptyTube K) p) := by
  obtain ⟨H₀, h₀, h⟩ := isRenormalizedKirbyKhR_unmoved (Subsingleton.elim _ _) hH
  exact ⟨(h p).some.trans ((isKirbySatelliteKhR_empty_iff
    (isFoamKhRAlgebra_of_isRenormalizedKirbyKhR hH) K _).1 h₀ p).some.toLinearEquiv⟩

/-- Zero is not the homology of the satellite of the empty link. -/
theorem not_isRenormalizedKirbyKhR_zero (A : Lasagna.Theory.{0} k 2)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsRenormalizedKirbyKhR A ⟨K.toSphere, Fin.elim0⟩
      fun _ : ℚ × ℚ => ModuleCat.of k PUnit := fun hH => by
  obtain ⟨i⟩ := isRenormalizedKirbyKhR_empty K hH (0, 0)
  obtain ⟨x, y, hxy⟩ := nontrivial_emptyValue (isFoamKhRAlgebra_of_isRenormalizedKirbyKhR hH) K
  exact hxy (i.symm.injective (@Subsingleton.elim PUnit.{1} inferInstance _ _))

/-- Homologies at one strand on `L₁` and the halves elsewhere, moved and summed, are the homology of
the satellite, so it has one as soon as the link has these. -/
theorem exists_isRenormalizedKirbyKhR {A : Lasagna.Theory.{0} k 2}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₁ : Finset (Fin n)} {G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hG : ∀ a, IsColouredKhR A L' (sublinkLabels k L₁ a) (G a)) :
    ∃ H, IsRenormalizedKirbyKhR A L' H L₁ :=
  ⟨fun P => ModuleCat.of k ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧
    Prod.map Int.cast Int.cast i.2 + orientationShift L' (fun l => ((i.1 l).val : ℤ)) = P}) →
      G i.1.1 i.1.2), G, hG, fun _ => ⟨LinearEquiv.refl k _⟩⟩

/-- The empty link has a satellite homology. -/
theorem exists_isRenormalizedKirbyKhR_empty {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ∃ H, IsRenormalizedKirbyKhR A ⟨K.toSphere, Fin.elim0⟩ H :=
  exists_isRenormalizedKirbyKhR fun _ =>
    (isColouredKhR_empty_iff hA K _ (emptyValue A (emptyTube K))).2 fun _ => ⟨Iso.refl _⟩

/-! ### The cables of the unknot -/

/-- **The unknot**: on the round unknot with its tube of framing `0` every cabling functor of
`gl₂` Khovanov–Rozansky homology has the graded ranks `q^t (q + q⁻¹)^m` of the polynomial
representation, all in homological degree `0`. -/
theorem khovanovCabling_unknot_ranks
    {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo) {Φ : MultilinearFunctor k 1}
    (hΦ : IsKhovanovCablingFunctor A HandledUnknot.unknotTube Φ) (t : ℤ) (m : ℕ) (p : ℤ × ℤ) :
    (Module.finrank k (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p) : ℤ) =
      if p.1 = 0 then ((LaurentPolynomial.T t : LaurentPolynomial ℤ) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ m).coeff p.2 else 0 := by
  classical
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  let so : Lasagna.StateOrders := fun Z =>
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  obtain ⟨D, F, hD, hl, hF, hK⟩ := HandledUnknot.exists_isPlaneRecord_framedCable (fun _ => m)
    (BarNatan.OrientedTangleDiagram.circles
      (Fintype.card (Parallel fun _ : Fin 1 => m)) fun _ => true) rfl rfl
  rw [(η (fun _ => t) (fun _ => m) p).finrank_eq, (e D F hF _ hK _).finrank_eq,
    KhovanovStudies.finrank_khRTwoPart_of_crossingless k so hD]
  have hm : Fintype.card (Parallel fun _ : Fin 1 => m) = m := by simp [Parallel]
  simp only [Fin.sum_univ_one, hl, hm]
  split_ifs with hp
  · rw [show ((LaurentPolynomial.T t : LaurentPolynomial ℤ) * _).coeff p.2 = _ from
      (congrArg _ (add_sub_cancel t p.2).symm).trans
        (AddMonoidAlgebra.coeff_single_mul_add _ _ _ _), one_mul]
  · rfl

end FoamCat.KirbyColour.ColouredHomologySanity

end
