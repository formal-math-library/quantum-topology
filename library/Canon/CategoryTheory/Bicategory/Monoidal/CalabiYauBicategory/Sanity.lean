/-
Tests of the bigroupoid of Calabi–Yau objects: its cells in general, relations, sign lines and
the integer model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject.Sanity
import Canon.Lemmas.Bicategory.CalabiYauGroupoid
import Canon.Lemmas.Bicategory.RankOneTwoVect
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.CalabiYauForm
import Canon.Lemmas.Morita.FrobeniusDual

/-!
# Tests of the bigroupoid of Calabi–Yau objects

* In every symmetric monoidal bicategory the 1-cells of the bigroupoid of Calabi–Yau objects
  are the equivalences that are compatible with the trivialisations, which are all the 1-cells
  that are compatible with them, and its 2-cells are the invertible 2-cells between them;
  identities, compositions, whiskerings, associators and unitors are those of the bicategory,
  every 2-cell has an inverse, and every 1-cell has an inverse in the bigroupoid.
* The Morita bicategory of a commutative ring `k`: a Calabi–Yau object has a symmetric linear form
  on its algebra, and the Morita contexts under the 1-cells of the bigroupoid carry the one form to
  the other; the algebra `k^n` is a Calabi–Yau object in one way for each unit of `k^n`, and two
  units are joined by a 1-cell over the identity exactly when they are equal.
* Relations between sets with at most one element: the point has one endomorphism in the
  bigroupoid, the identity relation; the empty relation, which is not compatible with the
  trivialisation, is under no 1-cell.
* Sign lines with the Koszul symmetry: every 1-cell between the lines of two Calabi–Yau objects
  is under exactly one 1-cell of the bigroupoid, and every 1-cell of the bigroupoid has an
  inverse in the bigroupoid.
* The integer model, where a Calabi–Yau object has the value `n` of the unit of the adjunction
  of its evaluation and the value `t` of its trivialisation: two Calabi–Yau objects are joined
  in the bigroupoid exactly when they have the same object and the same `t + n`, so the chosen
  duality data do not matter: for any other duality data of the object exactly one
  trivialisation gives a Calabi–Yau object joined to the given one; two different
  trivialisations of one object with the same duality data are not joined, although the
  identity is an equivalence between their objects; every 1-cell has an inverse in the
  bigroupoid; the 2-cells between two 1-cells of the same degree are the integers, and there is
  none between 1-cells of different degrees.
* 2-vector spaces of rank at most one over the field with two elements, where the 2-cells are
  the scalars `0` and `1`: the identity of the 2-vector space of rank one has two
  2-endomorphisms in the bicategory and one in the bigroupoid, the scalar `0` not being
  invertible.
-/

namespace CategoryTheory.Bicategory.CalabiYauBicategorySanity

open CategoryTheory Bicategory SymMonBicat SerreAutomorphismSanity CalabiYauObjectSanity

universe w v u

/-! ### The cells of the bigroupoid -/

section General

variable {C : SymMonBicat.{w, v, u}}

/-- The 1-cells of the bigroupoid between two Calabi–Yau objects are the equivalences that are
compatible with the trivialisations: every 1-cell has one under it, and every such equivalence
is under exactly one 1-cell. -/
theorem existsUnique_hom_val_eq_iff (X Y : C.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    (∃! F : X ⟶ Y, F.1 = f) ↔ IsEquivalence f ∧ X.IsCompatible Y f := by
  constructor
  · rintro ⟨F, rfl, -⟩
    exact ⟨(isEquivalence_iff_exists_equivalence _).2 F.2.1, F.2.2⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨f, (isEquivalence_iff_exists_equivalence _).1 h₁, h₂⟩, rfl,
      fun G hG => Subtype.ext hG⟩

/-- The 1-cells of the bigroupoid are the compatible 1-cells, these being equivalences: every
1-cell of the bicategory that is compatible with the trivialisations
of two Calabi–Yau objects is under exactly one 1-cell of the bigroupoid, and no other 1-cell is
under one. -/
theorem existsUnique_hom_val_eq_iff_isCompatible (X Y : C.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    (∃! F : X ⟶ Y, F.1 = f) ↔ X.IsCompatible Y f :=
  (existsUnique_hom_val_eq_iff X Y f).trans
    ⟨fun h => h.2, fun h => ⟨isEquivalence_of_isCompatible h, h⟩⟩

/-- The 1-cell of the bicategory under a 1-cell of the bigroupoid is an equivalence: it has an
inverse up to invertible 2-cells. -/
theorem isEquivalence_val {X Y : C.CalabiYauObject} (F : X ⟶ Y) :
    ∃ g : Y.dual.pair.left ⟶ X.dual.pair.left,
      Nonempty (𝟙 _ ≅ F.1 ≫ g) ∧ Nonempty (g ≫ F.1 ≅ 𝟙 _) :=
  (isEquivalence_iff_exists_equivalence _).2 F.2.1

/-- The 1-cell of the bicategory under a 1-cell of the bigroupoid is compatible with the
trivialisations: for some transport `T` of the duality data along it, the 2-cells `λ' * f` and
`(f * λ) ∘ s_f` agree. -/
theorem isCompatible_val {X Y : C.CalabiYauObject} (F : X ⟶ Y) :
    ∃ T : X.dual.TransportAlong Y.dual F.1,
      F.1 ◁ Y.triv.hom ≫ (ρ_ F.1).hom =
        T.serreNaturality.hom ≫ X.triv.hom ▷ F.1 ≫ (λ_ F.1).hom :=
  (isCompatible_iff_exists_transport X Y F.1).1 F.2.2

/-- The 2-cell `s_f` of the 1-cell under a 1-cell of the bigroupoid does not depend on the
transport of the duality data along it: any two transports give the same 2-cell. -/
theorem serreNaturality_val_eq {X Y : C.CalabiYauObject} (F : X ⟶ Y)
    (T T' : X.dual.TransportAlong Y.dual F.1) : T.serreNaturality = T'.serreNaturality :=
  AdjointDualPair.TransportAlong.serreNaturality_eq
    ((isEquivalence_iff_exists_equivalence _).2 F.2.1) T T'

/-- The compatibility of the 1-cell under a 1-cell of the bigroupoid does not depend on the
transport either: the 2-cells `λ' * f` and `(f * λ) ∘ s_f` agree for every transport `T` of the
duality data along it. -/
theorem isCompatible_val_forall {X Y : C.CalabiYauObject} (F : X ⟶ Y)
    (T : X.dual.TransportAlong Y.dual F.1) :
    F.1 ◁ Y.triv.hom ≫ (ρ_ F.1).hom =
      T.serreNaturality.hom ≫ X.triv.hom ▷ F.1 ≫ (λ_ F.1).hom :=
  (CalabiYauObject.isCompatible_iff_forall_transport X Y
    ((isEquivalence_iff_exists_equivalence _).2 F.2.1)).1 F.2.2 T

/-- The duality data chosen for the objects do not matter: for a Calabi–Yau object `X`, any
duality data `D'` of a fully dualizable object and an equivalence `f` from the object of `X` to
the object of `D'`, exactly one trivialisation of the Serre automorphism of `D'` gives a
Calabi–Yau object that receives a 1-cell of the bigroupoid from `X` over `f`. -/
theorem existsUnique_triv_hom_val_eq (X : C.CalabiYauObject) (D' : C.AdjointDualPair)
    (hD' : C.monoidal.IsFullyDualizableObject D'.pair.left)
    {f : X.dual.pair.left ⟶ D'.pair.left} (hf : IsEquivalence f) :
    ∃! t : D'.serre ≅ 𝟙 D'.pair.left,
      ∃ F : X ⟶ (⟨D', hD', t⟩ : C.CalabiYauObject), F.1 = f := by
  obtain ⟨t, ht, huniq⟩ := CalabiYauObject.existsUnique_triv_isCompatible X D' hD' hf
  refine ⟨t, ((existsUnique_hom_val_eq_iff_isCompatible X ⟨D', hD', t⟩ f).2 ht).exists, ?_⟩
  rintro t' ⟨F, rfl⟩
  exact huniq t' F.2.2

/-- Over an equivalence `f` between the objects of two Calabi–Yau objects nothing is chosen: any
two transports of the duality data along `f` give the same 2-cell `s_f`, and `f` is under a
1-cell of the bigroupoid, then under exactly one, exactly when the 2-cells `λ' * f` and
`(f * λ) ∘ s_f` agree for every transport. -/
theorem existsUnique_hom_val_eq_iff_forall_transport (X Y : C.CalabiYauObject)
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : IsEquivalence f) :
    (∀ T T' : X.dual.TransportAlong Y.dual f, T.serreNaturality = T'.serreNaturality) ∧
      ((∃! F : X ⟶ Y, F.1 = f) ↔
        ∀ T : X.dual.TransportAlong Y.dual f,
          f ◁ Y.triv.hom ≫ (ρ_ f).hom =
            T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom) :=
  ⟨AdjointDualPair.TransportAlong.serreNaturality_eq hf,
    (existsUnique_hom_val_eq_iff_isCompatible X Y f).trans
      (CalabiYauObject.isCompatible_iff_forall_transport X Y hf)⟩

/-- Every 1-cell of the bigroupoid has an inverse in the bigroupoid, up to 2-cells of the
bigroupoid: an inverse of the equivalence under it is compatible with the trivialisations, from
the target to the source.  With the invertibility of the 2-cells this makes the bicategory of
Calabi–Yau objects a bigroupoid. -/
theorem exists_inverse {X Y : C.CalabiYauObject} (F : X ⟶ Y) :
    ∃ G : Y ⟶ X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) :=
  calabiYau_isEquivalence F

/-- The identity 1-cell of the bigroupoid lies over the identity 1-cell of the bicategory. -/
theorem id_val (X : C.CalabiYauObject) : (𝟙 X : X ⟶ X).1 = 𝟙 X.dual.pair.left :=
  rfl

/-- The composite of two 1-cells of the bigroupoid lies over their composite in the
bicategory. -/
theorem comp_val {X Y Z : C.CalabiYauObject} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).1 = F.1 ≫ G.1 :=
  rfl

/-- The 2-cells of the bigroupoid between two 1-cells are the invertible 2-cells of the
bicategory between the 1-cells under them, and their vertical composite is that of the
bicategory. -/
theorem hom₂_comp_hom {X Y : C.CalabiYauObject} {F G H : X ⟶ Y} (η : F ⟶ G) (θ : G ⟶ H) :
    (show F.1 ≅ H.1 from η ≫ θ).hom =
      (show F.1 ≅ G.1 from η).hom ≫ (show G.1 ≅ H.1 from θ).hom :=
  rfl

/-- The identity 2-cell of a 1-cell of the bigroupoid is the identity 2-cell of the 1-cell
under it. -/
theorem id₂_hom {X Y : C.CalabiYauObject} (F : X ⟶ Y) :
    (show F.1 ≅ F.1 from 𝟙 F).hom = 𝟙 F.1 :=
  rfl

/-- Every invertible 2-cell of the bicategory between the 1-cells under two 1-cells of the
bigroupoid is a 2-cell of the bigroupoid. -/
theorem exists_hom₂_eq {X Y : C.CalabiYauObject} {F G : X ⟶ Y} (e : F.1 ≅ G.1) :
    ∃ η : F ⟶ G, (show F.1 ≅ G.1 from η) = e :=
  ⟨e, rfl⟩

/-- Every 2-cell of the bigroupoid is invertible. -/
theorem isIso_hom₂ {X Y : C.CalabiYauObject} {F G : X ⟶ Y} (η : F ⟶ G) : IsIso η :=
  ⟨(show F.1 ≅ G.1 from η).symm, Iso.ext (Iso.hom_inv_id _), Iso.ext (Iso.inv_hom_id _)⟩

/-- Whiskering in the bigroupoid is whiskering in the bicategory. -/
theorem whiskerLeft_hom {X Y Z : C.CalabiYauObject} (F : X ⟶ Y) {G H : Y ⟶ Z} (η : G ⟶ H) :
    (show F.1 ≫ G.1 ≅ F.1 ≫ H.1 from F ◁ η).hom = F.1 ◁ (show G.1 ≅ H.1 from η).hom ∧
      ∀ K : Z ⟶ X, (show G.1 ≫ K.1 ≅ H.1 ≫ K.1 from η ▷ K).hom =
        (show G.1 ≅ H.1 from η).hom ▷ K.1 :=
  ⟨rfl, fun _ => rfl⟩

/-- The associator of the bigroupoid is the associator of the bicategory. -/
theorem associator_hom {W X Y Z : C.CalabiYauObject} (F : W ⟶ X) (G : X ⟶ Y) (H : Y ⟶ Z) :
    (show (F.1 ≫ G.1) ≫ H.1 ≅ F.1 ≫ G.1 ≫ H.1 from (α_ F G H).hom) = α_ F.1 G.1 H.1 :=
  rfl

/-- The unitors of the bigroupoid are the unitors of the bicategory. -/
theorem unitors_hom {X Y : C.CalabiYauObject} (F : X ⟶ Y) :
    (show 𝟙 _ ≫ F.1 ≅ F.1 from (λ_ F).hom) = λ_ F.1 ∧
      (show F.1 ≫ 𝟙 _ ≅ F.1 from (ρ_ F).hom) = ρ_ F.1 :=
  ⟨rfl, rfl⟩

end General

/-! ### The Morita bicategory -/

section Morita

open _root_.Morita _root_.Morita.Alg2 FurtherTheorems.FrobeniusTheories

/-- A Calabi–Yau object of the Morita bicategory of a commutative ring has a linear form on its
algebra, which is symmetric, and a Morita context whose bimodule is under a 1-cell of the bigroupoid
carries the form of the source to the form of the target. -/
theorem isCompatible_form_of_val_eq {k : Type u} [CommRing k]
    {X Y : (symMonBicat k).CalabiYauObject} (F : X ⟶ Y) (c : Context (alg X) (alg Y)) (h : F.1 = c.N) :
    (∀ x y, form X (x * y) = form X (y * x)) ∧ c.IsCompatible (form X) (form Y) :=
  ⟨form_mul_comm X, isCompatible_form c (h ▸ F.2.2)⟩

/-- The algebra `k^n` over a commutative ring `k` is the algebra of a Calabi–Yau object of the
Morita bicategory for each unit of `k^n`, by which the trivialisation of the Serre automorphism
multiplies. The objects of two units are joined over the identity exactly when the units are
equal. -/
theorem existsUnique_hom_pi_id_iff (k : Type u) [CommRing k] (n : ℕ) (u v : (Fin n → k)ˣ) :
    (∃! F : (piForm k n).calabiYau u ⟶ (piForm k n).calabiYau v,
      F.1 = 𝟙 (of k (Fin n → k))) ↔ u = v := by
  refine (existsUnique_hom_val_eq_iff_isCompatible ((piForm k n).calabiYau u)
    ((piForm k n).calabiYau v) _).trans ⟨fun h => ?_, ?_⟩
  · let X := (piForm k n).calabiYau u
    have h' : X.triv = ((piForm k n).calabiYau v).triv :=
      (existsUnique_triv_isCompatible_id X X.dual.evR X.dual.adj).unique (isCompatible_id X) h
    exact (piForm k n).calabiYau_injective
      (congrArg (CalabiYauObject.mk X.dual X.fullyDualizable) h')
  · rintro rfl
    exact isCompatible_id _

end Morita

/-! ### Relations between sets with at most one element -/

section Relations

open SubsingletonRel

attribute [local instance] rel

/-- In the bigroupoid the point has one endomorphism, over the identity relation; the empty
relation on the point is under no 1-cell. -/
theorem hom_pointCY_val (F : pointCY ⟶ pointCY) : F.1 = (1 : ZMod 2) := by
  have h : ¬ F.1 = (0 : ZMod 2) := fun h => not_isCompatible_empty_relation (h ▸ F.2.2)
  have key : ∀ x : ZMod 2, ¬ x = 0 → x = 1 := by decide
  exact key F.1 h

end Relations

/-! ### Sign lines -/

section SignLines

open SignLine

/-- Between two Calabi–Yau objects of the sign lines every 1-cell of the lines is under exactly
one 1-cell of the bigroupoid. -/
theorem existsUnique_hom_koszul (X Y : koszulLines.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) : ∃! F : X ⟶ Y, F.1 = f :=
  (existsUnique_hom_val_eq_iff X Y f).2 (isCompatible_koszul X Y f)

/-- Every 1-cell of the bigroupoid of the sign lines has an inverse in the bigroupoid. -/
theorem exists_inverse_koszul {X Y : koszulLines.CalabiYauObject} (F : X ⟶ Y) :
    ∃ G : Y ⟶ X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  have hf : sgn F.1 + sgn (rev F.1) = 0 := by
    rw [sgn_rev]
    generalize sgn F.1 = z
    revert z; decide
  let e₁ : 𝟙 X.dual.pair.left ≅ F.1 ≫ rev F.1 :=
    eqToIso (hom₁_ext (by rw [sgn_comp, sgn_id, hf]))
  let e₂ : rev F.1 ≫ F.1 ≅ 𝟙 Y.dual.pair.left :=
    eqToIso (hom₁_ext (by rw [sgn_comp, sgn_id, add_comm, hf]))
  have hr := isCompatible_koszul Y X (rev F.1)
  exact ⟨⟨rev F.1, (isEquivalence_iff_exists_equivalence _).1 hr.1, hr.2⟩,
    ⟨⟨e₁, e₁.symm, Iso.ext e₁.hom_inv_id, Iso.ext e₁.inv_hom_id⟩⟩,
    ⟨⟨e₂, e₂.symm, Iso.ext e₂.hom_inv_id, Iso.ext e₂.inv_hom_id⟩⟩⟩

end SignLines

/-! ### The integer model -/

section Integers

open IntegerModel

/-- Two Calabi–Yau objects of the integer model are joined by a 1-cell of the bigroupoid exactly
when they have the same object and the same `t + n`. -/
theorem nonempty_hom_iff (X Y : intSym.{0}.CalabiYauObject) :
    Nonempty (X ⟶ Y) ↔ X.dual.pair.left.n = Y.dual.pair.left.n ∧
      val X.triv.hom + val X.dual.adj.unit = val Y.triv.hom + val Y.dual.adj.unit := by
  constructor
  · rintro ⟨F⟩
    exact ⟨GCell₁.eq F.1, (isCompatible_iff _ _ _).1 F.2.2⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨GCell₁.mk h₁ 0, (isEquivalence_iff_exists_equivalence _).1 (isEquivalence _ _ _),
      (isCompatible_iff _ _ _).2 h₂⟩⟩

/-- The chosen duality data do not matter: for a Calabi–Yau object of the integer model and any
other duality data of its object, exactly one trivialisation of the Serre automorphism formed
with the other data gives a Calabi–Yau object that is joined to the first in the bigroupoid. -/
theorem existsUnique_triv_int (X : intSym.{0}.CalabiYauObject) (D : intSym.{0}.AdjointDualPair)
    (h : X.dual.pair.left.n = D.pair.left.n) :
    ∃! t : D.serre ≅ 𝟙 D.pair.left,
      Nonempty (X ⟶ (⟨D, isFullyDualizableObject _, t⟩ : intSym.{0}.CalabiYauObject)) := by
  refine ⟨isoOfInt (deg_serre_int D).2 (val X.triv.hom + val X.dual.adj.unit - val D.adj.unit),
    (nonempty_hom_iff _ _).2 ⟨h, ?_⟩, fun t ht => Iso.ext (hom₂_ext ?_)⟩
  · show _ = val X.triv.hom + val X.dual.adj.unit - val D.adj.unit + val D.adj.unit
    omega
  · have h₁ : val X.triv.hom + val X.dual.adj.unit = val t.hom + val D.adj.unit :=
      ((nonempty_hom_iff _ _).1 ht).2
    show val t.hom = val X.triv.hom + val X.dual.adj.unit - val D.adj.unit
    omega

/-- Two different trivialisations of one object with the same duality data are not joined in
the bigroupoid, although the identity is an equivalence between their objects. -/
theorem isEmpty_hom_intCY (a e α β n : ℤ) :
    IsEmpty (intCY a e α β n 0 ⟶ intCY a e α β n 1) := by
  refine ⟨fun F => ?_⟩
  have h : 0 + n = 1 + n := ((nonempty_hom_iff _ _).1 ⟨F⟩).2
  omega

/-- Every 1-cell of the bigroupoid of the integer model has an inverse in the bigroupoid. -/
theorem exists_inverse_int {X Y : intSym.{0}.CalabiYauObject} (F : X ⟶ Y) :
    ∃ G : Y ⟶ X, Nonempty (𝟙 X ≅ F ≫ G) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  have h := (isCompatible_iff _ _ _).1 F.2.2
  let e₁ : (𝟙 X : X ⟶ X).1 ≅ F.1 ≫ negCell F.1 :=
    isoOfInt (show (0 : ℤ) = deg F.1 + -deg F.1 by omega) 0
  let e₂ : negCell F.1 ≫ F.1 ≅ (𝟙 Y : Y ⟶ Y).1 :=
    isoOfInt (show -deg F.1 + deg F.1 = (0 : ℤ) by omega) 0
  exact ⟨⟨negCell F.1, (isEquivalence_iff_exists_equivalence _).1 (isEquivalence _ _ _),
      (isCompatible_iff _ _ _).2 h.symm⟩,
    ⟨⟨e₁, e₁.symm, Iso.ext e₁.hom_inv_id, Iso.ext e₁.inv_hom_id⟩⟩,
    ⟨⟨e₂, e₂.symm, Iso.ext e₂.hom_inv_id, Iso.ext e₂.inv_hom_id⟩⟩⟩

/-- In the bigroupoid of the integer model there is a 2-cell of every integer value between two
1-cells of the same degree, and its inverse has the opposite value. -/
theorem exists_hom₂_val_eq {X Y : intSym.{0}.CalabiYauObject} (F G : X ⟶ Y)
    (h : deg F.1 = deg G.1) (v : ℤ) :
    ∃ η : F ⟶ G, val (show F.1 ≅ G.1 from η).hom = v ∧
      val (show F.1 ≅ G.1 from η).inv = -v :=
  ⟨isoOfInt h v, rfl, rfl⟩

/-- In the bigroupoid of the integer model there is no 2-cell between 1-cells of different
degrees. -/
theorem isEmpty_hom₂ {X Y : intSym.{0}.CalabiYauObject} (F G : X ⟶ Y)
    (h : deg F.1 ≠ deg G.1) : IsEmpty (F ⟶ G) :=
  ⟨fun η => h (GCell₂.eq (show F.1 ≅ G.1 from η).hom)⟩

end Integers

/-! ### 2-vector spaces of rank at most one -/

section RankOne

open RankOneTwoVect

/-- In the bicategory of 2-vector spaces of rank at most one the identity 1-cell of the
2-vector space of rank one has two 2-endomorphisms, the scalars `1` and `0`. -/
theorem exists_hom₂_ne_unitCY :
    ∃ x y : (𝟙 unitCY : unitCY ⟶ unitCY).1 ⟶ (𝟙 unitCY : unitCY ⟶ unitCY).1, x ≠ y :=
  ⟨𝟙 _, ⟨false, fun h => absurd h (by decide)⟩,
    fun h => absurd (congrArg Cell.val h) (by decide +kernel)⟩

/-- In the bigroupoid the identity 1-cell of the Calabi–Yau object of rank one has one
2-endomorphism only: the scalar `0` is a 2-cell of the bicategory and not of the bigroupoid,
whose 2-cells are invertible. -/
theorem hom₂_unitCY_eq (η θ : (𝟙 unitCY : unitCY ⟶ unitCY) ⟶ 𝟙 unitCY) : η = θ := by
  have key : ∀ (f : (⟨true⟩ : Obj) ⟶ ⟨true⟩) (e e' : f ≅ f), e = e' :=
    fun f e e' => Iso.ext (eq_of_isIso e.hom e'.hom)
  exact key _ η θ

end RankOne

end CategoryTheory.Bicategory.CalabiYauBicategorySanity
