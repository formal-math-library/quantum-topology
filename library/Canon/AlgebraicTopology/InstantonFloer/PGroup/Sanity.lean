import Canon.AlgebraicTopology.InstantonFloer.PGroup
import Canon.BarNatan.Projectivization.Sanity
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Tests for the category `p-group` and projective functors

The category `InstantonFloer.PGroup` has the abelian groups as objects and the homomorphisms up to
sign as morphisms. The tests show that the relation `InstantonFloer.signRel` identifies a
homomorphism with its negative and with nothing else, that composition and identities are those of
homomorphisms, that representatives of the values of a projective functor compose up to sign, and
compute classes of endomorphisms of the integers. The category is the projectivization
`BarNatan.Projectivization` of the category of abelian groups.
The endomorphisms of the integers are the natural numbers under multiplication.
-/

namespace InstantonFloer.PGroupSanity

open CategoryTheory

/-- The relation `signRel` is the relation of equality up to sign of the projectivization of a
preadditive category, for the category of abelian groups. -/
theorem signRel_eq_barNatan : signRel = BarNatan.signRel AddCommGrpCat.{0} := by
  funext A B h g
  exact propext ⟨fun hg => hg.elim (fun e => Or.inl e.symm) fun e => Or.inr (by rw [e, neg_neg]),
    fun hg => hg.elim (fun e => Or.inl e.symm) fun e => Or.inr (by rw [e, neg_neg])⟩

/-- The category `p-group` is the projectivization of the category of abelian groups. -/
theorem pGroup_eq_projectivization : PGroup = BarNatan.Projectivization AddCommGrpCat.{0} :=
  congrArg CategoryTheory.Quotient signRel_eq_barNatan

/-- Equality up to sign is an equivalence relation on homomorphisms and is compatible with
composition on both sides, so the quotient identifies nothing more. -/
theorem signRel_congruence : Congruence signRel :=
  signRel_eq_barNatan ▸ BarNatan.Projectivization.signRel_congruence

/-- The quotient functor from abelian groups to `p-group`, the identity on objects, which sends a
homomorphism `h` to the pair `{h, -h}`; it is a projective functor from the category of abelian
groups to groups. -/
def quotientFunctor : AddCommGrpCat.{0} ⥤ PGroup :=
  Quotient.functor signRel

/-- Two homomorphisms give the same morphism of `p-group` exactly when they are equal or
opposite. -/
theorem functor_map_eq_iff {A B : AddCommGrpCat.{0}} (h g : A ⟶ B) :
    (Quotient.functor signRel).map h = (Quotient.functor signRel).map g ↔ g = h ∨ g = -h :=
  @Quotient.functor_map_eq_iff _ _ signRel signRel_congruence _ _ h g

/-- A homomorphism and its negative give the same morphism of `p-group`. -/
theorem functor_map_neg {A B : AddCommGrpCat.{0}} (h : A ⟶ B) :
    (Quotient.functor signRel).map (-h) = (Quotient.functor signRel).map h :=
  (functor_map_eq_iff _ _).2 (Or.inr (neg_neg h).symm)

/-- The morphisms of `p-group` from `A` to `B` are the unordered pairs `{h, -h}`: the
homomorphisms with the class of `h` are `h` and `-h`. -/
theorem setOf_functor_map_eq {A B : AddCommGrpCat.{0}} (h : A ⟶ B) :
    {g | (Quotient.functor signRel).map g = (Quotient.functor signRel).map h} = {h, -h} := by
  ext g
  exact (eq_comm.trans (functor_map_eq_iff h g)).trans Iff.rfl

/-- The objects of `p-group` are the abelian groups. -/
theorem functor_obj_bijective :
    Function.Bijective (Quotient.functor signRel : AddCommGrpCat.{0} ⥤ PGroup).obj :=
  ⟨fun _ _ h => congrArg Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

/-- Every morphism of `p-group` is the class of a homomorphism. -/
theorem functor_map_surjective (A B : AddCommGrpCat.{0}) :
    Function.Surjective fun h : A ⟶ B => (Quotient.functor signRel).map h :=
  fun f => (Quotient.full_functor signRel).map_surjective f

/-- Composition is induced from composition of homomorphisms: the composite of the classes of `h`
and `g` is the class of `h ≫ g`, which is also the class of `-(h ≫ g)`. -/
theorem functor_map_comp_neg {A B C : AddCommGrpCat.{0}} (h : A ⟶ B) (g : B ⟶ C) :
    (Quotient.functor signRel).map h ≫ (Quotient.functor signRel).map g =
      (Quotient.functor signRel).map (-(h ≫ g)) := by
  rw [functor_map_neg, CategoryTheory.Functor.map_comp]

/-- The identity of `A` in `p-group` is the class of the identity, and also that of its
negative. -/
theorem functor_map_neg_id (A : AddCommGrpCat.{0}) :
    (Quotient.functor signRel).map (-𝟙 A) = 𝟙 ((Quotient.functor signRel).obj A) := by
  rw [functor_map_neg, CategoryTheory.Functor.map_id]

/-- The values of a projective functor are determined up to sign only: homomorphisms representing
the values of a projective functor `F` on `f`, on `g` and on `f ≫ g` compose up to sign. -/
theorem comp_eq_or_eq_neg_of_projective {C : Type*} [Category C] (F : C ⥤ PGroup) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : (F.obj X).as ⟶ (F.obj Y).as) (b : (F.obj Y).as ⟶ (F.obj Z).as)
    (c : (F.obj X).as ⟶ (F.obj Z).as) (ha : (Quotient.functor signRel).map a = F.map f)
    (hb : (Quotient.functor signRel).map b = F.map g)
    (hc : (Quotient.functor signRel).map c = F.map (f ≫ g)) : c = a ≫ b ∨ c = -(a ≫ b) := by
  rw [← functor_map_eq_iff, CategoryTheory.Functor.map_comp, ha, hb, hc, F.map_comp]
  rfl

/-- A functor to abelian groups gives a projective functor, whose value on a morphism is the class
of the value of the given functor. -/
theorem comp_quotientFunctor_map {C : Type*} [Category C] (F : C ⥤ AddCommGrpCat.{0}) {X Y : C}
    (f : X ⟶ Y) : (F ⋙ quotientFunctor).map f = (Quotient.functor signRel).map (F.map f) :=
  rfl

/-- Multiplication by `n` on the integers, as an endomorphism of the abelian group `ℤ`. -/
def mulInt (n : ℤ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.mulLeft n)

/-- Multiplications by integers on `ℤ` have the same class in `p-group` exactly when the integers
have the same absolute value. -/
theorem functor_map_mulInt_eq_iff (m n : ℤ) :
    (Quotient.functor signRel).map (mulInt m) = (Quotient.functor signRel).map (mulInt n) ↔
      m.natAbs = n.natAbs := by
  have key : ∀ a b : ℤ, mulInt a = mulInt b ↔ a = b := fun a b =>
    ⟨fun h => by simpa [mulInt] using congrArg (fun φ => φ.hom (1 : ℤ)) h, fun h => h ▸ rfl⟩
  have hneg : ∀ a : ℤ, -mulInt a = mulInt (-a) := fun a => by
    ext
    simp [mulInt]
  rw [functor_map_eq_iff, hneg, key, key, Int.natAbs_eq_natAbs_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])

/-- Multiplication by `2` and by `-2` on `ℤ` are the same morphism of `p-group`. -/
theorem functor_map_mulInt_two :
    (Quotient.functor signRel).map (mulInt 2) = (Quotient.functor signRel).map (mulInt (-2)) :=
  (functor_map_mulInt_eq_iff 2 (-2)).2 rfl

/-- The identity and the doubling map of `ℤ` are different morphisms of `p-group`: only signs are
forgotten. -/
theorem functor_map_mulInt_one_ne :
    (Quotient.functor signRel).map (mulInt 1) ≠ (Quotient.functor signRel).map (mulInt 2) :=
  fun h => absurd ((functor_map_mulInt_eq_iff 1 2).1 h) (by decide)

/-- The identity of `ℤ` is not the zero map in `p-group`. -/
theorem functor_map_id_ne_zero :
    (Quotient.functor signRel).map (𝟙 (AddCommGrpCat.of ℤ)) ≠
      (Quotient.functor signRel).map (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) := fun h => by
  rcases (functor_map_eq_iff _ _).1 h with h0 | h0
  · simpa using congrArg (fun φ => φ.hom (1 : ℤ)) h0
  · simpa using congrArg (fun φ => φ.hom (1 : ℤ)) h0

/-- The endomorphisms of `ℤ` in `p-group` form the multiplicative monoid of natural numbers: an
endomorphism is multiplication by an integer, known up to sign. -/
theorem nonempty_end_int_mulEquiv_nat :
    Nonempty (End (PGroup.of (AddCommGrpCat.of ℤ)) ≃* ℕ) := by
  let φ : ℕ →* End (PGroup.of (AddCommGrpCat.of ℤ)) :=
    { toFun := fun n => (Quotient.functor signRel).map (mulInt n)
      map_one' := by
        rw [show mulInt ((1 : ℕ) : ℤ) = 𝟙 _ by ext; simp [mulInt]]
        exact (Quotient.functor signRel).map_id _
      map_mul' := fun m n => by
        rw [show mulInt ((m * n : ℕ) : ℤ) = mulInt (n : ℤ) ≫ mulInt (m : ℤ) by
          ext; simp [mulInt]]
        exact (Quotient.functor signRel).map_comp _ _ }
  refine ⟨(MulEquiv.ofBijective φ ⟨fun m n h => ?_, fun f => ?_⟩).symm⟩
  · simpa using (functor_map_mulInt_eq_iff m n).1 h
  · obtain ⟨g, rfl⟩ := functor_map_surjective _ _ f
    refine ⟨(g.hom (1 : ℤ)).natAbs, ?_⟩
    have hg : g = mulInt (g.hom (1 : ℤ)) := by
      ext
      simp [mulInt]
    change (Quotient.functor signRel).map (mulInt _) = (Quotient.functor signRel).map g
    conv_rhs => rw [hg]
    exact (functor_map_mulInt_eq_iff _ _).2 (Int.natAbs_natCast _)

end InstantonFloer.PGroupSanity
