import Canon.Homfly.MarkovTrace.Statements.TangleAlgebra
import Canon.Homfly.CoefficientRing.Sanity
import Canon.Homfly.SkeinHecke.Sanity
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Closing
import Canon.Lemmas.ComparisonTheorems.TangleSkein.StandardIso
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Lemmas.Links2.HeckeA.PermutationBraid
import Canon.Lemmas.MixedLemmas.HomflyTangle.TangleAlgebra
import Canon.Lemmas.MixedLemmas.HomflyTangle.UnframedClass

/-!
# Tests for the HOMFLY skein algebras of oriented tangles

* Tangles: products are stacks of tangles.  The classes of tangles satisfy the three relations and
  no others, and beside a strand the relation of the trivial circle follows from the other two.
* Relations: they may be applied between any two tangles, hold for neighbouring strands of a braid
  and make no braid zero.
* Invertible `z`: the values of a trivial circle and of a negative kink; closed tangles are
  multiples of the empty one; for `v = x` framings have no influence, and the algebra is the skein
  of tangles without framings.  For `z = 0`, which the source excludes, `v⁻¹ - v` is zero in the
  algebra.
* Towers: adding strands puts them beside every tangle and keeps the index of every crossing; the
  maps of the tower are injective and proper, and no other maps keep the crossings.
* Hecke algebras: the standard isomorphisms exist, commute with the towers and are the only ones;
  they are those of the algebra of braids with the crossing relation.  The positive permutation
  braids are a basis.  Other isomorphisms of the same algebras are not standard.
* The source's coefficient ring `Λ` is an example and no field.
* Over a field the algebra is the one of endomorphisms in the framed HOMFLY-PT skein category, and
  the standard isomorphisms are those of `Homfly.IsStandardIso`.
-/

noncomputable section

namespace MixedLemmas.Homfly.TangleAlgebraSanity

open CategoryTheory MonoidalCategory TangleB ComparisonTheorems.TangleSkein Braid.BraidGroup
open StandardForms.JimboHecke (IsReducedWord)
open _root_.Homfly (SkeinAlgebra)

universe w

section Tangles

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}

/-- The row of `n` upward points is the sign word with `n` letters `+`. -/
theorem upRow_eq (n : ℕ) : upRow n = FT.of (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (FT.of [false] ⊗ ·) ih

/-- The product of the classes of two tangles is the class of the first put above the second. -/
theorem ofTangle_comp (S T : upRow n ⟶ upRow n) : TangleAlgebra.ofTangle x v z (S ≫ T) =
    TangleAlgebra.ofTangle x v z T * TangleAlgebra.ofTangle x v z S :=
  map_mul (TangleAlgebra.ofTangle x v z) (End.of T) (End.of S)

/-- On two strands the generator is the class of the positive crossing. -/
theorem ofBraid_two : TangleAlgebra.ofBraid x v z (σ (0 : Fin (2 - 1))) =
    TangleAlgebra.ofTangle x v z (n := 2)
      (up ◁ (ρ_ up).hom ≫ (β_ up up).hom ≫ up ◁ (ρ_ up).inv) := by
  refine congrArg (TangleAlgebra.ofTangle x v z) ((BraidRep.rep_σ_zero_hom up 0).trans ?_)
  change (α_ up up (𝟙_ FT)).inv ≫ (β_ up up).hom ▷ 𝟙_ FT ≫ (α_ up up (𝟙_ FT)).hom = _
  monoidal

/-- The functions of oriented `n`-tangles with values in a module that satisfy the three
relations. -/
def skeinFunctions (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R ((upRow n ⟶ upRow n) → M) where
  carrier := {φ |
    (∀ {p q : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n),
      (↑x⁻¹ : R) • φ (f ≫ p ◁ (β_ up up).hom ▷ q ≫ g) -
        (x : R) • φ (f ≫ p ◁ (β_ up up).inv ▷ q ≫ g) = z • φ (f ≫ g)) ∧
    (∀ {p q : FT} (f : upRow n ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow n),
      φ (f ≫ p ◁ FT.twist.hom.app up ▷ q ≫ g) = ((x : R) * (↑v⁻¹ : R)) • φ (f ≫ g)) ∧
    ∀ {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n),
      z • φ (f ≫ p ◁ Homfly.circle ▷ q ≫ g) = ((↑v⁻¹ : R) - v) • φ (f ≫ g)}
  add_mem' := by
    rintro φ ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨fun f g => ?_, fun f g => ?_, fun f g => ?_⟩
    · simp only [Pi.add_apply, smul_add, ← h₁, ← h₁']
      abel
    · simp only [Pi.add_apply, smul_add, h₂, h₂']
    · simp only [Pi.add_apply, smul_add, h₃, h₃']
  zero_mem' := by simp
  smul_mem' r φ := by
    rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun f g => ?_, fun f g => ?_, fun f g => ?_⟩
    · simp only [Pi.smul_apply, smul_comm _ r, ← h₁, smul_sub]
    · simp only [Pi.smul_apply, smul_comm _ r, h₂]
    · simp only [Pi.smul_apply, smul_comm _ r, h₃]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Tangles act on these functions: `T` sends `φ` to the function whose value at `S` is
`φ (S T)`. -/
def shift : End (upRow n) →* Module.End R (skeinFunctions x v z (n := n) M) where
  toFun T :=
    { toFun φ := ⟨fun S => φ.1 (End.asHom T ≫ S), by
        obtain ⟨φ, h₁, h₂, h₃⟩ := φ
        exact ⟨fun f g => by simpa using h₁ (End.asHom T ≫ f) g,
          fun f g => by simpa using h₂ (End.asHom T ≫ f) g,
          fun f g => by simpa using h₃ (End.asHom T ≫ f) g⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun S => congrArg φ.1 (Category.id_comp S))
  map_mul' T T' := LinearMap.ext fun φ => Subtype.ext (funext fun S =>
    congrArg φ.1 (Category.assoc (End.asHom T') (End.asHom T) S))

/-- The classes of tangles satisfy the three relations, and no others: a function of oriented
`n`-tangles is given by a linear map on the skein algebra, and then by exactly one, if and only if
it satisfies these relations. -/
theorem existsUnique_linearMap_iff (φ : (upRow n ⟶ upRow n) → M) :
    (∃! L : TangleAlgebra R x v z n →ₗ[R] M, ∀ T, L (TangleAlgebra.ofTangle x v z T) = φ T) ↔
      φ ∈ skeinFunctions x v z M := by
  constructor
  · rintro ⟨L, hL, -⟩
    obtain rfl : (fun T => L (TangleAlgebra.ofTangle x v z T)) = φ := funext hL
    exact ⟨fun f g => by
        simpa only [map_sub, map_smul] using congrArg L (TangleAlgebra.ofTangle_crossing x v z f g),
      fun f g => by simpa only [map_smul] using congrArg L (TangleAlgebra.ofTangle_kink x v z f g),
      fun f g => by
        simpa only [map_smul] using congrArg L (TangleAlgebra.ofTangle_circle x v z f g)⟩
  · intro hφ
    let Φ := TangleAlgebra.lift (x := x) (v := v) (z := z)
      (A := Module.End R (skeinFunctions x v z (n := n) M)) (shift x v z)
      (fun f g => LinearMap.ext fun ψ => Subtype.ext (funext fun S => by
        simpa [shift] using ψ.2.1 f (g ≫ S)))
      (fun f g => LinearMap.ext fun ψ => Subtype.ext (funext fun S => by
        simpa [shift] using ψ.2.2.1 f (g ≫ S)))
      (fun f g => LinearMap.ext fun ψ => Subtype.ext (funext fun S => by
        simpa [shift] using ψ.2.2.2 f (g ≫ S)))
    let L : TangleAlgebra R x v z n →ₗ[R] M := LinearMap.proj (𝟙 (upRow n)) ∘ₗ
      Submodule.subtype _ ∘ₗ LinearMap.applyₗ (R := R) ⟨φ, hφ⟩ ∘ₗ Φ.toLinearMap
    have hL T : L (TangleAlgebra.ofTangle x v z T) = φ T := by
      refine (congrArg (fun F : Module.End R (skeinFunctions x v z (n := n) M) =>
        (F ⟨φ, hφ⟩).1 (𝟙 _)) (TangleAlgebra.lift_ofTangle _ _ _ _ T)).trans ?_
      exact congrArg φ (Category.comp_id T)
    refine ⟨L, hL, fun L' hL' => LinearMap.ext_on TangleAlgebra.span_range_ofTangle ?_⟩
    rintro _ ⟨T, rfl⟩
    rw [hL', hL]

/-- Beside at least one strand the relation of the trivial circle follows from the other two. -/
theorem mem_skeinFunctions_succ_iff (φ : (upRow (n + 1) ⟶ upRow (n + 1)) → M) :
    φ ∈ skeinFunctions x v z M ↔
      (∀ {p q : FT} (f : upRow (n + 1) ⟶ p ⊗ (up ⊗ up) ⊗ q)
        (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow (n + 1)),
        (↑x⁻¹ : R) • φ (f ≫ p ◁ (β_ up up).hom ▷ q ≫ g) -
          (x : R) • φ (f ≫ p ◁ (β_ up up).inv ▷ q ≫ g) = z • φ (f ≫ g)) ∧
      ∀ {p q : FT} (f : upRow (n + 1) ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow (n + 1)),
        φ (f ≫ p ◁ FT.twist.hom.app up ▷ q ≫ g) = ((x : R) * (↑v⁻¹ : R)) • φ (f ≫ g) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, circle_of_crossing_of_kink x v z φ h.1 h.2⟩⟩

end Tangles

section Relation

variable {R : Type w} [CommRing R] {x v : Rˣ} {z : R} {n : ℕ}

/-- The relations may be applied between any two tangles. -/
theorem skeinRelation_mul {a b : MonoidAlgebra R (End (upRow n))} (h : SkeinRelation x v z n a b)
    (S T : End (upRow n)) :
    SkeinRelation x v z n (MonoidAlgebra.of R _ S * a * MonoidAlgebra.of R _ T)
      (MonoidAlgebra.of R _ S * b * MonoidAlgebra.of R _ T) := by
  have e {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (c : X ⟶ Y) (g : p ⊗ Y ⊗ q ⟶ upRow n) :
      MonoidAlgebra.of R _ S * placed f c g * MonoidAlgebra.of R _ T =
        placed (End.asHom T ≫ f) c (g ≫ End.asHom S) := by
    rw [placed, ← map_mul, ← map_mul]
    refine congrArg (MonoidAlgebra.of R (End (upRow n))) ?_
    change End.asHom T ≫ (f ≫ p ◁ c ▷ q ≫ g) ≫ End.asHom S = _
    simp only [Category.assoc]
  rcases h with ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ <;>
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e]
  · exact .crossing _ _
  · exact .kink _ _
  · exact .circle _ _

variable (x v z) in
/-- The braids with one positive, one negative and no crossing of two neighbouring strands are
related. -/
theorem skeinRelation_σ (i : Fin n) :
    SkeinRelation x v z (n + 1)
      ((↑x⁻¹ : R) • MonoidAlgebra.of R (End (upRow (n + 1))) (BraidRep.rep up (n + 1) (σ i)).hom -
        (x : R) • MonoidAlgebra.of R (End (upRow (n + 1))) (BraidRep.rep up (n + 1) (σ i)⁻¹).hom)
      (z • 1) := by
  obtain ⟨p, q, e, h, h'⟩ := exists_gen_eq up n i
  have h₁ := SkeinRelation.crossing (x := x) (v := v) (z := z) e.hom e.inv
  rw [placed, placed, placed, ← h, ← h', id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, e.hom_inv_id] at h₁
  rw [map_inv, BraidRep.rep_σ]
  exact h₁

/-- For invertible `z` no braid is related to zero. -/
theorem not_skeinRelation_zero [Nontrivial R] (hz : IsUnit z) (b : Braid.BraidGroup n) :
    ¬ SkeinRelation x v z n (MonoidAlgebra.of R _ (BraidRep.rep up n b).hom) 0 := by
  intro h
  have h₀ : TangleAlgebra.ofBraid x v z b = 0 := (RingQuot.mkAlgHom_rel R h).trans (map_zero _)
  have h₁ : heckeEquiv x v hz n (Published2.HeckeA.standardBasis z 1 n 1) = 0 := by
    rw [Published2.HeckeA.standardBasis_one, map_one, ← map_one (TangleAlgebra.ofBraid x v z),
      ← mul_inv_cancel b, map_mul, h₀, zero_mul]
  exact (Published2.HeckeA.standardBasis z 1 n).ne_zero 1
    ((map_eq_zero_iff _ (heckeEquiv x v hz n).injective).1 h₁)

/-- A linear combination of tangles vanishes in the skein algebra if and only if it is a linear
combination of differences of related ones. -/
theorem lift_ofTangle_eq_zero_iff (a : MonoidAlgebra R (End (upRow n))) :
    MonoidAlgebra.lift R _ _ (TangleAlgebra.ofTangle x v z) a = 0 ↔
      a ∈ Submodule.span R {d | ∃ b c, SkeinRelation x v z n b c ∧ d = b - c} := by
  let N := Submodule.span R {d | ∃ b c, SkeinRelation x v z n b c ∧ d = b - c}
  have h {b c : MonoidAlgebra R (End (upRow n))} (hb : SkeinRelation x v z n b c) :
      N.mkQ b = N.mkQ c := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨b, c, hb, rfl⟩
  constructor
  · intro ha
    obtain ⟨L, hL, -⟩ := (existsUnique_linearMap_iff x v z
      (fun T => N.mkQ (MonoidAlgebra.of R _ T))).2
      ⟨fun f g => by simpa only [placed, map_sub, map_smul, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] using h (.crossing f g),
      fun f g => by simpa only [placed, map_sub, map_smul, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] using h (.kink f g),
      fun f g => by simpa only [placed, map_sub, map_smul, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] using h (.circle f g)⟩
    have e (b : MonoidAlgebra R (End (upRow n))) :
        L (MonoidAlgebra.lift R _ _ (TangleAlgebra.ofTangle x v z) b) = N.mkQ b := by
      induction b using MonoidAlgebra.induction_on with
      | of T => rw [MonoidAlgebra.lift_of, hL]
      | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
      | smul r b hb => rw [map_smul, map_smul, map_smul, hb]
    exact (Submodule.Quotient.mk_eq_zero N).1 ((e a).symm.trans (by rw [ha, map_zero]))
  · refine fun ha => (Submodule.span_le (p := LinearMap.ker
      (MonoidAlgebra.lift R _ _ (TangleAlgebra.ofTangle x v z)).toLinearMap)).2 ?_ ha
    rintro _ ⟨b, c, hb, rfl⟩
    have e : MonoidAlgebra.lift R _ _ (TangleAlgebra.ofTangle x v z) =
        RingQuot.mkAlgHom R (SkeinRelation x v z n) := (MonoidAlgebra.lift R _ _).apply_symm_apply _
    exact (map_sub _ b c).trans (sub_eq_zero.2 (e ▸ RingQuot.mkAlgHom_rel R hb))

end Relation

section Invertible

variable {R : Type w} [CommRing R] (x v : Rˣ) {z : R} {n : ℕ}

/-- For an invertible `z` a trivial circle anywhere has the value `(v⁻¹ - v) / z`. -/
theorem ofTangle_circle_of_unit (x v z : Rˣ) {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q)
    (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n) :
    TangleAlgebra.ofTangle x v (z : R) (f ≫ p ◁ Homfly.circle ▷ q ≫ g) =
      (((↑v⁻¹ : R) - v) * ↑z⁻¹) • TangleAlgebra.ofTangle x v (z : R) (f ≫ g) := by
  have h := congrArg ((↑z⁻¹ : R) • ·) (TangleAlgebra.ofTangle_circle x v (z : R) f g)
  simp only [smul_smul, Units.inv_mul, one_smul] at h
  rw [h, mul_comm]

/-- A negative kink has the value `x⁻¹ v`. -/
theorem ofTangle_kink_inv (z : R) {p q : FT} (f : upRow n ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow n) :
    TangleAlgebra.ofTangle x v z (f ≫ p ◁ FT.twist.inv.app up ▷ q ≫ g) =
      ((↑x⁻¹ : R) * v) • TangleAlgebra.ofTangle x v z (f ≫ g) := by
  have h := TangleAlgebra.ofTangle_kink x v z f (p ◁ FT.twist.inv.app up ▷ q ≫ g)
  have e : p ◁ FT.twist.hom.app up ▷ q ≫ p ◁ FT.twist.inv.app up ▷ q ≫ g = g := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id_app]
    simp
  rw [e] at h
  rw [h, smul_smul, mul_comm (↑x⁻¹ : R), mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv,
    one_smul]

/-- For an invertible `z` every closed tangle is a multiple of the empty tangle, by one scalar. -/
theorem existsUnique_smul_one (hz : IsUnit z) (a : TangleAlgebra R x v z 0) :
    ∃! r : R, a = r • 1 := by
  let e := heckeEquiv x v hz 0
  let B := Published2.HeckeA.standardBasis z 1 0
  have h₁ : e (B 1) = 1 := by rw [Published2.HeckeA.standardBasis_one, map_one]
  refine ⟨B.repr (e.symm a) 1, ?_, fun r hr => ?_⟩
  · change a = B.repr (e.symm a) 1 • (1 : TangleAlgebra R x v z 0)
    rw [← h₁, ← map_smul, ← e.symm_apply_eq]
    refine (B.sum_repr _).symm.trans (Fintype.sum_unique _)
  · rw [hr, ← h₁, ← map_smul, e.symm_apply_apply, map_smul, B.repr_self]
    simp

/-- For `v = x` framings have no influence: framed tangles with isotopic underlying tangles have the
same class. -/
theorem ofTangle_eq_of_sameTangle (hz : IsUnit z) {S T : upRow n ⟶ upRow n}
    (h : MixedLemmas.SameTangle S T) :
    TangleAlgebra.ofTangle x x z S = TangleAlgebra.ofTangle x x z T := by
  obtain ⟨d, hd⟩ := hz.dvd (a := (↑x⁻¹ : R) - x)
  obtain ⟨L, hL⟩ := exists_linearMap_class hz hd.symm n
  obtain ⟨a, c, S', T', hS, hT, h⟩ := h
  have hF : MixedLemmas.IsCurlBlind (classFunctor x x z d) :=
    MixedLemmas.isCurlBlind_of_map_twist _ ((map_kink x x z d).trans (by
      rw [Units.mul_inv, one_smul]; rfl))
  rw [← hL, ← hL, hF.map_eq hS hT h]

/-- For `v = x` and invertible `z` the algebra is the skein of tangles without framings: a function
of framed tangles satisfies the three relations if and only if framings have no influence on it and
it satisfies the relations of the crossing and of the trivial circle. -/
theorem mem_skeinFunctions_iff_of_unframed {M : Type*} [AddCommGroup M] [Module R M]
    (hz : IsUnit z) (φ : (upRow n ⟶ upRow n) → M) : φ ∈ skeinFunctions x x z M ↔
      (∀ S T : upRow n ⟶ upRow n, MixedLemmas.SameTangle S T → φ S = φ T) ∧
      (∀ {p q : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n),
        (↑x⁻¹ : R) • φ (f ≫ p ◁ (β_ up up).hom ▷ q ≫ g) -
          (x : R) • φ (f ≫ p ◁ (β_ up up).inv ▷ q ≫ g) = z • φ (f ≫ g)) ∧
      ∀ {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n),
        z • φ (f ≫ p ◁ Homfly.circle ▷ q ≫ g) = ((↑x⁻¹ : R) - x) • φ (f ≫ g) := by
  refine ⟨fun h => ⟨fun S T hST => ?_, h.1, h.2.2⟩, fun h => ⟨h.2.1, fun {p q} f g => ?_, h.2.2⟩⟩
  · obtain ⟨L, hL, -⟩ := (existsUnique_linearMap_iff x x z φ).2 h
    rw [← hL, ← hL, ofTangle_eq_of_sameTangle x hz hST]
  · rw [Units.mul_inv, one_smul]
    refine h.1 _ _ ((MixedLemmas.SameTangle.refl f).comp ?_)
    have e : MixedLemmas.SameTangle (p ◁ FT.twist.hom.app up ▷ q ≫ g) (p ◁ 𝟙 up ▷ q ≫ g) :=
      ((MixedLemmas.sameTangle_twist false).whisker p q).comp (MixedLemmas.SameTangle.refl g)
    have e' : p ◁ 𝟙 up ▷ q ≫ g = g := by
      rw [id_whiskerRight]
      exact (congrArg (· ≫ g) (MonoidalCategory.whiskerLeft_id p (up ⊗ q))).trans
        (Category.id_comp g)
    rwa [e'] at e

/-- For `z = 0`, which the source excludes, the algebra is killed by `v⁻¹ - v`. -/
theorem smul_eq_zero_of_z_eq_zero (a : TangleAlgebra R x v 0 n) : ((↑v⁻¹ : R) - v) • a = 0 := by
  have h : (LinearMap.lsmul R (TangleAlgebra R x v 0 n)) ((↑v⁻¹ : R) - v) = 0 := by
    refine LinearMap.ext_on TangleAlgebra.span_range_ofTangle ?_
    rintro _ ⟨T, rfl⟩
    have h := TangleAlgebra.ofTangle_circle_left x v (0 : R) (ρ_ (upRow n)).inv
      ((ρ_ (upRow n)).hom ≫ T)
    rw [zero_smul, Iso.inv_hom_id_assoc] at h
    exact h.symm
  exact LinearMap.congr_fun h a

end Invertible

section Tower

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R) {m n : ℕ}

/-- One more strand is put beside every tangle, on its right. -/
theorem incl_ofTangle (T : upRow n ⟶ upRow n) :
    TangleAlgebra.incl x v z n.le_succ (TangleAlgebra.ofTangle x v z T) =
      TangleAlgebra.ofTangle x v z ((Semisimple.tensorPowSuccIso up n).hom ≫ T ▷ up ≫
        (Semisimple.tensorPowSuccIso up n).inv) := by
  rw [TangleAlgebra.incl_succ x v z (le_refl n), TangleAlgebra.incl_self]
  exact addStrand_ofTangle x v z T

/-- The tower maps keep the index of every crossing. -/
theorem incl_generator (h : m ≤ n) (i : Fin (m - 1)) (j : Fin (n - 1)) (hij : j.val = i.val) :
    TangleAlgebra.incl x v z h (TangleAlgebra.ofBraid x v z (σ i)) =
      TangleAlgebra.ofBraid x v z (σ j) :=
  (incl_ofBraid_σ x v z h i).trans
    (congrArg (fun l => TangleAlgebra.ofBraid x v z (σ l)) (Fin.ext hij.symm))

/-- Tower maps compose. -/
theorem incl_trans {l : ℕ} (h : l ≤ m) (h' : m ≤ n) (a : TangleAlgebra R x v z l) :
    TangleAlgebra.incl x v z h' (TangleAlgebra.incl x v z h a) =
      TangleAlgebra.incl x v z (h.trans h') a :=
  DirectedSystem.map_map (f := fun _ _ h => ⇑(TangleAlgebra.incl x v z h)) h h' a

variable {z} (hz : IsUnit z)

include hz

/-- For invertible `z` algebra maps are equal when they agree on the crossings of neighbouring
strands. -/
theorem algHom_ext_σ {A : Type*} [Ring A] [Algebra R A] {f g : TangleAlgebra R x v z n →ₐ[R] A}
    (h : ∀ i : Fin (n - 1), f (TangleAlgebra.ofBraid x v z (σ i)) =
      g (TangleAlgebra.ofBraid x v z (σ i))) : f = g := by
  have h' : f.comp (heckeEquiv x v hz n).toAlgHom = g.comp (heckeEquiv x v hz n).toAlgHom :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      change f (heckeEquiv x v hz n _) = g (heckeEquiv x v hz n _)
      rw [heckeEquiv_T, map_smul, map_smul, h]
  refine AlgHom.ext fun a => ?_
  obtain ⟨a, rfl⟩ := (heckeEquiv x v hz n).surjective a
  exact DFunLike.congr_fun h' a

/-- For invertible `z` the tower map is the only algebra map that keeps the index of every
crossing. -/
theorem incl_unique (h : m ≤ n) (f : TangleAlgebra R x v z m →ₐ[R] TangleAlgebra R x v z n)
    (hf : ∀ (i : Fin (m - 1)) (j : Fin (n - 1)), j.val = i.val →
      f (TangleAlgebra.ofBraid x v z (σ i)) = TangleAlgebra.ofBraid x v z (σ j)) :
    f = TangleAlgebra.incl x v z h :=
  algHom_ext_σ x v hz fun i =>
    (hf i ⟨i.val, by omega⟩ rfl).trans (incl_generator x v z h i ⟨i.val, by omega⟩ rfl).symm

/-- The isomorphisms with the Hecke algebras commute with the towers. -/
theorem heckeEquiv_incl (h : m ≤ n) (a : HeckeAlgebraB R z 1 m) :
    heckeEquiv x v hz n (HeckeAlgebraB.incl z 1 h a) =
      TangleAlgebra.incl x v z h (heckeEquiv x v hz m a) := by
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext z 1
    (f := (heckeEquiv x v hz n).toAlgHom.comp (HeckeAlgebraB.incl z 1 h))
    (g := (TangleAlgebra.incl x v z h).comp (heckeEquiv x v hz m).toAlgHom) fun i => ?_) a
  change heckeEquiv x v hz n (HeckeAlgebraB.incl z 1 h _) =
    TangleAlgebra.incl x v z h (heckeEquiv x v hz m _)
  rw [HeckeAlgebraB.incl_T, heckeEquiv_T, heckeEquiv_T, map_smul, incl_ofBraid_σ]

/-- For invertible `z` the tower maps are injective: every skein algebra of the tower is included in
the next one. -/
theorem incl_injective (h : m ≤ n) : Function.Injective (TangleAlgebra.incl x v z h) := by
  refine Function.Injective.of_comp_right (f := TangleAlgebra.incl x v z h) ?_
    (heckeEquiv x v hz m).surjective
  have e : ⇑(TangleAlgebra.incl x v z h) ∘ heckeEquiv x v hz m =
      heckeEquiv x v hz n ∘ HeckeAlgebraB.incl z 1 h :=
    funext fun a => (heckeEquiv_incl x v hz h a).symm
  exact e ▸ (heckeEquiv x v hz n).injective.comp (HeckeAlgebraB.incl_injective z 1 h)

/-- The crossing of the last two of `n + 2` strands does not come from `n + 1` strands, so the
inclusions are proper. -/
theorem incl_ne_last_generator [Nontrivial R] (n : ℕ) (a : TangleAlgebra R x v z (n + 1)) :
    TangleAlgebra.incl x v z (Nat.le_succ (n + 1)) a ≠
      TangleAlgebra.ofBraid x v z (σ (n := n + 2) (Fin.last n)) := by
  intro h
  obtain ⟨a, rfl⟩ := (heckeEquiv x v hz (n + 1)).surjective a
  refine HeckeAlgebraB.T_last_notMem_range_incl z 1 n ⟨(↑x⁻¹ : R) • a, ?_⟩
  refine (heckeEquiv x v hz (n + 2)).injective ?_
  rw [heckeEquiv_T]
  refine (congrArg (heckeEquiv x v hz (n + 2)) (map_smul _ _ a)).trans ((map_smul _ _ _).trans ?_)
  exact congrArg (_ • ·) ((heckeEquiv_incl x v hz _ a).trans h)

end Tower

section Hecke

variable {R : Type w} [CommRing R] (x v s : Rˣ) {z : R} {n : ℕ}

/-- For every unit `s` with `s - s⁻¹` invertible there is a standard isomorphism on every number of
strands, and these isomorphisms commute with the tower maps. -/
theorem exists_isStandardIso (hs : IsUnit ((s : R) - ↑s⁻¹)) :
    ∃ φ : ∀ n, TangleAlgebra R x v ((s : R) - ↑s⁻¹) n ≃ₐ[R]
        HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n,
      (∀ n, IsStandardIso (s : R) (φ n)) ∧
      ∀ (m n : ℕ) (h : m ≤ n) (a : TangleAlgebra R x v ((s : R) - ↑s⁻¹) m),
        φ n (TangleAlgebra.incl x v _ h a) = HeckeAlgebraB.incl _ _ h (φ m a) := by
  refine ⟨standardIso x v s hs, isStandardIso_standardIso x v s hs, fun m n h => ?_⟩
  refine DFunLike.congr_fun (algHom_ext_σ x v hs
    (f := (standardIso x v s hs n).toAlgHom.comp (TangleAlgebra.incl x v _ h))
    (g := (HeckeAlgebraB.incl _ _ h).comp (standardIso x v s hs m).toAlgHom) fun i => ?_)
  change standardIso x v s hs n (TangleAlgebra.incl x v _ h _) =
    HeckeAlgebraB.incl _ _ h (standardIso x v s hs m _)
  rw [incl_ofBraid_σ, standardIso_ofBraid, standardIso_ofBraid, map_smul, HeckeAlgebraB.incl_T]

variable {x v} {q r : R}

/-- Two standard isomorphisms for the same element are equal. -/
theorem isStandardIso_unique {φ ψ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n}
    (hφ : IsStandardIso r φ) (hψ : IsStandardIso r ψ) : φ = ψ := by
  obtain ⟨s, rfl, -, -, hφ⟩ := hφ
  obtain ⟨s', hs, -, -, hψ⟩ := hψ
  obtain rfl : s' = s := Units.ext hs
  have h : (φ.symm.trans ψ).toAlgHom = AlgHom.id R _ := HeckeAlgebraB.algHom_ext _ _ fun i => by
    have hi : φ (((↑x⁻¹ : R) * s') • TangleAlgebra.ofBraid x v z (σ i)) =
        HeckeAlgebraB.T (q - 1) q i := by
      rw [map_smul, hφ, smul_smul, mul_mul_mul_comm, Units.inv_mul, Units.mul_inv, one_mul,
        one_smul]
    change ψ (φ.symm _) = _
    rw [← hi, AlgEquiv.symm_apply_apply, map_smul, hψ, hi, smul_smul, mul_mul_mul_comm,
      Units.inv_mul, Units.mul_inv, one_mul, one_smul]
    rfl
  refine AlgEquiv.ext fun a => ?_
  have ha := DFunLike.congr_fun h (φ a)
  exact ((congrArg ψ (φ.symm_apply_apply a)).symm.trans ha).symm

/-- An element that is not invertible has no standard isomorphisms. -/
theorem not_isStandardIso_of_not_isUnit (hr : ¬ IsUnit r)
    (φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n) : ¬ IsStandardIso r φ :=
  fun ⟨u, hu, _⟩ => hr (hu ▸ u.isUnit)

/-- A standard isomorphism sends `q - x⁻¹ s σ_i` to `q - g_i`, so where `1 + q` is invertible the
idempotent `(q - g_i) / (1 + q)` of the Hecke algebra comes from `(q - x⁻¹ s σ_i) / (1 + q)`. -/
theorem apply_sub_generator {φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n}
    (hφ : IsStandardIso (s : R) φ) (i : Fin (n - 1)) :
    φ (q • (1 : TangleAlgebra R x v z n) - ((↑x⁻¹ : R) * s) • TangleAlgebra.ofBraid x v z (σ i)) =
      q • 1 - HeckeAlgebraB.T (q - 1) q i := by
  obtain ⟨s', hs, -, -, hφ⟩ := hφ
  obtain rfl : s' = s := Units.ext hs
  rw [map_sub, map_smul, map_one, map_smul, hφ, smul_smul, mul_mul_mul_comm, Units.inv_mul,
    Units.mul_inv, one_mul, one_smul]

variable (x v)

/-- The positive permutation braids are a basis of the skein algebra: the vector at a permutation is
the class of the braid that any of its reduced words spells.  The standard isomorphism sends them to
the positive permutation braids of the Hecke algebra. -/
theorem exists_basis_permutationBraid (hs : IsUnit ((s : R) - ↑s⁻¹)) (n : ℕ) :
    ∃ B : Module.Basis (Equiv.Perm (Fin n)) R (TangleAlgebra R x v ((s : R) - ↑s⁻¹) n),
      (∀ (π : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))), IsReducedWord π w →
        B π = TangleAlgebra.ofBraid x v _ (w.map σ).prod) ∧
      ∀ φ : TangleAlgebra R x v ((s : R) - ↑s⁻¹) n ≃ₐ[R]
        HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n, IsStandardIso (s : R) φ →
          ∀ π, φ (B π) = Published2.HeckeA.permutationBraidBasis s x n π⁻¹ := by
  let φ₀ := standardIso x v s hs n
  let B := ((Published2.HeckeA.permutationBraidBasis s x n).reindex (Equiv.inv _)).map
    φ₀.symm.toLinearEquiv
  have hB (π : Equiv.Perm (Fin n)) :
      φ₀ (B π) = Published2.HeckeA.permutationBraidBasis s x n π⁻¹ := by
    simp [B]
  refine ⟨B, fun π w hw => φ₀.injective ((hB π).trans ?_), fun φ hφ π => ?_⟩
  · rw [Published2.HeckeA.permutationBraidBasis_apply_word s x hw, map_list_prod, map_list_prod]
    refine (map_list_prod (Units.coeHom _) _).trans ?_
    rw [List.map_map, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ =>
      (standardIso_ofBraid x v s hs n i).symm)
  · rw [isStandardIso_unique hφ (isStandardIso_standardIso x v s hs n)]
    exact hB π

/-- Over a nontrivial ring the rank on `n` strands is `n !`. -/
theorem finrank_eq_factorial [Nontrivial R] (hz : IsUnit z) (n : ℕ) :
    Module.finrank R (TangleAlgebra R x v z n) = n.factorial :=
  (heckeEquiv x v hz n).toLinearEquiv.finrank_eq.symm.trans
    (HeckeAlgebraB.finrank_eq_factorial R z 1 n)

/-- On three strands the two crossings of neighbours do not commute. -/
theorem not_comm [Nontrivial R] (hz : IsUnit z) :
    TangleAlgebra.ofBraid x v z (σ (0 : Fin (3 - 1))) *
        TangleAlgebra.ofBraid x v z (σ (1 : Fin (3 - 1))) ≠
      TangleAlgebra.ofBraid x v z (σ (1 : Fin (3 - 1))) *
        TangleAlgebra.ofBraid x v z (σ (0 : Fin (3 - 1))) := by
  have h (i j : Fin (3 - 1)) : heckeEquiv x v hz 3 (HeckeAlgebraB.T z 1 i * HeckeAlgebraB.T z 1 j) =
      ((↑x⁻¹ : R) * ↑x⁻¹) • (TangleAlgebra.ofBraid x v z (σ i) *
        TangleAlgebra.ofBraid x v z (σ j)) := by
    rw [map_mul, heckeEquiv_T, heckeEquiv_T, smul_mul_smul_comm]
  have hw (i j : Fin 2) (hij : Garside.Perm.IsReduced [i, j]) :
      Published2.HeckeA.standardBasis z 1 3 (Garside.Perm.wordPerm [i, j]) =
        HeckeAlgebraB.T z 1 i * HeckeAlgebraB.T z 1 j :=
    (Published2.HeckeA.standardBasis_apply z 1
      (Published2.HeckeA.isReducedWord_wordPerm hij)).trans (by simp)
  intro e
  have e' := (heckeEquiv x v hz 3).injective ((h 0 1).trans ((congrArg _ e).trans (h 1 0).symm))
  rw [← hw 0 1 (by unfold Garside.Perm.IsReduced; decide),
    ← hw 1 0 (by unfold Garside.Perm.IsReduced; decide)] at e'
  exact absurd ((Published2.HeckeA.standardBasis z 1 3).injective e') (by decide)

/-- The theorem of Morton and Traczyk: the skein algebra of tangles is the algebra of braids with
the crossing relation. -/
theorem exists_algEquiv_skeinAlgebra (hz : IsUnit z) (n : ℕ) :
    ∃ e : Homfly.SkeinAlgebra R (↑x⁻¹ : R) z n ≃ₐ[R] TangleAlgebra R x v z n,
      ∀ b : Braid.BraidGroup n,
        e (Homfly.SkeinAlgebra.ofBraid (↑x⁻¹ : R) z b) = TangleAlgebra.ofBraid x v z b :=
  ⟨tangleAlgebraEquiv x⁻¹ v hz n, tangleAlgebraEquiv_ofBraid x⁻¹ v hz⟩

/-- An isomorphism between the right algebras need not be standard: over the rationals, on two
strands and with `s = 2`, the standard isomorphism may be followed by the automorphism of the Hecke
algebra that exchanges the two roots of the quadratic relation. -/
theorem exists_not_isStandardIso :
    ∃ φ : TangleAlgebra ℚ 1 1 ((2 : ℚ) - 2⁻¹) 2 ≃ₐ[ℚ] HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2,
      ¬ IsStandardIso 2 φ := by
  obtain ⟨φ, hφ⟩ := _root_.Homfly.SkeinHeckeSanity.exists_not_isStandardIso
  obtain ⟨e, he⟩ : ∃ e : Homfly.SkeinAlgebra ℚ 1 ((2 : ℚ) - 2⁻¹) 2 ≃ₐ[ℚ] TangleAlgebra ℚ 1 1 _ 2,
      ∀ b, e (Homfly.SkeinAlgebra.ofBraid 1 _ b) = TangleAlgebra.ofBraid 1 1 _ b :=
    exists_algEquiv_skeinAlgebra 1 1 (isUnit_iff_ne_zero.2 (by norm_num)) 2
  refine ⟨e.symm.trans φ, fun ⟨s, hs, _, _, h⟩ => hφ ⟨rfl, rfl, fun i => ?_⟩⟩
  have hi := h i
  rw [AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply, Units.val_inv_eq_inv_val, hs] at hi
  simpa using hi

end Hecke

section CoefficientRing

variable {R : Type w} [CommRing R] {x v s : Rˣ}

/-- The source's coefficient ring `Λ` is not a field. -/
theorem coefficientRing_not_isField (h : Homfly.IsCoefficientRing x v s) : ¬ IsField R := fun hR =>
  letI := hR.toField
  Homfly.CoefficientRingSanity.not_isCoefficientRing_field x v s h

/-- In the source's coefficient ring `Λ` the element `z = s - s⁻¹` is invertible. -/
theorem coefficientRing_isUnit (h : Homfly.IsCoefficientRing x v s) :
    IsUnit ((s : R) - ↑s⁻¹) := by
  simpa using Homfly.CoefficientRingSanity.isUnit_pow_sub h one_pos

/-- Over the source's coefficient ring `Λ` there is exactly one standard isomorphism for `s` on
every number of strands. -/
theorem existsUnique_isStandardIso_coefficientRing (h : Homfly.IsCoefficientRing x v s) (n : ℕ) :
    ∃! φ : TangleAlgebra R x v ((s : R) - ↑s⁻¹) n ≃ₐ[R]
      HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n, IsStandardIso (s : R) φ := by
  obtain ⟨φ, hφ, -⟩ := exists_isStandardIso x v s (coefficientRing_isUnit h)
  exact ⟨φ n, hφ n, fun ψ hψ => isStandardIso_unique hψ (hφ n)⟩

end CoefficientRing

section Field

variable {K : Type w} [Field K] (x v : Kˣ) {z q s : K} {m n : ℕ}

/-- Over a field the skein algebra of oriented tangles is the algebra of endomorphisms of a row of
upward points in the framed HOMFLY-PT skein category: an isomorphism keeps the classes of tangles
and of braids. -/
theorem exists_algEquiv_skeinCategory (hz : z ≠ 0) (n : ℕ) :
    ∃ e : TangleAlgebra K x v z n ≃ₐ[K] End (BraidRep.tensorPow (upPoint x v z) n),
      (∀ T : End (upRow n), e (TangleAlgebra.ofTangle x v z T) =
        tangleValue (Homfly.SkeinCategory.tangleFunctor x v z (((↑v⁻¹ : K) - v) / z)) n T) ∧
      ∀ b : Braid.BraidGroup n, e (TangleAlgebra.ofBraid x v z b) =
        End.of (BraidRep.rep (upPoint x v z) n b).hom :=
  ⟨fieldEquiv x v hz n, fieldEquiv_ofTangle x v hz n, fieldEquiv_ofBraid x v hz n⟩

variable {x v}

/-- Over a field the standard isomorphisms are those of the algebra of braids with the crossing
relation: an isomorphism of the two skein algebras that keeps the crossings exchanges them. -/
theorem isStandardIso_iff (hs : s ≠ 0)
    (e : Homfly.SkeinAlgebra K (↑x⁻¹ : K) z n ≃ₐ[K] TangleAlgebra K x v z n)
    (he : ∀ i : Fin (n - 1), e (Homfly.SkeinAlgebra.ofBraid (↑x⁻¹ : K) z (σ i)) =
      TangleAlgebra.ofBraid x v z (σ i))
    (φ : TangleAlgebra K x v z n ≃ₐ[K] HeckeAlgebraB K (q - 1) q n) :
    IsStandardIso s φ ↔ _root_.Homfly.IsStandardIso (↑x⁻¹ : K) s (e.trans φ) := by
  constructor
  · rintro ⟨u, rfl, hz, hq, h⟩
    refine ⟨by rw [hz, Units.val_inv_eq_inv_val], hq, fun i => ?_⟩
    rw [AlgEquiv.trans_apply, he, h, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv]
  · rintro ⟨hz, hq, h⟩
    refine ⟨Units.mk0 s hs, rfl, by rw [hz, Units.val_inv_eq_inv_val]; rfl, hq, fun i => ?_⟩
    rw [← he, ← AlgEquiv.trans_apply, h, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      inv_inv, Units.val_mk0]

/-- Over a field such isomorphisms commute with the tower maps of the two skein algebras. -/
theorem apply_skeinAlgebra_incl (h : m ≤ n)
    {e : Homfly.SkeinAlgebra K (↑x⁻¹ : K) z m ≃ₐ[K] TangleAlgebra K x v z m}
    {e' : Homfly.SkeinAlgebra K (↑x⁻¹ : K) z n ≃ₐ[K] TangleAlgebra K x v z n}
    (he : ∀ i : Fin (m - 1), e (Homfly.SkeinAlgebra.ofBraid (↑x⁻¹ : K) z (σ i)) =
      TangleAlgebra.ofBraid x v z (σ i))
    (he' : ∀ i : Fin (n - 1), e' (Homfly.SkeinAlgebra.ofBraid (↑x⁻¹ : K) z (σ i)) =
      TangleAlgebra.ofBraid x v z (σ i)) (a : Homfly.SkeinAlgebra K (↑x⁻¹ : K) z m) :
    e' (Homfly.SkeinAlgebra.incl (↑x⁻¹ : K) z h a) = TangleAlgebra.incl x v z h (e a) := by
  refine DFunLike.congr_fun (Homfly.SkeinAlgebra.algHom_ext (↑x⁻¹ : K) z
    (f := e'.toAlgHom.comp (Homfly.SkeinAlgebra.incl (↑x⁻¹ : K) z h))
    (g := (TangleAlgebra.incl x v z h).comp e.toAlgHom) fun i => ?_) a
  change e' (Homfly.SkeinAlgebra.incl (↑x⁻¹ : K) z h _) = TangleAlgebra.incl x v z h (e _)
  rw [Homfly.SkeinAlgebra.incl, Homfly.SkeinAlgebra.lift_ofBraid, MonoidHom.comp_apply,
    Braid.BraidGroup.lift_σ, he', he, incl_ofBraid_σ]

end Field

end MixedLemmas.Homfly.TangleAlgebraSanity

end
