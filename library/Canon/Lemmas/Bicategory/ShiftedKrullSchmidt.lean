/-
Krull–Schmidt decompositions of the shifted 1-morphisms of a graded linear bicategory, and
freeness of its split Grothendieck category over the Laurent polynomials.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.GradedIdEndAction
import Canon.Lemmas.Bicategory.Indecomposable
import Canon.Lemmas.Bicategory.ShiftedLinear
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.CategoryTheory.KrullSchmidt.NilIdeal
import Canon.Lemmas.KTheory.KrullSchmidtFunctorBasis

/-!
# The split Grothendieck category of a graded bicategory is free over the Laurent polynomials

Let `B` be a graded bicategory whose categories of 1-morphisms are linear over a field `k`, with
homogeneous parts stable under the scalars.  Suppose that

* for all 1-morphisms `f` and `g` the degrees of the 2-morphisms `f ⟶ g` are bounded below, and
* each homogeneous part of the 2-morphisms `f ⟶ g` is finite-dimensional modulo the 2-morphisms
  divisible by an endomorphism of positive degree of the identity 1-morphism.

Then each category of formal direct sums of direct summands of shifted 1-morphisms is a
Krull–Schmidt category, and no indecomposable object is isomorphic to a proper shift of itself.
Hence the morphism groups of the split Grothendieck category of `Shifted B` are free modules
over the Laurent polynomials `ℤ[T;T⁻¹]`.

## Main results

* `CategoryTheory.Bicategory.Shifted.exists_nil_submodule_end`: the endomorphism ring of a
  direct summand of a formal direct sum of shifted 1-morphisms is finite-dimensional modulo a
  two-sided ideal of nilpotent elements.
* `CategoryTheory.Bicategory.SplitGrothendieck.free_laurent_hom_of_divisible`,
  `CategoryTheory.Bicategory.SplitGrothendieck.free_laurent_hom`: the freeness.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace CategoryTheory.Bicategory

open Bicategory Idempotents KTheory Limits

universe w v u

namespace Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : Shifted B}

/-- The endomorphisms of a direct summand of a formal direct sum of shifted 1-morphisms all of
whose matrix entries are divisible by an endomorphism of degree at least `d` of the identity
1-morphism. -/
def divisibleEnd (P : Karoubi (Mat_ (a ⟶ b))) (d : ℤ) : AddSubgroup (P ⟶ P) where
  carrier := {f | ∀ i j, (f.f i j).1 ∈
    Grading.divisible (P.X.X i).hom (P.X.X j).hom d ((P.X.X i).shift - (P.X.X j).shift)}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun hf hg i j => add_mem (hf i j) (hg i j)
  neg_mem' := fun hf i j => neg_mem (hf i j)

/-- The ideals `divisibleEnd P d` multiply. -/
theorem comp_mem_divisibleEnd {P : Karoubi (Mat_ (a ⟶ b))} {d e : ℤ} {f g : P ⟶ P}
    (hf : f ∈ divisibleEnd P d) (hg : g ∈ divisibleEnd P e) :
    f ≫ g ∈ divisibleEnd P (d + e) := by
  intro i k
  have h : ((f ≫ g).f i k).1 = ∑ j, (f.f i j).1 ≫ (g.f j k).1 := by
    rw [Karoubi.comp_f, Mat_.comp_apply]
    exact map_sum (AddSubgroup.subtype _) _ _
  rw [h]
  refine sum_mem fun j _ => ?_
  have h1 := Grading.comp_mem_divisible (hf i j) (hg j k)
  rwa [show (P.X.X i).shift - (P.X.X j).shift + ((P.X.X j).shift - (P.X.X k).shift) =
    (P.X.X i).shift - (P.X.X k).shift by ring] at h1

/-- Every endomorphism lies in `divisibleEnd P 0`. -/
theorem mem_divisibleEnd_zero (P : Karoubi (Mat_ (a ⟶ b))) (f : P ⟶ P) :
    f ∈ divisibleEnd P 0 :=
  fun i j => Grading.deg_le_divisible_zero _ _ _ (f.f i j).2

/-- When the degrees of the 2-morphisms are bounded below, `divisibleEnd P d` vanishes for
large `d`. -/
theorem exists_divisibleEnd_eq_zero
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (P : Karoubi (Mat_ (a ⟶ b))) : ∃ D : ℕ, ∀ f ∈ divisibleEnd P D, f = 0 := by
  choose N hN using fun i j : P.X.ι => hbdd (P.X.X i).hom (P.X.X j).hom
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.image fun p : P.X.ι × P.X.ι =>
    (P.X.X p.1).shift - (P.X.X p.2).shift - N p.1 p.2)
  refine ⟨(M + 1).toNat, fun f hf => Karoubi.hom_ext _ _ ?_⟩
  funext i j
  refine Subtype.ext ?_
  have h1 := hf i j
  have h2 := hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have h3 : M + 1 ≤ ((M + 1).toNat : ℤ) := Int.self_le_toNat _
  rw [Grading.divisible_eq_bot (hN i j) (by simp only at h2; omega), AddSubgroup.mem_bot] at h1
  exact h1

/-- When the degrees of the 2-morphisms are bounded below, the endomorphisms with entries
divisible by endomorphisms of positive degree of the identity are nilpotent. -/
theorem isNilpotent_of_mem_divisibleEnd_one
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (P : Karoubi (Mat_ (a ⟶ b))) {f : P ⟶ P} (hf : f ∈ divisibleEnd P 1) :
    IsNilpotent (show End P from f) := by
  obtain ⟨D, hD⟩ := exists_divisibleEnd_eq_zero hbdd P
  have key : ∀ n : ℕ, ((show End P from f) ^ n : End P) ∈ divisibleEnd P n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact mem_divisibleEnd_zero P _
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_comm]
      exact comp_mem_divisibleEnd hf ih
  exact ⟨D, hD _ (key D)⟩

section Linear

variable (k : Type*) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

include hdeg in
/-- The 2-morphisms between two shifted 1-morphisms are finite-dimensional modulo those
divisible by an endomorphism of positive degree of the identity, when this holds in `B`. -/
theorem exists_submodule_divisible_finite
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ Grading.divisible f g 1 n)
    (x y : a ⟶ b) :
    letI : ∀ a b : Shifted B, Linear k (a ⟶ b) := homLinear hdeg
    ∃ Q : Submodule k (x ⟶ y),
      (∀ η : x ⟶ y, η ∈ Q ↔ η.1 ∈ Grading.divisible x.hom y.hom 1 (x.shift - y.shift)) ∧
        Module.Finite k ((x ⟶ y) ⧸ Q) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := homLinear hdeg
  let Q : Submodule k (x ⟶ y) :=
    { carrier := {η | η.1 ∈ Grading.divisible x.hom y.hom 1 (x.shift - y.shift)}
      add_mem' := fun h h' =>
        (Grading.divisible x.hom y.hom 1 (x.shift - y.shift)).add_mem h h'
      zero_mem' := (Grading.divisible x.hom y.hom 1 (x.shift - y.shift)).zero_mem
      smul_mem' := fun r η h => Grading.smul_mem_divisible hdeg r h }
  refine ⟨Q, fun η => Iff.rfl, ?_⟩
  obtain ⟨S, hS⟩ := hfin x.hom y.hom (x.shift - y.shift)
  let D : Submodule k (x.hom ⟶ y.hom) :=
    { carrier := Grading.deg x.hom y.hom (x.shift - y.shift)
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun r _ h => hdeg r h }
  let W : Submodule k (x.hom ⟶ y.hom) := Submodule.span k (S : Set (x.hom ⟶ y.hom)) ⊓ D
  have hW : Module.Finite k W := Submodule.finiteDimensional_inf_left _ _
  let φ : W →ₗ[k] (x ⟶ y) ⧸ Q :=
    { toFun := fun w => Submodule.Quotient.mk (⟨w.1, w.2.2⟩ : x ⟶ y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_surjective φ fun z => ?_
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective Q z
  obtain ⟨w, hw, hxw⟩ := hS η.1 η.2
  have hwD : w ∈ D := by
    have h1 : η.1 - (η.1 - w) ∈ Grading.deg x.hom y.hom (x.shift - y.shift) :=
      sub_mem η.2 (Grading.divisible_le_deg _ _ _ _ hxw)
    rwa [sub_sub_cancel] at h1
  refine ⟨⟨w, hw, hwD⟩, (Submodule.Quotient.eq Q).2 ?_⟩
  show w - η.1 ∈ Grading.divisible x.hom y.hom 1 (x.shift - y.shift)
  have h2 := neg_mem hxw
  rwa [neg_sub] at h2

include hdeg in
/-- **The endomorphism rings are finite-dimensional modulo a nil ideal.**  In a graded linear
bicategory whose 2-morphisms have degrees bounded below and are finite-dimensional in each
degree modulo those divisible by endomorphisms of positive degree of the identity, the
endomorphisms of a direct summand of a formal direct sum of shifted 1-morphisms with entries
divisible by such endomorphisms form a two-sided ideal of nilpotent elements, with a
finite-dimensional quotient. -/
theorem exists_nil_submodule_end
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ Grading.divisible f g 1 n)
    (P : Karoubi (Mat_ (a ⟶ b))) :
    letI : ∀ a b : Shifted B, Linear k (a ⟶ b) := homLinear hdeg
    letI : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
    ∃ J : Submodule k (P ⟶ P), (∀ f ∈ J, ∀ g : P ⟶ P, g ≫ f ∈ J ∧ f ≫ g ∈ J) ∧
      (∀ f ∈ J, IsNilpotent (show End P from f)) ∧ FiniteDimensional k ((P ⟶ P) ⧸ J) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
  choose Q hQ hQf using fun i j : P.X.ι =>
    exists_submodule_divisible_finite k hdeg hfin (P.X.X i) (P.X.X j)
  let Ψ : (P ⟶ P) →ₗ[k] (∀ i j : P.X.ι, (P.X.X i ⟶ P.X.X j) ⧸ Q i j) :=
    { toFun := fun f i j => Submodule.Quotient.mk (f.f i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : ∀ f : P ⟶ P, f ∈ LinearMap.ker Ψ ↔ f ∈ divisibleEnd P 1 := by
    intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro h i j
      exact (hQ i j _).1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrFun h i) j))
    · intro h
      funext i j
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hQ i j _).2 (h i j))
  refine ⟨LinearMap.ker Ψ, fun f hf g => ⟨?_, ?_⟩, fun f hf => ?_, ?_⟩
  · rw [hker] at hf ⊢
    have h := comp_mem_divisibleEnd (mem_divisibleEnd_zero P g) hf
    rwa [zero_add] at h
  · rw [hker] at hf ⊢
    have h := comp_mem_divisibleEnd hf (mem_divisibleEnd_zero P g)
    rwa [add_zero] at h
  · exact isNilpotent_of_mem_divisibleEnd_one hbdd P ((hker f).1 hf)
  · have : ∀ i j, Module.Finite k ((P.X.X i ⟶ P.X.X j) ⧸ Q i j) := hQf
    exact Module.Finite.equiv Ψ.quotKerEquivRange.symm

end Linear

/-- Composing with the identity 1-morphism with shift zero does nothing. -/
theorem nonempty_karComp_karIdShift_zero_iso (P : Karoubi (Mat_ (a ⟶ b))) :
    Nonempty (karComp (karIdShift a 0) P ≅ P) := by
  have h : karIdShift a 0 = karOne a := by
    refine Karoubi.ext rfl ?_
    show matOfMap (𝟙 (𝟙 a)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (matOne a)
    rw [Category.comp_id, Category.id_comp, matOfMap_id]
  rw [h]
  exact ⟨karLeftUnitor P⟩

/-- Composing with shifted identity 1-morphisms adds the shifts. -/
theorem nonempty_karComp_karIdShift_add_iso (s t : ℤ) (P : Karoubi (Mat_ (a ⟶ b))) :
    Nonempty (karComp (karIdShift a s) (karComp (karIdShift a t) P) ≅
      karComp (karIdShift a (s + t)) P) := by
  exact ⟨(karAssoc _ _ P).symm ≪≫ (karCompRight a P).mapIso (karIdShiftComp a s t)⟩

/-- When the degrees of the 2-morphisms are bounded below, a direct summand of a formal direct
sum of shifted 1-morphisms has no nonzero morphism to its translates by large shifts. -/
theorem exists_forall_hom_karComp_karIdShift_eq_zero
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (P : Karoubi (Mat_ (a ⟶ b))) :
    ∃ M : ℤ, ∀ m : ℤ, M < m → ∀ f : P ⟶ karComp (karIdShift a m) P, f = 0 := by
  choose N hN using fun i j : P.X.ι => hbdd (P.X.X i).hom (𝟙 a.as ≫ (P.X.X j).hom)
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.image fun p : P.X.ι × P.X.ι =>
    (P.X.X p.1).shift - (P.X.X p.2).shift - N p.1 p.2)
  refine ⟨M, fun m hm f => Karoubi.hom_ext _ _ ?_⟩
  funext i ⟨u, j⟩
  refine Subtype.ext ?_
  have h2 := hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have h3 : ∀ z ∈ Grading.deg (P.X.X i).hom (𝟙 a.as ≫ (P.X.X j).hom)
      ((P.X.X i).shift - (m + (P.X.X j).shift)), z = 0 := fun z hz => by
    rw [hN i j _ (by simp only at h2; omega), AddSubgroup.mem_bot] at hz
    exact hz
  exact h3 _ (f.f i (u, j)).2

end Shifted

namespace SplitGrothendieck

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- **The split Grothendieck category of a graded linear bicategory is free over the Laurent
polynomials.**  Let `B` be a graded bicategory whose categories of 1-morphisms are linear over
a field `k`, with homogeneous parts stable under the scalars.  Suppose that the degrees of the
2-morphisms between any two 1-morphisms are bounded below, and that each homogeneous part of
these 2-morphisms is finite-dimensional modulo the 2-morphisms divisible by an endomorphism of
positive degree of the identity 1-morphism.  Then the morphisms between any two objects of the
split Grothendieck category of the shifted 1-morphisms of `B` form a free module over the
Laurent polynomials `ℤ[T;T⁻¹]`, where `T` acts by the grading shift. -/
theorem free_laurent_hom_of_divisible (k : Type*) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ Grading.divisible f g 1 n)
    (a b : SplitGrothendieck (Shifted B)) : Module.Free (LaurentPolynomial ℤ) (a ⟶ b) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := Shifted.homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a.as ⟶ b.as))) := Karoubi.linear k
  let F : ℤ → Karoubi (Mat_ (a.as ⟶ b.as)) ⥤ Karoubi (Mat_ (a.as ⟶ b.as)) := fun s =>
    karCompLeft (Shifted.karIdShift a.as s) b.as
  have hzero : ∀ X, Nonempty ((F 0).obj X ≅ X) :=
    Shifted.nonempty_karComp_karIdShift_zero_iso
  have hadd : ∀ (s t : ℤ) X, Nonempty ((F s).obj ((F t).obj X) ≅ (F (s + t)).obj X) :=
    Shifted.nonempty_karComp_karIdShift_add_iso
  refine @KTheory.SplitK0.free_laurent_of_isLocalRing_of_functor _ _ _ _
    (Linear.homModule a b) F (fun s => karCompLeft_additive _ _) (fun s X => ?_) hzero hadd
    (exists_iso_biproduct_isLocalRing_end_of_nil k
      (Shifted.exists_nil_submodule_end k hdeg hbdd hfin)) fun X s hX hs => ?_
  · show (laurentToCenter B (LaurentPolynomial.T s)).app a ≫ SplitK0.of X = _
    rw [laurentToCenter_T]
    exact of_comp_of _ _
  · by_contra hs0
    obtain ⟨M, hM⟩ := Shifted.exists_forall_hom_karComp_karIdShift_eq_zero hbdd X
    obtain ⟨φ⟩ := KTheory.SplitK0.nonempty_iso_obj_mul F hzero hadd hs (s * (|M| + 1))
    have hlt : M < s * (|M| + 1) * s := by
      have h1 : 1 ≤ s * s := by
        rcases lt_or_gt_of_ne hs0 with h | h <;> nlinarith
      nlinarith [abs_nonneg M, le_abs_self M]
    have h0 : φ.hom = 0 := hM _ hlt φ.hom
    refine not_isZero_of_isLocalRing_end hX ((IsZero.iff_id_eq_zero X).2 ?_)
    rw [← φ.hom_inv_id, h0, zero_comp]

/-- **The split Grothendieck category of a graded linear bicategory is free over the Laurent
polynomials**, with the finiteness hypothesis in a form that does not mention homogeneous
2-morphisms on the right.  Let `B` be a graded bicategory whose categories of 1-morphisms are
linear over a field `k`, with homogeneous parts stable under the scalars.  Suppose that the
degrees of the 2-morphisms between any two 1-morphisms are bounded below, and that for all
1-morphisms `f` and `g` out of an object `a` and every degree `n` there is a finite set `S` of
2-morphisms `f ⟶ g` such that every 2-morphism of degree `n` is a linear combination of `S` up
to a sum of 2-morphisms `(λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η`, with `π` an endomorphism of
positive degree of the identity 1-morphism of `a`.  Then the morphisms between any two objects
of the split Grothendieck category of the shifted 1-morphisms of `B` form a free module over
the Laurent polynomials `ℤ[T;T⁻¹]`, where `T` acts by the grading shift. -/
theorem free_laurent_hom (k : Type*) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})
    (a b : SplitGrothendieck (Shifted B)) : Module.Free (LaurentPolynomial ℤ) (a ⟶ b) :=
  free_laurent_hom_of_divisible k hdeg hbdd (fun f g n => by
    obtain ⟨S, hS⟩ := hfin f g n
    exact Grading.exists_finset_sub_mem_divisible hdeg S hS) a b

end SplitGrothendieck

end CategoryTheory.Bicategory
