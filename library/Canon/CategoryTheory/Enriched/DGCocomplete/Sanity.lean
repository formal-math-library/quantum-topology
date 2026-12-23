import Canon.CategoryTheory.Enriched.DGCocomplete
import Canon.Lemmas.CategoryTheory.Enriched.CochainComplexDG
import Canon.Lemmas.CategoryTheory.Enriched.DegreeZeroDG
import Canon.Lemmas.CategoryTheory.Enriched.DualNumberDG
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Tests for cocomplete differential graded categories

* A direct sum on the nose, for which the morphisms out of the sum of every degree are exactly
  the families of morphisms out of the summands, is a direct sum.
* The complexes in a linear category with coproducts are a cocomplete differential graded
  category; so are the complexes of vector spaces over a field.
* In a linear category, in degree `0`, the direct sums are the coproducts; so a linear category
  with coproducts is cocomplete in degree `0`, and the vector spaces over a field are a
  cocomplete differential graded category.
* The finite dimensional vector spaces over the field with two elements are not: the countable
  family of copies of the line has no direct sum.
* Direct sums are taken up to homotopy: the dual numbers `k[ε]` with `dε = 1`, a differential
  graded category with one object and an acyclic complex of morphisms, are cocomplete, and have
  no direct sum on the nose of the empty family, an object out of which every morphism is zero.
* Composition with the inclusions of a direct sum commutes with the differentials.
* A cocomplete differential graded category has an object, the direct sum of the empty family,
  out of which every closed morphism is a boundary.
-/

namespace CategoryTheory.EnrichedDGCategory.CocompleteSanity

universe t w v u

open CategoryTheory Limits CochainComplex.HomComplex

section Strict

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The zero morphism is a boundary. -/
theorem isBoundary_zero (X Y : C) (n : ℤ) : IsBoundary k (0 : (hom (k := k) X Y).X n) :=
  ⟨n, 0, map_zero _⟩

/-- A boundary of degree `n` is the differential of a morphism of degree `n + 1`. -/
theorem exists_succ_of_isBoundary {X Y : C} {n : ℤ} {f : (hom (k := k) X Y).X n}
    (h : IsBoundary k f) :
    ∃ b : (hom (k := k) X Y).X (n + 1), ((hom (k := k) X Y).d (n + 1) n).hom b = f := by
  obtain ⟨m, b, rfl⟩ := h
  by_cases hm : n + 1 = m
  · subst hm
    exact ⟨b, rfl⟩
  · refine ⟨0, ?_⟩
    rw [map_zero, (hom (k := k) X Y).shape m n hm]
    rfl

/-- Composition with a closed morphism of degree `0` commutes with the differentials. -/
theorem d_comp_of_isClosed {X S Y : C} {inj : (hom (k := k) X S).X 0} (h : IsClosed k inj)
    (n n' : ℤ) (hn : n' + 1 = n) (g : (hom (k := k) S Y).X n) :
    ((hom (k := k) X Y).d n n').hom (comp (k := k) n 0 n (add_zero n) g inj) =
      comp (k := k) n' 0 n' (add_zero n') (((hom (k := k) S Y).d n n').hom g) inj := by
  rw [leibniz (k := k) n 0 n n' (-1) n' (add_zero n) hn (by norm_num) hn g inj, h (-1),
    map_zero, smul_zero, add_zero]

/-- A direct sum on the nose is a direct sum: if the inclusions are closed and, for every object
`Y` and every degree `n`, each family of morphisms `X i → Y` of degree `n` is `i ↦ g ∘ inj i`
for exactly one morphism `g : S → Y` of degree `n`, then `S` is a direct sum of the family. -/
theorem isHomotopyDirectSum_of_bijective {ι : Type t} (X : ι → C) (S : C)
    (inj : ∀ i, (hom (k := k) (X i) S).X 0) (hcl : ∀ i, IsClosed k (inj i))
    (hb : ∀ (Y : C) (n : ℤ), Function.Bijective fun (g : (hom (k := k) S Y).X n) (i : ι) =>
      comp (k := k) n 0 n (add_zero n) g (inj i)) :
    IsHomotopyDirectSum k X S inj := by
  refine ⟨hcl, fun Y n => ⟨fun z hz => ?_, fun g _ hg => ?_⟩⟩
  · obtain ⟨g, hg⟩ := (hb Y n).2 z
    refine ⟨g, fun j => ?_, fun i => ?_⟩
    · by_cases hj : j + 1 = n
      · refine (hb Y j).1 (funext fun i => ?_)
        show comp (k := k) j 0 j (add_zero j) (((hom (k := k) S Y).d n j).hom g) (inj i) =
          comp (k := k) j 0 j (add_zero j) 0 (inj i)
        have hgi : comp (k := k) n 0 n (add_zero n) g (inj i) = z i := congrFun hg i
        rw [← d_comp_of_isClosed k (hcl i) n j hj g, hgi, hz i j, map_zero,
          LinearMap.zero_apply]
      · rw [(hom (k := k) S Y).shape n j hj]
        rfl
    · have hgi : comp (k := k) n 0 n (add_zero n) g (inj i) = z i := congrFun hg i
      rw [hgi, sub_self]
      exact isBoundary_zero k _ _ n
  · choose b hb' using fun i => exists_succ_of_isBoundary k (hg i)
    obtain ⟨h, hh⟩ := (hb Y (n + 1)).2 b
    refine ⟨n + 1, h, (hb Y n).1 (funext fun i => ?_)⟩
    have hhi : comp (k := k) (n + 1) 0 (n + 1) (add_zero (n + 1)) h (inj i) = b i := congrFun hh i
    show comp (k := k) n 0 n (add_zero n) (((hom (k := k) S Y).d (n + 1) n).hom h) (inj i) =
      comp (k := k) n 0 n (add_zero n) g (inj i)
    rw [← d_comp_of_isClosed k (hcl i) (n + 1) n rfl h, hhi, hb' i]

end Strict

section Complexes

variable (k : Type w) [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- The components of the composite of a morphism of complexes and a cochain. -/
theorem ofHom_comp_v {K L M : CochainComplex A ℤ} (φ : K ⟶ L) {n : ℤ} (g : Cochain L M n)
    (p q : ℤ) (hpq : p + n = q) :
    ((Cochain.ofHom φ).comp g (zero_add n)).v p q hpq = φ.f p ≫ g.v p q hpq := by
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

/-- In the differential graded category of complexes, a coproduct of complexes whose terms are
coproducts of the terms is a direct sum. -/
theorem isHomotopyDirectSum_cochainComplex {ι : Type t} (K : ι → CochainComplex A ℤ)
    (c : Cofan K) (hc : ∀ p : ℤ, IsColimit (Cofan.mk (c.pt.X p) fun i => (c.inj i).f p)) :
    IsHomotopyDirectSum k K c.pt
      fun i => (Cochain.ofHom (c.inj i) : Cochain (K i) c.pt 0) := by
  refine isHomotopyDirectSum_of_bijective k K c.pt _ (fun i j => δ_ofHom (c.inj i))
    fun L n => ⟨fun g g' h => ?_, fun f => ?_⟩
  · refine Cochain.ext (n := -n) g g' fun p q hpq => Cofan.IsColimit.hom_ext (hc p) _ _ fun i => ?_
    exact (ofHom_comp_v (c.inj i) (g : Cochain c.pt L (-n)) p q hpq).symm.trans
      ((Cochain.congr_v (congrFun h i) p q hpq).trans
        (ofHom_comp_v (c.inj i) (g' : Cochain c.pt L (-n)) p q hpq))
  · refine ⟨Cochain.mk fun p q hpq => Cofan.IsColimit.desc (hc p) fun i =>
      (f i : Cochain (K i) L (-n)).v p q hpq, funext fun i => ?_⟩
    refine Cochain.ext (n := -n) _ _ fun p q hpq => ?_
    refine (ofHom_comp_v (c.inj i) (Cochain.mk fun p q hpq => Cofan.IsColimit.desc (hc p) fun i =>
      (f i : Cochain (K i) L (-n)).v p q hpq) p q hpq).trans ?_
    rw [Cochain.mk_v]
    exact Cofan.IsColimit.fac (hc p) _ i

/-- The complexes in a linear category with coproducts are a cocomplete differential graded
category. -/
theorem isCocomplete_cochainComplex [HasCoproducts.{v} A] :
    IsCocomplete k (CochainComplex A ℤ) := fun _ K =>
  ⟨∐ K, _, isHomotopyDirectSum_cochainComplex k K (Cofan.mk (∐ K) (Sigma.ι K)) fun p =>
    isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (ComplexShape.up ℤ) p) K _
      (coproductIsCoproduct K)⟩

end Complexes

/-- The complexes of vector spaces over a field are a cocomplete differential graded
category. -/
theorem isCocomplete_cochainComplex_moduleCat (k : Type u) [Field k] :
    IsCocomplete k (CochainComplex (ModuleCat.{u} k) ℤ) :=
  isCocomplete_cochainComplex k

section DegreeZero

variable (k : Type w) [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- In a linear category in degree `0` the only boundary is zero. -/
theorem eq_zero_of_isBoundary_degreeZero {X Y : DegreeZero A} {n : ℤ}
    {f : (hom (k := k) X Y).X n} (h : IsBoundary k f) : f = 0 := by
  obtain ⟨m, b, rfl⟩ := h
  rfl

/-- In a linear category in degree `0` the direct sums are the coproducts: `S` with the
morphisms `inj i : X i ⟶ S` is a direct sum of the family `X` exactly when every family of
morphisms `X i ⟶ Y` is `i ↦ inj i ≫ g` for exactly one morphism `g : S ⟶ Y`. -/
theorem isHomotopyDirectSum_degreeZero_iff {ι : Type t} (X : ι → A) (S : A)
    (inj : ∀ i, X i ⟶ S) :
    IsHomotopyDirectSum k (C := DegreeZero A) X S
        (fun i => DegreeZero.homEquiv k (X i) S (inj i)) ↔
      ∀ Y : A, Function.Bijective fun (g : S ⟶ Y) (i : ι) => inj i ≫ g := by
  constructor
  · rintro ⟨-, h⟩ Y
    refine ⟨fun g g' hgg' => ?_, fun f => ?_⟩
    · have h0 := (h Y 0).2 (DegreeZero.homEquiv k S Y (g - g')) (fun _ => rfl) fun i => by
        have : inj i ≫ (g - g') = 0 := by
          rw [Preadditive.comp_sub, sub_eq_zero]
          exact congrFun hgg' i
        have h2 : EnrichedDGCategory.comp (k := k) 0 0 0 (add_zero 0)
            (DegreeZero.homEquiv k S Y (g - g')) (DegreeZero.homEquiv k (X i) S (inj i)) = 0 := by
          rw [DegreeZero.comp_homEquiv, this, map_zero]
        rw [h2]
        exact isBoundary_zero k _ _ 0
      have h1 := eq_zero_of_isBoundary_degreeZero k h0
      exact sub_eq_zero.1 ((DegreeZero.homEquiv k S Y).injective (h1.trans (map_zero _).symm))
    · obtain ⟨g, -, hg⟩ := (h Y 0).1 (fun i => DegreeZero.homEquiv k (X i) Y (f i)) fun _ _ => rfl
      refine ⟨(DegreeZero.homEquiv k S Y).symm g, funext fun i => ?_⟩
      have h1 := sub_eq_zero.1 (eq_zero_of_isBoundary_degreeZero k (hg i))
      exact (congrArg Subtype.val h1).symm
  · intro h
    exact isHomotopyDirectSum_of_bijective k (C := DegreeZero A) X S _ (fun _ _ => rfl)
      (DegreeZero.bijective_comp_homEquiv k X S inj h)

/-- A linear category with coproducts, in degree `0`, is a cocomplete differential graded
category. -/
theorem isCocomplete_degreeZero [HasCoproducts.{v} A] : IsCocomplete k (DegreeZero A) :=
  fun ι X => ⟨(∐ (show ι → A from X) : A), _,
    (isHomotopyDirectSum_degreeZero_iff k (show ι → A from X) _ (Sigma.ι _)).2 fun _ =>
      ⟨fun _ _ h => Sigma.hom_ext _ _ fun i => congrFun h i,
        fun f => ⟨Sigma.desc f, funext fun i => Sigma.ι_desc f i⟩⟩⟩

end DegreeZero

/-- The vector spaces over a field, in degree `0`, are a cocomplete differential graded
category. -/
theorem isCocomplete_moduleCat (k : Type u) [Field k] :
    IsCocomplete k (DegreeZero (ModuleCat.{u} k)) :=
  isCocomplete_degreeZero k

/-- The identity of the line is not zero, in the finite dimensional vector spaces over the field
with two elements. -/
theorem id_line_ne_zero :
    𝟙 (FGModuleCat.of (ZMod 2) (ZMod 2)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : FGModuleCat.of (ZMod 2) (ZMod 2) ⟶ FGModuleCat.of (ZMod 2) (ZMod 2) =>
    f.hom.hom (1 : ZMod 2)) h
  exact one_ne_zero h1

/-- The finite dimensional vector spaces over the field with two elements, in degree `0`, are
not a cocomplete differential graded category: the family of countably many copies of the line
has no direct sum, since the morphisms from an object to the line are finitely many. -/
theorem not_isCocomplete_fgModuleCat :
    ¬ IsCocomplete (ZMod 2) (DegreeZero (FGModuleCat.{0} (ZMod 2))) := by
  intro h
  let L : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (ZMod 2)
  obtain ⟨S, inj, hS⟩ := h ℕ fun _ => L
  let S' : FGModuleCat.{0} (ZMod 2) := S
  have hb := (isHomotopyDirectSum_degreeZero_iff (ZMod 2) (fun _ : ℕ => L) S'
    fun i => (DegreeZero.homEquiv (ZMod 2) L S').symm (inj i)).1
      (by simpa only [LinearEquiv.apply_symm_apply] using hS) L
  have hfin : Finite (S' ⟶ L) := Module.finite_of_finite (ZMod 2)
  have hnt : Nontrivial (L ⟶ L) := ⟨⟨𝟙 L, 0, id_line_ne_zero⟩⟩
  have := Finite.of_equiv _ (Equiv.ofBijective _ hb)
  exact not_finite (ℕ → (L ⟶ L))

section DualNumbers

variable (k : Type w) [CommRing k]

/-- In the one-object differential graded category of the dual numbers `k[ε]` with `dε = 1`,
every closed morphism is a boundary: `a` is the differential of `a ε`. -/
theorem isBoundary_of_isClosed_dualNumber {X Y : DualNumberObj (1 : k)} {n : ℤ}
    (z : (hom (k := k) X Y).X n) (hz : IsClosed k z) : IsBoundary k z := by
  have h0 : dualNumberDif (1 : k) n (n - 1) z = 0 := hz (n - 1)
  have h1 := congrArg (fun x : dualNumberDeg k (n - 1) => (x : DualNumber k).fst) h0
  have h2 : z.1.snd = 0 := by
    simpa only [dualNumberDif_apply (1 : k) (sub_add_cancel n 1) z, fst_dualNumberD, one_mul,
      ZeroMemClass.coe_zero, TrivSqZeroExt.fst_zero] using h1
  refine ⟨n + 1, ⟨TrivSqZeroExt.inr z.1.fst, fun _ => TrivSqZeroExt.fst_inr _ _,
    fun h => (TrivSqZeroExt.snd_inr _ _).trans (z.2.1 (by omega))⟩, ?_⟩
  refine Subtype.ext (((dualNumberDif_apply (1 : k) rfl _).trans
    (dualNumberD_inr (1 : k) _)).trans (TrivSqZeroExt.ext ?_ ?_))
  · rw [TrivSqZeroExt.fst_inl, one_mul]
    rfl
  · rw [TrivSqZeroExt.snd_inl, h2]

/-- Direct sums are taken up to homotopy: the one-object differential graded category of the
dual numbers `k[ε]` with `dε = 1`, whose complex of morphisms is acyclic, is cocomplete. Its
object is a direct sum of every family. -/
theorem isCocomplete_dualNumber : IsCocomplete k (DualNumberObj (1 : k)) := fun _ X =>
  ⟨DualNumberObj.pt, fun i => EnrichedDGCategory.id (k := k) (X i),
    fun i j => by
      by_cases hj : j + 1 = 0
      · obtain rfl : j = -1 := by omega
        exact d_id (k := k) (X i)
      · show ((hom (k := k) (X i) (X i)).d 0 j).hom _ = 0
        rw [(hom (k := k) (X i) (X i)).shape 0 j hj]
        rfl,
    fun _ n => ⟨fun z hz => ⟨0, fun _ => map_zero _, fun i => by
      rw [map_zero, LinearMap.zero_apply, sub_zero]
      exact isBoundary_of_isClosed_dualNumber k (z i) (hz i)⟩,
      fun g hg _ => isBoundary_of_isClosed_dualNumber k g hg⟩⟩

/-- The differential graded category of the dual numbers `ℚ[ε]` with `dε = 1` is cocomplete. -/
theorem isCocomplete_dualNumber_rat : IsCocomplete ℚ (DualNumberObj (1 : ℚ)) :=
  isCocomplete_dualNumber ℚ

/-- In the differential graded category of the dual numbers `k[ε]` with `dε = 1`, over a ring
`k` other than zero, no object is a direct sum on the nose of the empty family, that is, an
object out of which the only morphism of each degree is zero: the identity of the object is a
morphism other than zero. -/
theorem not_exists_forall_subsingleton_dualNumber [Nontrivial k] :
    ¬ ∃ S : DualNumberObj (1 : k), ∀ (Y : DualNumberObj (1 : k)) (n : ℤ),
      Subsingleton ((hom (k := k) S Y).X n) := by
  rintro ⟨S, h⟩
  have h1 := (h S 0).elim (EnrichedDGCategory.id (k := k) S) 0
  exact one_ne_zero (congrArg (fun x : (hom (k := k) S S).X 0 => x.1.fst) h1)

end DualNumbers

section Properties

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Composition with the inclusions of a direct sum commutes with the differentials: it is a
morphism from the complex of morphisms out of the sum to the product of the complexes of
morphisms out of the summands. -/
theorem IsHomotopyDirectSum.d_comp {ι : Type t} {X : ι → C} {S : C}
    {inj : ∀ i, (hom (k := k) (X i) S).X 0} (h : IsHomotopyDirectSum k X S inj) (Y : C)
    (n n' : ℤ) (hn : n' + 1 = n) (g : (hom (k := k) S Y).X n) (i : ι) :
    ((hom (k := k) (X i) Y).d n n').hom (comp (k := k) n 0 n (add_zero n) g (inj i)) =
      comp (k := k) n' 0 n' (add_zero n') (((hom (k := k) S Y).d n n').hom g) (inj i) :=
  d_comp_of_isClosed k (h.1 i) n n' hn g

/-- A cocomplete differential graded category has a zero object up to homotopy, the direct sum
of the empty family: an object out of which every closed morphism, to any object and of any
degree, is a boundary. -/
theorem exists_forall_isBoundary (h : IsCocomplete k C) :
    ∃ Z : C, ∀ (Y : C) (n : ℤ) (g : (hom (k := k) Z Y).X n), IsClosed k g → IsBoundary k g := by
  obtain ⟨Z, inj, -, hb⟩ := h PEmpty fun i => i.elim
  exact ⟨Z, fun Y n g hg => (hb Y n).2 g hg fun i => i.elim⟩

end Properties

end CategoryTheory.EnrichedDGCategory.CocompleteSanity
