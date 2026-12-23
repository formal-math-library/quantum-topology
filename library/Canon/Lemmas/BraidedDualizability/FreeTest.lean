/-
A tensor category that tests endofunctors on a small set of objects.
-/
import Canon.Lemmas.BraidedDualizability.FreeTest.Universal
import Canon.Lemmas.PrTensor.CompactGenerators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The free test tensor category on a small set

Vector spaces graded by the words on a small set `S` form a tensor category in the presentable
setting with one object `pt s` for each letter, free on these: any family of objects of a tensor
category is the image of the letters under a cocontinuous linear monoidal functor. An object
with the same image as `pt s` under every such functor into vector spaces is isomorphic to
`pt s`, as dimensions show.

* `BraidedDualizability.exists_freeTest`: such a category.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor FreeTest

universe u

variable {k : Type u} [Field k] {S : Type u}

namespace FreeTest

attribute [local instance] preservesColimits_curriedTensor_left
  preservesColimits_curriedTensor_right PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear wordDecidableEq gradedMonoidal

/-- The dimension of a tensor product of a word of vector spaces. -/
theorem finrank_wordObj (t : S → ModuleCat.{u} k) (w : List S) :
    Module.finrank k ↑(wordObj t (FreeAddMonoid.ofList w)) =
      (w.map fun s => Module.finrank k (t s)).prod := by
  induction w with
  | nil => exact Module.finrank_self k
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact Module.finrank_tensorProduct (R := k) (S := k) (M := t a)
      (M' := ↑(wordObj t (FreeAddMonoid.ofList l)))

/-- A small coproduct of one-dimensional spaces that is one-dimensional has one summand. -/
theorem exists_unique_index {I : Type u} {f : I → ModuleCat.{u} k} {c : Cofan f}
    (hc : IsColimit c) (hf : ∀ i, Module.finrank k ↑(f i) = 1)
    (h1 : Module.finrank k ↑(c.pt) = 1) : ∃ i₀ : I, ∀ i, i = i₀ := by
  classical
  have hne : Nonempty I := by
    by_contra hI
    have := not_nonempty_iff.1 hI
    have h0 : 𝟙 c.pt = 0 := hc.hom_ext fun j => isEmptyElim j.as
    have : Subsingleton c.pt := ⟨fun a b => by
      have ha := congrArg (fun φ : c.pt ⟶ c.pt => φ.hom a) h0
      have hb := congrArg (fun φ : c.pt ⟶ c.pt => φ.hom b) h0
      exact ha.trans hb.symm⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega
  obtain ⟨i₀⟩ := hne
  refine ⟨i₀, fun i => ?_⟩
  by_contra hi
  let π (a : I) : c.pt ⟶ f a :=
    Cofan.IsColimit.desc hc fun b => if h : b = a then eqToHom (congrArg f h) else 0
  have hπ : ∀ a, c.inj a ≫ π a = 𝟙 (f a) := fun a => by
    simp [π]
  have hπ' : c.inj i ≫ π i₀ = 0 := by
    simp [π, hi]
  obtain ⟨x, hx⟩ : ∃ x : f i, x ≠ 0 :=
    @exists_ne _ (Module.nontrivial_of_finrank_pos (R := k) (by rw [hf]; exact one_pos)) 0
  have hv : c.inj i x ≠ 0 := fun h => hx (by
    have := congrArg (fun φ : f i ⟶ f i => φ x) (hπ i)
    simpa [h] using this.symm)
  obtain ⟨y, hy⟩ : ∃ y : f i₀, y ≠ 0 :=
    @exists_ne _ (Module.nontrivial_of_finrank_pos (R := k) (by rw [hf]; exact one_pos)) 0
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one h1 hv (c.inj i₀ y)
  apply hy
  calc y = π i₀ (c.inj i₀ y) := (congrArg (fun φ : f i₀ ⟶ f i₀ => φ y) (hπ i₀)).symm
    _ = r • π i₀ (c.inj i x) := by rw [← hr, map_smul]
    _ = 0 := by
      rw [show π i₀ (c.inj i x) = 0 from congrArg (fun φ : f i ⟶ f i₀ => φ x) hπ', smul_zero]

/-- An object of the tensor category of vector spaces, as a vector space. -/
abbrev vectModule (x : (BrTensCat.vect k).toTensCat.carrier) : ModuleCat.{u} k := x

/-- The dimension of an object of the tensor category of vector spaces. -/
noncomputable def vectRank (x : (BrTensCat.vect k).toTensCat.carrier) : ℕ :=
  Module.finrank k ↑(vectModule x)

/-- Isomorphic vector spaces have the same dimension. -/
theorem vectRank_congr {x y : (BrTensCat.vect k).toTensCat.carrier} (e : x ≅ y) :
    vectRank x = vectRank y :=
  ((show vectModule x ≅ vectModule y from e).toLinearEquiv).finrank_eq

/-- An object with the same dimensions as a letter under every functor into vector spaces is
the letter. -/
theorem nonempty_iso_gradedUnitAt_of
    [HasColimitsOfSize.{u, u} (BrTensCat.vect k).toTensCat.carrier]
    (V : WordSpace k S) (s : S)
    (h : ∀ t : S → (BrTensCat.vect k).toTensCat.carrier,
      Nonempty ((wordFunctor (BrTensCat.vect k).toTensCat t).obj V ≅ t s)) :
    Nonempty (V ≅ gradedUnitAt k _ (FreeAddMonoid.of s)) := by
  classical
  let C := (BrTensCat.vect k).toTensCat
  have hline : ∀ (t : S → ModuleCat.{u} k) (w : FreeAddMonoid S),
      vectRank ((wordFunctor C t).obj (gradedUnitAt k _ w)) =
        (w.toList.map fun r => Module.finrank k (t r)).prod := fun t w => by
    have := isIso_wordVec_gen C t w
    refine (vectRank_congr (@asIso _ _ _ _ (wordVec C t _ w (gradedUnitGen k _ w))
      this)).symm.trans ?_
    change Module.finrank k ↑(wordObj t (FreeAddMonoid.ofList w.toList)) = _
    exact finrank_wordObj t _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : WordIndex V, ∀ i, i = i₀ := by
    let t : S → ModuleCat.{u} k := fun _ => ModuleCat.of k k
    have : PreservesColimitsOfSize.{u, u} (wordFunctor C t) :=
      (wordAdjunction C t).leftAdjoint_preservesColimits
    obtain ⟨e⟩ := h t
    refine exists_unique_index (k := k)
      (f := fun p : WordIndex V => vectModule ((wordFunctor C t).obj (gradedUnitAt k _ p.1)))
      (c := Cofan.mk (vectModule ((wordFunctor C t).obj V)) fun p =>
        (wordFunctor C t).map (gradedUnitDesc (Module.Basis.ofVectorSpace k (V p.1) p.2)))
      (isColimitCofanMkObjOfIsColimit (wordFunctor C t) _ _ (isColimitBasisCofan V))
      (fun p => (hline t p.1).trans ?_) ?_
    · simp [t]
    · exact (vectRank_congr e).trans (Module.finrank_self k)
  obtain ⟨w, b⟩ := i₀
  let hc := isColimitBasisCofan V
  let e : gradedUnitAt k _ w ≅ V :=
    { hom := gradedUnitDesc (Module.Basis.ofVectorSpace k (V w) b)
      inv := Cofan.IsColimit.desc hc fun i => eqToHom (by rw [hi₀ i])
      hom_inv_id := by
        exact (Cofan.IsColimit.fac hc _ ⟨w, b⟩).trans (eqToHom_refl _ _)
      inv_hom_id := by
        refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
        obtain rfl := hi₀ i
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [Cofan.IsColimit.fac]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  suffices hw : w = FreeAddMonoid.of s from ⟨e.symm ≪≫ eqToIso (by rw [hw])⟩
  have hprod : ∀ t : S → ModuleCat.{u} k,
      (w.toList.map fun r => Module.finrank k (t r)).prod = Module.finrank k (t s) := fun t => by
    obtain ⟨e'⟩ := h t
    rw [← hline]
    exact vectRank_congr ((wordFunctor C t).mapIso e ≪≫ e')
  have hall : ∀ r ∈ w.toList, r = s := fun r hr => by
    by_contra hne
    have h' := hprod fun r => if r = s then ModuleCat.of k k else ModuleCat.of k PUnit
    rw [if_pos rfl, Module.finrank_self] at h'
    have h0 := List.prod_eq_zero (l := w.toList.map fun r => Module.finrank k
      ↑(if r = s then ModuleCat.of k k else ModuleCat.of k PUnit))
      (List.mem_map.2 ⟨r, hr, by
        rw [if_neg hne]
        exact Module.finrank_zero_of_subsingleton⟩)
    omega
  have h2 := hprod fun _ => ModuleCat.of k (Fin 2 → k)
  simp only [List.map_const', List.prod_replicate] at h2
  have hlen : w.toList.length = 1 := by
    rw [Module.finrank_fin_fun] at h2
    exact (Nat.pow_eq_self_iff one_lt_two).1 h2
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 hlen
  apply FreeAddMonoid.toList.injective
  rw [hr, hall r (by rw [hr]; exact List.mem_singleton_self r), FreeAddMonoid.toList_of]

end FreeTest

/-- **The free test category.** For every small set `S` there is a tensor category `X` in the
presentable setting with objects `pt s` such that any family of objects of a tensor category is
the image of the `pt s` under a cocontinuous linear monoidal functor, and such that an object
with the image of `pt s` under all those functors into vector spaces is isomorphic to `pt s`. -/
theorem exists_freeTest (k : Type u) [Field k] (S : Type u) :
    ∃ (X : TensCat k) (pt : S → X.carrier),
      (∀ (C : TensCat k) (t : S → C.carrier),
        ∃ (F : X.carrier ⥤ C.carrier) (_ : F.Monoidal),
          IsCocontinuousLinear k F ∧ ∀ s, Nonempty (F.obj (pt s) ≅ t s)) ∧
      ∀ (V : X.carrier) (s : S),
        (∀ (G : X.carrier ⥤ (BrTensCat.vect k).toTensCat.carrier) (_ : G.Monoidal),
          IsCocontinuousLinear k G → Nonempty (G.obj V ≅ G.obj (pt s))) →
        Nonempty (V ≅ pt s) := by
  have hcolim : ∀ C : TensCat k, HasColimitsOfSize.{u, u} C.carrier := fun C =>
    PrTensorLemmas.hasColimits_of_isLocallyPresentable C.isPrTensor.locallyPresentable
  let _ := wordDecidableEq S
  refine ⟨gradedTens k (FreeAddMonoid S), fun s => gradedUnitAt k _ (FreeAddMonoid.of s),
    fun C t => ?_, fun V s hV => ?_⟩
  · have : HasColimitsOfSize.{u, u} C.carrier := hcolim C
    exact ⟨wordFunctor C t, wordFunctorMonoidal C t, isCocontinuousLinear_wordFunctor C t,
      nonempty_iso_wordFunctor_of C t⟩
  · have := hcolim (BrTensCat.vect k).toTensCat
    refine nonempty_iso_gradedUnitAt_of V s fun t => ?_
    obtain ⟨a⟩ := hV (wordFunctor _ t) (wordFunctorMonoidal _ t)
      (isCocontinuousLinear_wordFunctor _ t)
    obtain ⟨b⟩ := nonempty_iso_wordFunctor_of (BrTensCat.vect k).toTensCat t s
    exact ⟨a ≪≫ b⟩

end BraidedDualizability
