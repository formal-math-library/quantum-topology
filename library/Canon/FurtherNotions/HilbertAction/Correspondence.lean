/-
Tautological bundles and direct images on the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.FurtherNotions.HilbertAction.KTheory
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Tautological bundles and direct images

The nested Hilbert scheme of the pairs of ideals `I ⊃ J` of colengths `n` and `n + 1` has two
tautological bundles, with the fibres `ℂ[x, y] / I` and `ℂ[x, y] / J`, and the line bundle with the
fibres `I / J`.

The map to the Hilbert scheme of the ideals `J` is projective.  The inverse image of an affine open
set is covered by the affine open sets where a set of `n` monomials is a basis modulo `I`, finitely
many of which suffice.  The alternating Čech complex of this cover gives the higher direct images.

## Main definitions

* `Supplements.HilbertKTheory.forms n G`: the product of `G` with the dual of the tautological
  bundle, whose fibres are the `ℂ[x, y] / I_n`.
* `Supplements.HilbertKTheory.lineForms n G`: the product of `G` with the dual of the line bundle
  with the fibres `I / J`.
* `Supplements.HilbertKTheory.directImage i F`: the `i`-th higher direct image.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory Functions Site

variable {s : Finset ℕ}

/-! ### The tautological bundles -/

/-- The coefficient of `b` in the monomial `m` modulo the ideal for which `B` is a basis, as a
morphism. -/
def coeffHom (A : Site s) (B : A.chart) (m : ℕ × ℕ) (b : B.1) :
    A.up (degree b) ⟶ A.up (degree m) :=
  Hom.mk (subset_refl A.chart) (coeff B m b) fun τ => by
    rw [scale_coeff, add_sub_add_left_eq_sub]

/-- The families of sections `ω m` of `G`, one for each monomial `m`, that are linear forms on
`ℂ[x, y]` with values in `G` and vanish on the ideal of colength `n`. -/
def formSubmodule (n : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) :
    Submodule ℂ (∀ m : ℕ × ℕ, G.obj (A.up (degree m))) where
  carrier := {ω | ∀ (A' : Site s) (g : A ⟶ A') (B : A'.chart), B.1.card = n → ∀ m,
    G.map (Hom.up g (degree m)) (ω m) =
      ∑ b : B.1, G.map (coeffHom A' B m b) (G.map (Hom.up g (degree b)) (ω b))}
  add_mem' hω hη A' g B hB m := by
    simp only [Pi.add_apply, map_add, hω A' g B hB m, hη A' g B hB m, Finset.sum_add_distrib]
  zero_mem' A' g B hB m := by simp
  smul_mem' c ω hω A' g B hB m := by
    simp only [Pi.smul_apply, map_smul, hω A' g B hB m, Finset.smul_sum]

/-- The map of families of sections for a morphism. -/
def formMap (G : Site s ⥤ ModuleCat.{0} ℂ) {A A' : Site s} (f : A ⟶ A') :
    (∀ m : ℕ × ℕ, G.obj (A.up (degree m))) →ₗ[ℂ] ∀ m : ℕ × ℕ, G.obj (A'.up (degree m)) :=
  LinearMap.pi fun m => (G.map (Hom.up f (degree m))).hom ∘ₗ LinearMap.proj m

theorem formMap_mem (n : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) {A A' : Site s} (f : A ⟶ A')
    {ω : ∀ m : ℕ × ℕ, G.obj (A.up (degree m))} (hω : ω ∈ formSubmodule n G A) :
    formMap G f ω ∈ formSubmodule n G A' := fun A'' g B hB m => by
  have h := hω A'' (f ≫ g) B hB m
  simp only [up_comp, G.map_comp, ModuleCat.comp_apply] at h
  exact h

theorem formMap_id (G : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) : formMap G (𝟙 A) = LinearMap.id :=
  LinearMap.ext fun ω => funext fun m => by
    show G.map (Hom.up (𝟙 A) (degree m)) (ω m) = ω m
    rw [up_id, G.map_id]; rfl

theorem formMap_comp (G : Site s ⥤ ModuleCat.{0} ℂ) {A A' A'' : Site s} (f : A ⟶ A')
    (g : A' ⟶ A'') : formMap G (f ≫ g) = formMap G g ∘ₗ formMap G f :=
  LinearMap.ext fun ω => funext fun m => by
    show G.map (Hom.up (f ≫ g) (degree m)) (ω m) = _
    rw [up_comp, G.map_comp]; rfl

/-- The tensor product of `G` with the dual of the tautological bundle of the ideals of colength
`n`, whose fibres are the quotients `ℂ[x, y] / I_n`. -/
def forms (n : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (formSubmodule n G A)
  map f := ModuleCat.ofHom ((formMap G f).restrict fun _ => formMap_mem n G f)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun ω => Subtype.ext <|
    DFunLike.congr_fun (formMap_id G A) ω.1
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun ω => Subtype.ext <|
    DFunLike.congr_fun (formMap_comp G f g) ω.1

/-- The tensor product of `G` with the dual of the line bundle with the fibres `I / J` for the
ideals `I ⊃ J` of colengths `n` and `n + 1`: the forms on `ℂ[x, y] / J` modulo those that are zero
on `I`. -/
def lineForms (n : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) : Site s ⥤ ModuleCat.{0} ℂ :=
  quotientFunctor (forms (n + 1) G) (fun A => (formSubmodule n G A).comap (Submodule.subtype _))
    fun f _ hω => formMap_mem n G f hω

/-! ### The direct images -/

/-- The sets of `n` monomials `x ^ j * y ^ i` with `i, j ≤ n`. -/
abbrev Frame (n : ℕ) : Type := {B : Finset (ℕ × ℕ) // B ∈ (Finset.Iic (n, n)).powersetCard n}

/-- An order, for the signs in the Čech complex. -/
abbrev frameOrder (n : ℕ) : LinearOrder (Frame n) :=
  LinearOrder.lift' (Fintype.equivFin (Frame n)) (Fintype.equivFin _).injective

variable {n : ℕ}

/-- The pairs `I ⊃ J` with `J` in an open set and the members of `S` as bases modulo `I`. -/
abbrev fibreSite (S : Finset (Frame n)) (hS : S.Nonempty) (A : Site {n + 1}) : Site {n, n + 1} :=
  .mk (S.image Subtype.val ∪ A.chart) (by
    rw [Finset.image_union, A.image_card, Finset.image_image]
    have : S.image (Finset.card ∘ Subtype.val) = {n} := by
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS.image _, fun k hk => ?_⟩
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hk
      exact (Finset.mem_powersetCard.1 B.2).2
    rw [this]; rfl) A.weight

/-- The pull-back of a function. -/
def fibreHom {S T : Finset (Frame n)} (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T)
    {A B : Site {n + 1}} (f : A ⟶ B) : fibreSite S hS A ⟶ fibreSite T hT B :=
  Hom.mk (Finset.union_subset_union (Finset.image_subset_image h) (Hom.le f))
    (res Finset.subset_union_right (Hom.fn f)) (res_mem_piece _ (Hom.mem f))

theorem fibreHom_id {S : Finset (Frame n)} (hS : S.Nonempty) (A : Site {n + 1}) :
    fibreHom hS hS (subset_refl S) (𝟙 A) = 𝟙 _ :=
  Site.hom_ext (map_one _)

theorem fibreHom_comp {S T U : Finset (Frame n)} (hS : S.Nonempty) (hT : T.Nonempty)
    (hU : U.Nonempty) (h : S ⊆ T) (h' : T ⊆ U) {A B C : Site {n + 1}} (f : A ⟶ B) (g : B ⟶ C) :
    fibreHom hS hU (h.trans h') (f ≫ g) = fibreHom hS hT h f ≫ fibreHom hT hU h' g :=
  Site.hom_ext <| (map_mul _ _ _).trans <| congr_arg (· * _) <|
    (scale_scale _ _ _ _ _).trans (scale_scale _ _ _ _ _).symm

open scoped Classical in
/-- The sections of `F` over the intersections of the cover; the empty intersection does not enter
the Čech complex and has the value zero. -/
def cechSystem (F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ) :
    Finset (Frame n) ⥤ Site {n + 1} ⥤ ModuleCat.{0} ℂ :=
  Functor.curry.obj
    { obj p := ModuleCat.of ℂ (∀ hS : PLift p.1.Nonempty, F.obj (fibreSite p.1 hS.down p.2))
      map {p p'} f := ModuleCat.ofHom <| LinearMap.pi fun hT =>
        if hS : p.1.Nonempty then
          (F.map (fibreHom hS hT.down (leOfHom f.1) f.2)).hom ∘ₗ LinearMap.proj ⟨hS⟩
        else 0
      map_id p := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
        simp [hS.down, fibreHom_id]
      map_comp {p p' p''} f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hU => by
        by_cases hS : p.1.Nonempty
        · have hT := hS.mono (leOfHom f.1)
          simp [hS, hT, fibreHom_comp hS hT hU.down (leOfHom f.1) (leOfHom g.1)]
        · by_cases hT : p'.1.Nonempty <;> simp [hS, hT] }

/-- The higher direct images on the Hilbert scheme of the smaller ideals. -/
def directImage (i : ℕ) (F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ) : Site {n + 1} ⥤ ModuleCat.{0} ℂ :=
  letI := frameOrder n
  (FinsetComplex.complex (cechSystem F)).homology i

end Supplements.HilbertKTheory

end
