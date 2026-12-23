import Canon.Lemmas.Algebra.Homology.FiniteTotal
import Canon.Lemmas.Algebra.Homology.RowBicomplex
import Canon.Lemmas.Algebra.Homology.TotalColumns
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Complexes resolved by bicomplexes, read through an additive functor

Let `K` be a bicomplex with second degrees in `[a₀, 0]` and `G` an additive functor to abelian
groups. A map from a complex `L` to `G` of the total complex of `K` through row `0` is a
quasi-isomorphism as soon as each `G K^{p,•}` resolves `L^p`.

## Main results

* `HomologicalComplex₂.quasiIso_of_topRow`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe w v u

namespace HomologicalComplex₂

variable {B : Type u} [Category.{v} B] [Preadditive B] (G : B ⥤ Ab.{w}) [G.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- A map through row `0` into `G` of a total complex is a quasi-isomorphism if the columns
resolve the terms of its source. -/
theorem quasiIso_of_topRow (K : HomologicalComplex₂ B (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]
    (a₀ : ℤ) (hK : ∀ p q, (q < a₀ ∨ 0 < q) → IsZero ((K.X p).X q))
    {L : CochainComplex Ab.{w} ℤ} (φ : L ⟶ (G.mapHomologicalComplex (up ℤ)).obj (K.total (up ℤ)))
    (ha₀ : a₀ ≤ 0) (ψ : ∀ p, L.X p ⟶ G.obj ((K.X p).X 0))
    (hψ : ∀ p, ψ p ≫ G.map ((K.d p (p + 1)).f 0) = L.d p (p + 1) ≫ ψ (p + 1))
    (hφ : ∀ p, φ.f p = ψ p ≫ G.map (K.ιTotal (up ℤ) p 0 p (add_zero p)))
    (hq : ∀ p (χ : (HomologicalComplex.single Ab.{w} (up ℤ) 0).obj (L.X p) ⟶
        (G.mapHomologicalComplex (up ℤ)).obj (K.X p)),
      χ.f 0 = (HomologicalComplex.singleObjXSelf (up ℤ) 0 (L.X p)).hom ≫ ψ p → QuasiIso χ) :
    QuasiIso φ := by
  have hz : ∀ p l, (up ℤ).Rel 0 l →
      ψ p ≫ ((G.mapHomologicalComplex (up ℤ)).obj (K.X p)).d 0 l = 0 := fun p l hl =>
    (G.map_isZero (hK p l (Or.inr (by change (0 : ℤ) + 1 = l at hl; omega)))).eq_of_tgt _ _
  let τ : ∀ p, (HomologicalComplex.single Ab.{w} (up ℤ) 0).obj (L.X p) ⟶
      (G.mapHomologicalComplex (up ℤ)).obj (K.X p) := fun p =>
    HomologicalComplex.mkHomFromSingle (ψ p) (hz p)
  have hτ : ∀ p, (τ p).f 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (L.X p)).hom ≫ ψ p := fun p =>
    HomologicalComplex.mkHomFromSingle_f (K := (G.mapHomologicalComplex (up ℤ)).obj (K.X p))
      (ψ p) (hz p)
  let Ψ : (ofRow Ab.{w}).obj L ⟶ mapEntries G K :=
    { f := τ
      comm' := fun p p' hp => by
        obtain rfl : p + 1 = p' := hp
        refine HomologicalComplex.from_single_hom_ext ?_
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
        change (τ p).f 0 ≫ G.map ((K.d p (p + 1)).f 0) =
          ((HomologicalComplex.single Ab.{w} (up ℤ) 0).map (L.d p (p + 1))).f 0 ≫ (τ (p + 1)).f 0
        rw [hτ, hτ, HomologicalComplex.single_map_f_self, Category.assoc, hψ, Category.assoc,
          Category.assoc, Iso.inv_hom_id_assoc] }
  have : QuasiIso (total.map Ψ (up ℤ)) :=
    quasiIso_total_map_of_columns_bounded_below Ψ a₀
      (fun p q hq => isZero_ofRow_X_X L p q (by omega))
      (fun p q hq => G.map_isZero (hK p q (Or.inl hq))) fun p => hq p (τ p) (hτ p)
  have := isIso_totalMapComparison_of_finite K G fun n =>
    ⟨Finset.Icc n (n - a₀), fun p hp => hK p (n - p) (by
      rw [Finset.mem_Icc] at hp
      omega)⟩
  have h : φ = (totalOfRowIso L).inv ≫ total.map Ψ (up ℤ) ≫ totalMapComparison G K := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    rw [hφ, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    change _ = ((HomologicalComplex.singleObjXSelf (up ℤ) 0 (L.X n)).inv ≫
      ((ofRow Ab.{w}).obj L).ιTotal (up ℤ) n 0 n (add_zero n)) ≫ _
    rw [Category.assoc, ιTotal_map_assoc, ι_totalMapComparison_f]
    change _ = _ ≫ (τ n).f 0 ≫ _
    rw [hτ, Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end HomologicalComplex₂
