import Canon.Lemmas.ClassicalLanglands.Koszul.FreeComplex
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalArrows

/-!
# Koszul complexes in the derived category

The Koszul complex of commuting elements on the free module is an object of the derived category.
The arrows from it to a complex are the cohomology of the total complex of the elements.

## Main definitions and results

* `Koszul.freeObject`
* `Koszul.exists_totalArrow`
-/

noncomputable section

universe w u

open CategoryTheory DerivedCategory CochainComplex.HomComplex
open ComplexShape (embeddingDownNat)
open SatakeTheory.CoarseFunctor.Detect SatakeTheory.CoarseFunctor.Spencer

namespace Koszul

variable {n : ℕ} {D : Type u} [Ring D] (v : Fin n → D) (hv : ∀ i j, Commute (v i) (v j))

section Cochains

variable (K : CochainComplex (ModuleCat.{u} D) ℤ) (d : ℤ)

/-- The part of degree `d` of the maps from the Koszul complex to a complex that a cochain gives. -/
def totalCochain : (Finset (Fin n) → sumObj K) →+
    Cochain ((freeComplex v hv).extend embeddingDownNat) K d :=
  AddMonoidHom.mk' (fun a => toCochain _ K d (toFamily v hv a)) fun a b => by
    ext i j hij : 1
    rcases lt_or_ge 0 i with hi | hi
    · exact ((freeComplex v hv).isZero_extend_X embeddingDownNat i (by simp; omega)).eq_of_src _ _
    · obtain ⟨p, hi⟩ : ∃ p, embeddingDownNat.f p = i := ⟨(-i).toNat, by simp; omega⟩
      have h : toFamily v hv (a + b) p = toFamily v hv a p + toFamily v hv b p :=
        ModuleCat.hom_ext (LinearMap.ext fun (c : chains n D p) => pairing_add a b c.1)
      rw [Cochain.add_v, toCochain_v _ hi, toCochain_v _ hi, toCochain_v _ hi, h,
        Preadditive.add_comp, Preadditive.comp_add]

variable {K}

theorem totalCochain_apply (a : Finset (Fin n) → sumObj K) :
    totalCochain v hv K d a = toCochain _ K d (toFamily v hv a) :=
  rfl

/-- The maps that a part of a cochain gives are a part of the maps that the cochain gives. -/
theorem toFamily_totalPart (a : Finset (Fin n) → sumObj K) :
    toFamily v hv (totalPart (sumProj K) d a) =
      ofCochain (freeComplex v hv) K d (totalCochain v hv K d a) := by
  funext p
  have hi : embeddingDownNat.f p = -p := by simp
  rw [totalCochain_apply, ofCochain_eq _ hi (neg_add_eq_sub _ d), toCochain_v _ hi, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : chains n D p) => ?_)
  refine (toFamily_apply v hv _ c).trans (.trans ?_
    (congrArg (sumπ K (d - p) ≫ sumι K (d - p)).hom (toFamily_apply v hv a c)).symm)
  rw [pairing_apply, pairing_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, map_smul]
  by_cases ht : t.card + p = n
  · have h1 : tᶜ.card = p := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [totalPart_apply, h1]
    rfl
  · rw [mem_chains.1 c.2 t ht, zero_smul, zero_smul]

theorem δ_totalCochain {m : ℤ} (h : d + 1 = m) (a : Finset (Fin n) → sumObj K) :
    δ d m (totalCochain v hv K d a) =
      m.negOnePow • totalCochain v hv K m (total (sumDelta K) (sumOp K v) a) := by
  rw [totalCochain_apply, δ_toCochain h, familyDiff_toFamily, totalCochain_apply]

end Cochains

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)]

/-- The Koszul complex of commuting elements on the free module, in the derived category. -/
def freeObject : DerivedCategory (ModuleCat.{u} D) :=
  Q.obj ((freeComplex v hv).extend embeddingDownNat)

/-- **The arrows from the Koszul complex** to the translates of a complex are the classes of the
cocycles of its total complex, naturally in the complex. -/
theorem exists_totalArrow (d : ℤ) :
    ∃ θ : ∀ K : CochainComplex (ModuleCat.{u} D) ℤ,
        LinearMap.ker (total (sumDelta K) (sumOp K v)) →+ (freeObject v hv ⟶ (Q.obj K)⟦d⟧),
      (∀ K, Function.Surjective (θ K)) ∧
      (∀ K a, θ K a = 0 ↔ ∃ c, total (sumDelta K) (sumOp K v) c = totalPart (sumProj K) d a) ∧
      ∀ ⦃K K' : CochainComplex (ModuleCat.{u} D) ℤ⦄ (u : K ⟶ K')
        (a : LinearMap.ker (total (sumDelta K) (sumOp K v)))
        (a' : LinearMap.ker (total (sumDelta K') (sumOp K' v))),
        (∀ t i, sumπ K' i (a'.1 t) = u.f i (sumπ K i (a.1 t))) →
          θ K' a' = θ K a ≫ (Q.map u)⟦d⟧' := by
  have hδ (K) (a : LinearMap.ker (total (sumDelta K) (sumOp K v))) :
      δ d (d + 1) (totalCochain v hv K d a) = 0 := by
    rw [δ_totalCochain v hv d rfl, LinearMap.mem_ker.1 a.2, map_zero, smul_zero]
  have hb (K : CochainComplex (ModuleCat.{u} D) ℤ) := bijective_toFamily v hv (K := sumObj K)
  refine ⟨fun K => (cocycleArrow _ K d).comp (AddMonoidHom.mk' (fun a =>
    Cocycle.mk _ _ rfl (hδ K a)) fun a b => Subtype.ext (map_add (totalCochain v hv K d) a.1 b.1)),
      fun K => ?_, fun K a => ?_, fun K K' u a a' h => ?_⟩
  · refine surjective_cocycleArrow.comp fun z => ?_
    obtain ⟨b, hb'⟩ := (hb K).2 (ofCochain _ K d z)
    refine ⟨⟨b, (hb K).1 ?_⟩, Subtype.ext ?_⟩
    · rw [← familyDiff_toFamily, hb', familyDiff_ofCochain rfl, Cocycle.δ_eq_zero, smul_zero,
        ofCochain_zero, toFamily_zero]
    · exact (congrArg (toCochain _ K d) hb').trans (toCochain_ofCochain _)
  · refine (cocycleArrow_eq_zero_iff.trans
      (mem_coboundaries_iff _ (d - 1) (sub_add_cancel d 1))).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨c, hc⟩ := (hb K).2 (ofCochain _ K (d - 1) (d.negOnePow • y))
      refine ⟨c, (hb K).1 ?_⟩
      rw [← familyDiff_toFamily, hc, familyDiff_ofCochain (sub_add_cancel d 1), δ_units_smul, hy,
        smul_smul, Int.units_mul_self, one_smul, toFamily_totalPart]
      rfl
    · rintro ⟨c, hc⟩
      refine ⟨d.negOnePow • totalCochain v hv K (d - 1) c, ?_⟩
      rw [δ_units_smul, δ_totalCochain v hv _ (sub_add_cancel d 1), smul_smul, Int.units_mul_self,
        one_smul, hc, totalCochain_apply, toFamily_totalPart, toCochain_ofCochain]
      rfl
  · refine Eq.trans ?_ (cocycleArrow_postcomp _ u)
    refine congrArg (cocycleArrow _ K' d) (Subtype.ext ?_)
    ext i j hij : 1
    rcases lt_or_ge 0 i with hi | hi
    · exact ((freeComplex v hv).isZero_extend_X embeddingDownNat i (by simp; omega)).eq_of_src _ _
    · obtain ⟨p, hi⟩ : ∃ p, embeddingDownNat.f p = i := ⟨(-i).toNat, by simp; omega⟩
      refine (toCochain_v _ hi hij).trans (.trans ?_ ((Cochain.comp_zero_cochain_v _ _ _ _ _).trans
        (congr($(toCochain_v _ hi hij) ≫ $(Cochain.ofHom_v u j)))).symm)
      rw [Category.assoc, Category.assoc]
      refine congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext fun (c : chains n D p) => ?_))
      refine (congrArg (sumπ K' j).hom (toFamily_apply v hv a'.1 c)).trans (.trans ?_
        (congrArg (sumπ K j ≫ u.f j).hom (toFamily_apply v hv a.1 c)).symm)
      rw [pairing_apply, pairing_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_zsmul, map_zsmul, map_smul, map_smul]
      exact congrArg (_ • _ • ·) (h tᶜ j)

end Koszul

end
