import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.HornExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Slices

/-!
# Changing a section on a simplicial subset to an equivalent one

A section is equivalent to one which takes on a simplicial subset any values equivalent to its
own there.

## Main results

* `Canon.NerveSection.exists_isEquivalentTo_of_mono`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {A X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

theorem const_zero_of_mem_horn {k : SimplexCategoryᵒᵖ} {b : (Δ[1] : SSet.{0}).obj k}
    (h : b ∈ (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).obj k) :
    b = SSet.stdSimplex.const 1 0 k := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  by_contra hi
  rw [SSet.mem_horn_iff] at h
  refine h (Set.eq_univ_of_forall fun j ↦ ?_)
  fin_cases j
  · exact Or.inr rfl
  · exact Or.inl ⟨i, Fin.eq_one_of_ne_zero _ hi⟩

/-- **A section may be changed on a simplicial subset to equivalent values.** -/
theorem exists_isEquivalentTo_of_mono (hF : ∀ c, SSet.Quasicategory (F.obj c)) (φ : A ⟶ X)
    [Mono φ] (s : NerveSection p F) (B : NerveSection (φ ≫ p) F)
    (h : (s.pullback φ).IsEquivalentTo B.app) :
    ∃ t : NerveSection p F, s.IsEquivalentTo t.app ∧
      ∀ {m : SimplexCategoryᵒᵖ} (c : A.obj m), t.app (φ.app m c) = B.app c := by
  obtain ⟨H, hH₀, hH₁, hH⟩ := h
  let K : (Δ[1] : SSet.{0}).Subcomplex := Λ[1, 0]
  obtain ⟨w, hu, hv, -⟩ := NerveSection.exists_section_unionProd (φ := φ) (K := K)
    (s.pullback (fst X (K : SSet.{0}))) H fun {k} x b ↦ by
      have e : ((x, b.1) : (A ⊗ (Δ[1] : SSet.{0})).obj k) =
          (x, SSet.stdSimplex.const 1 0 k) := Prod.ext rfl (const_zero_of_mem_horn b.2)
      exact eq_of_heq (((heq_of_eq (hH₀ x)).symm).trans (NerveSection.app_congr_heq H e.symm))
  have hw : ∀ z : ((SSet.Subcomplex.range φ).unionProd K : SSet) _⦋1⦌,
      (∃ a, z.1.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (w.app z)) := by
    rintro ⟨⟨x, b⟩, hz⟩ ⟨a, ha'⟩
    have ha : x = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a := ha'
    clear ha'
    rcases hz with hz | ⟨⟨y, hy⟩, -⟩
    · rw [hu ((x, ⟨b, hz.2⟩) : (X ⊗ (K : SSet.{0})).obj _)]
      obtain rfl : x = _ := ha
      exact NerveSection.isEquivalenceEdge_app_degenerate s a
    · have hy₁ : φ.app _ y = x := hy
      have hy' : y = A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y) := by
        refine (mono_iff_injective (φ.app (op ⦋1⦌))).1 inferInstance ?_
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy₁, ha]
        exact (congrArg (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
          ((RelativeExtension.map_op_map_op _ _ a).trans
            ((congrArg (fun φ ↦ X.map φ a) (congrArg Quiver.Hom.op
              (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
                (X.map_id_apply _ a)))).symm
      subst hy₁
      rw [hv ((y, b) : (A ⊗ (Δ[1] : SSet.{0})).obj _)]
      refine NerveSection.isEquivalenceEdge_app_congr (s := H)
        (congrArg (fun y' ↦ ((y', b) : (A ⊗ (Δ[1] : SSet.{0})) _⦋1⦌))
          hy'.symm) ?_
      rcases NerveSection.interval_edge_cases b with rfl | ⟨i, rfl⟩
      · exact hH _
      · exact NerveSection.isEquivalenceEdge_app_degenerate H
          ((A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y,
            SSet.stdSimplex.const 1 i _) : (A ⊗ (Δ[1] : SSet.{0})) _⦋0⦌)
  obtain ⟨T, hT, hTe⟩ := NerveSection.exists_extension_horn (n := 0) (i := 0) hF w hw
  have hzero : ∀ m, SSet.stdSimplex.const 1 0 m ∈ K.obj m := fun m ↦ by
    rw [SSet.mem_horn_iff]
    exact fun hu ↦ by
      obtain ⟨i, hi⟩ | h' := hu.ge (Set.mem_univ (1 : Fin 2))
      · exact absurd (show (0 : Fin 2) = 1 from hi) (by decide)
      · exact absurd h' (by decide)
  refine ⟨T.atParam (SSet.stdSimplex.obj₀Equiv.symm 1), ⟨T, fun {m} x ↦ ?_, fun _ ↦ rfl,
    fun x ↦ hTe _ ⟨x, rfl⟩⟩, fun {m} c ↦ ?_⟩
  · exact (hT ⟨(x, SSet.stdSimplex.const 1 0 m), Or.inl ⟨trivial, hzero m⟩⟩).trans
      (hu ((x, ⟨SSet.stdSimplex.const 1 0 m, hzero m⟩) :
        (X ⊗ (K : SSet.{0})).obj m))
  · exact ((hT ⟨(φ.app m c, SSet.stdSimplex.const 1 1 m),
      Or.inr ⟨⟨c, rfl⟩, trivial⟩⟩).trans
        (hv ((c, SSet.stdSimplex.const 1 1 m) :
          (A ⊗ (Δ[1] : SSet.{0})).obj m))).trans (hH₁ c)


end Canon.NerveSection
