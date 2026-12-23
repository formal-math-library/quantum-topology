import Canon.Lemmas.DerivedGeometry.IndCoherent.Compact
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionTStructure

/-!
# The theorem on ind-coherent sheaves, from its inputs on quasi-coherent sheaves

For an Ind-completion `j` of the coherent sheaves of `Z` and a colimit preserving extension `Ψ` of
their inclusion, all clauses of the theorem follow from facts on quasi-coherent sheaves alone: a
t-structure with the connective sheaves as connective part, detected by homological functors, for
which coherent sheaves are bounded, closed under truncation, small up to isomorphism, tested on
finitely many elements and hit every element of a bounded below object; and the criterion for the
coherent sheaves to be exactly the compact ones.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.Prestack.indCoherentSheaves_clauses`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  [HasShift (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [LocallySmall.{u} (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [LocallySmall.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]

/-- The clauses of the theorem on ind-coherent sheaves, from facts on quasi-coherent sheaves. -/
theorem indCoherentSheaves_clauses
    (φ : SuspensionIso (indCoherentSheaves Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
    (hdist' : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hC : IsStableCategory (indCoherentSheaves Z : SSet.{u + 1}))
    (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hcC : SSet.IsCocomplete.{u} (indCoherentSheaves Z : SSet.{u + 1}))
    (hcD : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}))
    {ι : Type u} (g : ι → (coherentSheaves Z) _⦋0⦌)
    (hg : ∀ s ∈ coherentObjects Z, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s))
    (hne : (coherentObjects Z).Nonempty) {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    (hconn : connectiveSheaves Z = {y | t.le 0 (hoObj y)})
    {β : Type*} (h : β → (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⥤ AddCommGrpCat.{v})
    [∀ b, (h b).IsHomological]
    (hle : ∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧)))
    (hge : ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)))
    (hsupp : ∀ b (J : Type u) (Y : J → (hoFunctor.obj (QCoh Z : SSet.{u + 1})))
      (x : (h b).obj (∐ Y)),
      ∃ s : Finset J, x = ∑ i ∈ s, (h b).map (CompactLocalizing.proj Y i ≫ Sigma.ι Y i) x)
    (htrunc : ∀ s ∈ coherentObjects Z, ∀ n : ℤ, ∃ s₁ ∈ coherentObjects Z,
      ∃ s₂ ∈ coherentObjects Z, ∃ (a : hoObj s₁ ⟶ hoObj s) (b : hoObj s ⟶ hoObj s₂)
        (c : hoObj s₂ ⟶ (hoObj s₁)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang _ ∧
          t.le n (hoObj s₁) ∧ t.ge (n + 1) (hoObj s₂))
    (hbdd : ∀ s ∈ coherentObjects Z, ∃ a b : ℤ, t.ge a (hoObj s) ∧ t.le b (hoObj s))
    (hfin : ∀ s ∈ coherentObjects Z, t.le 0 (hoObj s) → t.ge 0 (hoObj s) →
      ∃ E : Finset (Σ b, (h b).obj (hoObj s)), ∀ Y, t.le 0 Y → t.ge 0 Y →
        ∀ f : hoObj s ⟶ Y, (∀ p ∈ E, (h p.1).map f p.2 = 0) → f = 0)
    (hsurj : ∀ Y (m : ℤ), t.ge m Y → ∀ b (y : (h b).obj Y), ∃ s ∈ coherentObjects Z,
      ∃ (f : hoObj s ⟶ Y) (z : (h b).obj (hoObj s)), (h b).map f z = y)
    {R : Prop}
    (hR : (∀ s ∈ coherentObjects Z, SSet.IsCardinalCompact.{u} Cardinal.aleph0 s) →
      (∀ y, SSet.IsCardinalCompact.{u} Cardinal.aleph0 y →
        ∃ s ∈ coherentObjects Z, Nonempty (hoObj s ≅ hoObj y)) → R)
    (hcompact : R → ∀ s ∈ coherentObjects Z, SSet.IsCardinalCompact.{u} Cardinal.aleph0 s)
    (hdet : R → ∀ Y, (∀ s ∈ coherentObjects Z, ∀ f : hoObj s ⟶ Y, f = 0) → IsZero Y)
    (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
    (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1}))
    (hj : InfinityCat.IsIndCompletion.{u} j) (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
    (hψ : SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z)) :
    let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z}
    let Q := InfinityCat.rightOrthogonal (indCoherentSheaves Z : SSet.{u + 1}) P
    let Q' := InfinityCat.rightOrthogonal (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
    (∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
      ∃ a, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) a) ≅ SSet.hoObj x)) ∧
    InfinityCat.IsTStructure (indCoherentSheaves Z : SSet.{u + 1}) P Q ∧
    InfinityCat.IsTExact Ψ P Q (connectiveSheaves Z) Q' ∧
    InfinityCat.IsClosedUnderFilteredColimits.{u} (indCoherentSheaves Z : SSet.{u + 1}) Q ∧
    (∀ n : ℤ, InfinityCat.IsEquivalenceBetween Ψ
      (InfinityCat.coconnectiveUpTo (indCoherentSheaves Z : SSet.{u + 1}) Q (-n))
      (InfinityCat.coconnectiveUpTo (QCoh Z : SSet.{u + 1}) Q' (-n))) ∧
    (InfinityCat.IsEquivalence Ψ ↔ R) := by
  let C : SSet.QCat.{u + 1} := ⟨(indCoherentSheaves Z : SSet.{u + 1}), hj.snd.fst⟩
  let D : SSet.QCat.{u + 1} := ⟨(QCoh Z : SSet.{u + 1}), quasicategory_qcoh Z⟩
  let F : C ⟶ D := ObjectProperty.homMk Ψ
  have hcpt := isCardinalCompact_iff_exists_coherent hj hψ
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := @InfinityCat.indCompletion_tStructure C D
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hdist ψ hdist' hC hD hcC hcD (coherentObjects Z) _ j hj F hΨ
    hψ (fun x hx => (hcpt x).1 hx) ι g hg hne t hconn β h _ hle hge hsupp htrunc hbdd hfin hsurj
  exact ⟨hcpt, h₁, h₂, h₃, h₄, fun he => hR (h₆ he).1 (h₆ he).2,
    fun hr => h₅ (hcompact hr) (hdet hr)⟩

end DerivedGeometry.Prestack

end
