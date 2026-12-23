/-
Actions on an algebra are left modules in the algebras.
-/
import Canon.Lemmas.ChainFactorization.ModuleBifunctors
import Canon.Lemmas.InfinityCat.Limits.TerminalEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Actions on an algebra as left modules in the algebras

Let `p : E ⟶ N(Fin_*)` be the envelope of an operad `O`: a part of `E` towards which every object
of `E` splits.  An action on an algebra `B`, a functor of the two envelopes that is symmetric
monoidal in each variable, is determined by its restriction to the operads themselves, which is a
bifunctor of operads.  So the actions on `B` are the left modules in the algebras over `O` that act
on `B` (Lurie, *Higher algebra*, 2.2.4.9), and the centres agree.

## Main results

* `FieldTheoryResults.DefectTriple.exists_moduleBifunctors_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The splitting of the families into their points, with values in the operad. -/
def splitToOperad : nerve ModuleFamily.{u} ⟶ (moduleOperad.{u} : SSet.{u}) :=
  Subcomplex.lift (nerveMap (split ⋙ splitInclusion))
    (range_le_fullSubcomplex _ fun _ => Function.bijective_id)

/-- The homotopy that puts the points back into their members keeps the operad. -/
theorem exists_splitHomotopy_restrict :
    ∃ K₁ : (moduleOperad.{u} : SSet.{u}) ⊗ Δ[1] ⟶ (moduleOperad.{u} : SSet.{u}),
      K₁ ≫ moduleOperad.ι = moduleOperad.ι ▷ Δ[1] ≫ nerveHomotopy splitCounit := by
  refine ⟨Subcomplex.lift (B := moduleOperad.{u})
    (moduleOperad.ι ▷ Δ[1] ≫ nerveHomotopy splitCounit)
    (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _⟩
  obtain ⟨v, t⟩ := x
  obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := Fin.exists_fin_two.1 ⟨ε, rfl⟩
  · refine (congrArg (fun z => Function.Bijective (nerveEquiv z).index)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_nerveHomotopy splitCounit.{u}) (op ⦋0⦌))
        v.1)).mpr ?_
    exact Function.bijective_id
  · refine (congrArg (fun z => Function.Bijective (nerveEquiv z).index)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_nerveHomotopy splitCounit.{u}) (op ⦋0⦌))
        v.1)).mpr ?_
    exact (vertex_mem_fullSubcomplex_iff _).1 v.2

/-- Two properties that agree on the vertices of a simplicial subset have the same full part
there. -/
theorem inf_fullSubcomplex_congr {X : SSet.{u}} {A : X.Subcomplex} {P P' : Set (X _⦋0⦌)}
    (h : ∀ x ∈ A.obj (op ⦋0⦌), x ∈ P ↔ x ∈ P') :
    A ⊓ InfinityCat.fullSubcomplex X P = A ⊓ InfinityCat.fullSubcomplex X P' := by
  ext d x
  exact and_congr_right fun hx => forall_congr' fun v => h _ (A.map v.op hx)

variable {E V O : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (j : O ⟶ E)

/-- The left modules in the algebras as maps on parts of the envelopes. -/
theorem moduleBifunctors_eq
    (hj : ∀ e, IsInertEdgeOver (j ≫ p) e ↔ IsCoCartesianEdge p (j.app _ e)) :
    moduleBifunctors (j ≫ p) q = fullSections q ((moduleOperad.ι ⊗ₘ j) ≫ smashProj moduleEnvelope p)
      {x | ∀ (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (e' : O _⦋1⦌),
        IsCoCartesianEdge moduleEnvelope (moduleOperad.ι.app _ e) →
          IsCoCartesianEdge p (j.app _ e') →
            IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ (e, e'))} := by
  refine inf_fullSubcomplex_congr fun x hx => forall_congr' fun e => forall_congr' fun e' => ?_
  have hxq : (homVertexEquiv _ V).symm x ≫ q = smashProj moduleOperad.proj (j ≫ p) := by
    refine (homVertexEquiv_symm_map_app _ _).symm.trans ?_
    rw [(vertex_mem_fibre_iff _ _ _).1 hx, Equiv.symm_apply_apply]
  rw [isInertEdgeOver_moduleOperad_iff, hj]
  refine imp_congr_right fun he => imp_congr_right fun he' => and_iff_right ?_
  exact (congrArg (fun f => NFin.IsInertEdge (f.app (op ⦋1⦌) (e, e'))) hxq).mpr
    (isInertEdge_smashProj _ _ ((isInertEdgeOver_moduleOperad_iff e).2 he).1 ((hj e').2 he').1)

/-- The fibre of the restriction of a map to a simplicial subset. -/
theorem exists_isIso_fibre {X Z : SSet.{u}} (A : X.Subcomplex) (f : X ⟶ Z) (z : Z _⦋0⦌) :
    ∃ φ : ((A ⊓ fibre f z : X.Subcomplex) : SSet.{u}) ⟶ (fibre (A.ι ≫ f) z : SSet.{u}),
      φ ≫ (fibre (A.ι ≫ f) z).ι ≫ A.ι = (A ⊓ fibre f z).ι ∧ IsIso φ := by
  have h : Subcomplex.range ((fibre (A.ι ≫ f) z).ι ≫ A.ι) ≤ A ⊓ fibre f z := by
    rintro d _ ⟨x, rfl⟩
    exact ⟨x.1.2, x.2⟩
  have h' : Subcomplex.range (Subcomplex.homOfLE (inf_le_left : A ⊓ fibre f z ≤ A)) ≤
      fibre (A.ι ≫ f) z := by
    rintro d _ ⟨x, rfl⟩
    exact x.2.2
  exact ⟨Subcomplex.lift _ h', rfl, Subcomplex.lift _ h, rfl, rfl⟩

/-- **The actions on an algebra are the left modules in the algebras that act on it**: if every
object of the envelope `E` splits towards the operad `O`, restriction to operads is an
equivalence. -/
theorem exists_moduleBifunctors_isEquivalence [Mono j] (hq : IsCoCartesianFibration q)
    (B : (FunTensor p q : SSet.{u}) _⦋0⦌)
    (hj : ∀ e, IsInertEdgeOver (j ≫ p) e ↔ IsCoCartesianEdge p (j.app _ e))
    (σE : E ⟶ O) (H : E ⊗ Δ[1] ⟶ E) (H₁ : O ⊗ Δ[1] ⟶ O) (hH₁ : H₁ ≫ j = j ▷ Δ[1] ≫ H)
    (hσ : ι₀ ≫ H = σE ≫ j) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (j.app _ (σE.app _ e))) :
    ∃ i : (algebraActions p q B : SSet.{u}) ⟶
        (fibre (moduleBifunctors.module (j ≫ p) q)
          (((MonoidalClosed.pre j).app V).app _ B.1) : SSet.{u}),
      i ≫ (fibre (moduleBifunctors.module (j ≫ p) q) _).ι ≫ (moduleBifunctors (j ≫ p) q).ι =
          (algebraActions p q B).ι ≫ (MonoidalClosed.pre (moduleOperad.ι ⊗ₘ j)).app V ∧
        IsEquivalence i := by
  have hB : homVertexEquiv O V (j ≫ (homVertexEquiv E V).symm B.1) =
      ((MonoidalClosed.pre j).app V).app _ B.1 := by
    rw [← Equiv.eq_symm_apply, homVertexEquiv_symm_pre_app]
  have e : restrictedActions p q moduleOperad.{u}.ι moduleOperad.module j
      ((homVertexEquiv E V).symm B.1) = moduleBifunctors (j ≫ p) q ⊓ fibre ((MonoidalClosed.pre
        (lift (SSet.const moduleOperad.module) (𝟙 O))).app V)
          (((MonoidalClosed.pre j).app V).app _ B.1) := by
    rw [moduleBifunctors_eq p q j hj, ← hB]
  obtain ⟨K₁, hK₁⟩ := exists_splitHomotopy_restrict.{u}
  have h := exists_restrictedActions_isEquivalence p q moduleOperad.{u}.ι
    moduleOperad.module j hq B splitToOperad (nerveHomotopy splitCounit) K₁ hK₁
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) isCoCartesianEdge_splitHomotopy
    (fun _ => isCoCartesianEdge_nerveMap_split) rfl lift_const_splitHomotopy σE H H₁ hH₁ hσ hH
    hHc hσc
  rw [e] at h
  obtain ⟨i, hi, hie⟩ := h
  obtain ⟨φ, hφ, hφi⟩ := exists_isIso_fibre (moduleBifunctors (j ≫ p) q) ((MonoidalClosed.pre
    (lift (SSet.const moduleOperad.module) (𝟙 O))).app V) (((MonoidalClosed.pre j).app V).app _ B.1)
  have := hie.2.1
  exact ⟨i ≫ φ, (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hφ).trans hi),
    hie.comp (isEquivalence_of_isIso φ)⟩

end FieldTheoryResults.DefectTriple

end
