/-
Transformations given member by member, inverted when they are inverted on single members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.FamilyNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Tensor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence

/-!
# Transformations given member by member

A natural transformation of functors of objects that keep embeddings disjoint acts member by
member on families.  After a family of maps to a symmetric monoidal ∞-category sending the
projections to members to coCartesian edges, it is invertible as soon as it is at single members.

See more: Lurie, *Higher algebra*, 2.1.1.14 and 2.4.1.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.memberwiseNatTrans`: the transformation of functors of families.
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_memberwise`: the two maps agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {A : Type (u + 1)} [Category.{u} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)]
  {U : A ⥤ Type u} {hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {B : Type (u + 1)} [Category.{u} B] [∀ X Y : B, TopologicalSpace (X ⟶ Y)]
  {U' : B ⥤ Type u} {hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G₀ G₁ : A ⥤ B} (hinj : ∀ {X Y : B} (f : X ⟶ Y), Function.Injective (U'.map f))
  (h₀ : KeepsDisjoint U U' G₀) (h₁ : KeepsDisjoint U U' G₁) (μ : G₀ ⟶ G₁)

/-- A natural transformation acting member by member on families. -/
def memberwiseNatTrans :
    familyFunctor (hC := hA) (hC' := hB) h₀ ⟶ familyFunctor (hC := hA) (hC' := hB) h₁ where
  app X := memberwise (Y := familyObj G₁ X) hinj fun i => μ.app (X.2 i)
  naturality X Y F := Subtype.ext <| funext fun i => by
    rcases hF : F.1 i with c | ⟨j, f⟩
    · exact (congrArg (Fam.compComponent · _) (congrArg (componentMap G₀) hF)).trans
        (Fam.compComponent_inr_of_eq_inl _ (congrArg (componentMap G₁) hF)).symm
    · refine (congrArg (Fam.compComponent · _) (congrArg (componentMap G₀) hF)).trans
        (Eq.trans ?_
          (Fam.compComponent_inr_of_eq_inr _ (congrArg (componentMap G₁) hF)).symm)
      exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component
        (familyObj (U' := U') (hC' := hB) G₀ X) (familyObj G₁ Y) i)) (μ.naturality f)

/-- The image of the projection to a member is the projection to its image. -/
theorem familyFunctor_map_memberHom {G : A ⥤ B} (h : KeepsDisjoint U U' G) (X : Fam U hA)
    (i : Fin X.1) :
    (familyFunctor (hC' := hB) h).map (Fam.memberHom X i) =
      Fam.memberHom (familyObj G X) i := by
  refine Subtype.ext (funext fun (k : Fin X.1) => ?_)
  change componentMap G ((Fam.memberHom X i).1 k) = (Fam.memberHom (familyObj G X) i).1 k
  rcases eq_or_ne k i with rfl | hk
  · refine (congrArg (componentMap G) (Fam.memberHom_apply_self X k)).trans
      (Eq.trans ?_ (Fam.memberHom_apply_self (familyObj G X) k).symm)
    exact congrArg (fun g => (Sum.inr ⟨0, g⟩ : Fam.Component (familyObj G X)
      (Fam.singleObj U' hB (G.obj (X.2 k))) k)) (G.map_id _)
  · exact (congrArg (componentMap G) (Fam.memberHom_apply_of_ne X hk)).trans
      (Fam.memberHom_apply_of_ne (familyObj G X) hk).symm

variable (c₀ : ∀ X Y : A, Continuous fun f : X ⟶ Y => G₀.map f)
  (c₁ : ∀ X Y : A, Continuous fun f : X ⟶ Y => G₁.map f)

/-- **A transformation given member by member becomes a natural equivalence after a family of
maps that send the projections to members to coCartesian edges and invert it at single
members.** -/
theorem areNaturallyEquivalentOver_of_memberwise {L V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q) (F : OperadicNerve U' hB ⊗ L ⟶ V)
    (hF : F ≫ q = fst _ _ ≫ proj U' hB)
    (hρ : ∀ (Y : Fam U' hB) (i : Fin Y.1) (l : L _⦋0⦌),
      IsCoCartesianEdge q (F.app _ ((edge (Fam.memberHom Y i), L.σ 0 l) :
        (OperadicNerve U' hB ⊗ L : SSet.{u + 1}) _⦋1⦌)))
    (hμ : ∀ (a : A) (l : L _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (F.app _ ((edge (singleHom (hC := hB) U' hinj (μ.app a)),
        L.σ 0 l) : (OperadicNerve U' hB ⊗ L : SSet.{u + 1}) _⦋1⦌)))) :
    AreNaturallyEquivalentOver q (operadicNerveMap (hC := hA) (hC' := hB) h₀ c₀ ▷ L ≫ F)
      (operadicNerveMap (hC := hA) (hC' := hB) h₁ c₁ ▷ L ≫ F) := by
  have : IsSymmetricMonoidal q := hq
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let g₀ := continuous_familyFunctor_map (hC := hA) (hC' := hB) h₀ c₀
  let g₁ := continuous_familyFunctor_map (hC := hA) (hC' := hB) h₁ c₁
  let η := memberwiseNatTrans (hA := hA) (hB := hB) hinj h₀ h₁ μ
  let H := famNerveHomotopy g₀ g₁ η
  let T : (OperadicNerve U hA ⊗ L) ⊗ Δ[1] ⟶ (OperadicNerve U hA ⊗ Δ[1]) ⊗ L :=
    lift (lift (fst _ _ ≫ fst _ L) (snd _ _)) (fst _ _ ≫ snd _ L)
  let h := T ≫ H ▷ L ≫ F
  have hH : H ≫ proj U' hB = fst _ _ ≫ proj U hA := by
    have e₀ : famNerveMap g₀ ≫ proj U' hB = proj U hA ≫ indexMap (𝟭 FinPtd.{u + 1}) := by
      rw [indexMap_id, Category.comp_id]
      exact operadicNerveMap_comp_proj h₀ c₀
    have e₁ : famNerveMap g₁ ≫ proj U' hB = proj U hA ≫ indexMap (𝟭 FinPtd.{u + 1}) := by
      rw [indexMap_id, Category.comp_id]
      exact operadicNerveMap_comp_proj h₁ c₁
    rw [famNerveHomotopy_comp_proj g₀ g₁ η (𝟙 (𝟭 FinPtd.{u + 1})) e₀ e₁
      (fun X => (proj_app_edge _).trans rfl), indexHomotopy_id, whiskerRight_fst_assoc,
      indexMap_id, Category.comp_id]
  have hh : h ≫ q = fst _ _ ≫ fst _ L ≫ proj U hA := by
    simp only [h, Category.assoc, hF, whiskerRight_fst_assoc, hH]
    rfl
  have e₀ : ι₀ ≫ h = operadicNerveMap (hC := hA) (hC' := hB) h₀ c₀ ▷ L ≫ F := by
    rw [show operadicNerveMap (hC := hA) (hC' := hB) h₀ c₀ = ι₀ ≫ H from
      (ι₀_famNerveHomotopy g₀ g₁ η).symm]
    rfl
  have e₁ : ι₁ ≫ h = operadicNerveMap (hC := hA) (hC' := hB) h₁ c₁ ▷ L ≫ F := by
    rw [show operadicNerveMap (hC := hA) (hC' := hB) h₁ c₁ = ι₁ ≫ H from
      (ι₁_famNerveHomotopy g₀ g₁ η).symm]
    rfl
  refine areNaturallyEquivalentOver_of_transformation h e₀ e₁ ?_ fun z => ?_
  · refine hh.trans ?_
    rw [Category.assoc, hF, whiskerRight_fst_assoc, operadicNerveMap_comp_proj]
  · obtain ⟨v, l⟩ := z
    obtain ⟨X, rfl⟩ : ∃ X, vertex X = v := ⟨family v, vertex_family v⟩
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (track h (vertex X, l)))
      (yonedaEquiv_component_eq_track h _).symm
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2
      (isEquivalenceEdge_track_of_forall_rho (f := fst _ L ≫ proj U hA)
        hh ((vertex X, l) : (OperadicNerve U hA ⊗ L : SSet.{u + 1}) _⦋0⦌)
        (proj_app_vertex X) fun i => ?_))
    refine ⟨(edge (Fam.memberHom X i), L.σ 0 l), Prod.ext (δ_one_edge _) ?_, ?_, ?_, ?_, ?_⟩
    · exact δ_comp_σ_succ_apply (S := L) (0 : Fin 1) l
    · exact proj_app_memberHom X rfl i
    · rw [e₀]
      refine cast (congrArg (fun e => IsCoCartesianEdge q (F.app _
        ((e, L.σ 0 l) : (OperadicNerve U' hB ⊗ L : SSet.{u + 1}) _⦋1⦌))) ?_)
        (hρ (familyObj G₀ X) i l)
      exact ((famNerveMap_app_edge g₀ _).trans
        (congrArg edge (familyFunctor_map_memberHom h₀ X i))).symm
    · rw [e₁]
      refine cast (congrArg (fun e => IsCoCartesianEdge q (F.app _
        ((e, L.σ 0 l) : (OperadicNerve U' hB ⊗ L : SSet.{u + 1}) _⦋1⦌))) ?_)
        (hρ (familyObj G₁ X) i l)
      exact ((famNerveMap_app_edge g₁ _).trans
        (congrArg edge (familyFunctor_map_memberHom h₁ X i))).symm
    · refine cast (congrArg (fun p : (OperadicNerve U' hB ⊗ L : SSet.{u + 1}) _⦋1⦌ =>
        IsEquivalenceEdge_o (Edge.mk' (F.app _ p))) (Prod.ext ?_ ?_)) (hμ (X.2 i) l)
      · refine Eq.trans ?_ (famNerveHomotopy_app_edge g₀ g₁ η
          ((OperadicNerve U hA).δ 0 (edge (Fam.memberHom X i)))).symm
        rw [δ_zero_edge, family_vertex]
        exact congrArg edge (Subtype.ext (funext fun k => by
          obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl))
      · exact (congrArg (L.σ 0) (δ_comp_σ_self_apply (S := L) (0 : Fin 1) l)).symm

end FieldTheoryResults.DefectTriple

end
