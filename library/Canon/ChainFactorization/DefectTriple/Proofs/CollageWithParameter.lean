/-
The forgetting of sides and the splitting into single cubes with a parameter.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction
import Canon.ChainFactorization.DefectTriple.Proofs.KanFamily
import Canon.ChainFactorization.DefectTriple.Proofs.TrackPropagation

/-!
# Families on the collage and on the families of cubes

A family on the collage that sends the edges from numbers of cubes to their families to coCartesian
edges is its restriction to families of pieces, and two families of algebras over the little cubes
that agree on the numbers of cubes agree.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_upToFrOp_parameter`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_cubeFamilies_parameter`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology FactorizationHomology.CubeCollage

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The homotopy on the collage from the identity to forgetting the sides. -/
abbrev collagePrism (n : ℕ) : collage.{u} n ⊗ Δ[1] ⟶ collage.{u} n :=
  upCylinder (CubeCollage.nerve n) ≫ SSet.uliftFunctor.map (forgetPrism n)

/-- The homotopy on the collage starts at the identity. -/
theorem ι₀_collagePrism (n : ℕ) : ι₀ ≫ collagePrism.{u} n = 𝟙 _ := by
  refine Eq.trans ?_ ((congrArg SSet.uliftFunctor.map ι₀_comp_forgetPrism).trans
    (CategoryTheory.Functor.map_id _ _))
  rw [Functor.map_comp, ← Category.assoc]
  rfl

/-- The homotopy on the collage ends at forgetting the sides. -/
theorem ι₁_collagePrism (n : ℕ) :
    ι₁ ≫ collagePrism.{u} n = upToFrOp n ≫ upOfFrOp n := by
  refine Eq.trans ?_ ((congrArg SSet.uliftFunctor.map ι₁_comp_forgetPrism).trans
    upToFrOp_upOfFrOp.symm)
  rw [Functor.map_comp, ← Category.assoc]
  rfl

/-- The homotopy on the collage is constant over finite pointed sets. -/
theorem collagePrism_base (n : ℕ) :
    collagePrism.{u} n ≫ collageBase n = fst _ _ ≫ collageBase n := by
  refine (Category.assoc _ _ _).trans (((congrArg (upCylinder (CubeCollage.nerve n) ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ segalNerve)
      ((Functor.map_comp _ _ _).symm.trans
        (congrArg SSet.uliftFunctor.map forgetPrism_comp_toNerve))))).trans ?_))
  rfl

/-- The track of the homotopy on the collage is the edge to the family of pieces. -/
theorem track_collagePrism (v : (CubeCollage.nerve n) _⦋0⦌) :
    track (collagePrism.{u} n) (ULift.up v : (collage.{u} n) _⦋0⦌) = upSimplex (forgetEdge v) :=
  rfl

/-- The family under an object does not change in time. -/
theorem family_timeObj (s : Fin 2) (a : CubeCollage n) : family (timeObj s a) = family a := by
  fin_cases s <;> rfl

/-- The morphisms at the times `s ≤ t` have the same morphisms of families under them. -/
theorem sideMap_homMap {s t : Fin 2} (hst : s ≤ t) (a b : CubeCollage n) :
    (sideMap hst a b ≫ TopCat.toSSet.map (homMap (timeObj s a) (timeObj t b))) ≫
        eqToHom (by rw [family_timeObj, family_timeObj]) =
      TopCat.toSSet.map (homMap a b) := by
  fin_cases s <;> fin_cases t <;>
    first
      | (refine (Category.comp_id _).trans ?_; exact (TopCat.toSSet.map_comp _ _).symm.trans rfl)
      | exact absurd hst (by decide)

/-- The homotopy forgetting the sides is constant on the families of pieces under the objects. -/
theorem forgetPrism_toFrOp (n : ℕ) : forgetPrism n ≫ toFrOp n = fst _ _ ≫ toFrOp n := by
  ext d z
  refine EnrichedFunctor.ext _ (fun i => family_timeObj _ _) fun i j => ?_
  ext d' x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (sideMap_homMap ((SSet.stdSimplex.asOrderHom z.2).monotone
      (CoherentNerve.Chains.le_of_chain x : i.as ≤ j.as)) _ _) d') _

/-- The edge to the family of pieces is degenerate on families of pieces. -/
theorem upToFrOp_forgetEdge (v : (CubeCollage.nerve n) _⦋0⦌) :
    (upToFrOp.{u + 1} n).app _ (upSimplex (forgetEdge v)) =
      (FrOp.{u + 1} n).σ 0 ((upToFrOp.{u + 1} n).app _ (upSimplex v)) :=
  (congrArg (fun k : CubeCollage.nerve n ⊗ Δ[1] ⟶ FrOp.{0} n =>
      EnrichedFunctor.comp SSet (k.app (op ⦋1⦌)
        ((CubeCollage.nerve n).σ 0 v, SSet.stdSimplex.objMk₁ (n := 1) 1)) liftFunctor)
    (forgetPrism_toFrOp n)).trans
    (SSet.σ_naturality_apply (upToFrOp.{u + 1} n) 0 (upSimplex v))

/-- The edge from a family of pieces to itself is degenerate. -/
theorem forgetEdge_familyVertex (X : FrFam.{0} n) :
    forgetEdge (familyVertex X) = (CubeCollage.nerve n).σ 0 (familyVertex X) := by
  refine Eq.trans ?_ (SSet.σ_naturality_apply (ofFrOp n) 0 (FrOp.vertex X))
  exact (congrArg (fun x => (forgetPrism n).app (op ⦋1⦌)
    (x, SSet.stdSimplex.objMk₁ (n := 1) 1))
      (SSet.σ_naturality_apply (ofFrOp n) 0 (FrOp.vertex X)).symm).trans
    (congrArg (fun f => f.app (op ⦋1⦌) ((FrOp n).σ 0 (FrOp.vertex X),
      SSet.stdSimplex.objMk₁ (n := 1) 1)) whiskerRight_ofFrOp_forgetPrism)

/-- A coCartesian image of an edge to the family of pieces is invertible. -/
theorem isEquivalenceEdge_forget (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : collage.{u} n ⟶ V} (hF : F ≫ q = collageBase n)
    (hcubes : ∀ v, IsCubesVertex v → IsCoCartesianEdge q (F.app _ (upSimplex (forgetEdge v))))
    (v : (CubeCollage.nerve n) _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _ (upSimplex (forgetEdge v)))) := by
  by_cases hv : IsCubesVertex v
  · refine (hcubes v hv).isEquivalenceEdge_of_degenerate hq.isCoCartesianFibration.1
      (s := (F ≫ q).app _ (upSimplex v)) ?_
    rw [hF]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌))
      (upSimplex (forgetEdge v))).trans ?_
    exact (congrArg (fun x => segalNerve.app (op ⦋1⦌) (ULift.up x)) (toGamma_forgetEdge v)).trans
      (SSet.σ_naturality_apply segalNerve 0 (ULift.up ((toGamma n).toNerve.app _ v)))
  · obtain ⟨X, hX⟩ := exists_eq_familyPoint.{u + 1} ⟨v⟩ hv
    obtain rfl : v = familyVertex X := congrArg ULift.down hX
    rw [forgetEdge_familyVertex]
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (SSet.σ_naturality_apply F 0 (upSimplex (familyVertex X))).symm
      (SSet.isEquivalenceEdge_σ _)

/-- A family on the collage that inverts the forgetting of sides is, up to equivalence over finite
pointed sets, its restriction to the families of pieces read back on the collage. -/
theorem areNaturallyEquivalentOver_upToFrOp_parameter (hq : InfinityCat.IsSymmetricMonoidal q)
    {G : collage.{u} n ⊗ C ⟶ V} (hG : G ≫ q = fst _ C ≫ collageBase n)
    (hcubes : ∀ c v, IsCubesVertex v →
      IsCoCartesianEdge q ((atVertex c ≫ G).app _ (upSimplex (forgetEdge v)))) :
    AreNaturallyEquivalentOver q G ((upToFrOp n ≫ upOfFrOp n) ▷ C ≫ G) := by
  have : InnerFibration (show V ⟶ CategoryTheory.nerve FinPtd.{u + 1} from q) :=
    hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ CategoryTheory.nerve FinPtd.{u + 1} from q)
  have : InnerFibration q := hq.isCoCartesianFibration.1
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation
    (withParameter (collagePrism n) C ≫ G) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, ι₀_withParameter, ι₀_collagePrism, id_whiskerRight, Category.id_comp]
  · rw [← Category.assoc, ι₁_withParameter, ι₁_collagePrism]
  · rw [Category.assoc, hG, withParameter_fst _ C (collagePrism_base n)]
  refine (isInvertibleTransformation_iff_edges _).2 fun z ↦ ?_
  obtain ⟨⟨v⟩, c⟩ := z
  show IsEquivalenceEdge_o (Edge.mk' (track (withParameter (collagePrism n) C ≫ G) _))
  refine (congrArg (fun x ↦ IsEquivalenceEdge_o (Edge.mk' x))
    ((track_withParameter (collagePrism n) G (ULift.up v : (collage.{u} n) _⦋0⦌) c).trans
      (congrArg _ (track_collagePrism v)))).mpr ?_
  exact isEquivalenceEdge_forget hq
    (by rw [Category.assoc, hG]; exact atVertex_fst_comp c) (hcubes c) v

/-- Two families of algebras over the little cubes that are naturally equivalent over the base on
the numbers of cubes are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_cubeFamilies_parameter
    (hq : InfinityCat.IsCoCartesianFibration q)
    {A B : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C ⟶ V}
    (hA : A ≫ q = fst _ C ≫ cubeFamilies.proj n) (hB : B ≫ q = fst _ C ≫ cubeFamilies.proj n)
    (hAm : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ A))
    (hBm : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ B))
    (h : AreNaturallyEquivalentOver q (cubesToFamilies n ▷ C ≫ A) (cubesToFamilies n ▷ C ≫ B)) :
    AreNaturallyEquivalentOver q A B := by
  have := hq.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, h₁, hs, hH⟩ := exists_split.{u + 1} n
  have := isIso_toSingleCubes.{u + 1} (n := n)
  let S := Subcomplex.lift (B := singleCubes.{u + 1} n) (ι₀ ≫ H)
    (range_le_fullSubcomplex _ fun v ↦ hs v) ≫ inv (toSingleCubes.{u + 1} n)
  have hS : S ≫ cubesToFamilies n = ι₀ ≫ H := by
    refine (congrArg (S ≫ ·) (show cubesToFamilies n = toSingleCubes n ≫ (singleCubes n).ι from
      rfl)).trans ?_
    simp only [S, Category.assoc, IsIso.inv_hom_id_assoc]
    exact Subcomplex.lift_ι _ _
  have key : ∀ (F : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C ⟶ V),
      (∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ F)) →
      ∀ z : ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C) _⦋0⦌,
        IsCoCartesianEdge q
          (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ withParameter H C ≫ F)) := by
    rintro F hF ⟨v, c⟩
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr ((hF c).2 _ (hH v))
    rw [SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (track_withParameter H F v c)
    refine congrArg ((withParameter H C ≫ F).app _) (Prod.ext ?_ ?_)
    · exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C).map g.op (v, c)) (Subsingleton.elim _ _)
    · exact stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl)
  have e := IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations hq
    (G := withParameter H C ≫ A) (G' := withParameter H C ≫ B)
    ((Category.assoc _ _ _).trans ((congrArg (withParameter H C ≫ ·) (hB.trans hA.symm)).trans
      (Category.assoc _ _ _).symm)) (key A hAm) (key B hBm)
    (by
      have e₂ := h.precomp_of_quasicategory (S ▷ C)
      rwa [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, hS, ← ι₀_withParameter,
        Category.assoc, Category.assoc] at e₂)
  rwa [← Category.assoc, ← Category.assoc, ι₁_withParameter, h₁, id_whiskerRight,
    Category.id_comp, Category.id_comp] at e

end FieldTheoryResults.DefectTriple
