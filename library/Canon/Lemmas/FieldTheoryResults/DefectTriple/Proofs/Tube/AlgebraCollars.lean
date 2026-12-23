/-
Algebra colours times cubes as unions of collars of single cubes.
-/
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.PairsNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.SplitUnionIso
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.FamilyTransformations
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.ModuleCubesCollars

/-!
# Algebra colours times cubes as collars

Reading every half open cube as an open one gives collars, and these map naturally into the
tubes and collars.  On the algebra colours, which have no half open interval, this is an
isomorphism, so there the products with cubes are the collars of the products as unions of
cubes of one dimension more.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collarsOfCubes h`: unions of cubes as unions of collars of single cubes.
* `FieldTheoryResults.DefectTriple.collarsIntoUnions h`: the collars in the tubes and collars.
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_collarsOfCubes`: without half open cubes the
  two maps agree.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Topology SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ} (h : d < n)

/-- Unions of cubes as unions of collars of single cubes. -/
abbrev collarsOfCubes : CubeObj (d + 1) ⥤ DefectUnion d n :=
  HalfCubes.plain d ⋙ collarUnions h

/-- The collars of single cubes keep embeddings disjoint. -/
theorem keepsDisjoint_collarsOfCubes :
    KeepsDisjoint (CubeObj.points (d + 1)) (FormalUnion.points (DefectPiece.points d n))
      (collarsOfCubes h) :=
  keepsDisjoint_comp_functor HalfCubes.keepsDisjoint_plain (keepsDisjoint_collarUnions h)

/-- The collars of single cubes depend continuously on embeddings. -/
theorem continuous_collarsOfCubes_map (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => (collarsOfCubes h).map f :=
  (continuous_collarUnions_map h _ _).comp (HalfCubes.continuous_plain_map a b)

/-- The collar of a cube in its piece. -/
abbrev collarInAtom (m : Bool) : atomOf h false ⟶ atomOf h m :=
  atomHom h false m ⟨RectMap.one, fun hf => absurd hf Bool.false_ne_true⟩

/-- An open cube is its collar. -/
theorem collarInAtom_eq {m : Bool} (hm : m = false) :
    collarInAtom h m = eqToHom (congrArg (atomOf h) hm.symm) := by
  subst hm
  exact atomHom_one h _ _ rfl

/-- The collars in the tubes and collars. -/
def collarsIntoUnions : HalfCubes.forget d ⋙ collarsOfCubes h ⟶ collarUnions h where
  app a := ⟨fun c => ⟨c, collarInAtom h (a.marked c)⟩, fun p q e => by
    obtain ⟨c, x⟩ := p
    obtain ⟨c', x'⟩ := q
    obtain rfl : c = c' := congrArg Sigma.fst e
    exact congrArg (Sigma.mk c)
      ((collarInAtom h (a.marked c)).1.injective_map (eq_of_heq (Sigma.mk.inj e).2))⟩
  naturality a b f := by
    refine Subtype.ext (funext fun c => ?_)
    let f' := (HalfCubes.plain d).map ((HalfCubes.forget d).map f)
    refine congrArg (Sigma.mk (β := fun j => atomOf h false ⟶ atomOf h (b.marked j))
      (HalfCubes.target f c)) ?_
    refine (atomHom_comp h (atomPart f' c) ⟨RectMap.one, fun hf => absurd hf Bool.false_ne_true⟩
      ).symm.trans (Eq.trans (congrArg (atomHom h _ _) (Subtype.ext ?_))
        (atomHom_comp h ⟨RectMap.one, fun hf => absurd hf Bool.false_ne_true⟩ (atomPart f c)))
    change RectMap.one.comp (HalfCubes.part f' c) = (HalfCubes.part f c).comp RectMap.one
    exact ((RectMap.one_comp _).trans (Subtype.ext rfl)).trans (RectMap.comp_one _).symm

/-- A union without half open cube is the union of its collars. -/
def collarsIso (a : HalfCubes d) (ha : ∀ c, a.marked c = false) :
    (HalfCubes.forget d ⋙ collarsOfCubes h).obj a ≅ (collarUnions h).obj a :=
  FormalUnion.isoOfAtoms fun c => eqToIso (congrArg (atomOf h) (ha c).symm)

/-- The isomorphism is the inclusion of the collars. -/
theorem collarsIso_hom (a : HalfCubes d) (ha : ∀ c, a.marked c = false) :
    (collarsIso h a ha).hom = (collarsIntoUnions h).app a :=
  Subtype.ext (funext fun c => congrArg (Sigma.mk c) (collarInAtom_eq h (ha c)).symm)

/-- **Where no cube is half open, tubes and collars are the collars of the cubes.** -/
theorem areNaturallyEquivalentOver_collarsOfCubes {K : SSet.{1}}
    (Y : K ⟶ OperadicNerve (HalfCubes.points d) (HalfCubes.continuous_comp (d := d)))
    (hY : ∀ k : K _⦋0⦌, ∀ i c, ((family (Y.app _ k)).2 i).marked c = false) :
    AreNaturallyEquivalentOver (proj (FormalUnion.points (DefectPiece.points d n))
        (FormalUnion.continuous_comp DefectPiece.continuous_comp))
      (Y ≫ operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map ≫
        operadicNerveMap (hC := CubeObj.continuous_comp (n := d + 1))
          (keepsDisjoint_collarsOfCubes h) (continuous_collarsOfCubes_map h))
      (Y ≫ operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h)) := by
  let hD := FormalUnion.continuous_comp (UA := DefectPiece.points d n)
    (DefectPiece.continuous_comp (d := d) (n := n))
  have : InnerFibration (proj (FormalUnion.points (DefectPiece.points d n)) hD) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hk := keepsDisjoint_comp_functor (HalfCubes.keepsDisjoint_forget (d := d))
    (keepsDisjoint_collarsOfCubes h)
  have ck : ∀ a b : HalfCubes d, Continuous fun f : a ⟶ b =>
      (HalfCubes.forget d ⋙ collarsOfCubes h).map f := fun a b =>
    (continuous_collarsOfCubes_map h _ _).comp (HalfCubes.continuous_forget_map a b)
  let G₀ := familyFunctor (hC := HalfCubes.continuous_comp (d := d)) (hC' := hD) hk
  let G₁ := familyFunctor (hC := HalfCubes.continuous_comp (d := d)) (hC' := hD)
    (keepsDisjoint_collarUnions h)
  let η : G₀ ⟶ G₁ :=
    { app := fun X => memberwise (Y := G₁.obj X) FormalUnion.injective_map
        fun i => (collarsIntoUnions h).app (X.2 i)
      naturality := fun X X' F => Subtype.ext (funext fun i => by
        rcases hF : F.1 i with u | ⟨j, f⟩
        · exact (congrArg (Fam.compComponent · _) (congrArg (componentMap _) hF)).trans
            (Fam.compComponent_inr_of_eq_inl _ (congrArg (componentMap _) hF)).symm
        · refine (congrArg (Fam.compComponent · _) (congrArg (componentMap _) hF)).trans
            (Eq.trans ?_
              (Fam.compComponent_inr_of_eq_inr _ (congrArg (componentMap _) hF)).symm)
          exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component (G₀.obj X) (G₁.obj X') i))
            ((collarsIntoUnions h).naturality f)) }
  have e : operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map ≫
      operadicNerveMap (hC := CubeObj.continuous_comp (n := d + 1)) (hC' := hD)
        (keepsDisjoint_collarsOfCubes h) (continuous_collarsOfCubes_map h) =
      famNerveMap (G := G₀) (continuous_familyFunctor_map hk ck) :=
    (operadicNerveMap_comp_map _ _ _ _).trans rfl
  let hG₁ := continuous_familyFunctor_map (hC := HalfCubes.continuous_comp (d := d)) (hC' := hD)
    (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h)
  let H := famNerveHomotopy (continuous_familyFunctor_map hk ck) hG₁ η
  rw [e]
  refine areNaturallyEquivalentOver_of_transformation (Y ▷ Δ[1] ≫ H) ?_ ?_ ?_ fun k => ?_
  · exact (ι₀_comp_assoc _ _).trans (congrArg (Y ≫ ·) (ι₀_famNerveHomotopy _ _ _))
  · exact (ι₁_comp_assoc _ _).trans (congrArg (Y ≫ ·) (ι₁_famNerveHomotopy _ _ _))
  · have h₀ : famNerveMap (G := G₀) (continuous_familyFunctor_map hk ck) ≫ proj _ _ =
        proj (HalfCubes.points d) _ ≫ indexMap (𝟭 FinPtd.{1}) := by
      rw [indexMap_id, Category.comp_id]
      exact operadicNerveMap_comp_proj hk ck
    rw [Category.assoc, famNerveHomotopy_comp_proj (continuous_familyFunctor_map hk ck) hG₁ η
      (𝟙 (𝟭 FinPtd.{1})) h₀ (by
        rw [indexMap_id, Category.comp_id]
        exact operadicNerveMap_comp_proj (keepsDisjoint_collarUnions h)
          (continuous_collarUnions_map h))
      (fun X => proj_app_edge_of_index (η.app X) rfl fun _ => rfl),
      indexHomotopy_id, whiskerRight_fst_assoc, whiskerRight_fst_assoc, Category.assoc, h₀]
  · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_edge_iso
      (familyIsoOfMembers (hC := hD) FormalUnion.injective_map
        fun i => collarsIso h ((family (Y.app _ k)).2 i) (hY k i)))
    refine Eq.trans (b := SSet.yonedaEquiv (lift (SSet.const (Y.app _ k)) (𝟙 _) ≫ H)) ?_
      (congrArg SSet.yonedaEquiv ?_)
    · refine Eq.trans (congrArg edge ?_) (component_famNerveHomotopy _ _ η (Y.app _ k)).symm
      exact Subtype.ext (funext fun i => congrArg (fun g => (Sum.inr ⟨i, g⟩ :
        Fam.Component (G₀.obj (family (Y.app _ k))) (G₁.obj (family (Y.app _ k))) i))
        (collarsIso_hom h _ (hY k i)))
    · rw [lift_whiskerRight_assoc, const_comp]

/-- Families of intervals of algebra colours times cubes have no half open cube. -/
theorem marked_algebraCubes {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (k : (nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1})) _⦋0⦌) :
    ∀ i c, ((family ((((nerveMap algebraInclusion.{1} ▷ _) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)))).app _ k)).2
        i).marked c = false := by
  obtain ⟨a, T⟩ := k
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective a
  let v := Λ.app (op ⦋0⦌) ((nerveMap algebraInclusion.{1}).app (op ⦋0⦌) (nerveEquiv.symm A))
  have hv : family v = HalfIntervals.intervals A.obj := by
    have e : (HalfIntervals.toClasses).app (op ⦋0⦌) v =
        (nerveMap HalfIntervals.intervalClasses).app (op ⦋0⦌)
          ((nerveMap algebraInclusion.{1}).app (op ⦋0⦌) (nerveEquiv.symm A)) :=
      congrArg (fun φ => φ.app (op ⦋0⦌)
        ((nerveMap algebraInclusion.{1}).app (op ⦋0⦌) (nerveEquiv.symm A))) hΛ
    exact congrArg (fun Z => CategoryTheory.Quotient.as (Z.obj 0)) e
  have key : ∀ X : HalfIntervals.Families, X = HalfIntervals.intervals A.obj →
      ∀ x c, (X.2 x).marked c = false := by
    rintro _ rfl x c
    by_contra hm
    have hA : A.obj.points.2 = ∅ := A.property
    exact Set.notMem_empty _
      (hA ▸ (HalfIntervals.marked_iff (X := A.obj) ⟨x, c⟩).1 (eq_true_of_ne_false hm))
  exact fun i c => key _ hv _ _

end FieldTheoryResults.DefectTriple

end
