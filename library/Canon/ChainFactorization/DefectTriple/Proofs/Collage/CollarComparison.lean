/-
The comparison with factorization homology on collars.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ColimitEdge
import Canon.ChainFactorization.DefectTriple.Proofs.CubeFamiliesDetection
import Canon.ChainFactorization.DefectTriple.Proofs.FactorizationHomology
import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison

/-!
# Extended families and factorization homology on collars

A family of maps on framed manifolds which restricts to a family of algebras on unions of cubes,
is symmetric monoidal on the cubes of collars and is computed by colimits over the cubes in one
collar agrees on collars with the factorization homology of that family of algebras.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.9.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_restrict_factorizationHomology`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_collarCubes_factorizationHomology`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories InfinityCat.LocalizationExistence
open FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A transformation between colimit cylinders is invertible at the cone point if it is
invertible on the diagram. -/
theorem isEquivalenceEdge_track_of_isColimitCylinder {K A X : SSet.{u}} [Quasicategory X]
    (c : K ⊗ Δ[1] ⟶ A) {z : A _⦋0⦌} (hc : ι₁ ≫ c = SSet.const z) (U : A ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.IsColimitCylinder (c ≫ ι₀ ≫ U) ((ι₀ ≫ U).app _ z))
    (h₁ : SSet.IsColimitCylinder (c ≫ ι₁ ≫ U) ((ι₁ ≫ U).app _ z))
    (hU : ∀ x : K _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (track U ((ι₀ ≫ c).app _ x)))) :
    IsEquivalenceEdge_o (Edge.mk' (track U z)) := by
  let L : SSet.Homotopy (c ≫ ι₀ ≫ U) (c ≫ ι₁ ≫ U) :=
    SSet.Homotopy.ofCylinder (c ▷ Δ[1] ≫ U) (ι₀_comp_assoc _ _) (ι₁_comp_assoc _ _)
  refine isEquivalenceEdge_of_edge_eq (e := cylinderEdge U z) rfl
    (h₀.isEquivalenceEdge_of_start h₁ L (fun x ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hU x)
    show track U ((ι₀ ≫ c).app _ x) = track (ι₀ ▷ Δ[1] ≫ c ▷ Δ[1] ≫ U) x
    rw [← comp_whiskerRight_assoc, track_whiskerRight_comp]) (cylinderEdge U z) (by
    show ι₁ ▷ Δ[1] ≫ c ▷ Δ[1] ≫ U = _
    rw [← comp_whiskerRight_assoc, hc]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    refine Eq.trans ?_ (NatTrans.naturality_apply U f.op _)
    refine congrArg (U.app m) (Prod.ext ?_ ?_)
    · exact (congrArg (fun g ↦ A.map (Quiver.Hom.op g) z) (Subsingleton.elim _ _)).trans
        (A.map_comp_apply _ _ z)
    · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ ?_)))
      show f.toOrderHom i =
        (stdSimplex.objEquiv (stdSimplex.objMk₁.{u} 1)).toOrderHom (f.toOrderHom i)
      generalize f.toOrderHom i = b
      fin_cases b <;> rfl))

variable {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- A transformation of maps on families of pieces, invertible on unions of cubes, is invertible
at a manifold on which both of them make colimit cocones. -/
theorem isEquivalenceEdge_track_of_isColimitCocone (hq : InfinityCat.IsSymmetricMonoidal q)
    {T : FrOp.{1} n ⊗ Δ[1] ⟶ V} (hT : T ≫ q = fst _ _ ≫ FrOp.proj n) (M : FramedManifold n)
    (h₀ : ∃ (h : (IsChiralHomology.cubesOver.{1} M : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone M ≫ (underlying (FrOp.proj n)).ι ≫ ι₀ ≫ T ∧
          x.1 = (ι₀ ≫ T).app _ (FrOp.vertex (FrFam.single (Sum.inr M))) ∧ IsColimitCocone h x)
    (h₁ : ∃ (h : (IsChiralHomology.cubesOver.{1} M : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone M ≫ (underlying (FrOp.proj n)).ι ≫ ι₁ ≫ T ∧
          x.1 = (ι₁ ≫ T).app _ (FrOp.vertex (FrFam.single (Sum.inr M))) ∧ IsColimitCocone h x)
    (hcubes : ∀ x ∈ (cubeFamilies.{1} n).obj _,
      IsEquivalenceEdge_o (Edge.mk' (track T x))) :
    IsEquivalenceEdge_o (Edge.mk' (track T (FrOp.vertex (FrFam.single (Sum.inr M))))) := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hco := hq.isCoCartesianFibration
  have := hco.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := Rectification.quasicategory_underlying hq
  have e₀ : (ι₀ ≫ T) ≫ q = FrOp.proj n := by rw [Category.assoc, hT, ι₀_fst_assoc]
  have e₁ : (ι₁ ≫ T) ≫ q = FrOp.proj n := by rw [Category.assoc, hT, ι₁_fst_assoc]
  let P := underlying (FrOp.proj.{1} n)
  let U : (P : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}) :=
    Subcomplex.lift (P.ι ▷ Δ[1] ≫ T) (range_le_fibre q _ _ (by
      rw [Category.assoc, hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hU : U ≫ (underlying q).ι = P.ι ▷ Δ[1] ≫ T := Subcomplex.lift_ι _ _
  have u₀ : ι₀ ≫ U = underlyingMap (ι₀ ≫ T) e₀ := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hU, underlyingMap_ι, ι₀_comp_assoc]
  have u₁ : ι₁ ≫ U = underlyingMap (ι₁ ≫ T) e₁ := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hU, underlyingMap_ι, ι₁_comp_assoc]
  have htr : ∀ y : (P : SSet.{1}) _⦋0⦌, (track U y).1 = track T y.1 := fun y ↦
    (congrArg (fun g : (P : SSet.{1}) ⊗ Δ[1] ⟶ V ↦ track g y) hU).trans
      (track_whiskerRight_comp P.ι T y)
  let z : (P : SSet.{1}) _⦋0⦌ := IsChiralHomology.pieceVertex (Sum.inr M)
  have hc : ι₁ ≫ IsChiralHomology.cubesCocone M = SSet.const z := by
    rw [IsChiralHomology.cubesCocone, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have hz : IsEquivalenceEdge_o (Edge.mk' (track U z)) := by
    refine isEquivalenceEdge_track_of_isColimitCylinder _ hc U ?_ ?_ fun x ↦ ?_
    · rw [u₀, ← isColimitCocone_iff_isColimitCylinder]
      exact (isColimitCocone_cubesCocone_underlyingMap_iff e₀ M).2 h₀
    · rw [u₁, ← isColimitCocone_iff_isColimitCylinder]
      exact (isColimitCocone_cubesCocone_underlyingMap_iff e₁ M).2 h₁
    · let y := (ι₀ ≫ IsChiralHomology.cubesCocone M).app _ x
      have hy : y.1 ∈ (cubeFamilies.{1} n).obj _ := by
        have h : ι₀ ≫ IsChiralHomology.cubesCocone M =
            (IsChiralHomology.cubesOver M).ι ≫ altSliceOver.forget _ := by
          rw [IsChiralHomology.cubesCocone, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
        show (((ι₀ ≫ IsChiralHomology.cubesCocone M).app _ x).1 ∈ _)
        rw [h]
        exact (cubeUnions_le_cubeFamilies (n := n)) _ x.2
      refine (isInvertibleEdge_iff_isEquivalenceEdge _).1
        (Straightening.isInvertibleEdge_fibre hco _
          (isCoCartesianEdge_of_isInvertibleEdge hco.1 (Edge.mk' _) ?_))
      exact (congrArg V.IsInvertibleEdge (htr y)).mpr (hcubes _ hy)
  refine (congrArg (fun e ↦ IsEquivalenceEdge_o (Edge.mk' e)) (htr z)).mp ?_
  exact isEquivalenceEdge_mk'_app hz (underlying q).ι

variable {d : ℕ} {L : SSet.{1}} [Quasicategory L]

omit [Quasicategory L] in
/-- A transformation of families on families of pieces, invertible on unions of cubes, between
families which are symmetric monoidal on the cubes of collars and make colimit cocones on one
collar gives equivalent families on collars. -/
theorem areNaturallyEquivalentOver_collarCubes_of_transformation
    (hq : InfinityCat.IsSymmetricMonoidal q) (h : d ≤ n)
    {T : (FrOp.{1} n ⊗ L) ⊗ Δ[1] ⟶ V} (hT : T ≫ q = fst _ _ ≫ fst _ L ≫ FrOp.proj n)
    {F F' : FrOp.{1} n ⊗ L ⟶ V} (hF : ι₀ ≫ T = F) (hF' : ι₁ ≫ T = F')
    (hm : ∀ l, IsSymMonFunctor (cubeFamilies.proj (d + 1)) q (collarCubes h ≫ atVertex l ≫ F))
    (hm' : ∀ l, IsSymMonFunctor (cubeFamilies.proj (d + 1)) q (collarCubes h ≫ atVertex l ≫ F'))
    (hcol : ∀ l, ∃ (hh : (IsChiralHomology.cubesOver.{1} (collar h 1) : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
        hh ≫ (underlying q).ι = IsChiralHomology.cubesCocone (collar h 1) ≫
            (underlying (FrOp.proj n)).ι ≫ atVertex l ≫ F ∧
          x.1 = (atVertex l ≫ F).app _ (FrOp.vertex (FrFam.single (Sum.inr (collar h 1)))) ∧
          IsColimitCocone hh x)
    (hcol' : ∀ l, ∃ (hh : (IsChiralHomology.cubesOver.{1} (collar h 1) : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
        hh ≫ (underlying q).ι = IsChiralHomology.cubesCocone (collar h 1) ≫
            (underlying (FrOp.proj n)).ι ≫ atVertex l ≫ F' ∧
          x.1 = (atVertex l ≫ F').app _
            (FrOp.vertex (FrFam.single (Sum.inr (collar h 1)))) ∧
          IsColimitCocone hh x)
    (hcubes : ∀ (x : (FrOp.{1} n) _⦋0⦌) (l : L _⦋0⦌), x ∈ (cubeFamilies.{1} n).obj _ →
      IsEquivalenceEdge_o (Edge.mk' (track T ((x, l) : (FrOp.{1} n ⊗ L) _⦋0⦌)))) :
    AreNaturallyEquivalentOver q ((collarCubes h).1 ▷ L ≫ F) ((collarCubes h).1 ▷ L ≫ F') := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  subst hF hF'
  let p := cubeFamilies.proj.{1} (d + 1)
  let R : ((cubeFamilies.{1} (d + 1) : SSet.{1}) ⊗ L) ⊗ Δ[1] ⟶ V :=
    (collarCubes h).1 ▷ L ▷ Δ[1] ≫ T
  have hR : R ≫ q = fst _ _ ≫ fst _ L ≫ p := by
    rw [Category.assoc, hT, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      (isSymMonFunctor_collarCubes h).1]
  have hf : ∀ {G : (cubeFamilies.{1} (d + 1) : SSet.{1}) ⊗ L ⟶ V} (_ : G ≫ q = fst _ L ≫ p),
      (∀ l, IsSymMonFunctor p q (atVertex l ≫ G)) →
      ∃ f : L ⟶ (FunTensor p q : SSet.{1}), MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι) = G :=
    fun hG hm ↦ ⟨Subcomplex.lift _ (range_curry_le_funTensor _ hG hm),
      by rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]⟩
  obtain ⟨f, hf₀⟩ := hf (G := ι₀ ≫ R) (by rw [Category.assoc, hR, ι₀_fst_assoc]) fun l ↦
    (congrArg (IsSymMonFunctor p q) (congrArg (atVertex l ≫ ·)
      (ι₀_comp_assoc ((collarCubes h).1 ▷ L) T))).mpr (hm l)
  obtain ⟨g, hg₁⟩ := hf (G := ι₁ ≫ R) (by rw [Category.assoc, hR, ι₁_fst_assoc]) fun l ↦
    (congrArg (IsSymMonFunctor p q) (congrArg (atVertex l ≫ ·)
      (ι₁_comp_assoc ((collarCubes h).1 ▷ L) T))).mpr (hm' l)
  obtain ⟨S, -, -, hS⟩ := exists_transformation_of_family R hf₀.symm hg₁.symm hR
  refine areNaturallyEquivalentOver_of_transformation R (ι₀_comp_assoc _ T) (ι₁_comp_assoc _ T)
    (hR.trans (congrArg (fst _ _ ≫ ·) (by
      rw [Category.assoc, Category.assoc, hT, ι₀_fst_assoc, whiskerRight_fst_assoc,
        (isSymMonFunctor_collarCubes h).1])))
    ((isInvertibleTransformation_iff_edges _).2 fun ⟨c, l⟩ ↦ ?_)
  have hv : ∀ c : (cubeFamilies.{1} (d + 1) : SSet.{1}) _⦋0⦌,
      (valueEdge (cylinderEdge S l) c).edge =
        track R ((c, l) : ((cubeFamilies.{1} (d + 1) : SSet.{1}) ⊗ L) _⦋0⦌) := fun c ↦ by
    rw [← hS, MonoidalClosed.uncurry_natural_left]
    rfl
  have : IsSymmetricMonoidal q := hq
  refine (congrArg (fun e ↦ IsEquivalenceEdge_o (Edge.mk' e)) (hv c)).mp
    (isInvertibleEdge_value_cubeFamilies (cylinderEdge S l) ?_ c)
  refine (congrArg V.IsInvertibleEdge ((hv _).trans (track_whiskerRight_comp _ T _))).mpr ?_
  have hone : (collarCubes h).1.app _ (cubeFamVertex ⟨1, fun _ => ⟨1⟩⟩) =
      FrOp.vertex (FrFam.single (Sum.inr (collar h 1))) := by
    refine (congrArg (fun f => f.app _ (cubeFamVertex ⟨1, fun _ => ⟨1⟩⟩))
      (collarCubes_val h)).trans ?_
    refine Eq.trans (congrArg ((CoherentNerve.mapOfEnriched (Collar.enrichedFunctor h)).app _)
      ((cubesAsNerve (d + 1)).inv_hom_id_app_apply _ _)) ?_
    exact CoherentNerve.vertex_ext rfl
  show IsEquivalenceEdge_o (Edge.mk' (track T (((collarCubes h).1.app _
    (cubeFamVertex ⟨1, fun _ => ⟨1⟩⟩), l) : (FrOp.{1} n ⊗ L) _⦋0⦌)))
  rw [hone]
  have htl : ∀ x : (FrOp.{1} n) _⦋0⦌, track (atVertex l ▷ Δ[1] ≫ T) x =
      track T ((x, l) : (FrOp.{1} n ⊗ L) _⦋0⦌) := fun x ↦
    (track_whiskerRight_comp (atVertex l) T x).trans (congrArg (track T)
      (Prod.ext rfl ((congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ L.map g.op l)
        (Subsingleton.elim _ (𝟙 _))).trans (L.map_id_apply _ l))))
  refine (congrArg (fun e ↦ IsEquivalenceEdge_o (Edge.mk' e)) (htl _)).mp ?_
  refine isEquivalenceEdge_track_of_isColimitCocone hq (by
    rw [Category.assoc, hT, whiskerRight_fst_assoc, atVertex_fst_comp]) _
    (by rw [ι₀_comp_assoc]; exact hcol l) (by rw [ι₁_comp_assoc]; exact hcol' l) fun x hx ↦ ?_
  rw [htl]
  exact hcubes x l hx

omit [Quasicategory L] in
/-- The restriction of factorization homology to the unions of cubes is equivalent to the family
of algebras. -/
theorem areNaturallyEquivalentOver_restrict_factorizationHomology
    (hq : InfinityCat.IsSymmetricMonoidal q) (hS : (symmetricMonoidal hq).IsGood)
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (hG : IsFactorizationHomology q G)
    (r : L ⟶ (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})) :
    AreNaturallyEquivalentOver q
      ((cubeFamilies n).ι ▷ L ≫
        MonoidalClosed.uncurry ((r ≫ G) ≫ (FunTensor (FrOp.proj.{1} n) q).ι))
      (MonoidalClosed.uncurry (r ≫ (FunTensor (cubeFamilies.proj.{1} n) q).ι)) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  obtain ⟨G₁, hG₁, -, hunit⟩ :=
    exists_isFactorizationHomology_isPointwiseChiralHomology_of_isGood (n := n) hq hS
  obtain ⟨res₁, hA, hD, hres₁, ⟨adj₁⟩⟩ := RefinedNotions.isFactorizationHomology_iff.1 hG₁
  obtain ⟨res, _, _, hres, ⟨adj⟩⟩ := RefinedNotions.isFactorizationHomology_iff.1 hG
  obtain rfl : res = res₁ := (cancel_mono _).1 (hres.trans hres₁.symm)
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨b₁⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₁⟩
  let i := (Bicategory.conjugateIsoEquiv b₁ b).symm (Iso.refl _)
  have e : AreNaturallyEquivalent (r ≫ G ≫ res) r := by
    have e' : AreNaturallyEquivalent (G ≫ res) (𝟙 _) :=
      ((areNaturallyEquivalent_of_isIso (hm := i.isIso_hom) i.hom).comp_right res).trans
        (hunit res hres).symm
    have e'' := e'.comp_left r
    rwa [Category.comp_id] at e''
  let m := (FunTensor (cubeFamilies.proj.{1} n) q).ι
  have hm : m ≫ (ihom _).map q = SSet.const (homVertexEquiv _ NFin.{1} (cubeFamilies.proj n)) :=
    ((congrArg (Subcomplex.homOfLE (inf_le_left : FunTensor (cubeFamilies.proj.{1} n) q ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _))
  have h := areNaturallyEquivalentOver_uncurry m _ hm e
  rwa [Category.assoc, Category.assoc, hres, ← Category.assoc G, ← Category.assoc r,
    MonoidalClosed.uncurry_pre_app] at h

omit [Quasicategory L] in
/-- The member of a family of values of factorization homology at a parameter is the value at
the algebra there. -/
theorem atVertex_uncurry_comp {M X : SSet.{1}} {p : X ⟶ NFin.{1}} (r : L ⟶ M)
    (G : M ⟶ (FunTensor p q : SSet.{1})) (l : L _⦋0⦌) :
    atVertex l ≫ MonoidalClosed.uncurry ((r ≫ G) ≫ (FunTensor p q).ι) =
      (homVertexEquiv X V).symm (G.app _ (r.app _ l)).1 :=
  (homVertexEquiv_symm_eq_atVertex_comp (r ≫ G) l).symm

/-- **An extended family agrees with factorization homology on collars.** -/
theorem areNaturallyEquivalentOver_collarCubes_factorizationHomology
    (hq : InfinityCat.IsSymmetricMonoidal q) (hS : (symmetricMonoidal hq).IsGood) (h : d ≤ n)
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (hG : IsFactorizationHomology q G) (hG' : IsPointwiseChiralHomology q G)
    (r : L ⟶ (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}))
    {F : FrOp.{1} n ⊗ L ⟶ V} (hF : F ≫ q = fst _ L ≫ FrOp.proj n)
    (hres : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ▷ L ≫ F)
      (MonoidalClosed.uncurry (r ≫ (FunTensor (cubeFamilies.proj.{1} n) q).ι)))
    (hm : ∀ l, IsSymMonFunctor (cubeFamilies.proj (d + 1)) q (collarCubes h ≫ atVertex l ≫ F))
    (hcol : ∀ l, ∃ (hh : (IsChiralHomology.cubesOver.{1} (collar h 1) : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
        hh ≫ (underlying q).ι = IsChiralHomology.cubesCocone (collar h 1) ≫
            (underlying (FrOp.proj n)).ι ≫ atVertex l ≫ F ∧
          x.1 = (atVertex l ≫ F).app _ (FrOp.vertex (FrFam.single (Sum.inr (collar h 1)))) ∧
          IsColimitCocone hh x) :
    AreNaturallyEquivalentOver q ((collarCubes h).1 ▷ L ≫ F)
      ((collarCubes h).1 ▷ L ≫
        MonoidalClosed.uncurry ((r ≫ G) ≫ (FunTensor (FrOp.proj.{1} n) q).ι)) := by
  let G' := MonoidalClosed.uncurry ((r ≫ G) ≫ (FunTensor (FrOp.proj.{1} n) q).ι)
  let ev := MonoidalClosed.uncurry (r ≫ (FunTensor (cubeFamilies.proj.{1} n) q).ι)
  have hev : ev ≫ q = fst _ L ≫ cubeFamilies.proj n := by
    simp only [ev, MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_funTensor_ι_comp,
      whiskerLeft_fst_assoc]
  have hG'q : G' ≫ q = fst _ L ≫ FrOp.proj n := by
    simp only [G', MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_funTensor_ι_comp,
      whiskerLeft_fst_assoc]
  obtain ⟨G₀, hG₀, -, hmem, univ⟩ := exists_chiralFamily hq hS ev hev fun l ↦
    (congrArg (IsSymMonFunctor _ q) (homVertexEquiv_symm_eq_atVertex_comp r l)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 (r.app _ l).2.2)
  have hc := isSymMonFunctor_collarCubes (n := n) h
  have hm₀ : ∀ l, IsSymMonFunctor (cubeFamilies.proj (d + 1)) q
      (collarCubes h ≫ atVertex l ≫ G₀) := fun l ↦ isSymMonFunctor_trans hc (hmem l).1
  have hcol₀ := fun l ↦ (isSymMonFunctor_and_isChiralHomologyFunctor_iff.1
    ⟨(hmem l).1, (hmem l).2.1⟩).2.2.2 (collar h 1)
  have hG'm : ∀ l, IsSymMonFunctor (FrOp.proj n) q (atVertex l ≫ G') ∧
      ∀ M, ∃ (hh : (IsChiralHomology.cubesOver.{1} M : SSet.{1}) ⊗ Δ[1] ⟶
            (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
          hh ≫ (underlying q).ι = IsChiralHomology.cubesCocone M ≫
              (underlying (FrOp.proj n)).ι ≫ atVertex l ≫ G' ∧
            x.1 = (atVertex l ≫ G').app _ (FrOp.vertex (FrFam.single (Sum.inr M))) ∧
            IsColimitCocone hh x := fun l ↦ by
    have hm : IsSymMonFunctor (FrOp.proj.{1} n) q
        ((homVertexEquiv _ _).symm (G.app _ (r.app _ l)).1) :=
      (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (r.app _ l)).2.2
    obtain ⟨F₁, hF₁, hch, -⟩ := hG' (r.app _ l)
    obtain ⟨-, hm', -, hcol⟩ :=
      isSymMonFunctor_and_isChiralHomologyFunctor_iff.1 ⟨hm, F₁, hF₁, hch⟩
    rw [atVertex_uncurry_comp r G l]
    exact ⟨hm', hcol⟩
  obtain ⟨T, T₀, T₁, hT, hi⟩ := univ F hF hres
  obtain ⟨T', T'₀, T'₁, hT', hi'⟩ := univ G' hG'q
    (areNaturallyEquivalentOver_restrict_factorizationHomology hq hS hG r)
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  exact (areNaturallyEquivalentOver_collarCubes_of_transformation hq h hT T₀ T₁ hm₀ hm hcol₀
      hcol fun x l hx ↦ hi x l (Or.inl hx)).symm_of_nerve.trans_of_nerve
    (areNaturallyEquivalentOver_collarCubes_of_transformation hq h hT' T'₀ T'₁ hm₀
      (fun l ↦ isSymMonFunctor_trans hc (hG'm l).1) hcol₀ (fun l ↦ (hG'm l).2 _)
      fun x l hx ↦ hi' x l (Or.inl hx))

end FieldTheoryResults.DefectTriple
