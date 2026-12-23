/-
Bifunctors on algebra colours and points.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.DunnEquivalence
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.FunctorClasses
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.PointedAlgebras
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.SingleCubesPoints
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.UnitInitial

/-!
# Bifunctors on algebra colours and cubes of dimension zero

The cubes of dimension zero are points, so a bifunctor on algebra colours and their families is an
algebra over semi-inert maps in the power of the target along algebra colours.  The units there
are initial, the trivial associative algebra being so, and such an algebra is determined by its
value at one point (Lurie, *Higher algebra*, Propositions 2.1.3.10 and 3.2.1.8).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_point`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The family of algebra colours without members. -/
def emptyAlgebraFamily : hasNoModulePoint.{u}.FullSubcategory :=
  ⟨⟨0, leftModuleOperad.Pair.mk 0 ∅, fun i => i.elim0⟩, rfl⟩

/-- It is initial among the families of algebra colours. -/
def isInitialEmptyAlgebraFamily : IsInitial emptyAlgebraFamily.{u} :=
  IsInitial.ofUniqueHom
    (fun Y => ObjectProperty.homMk ⟨(⟨(fun i => i.elim0, fun _ => []), fun _ => List.nodup_nil,
      fun i => i.elim0, fun i => i.elim0, fun j hj =>
        absurd hj (Set.eq_empty_iff_forall_notMem.1 Y.property j)⟩, fun a => a.elim0),
      fun i => i.elim0⟩)
    fun _ _ => ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (funext fun i => i.elim0) (funext fun _ => List.eq_nil_iff_forall_not_mem.2
        fun i => i.elim0))) (funext fun a => a.elim0)))

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

section Units

variable {J : Type u} [Category.{0} J] (R : J ⥤ FinPtd.{u})

/-- In the power along a nerve with an initial object over the empty pointed set the units are
initial. -/
theorem hasInitialUnits_powers (hq : IsSymmetricMonoidal q) {j₀ : J} (h₀ : IsInitial j₀)
    (hR : (R.obj j₀).card = 0) :
    HasInitialUnits (powers.proj q (smashProj (nerveMap R) (𝟙 NFin.{u}))) := by
  intro e s w he hs hw
  refine isInitialOver_fibre_powers hq h₀ hR w fun ε => ?_
  have hc := hq.isCoCartesianFibration
  let r : nerve J ⟶ NFin.{u} := nerveMap R
  let β : nerve J ⊗ NFin.{u} ⟶ NFin.{u} := smashProj r (𝟙 _)
  let P := powers q β
  let v := powers.eval q β
  have key := (isCoCartesianEdge_powers_iff hc e).1 he
  -- the square of the two edges, in two triangles
  let t₁ : V _⦋2⦌ := v.app _ ((nerve J).σ 1 ε, P.σ 0 e)
  let t₂ : V _⦋2⦌ := v.app _ ((nerve J).σ 0 ε, P.σ 1 e)
  have hd : ∀ (i : Fin 3) {a : (nerve J) _⦋2⦌} {b : P _⦋2⦌} {a' : (nerve J) _⦋1⦌} {b' : P _⦋1⦌},
      (nerve J).δ i a = a' → P.δ i b = b' →
      (IsCoCartesianEdge q (V.δ i (v.app (op ⦋2⦌) (a, b))) ↔
        IsCoCartesianEdge q (v.app (op ⦋1⦌) (a', b'))) := fun i a b a' b' ha hb => by
    refine iff_of_eq (congrArg (IsCoCartesianEdge q) ?_)
    rw [← ha, ← hb]
    exact (δ_naturality_apply v i ((a, b) : (nerve J ⊗ P : SSet.{u}) _⦋2⦌)).symm
  have hzero : IsCoCartesianEdge q (v.app (op ⦋1⦌) (ε, P.σ 0 (P.δ 1 e))) := by
    refine hq.isCoCartesianEdge_of_target_zero ((δ_naturality_apply q 0 _).trans
      ((congrArg (NFin.{u}.δ 0) ?_).trans (δ_comp_σ_self_apply (i := 0) (NFin.pt 0))))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (powers.eval_comp q β) (op ⦋1⦌))
      ((ε, P.σ 0 (P.δ 1 e)) : (nerve J ⊗ P : SSet.{u}) _⦋1⦌)).trans ?_
    refine (congrArg (fun z => β.app (op ⦋1⦌) (ε, z))
      ((σ_naturality_apply (powers.proj q β) 0 _).trans (congrArg (NFin.{u}.σ 0) hs))).trans ?_
    exact ComposableArrows.ext₁ (congrArg FinPtd.of (Nat.mul_zero _))
      (congrArg FinPtd.of (Nat.mul_zero _))
      (funext fun i => (Fin.cast (Nat.mul_zero ((ε.obj 0 : J) |> R.obj).card) i).elim0)
  have h₁ : IsCoCartesianEdge q (v.app (op ⦋1⦌) (ε, e)) := by
    refine (hd 1 (δ_comp_σ_self_apply (i := 1) ε) (δ_comp_σ_succ_apply (i := 0) e)).1
      (IsCoCartesianEdge.long_of_triangle hc.1 t₁ ((hd 2 (δ_comp_σ_succ_apply (i := 1) ε)
        (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)).2 hzero) ?_)
    exact (hd 0 (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl ε)
      (δ_comp_σ_self_apply (i := 0) e)).2 (key _)
  rw [hw]
  refine (hd 0 (δ_comp_σ_self_apply (i := 0) ε)
    (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl e)).1
      (IsCoCartesianEdge.second_of_triangle hc.1 t₂ ?_ ?_)
  · exact (hd 2 (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) ε)
      (δ_comp_σ_succ_apply (i := 1) e)).2 (key _)
  · exact (hd 1 (δ_comp_σ_succ_apply (i := 0) ε) (δ_comp_σ_self_apply (i := 1) e)).2 h₁

end Units

/-- The grid without directions. -/
def pointGrid : CubeGrid.{u} 0 :=
  ⟨⟨Over.mk (𝟙 _), fun d => d.elim0, fun d => d.elim0⟩, fun d => d.elim0, fun d => d.elim0⟩

/-- Its family is the one point. -/
theorem toCubeFamilies_pointGrid :
    (CubeGrid.toCubeFamilies.{u} 0).app (op ⦋0⦌) (nerveEquiv.symm pointGrid) =
      pointFamilies.app (op ⦋0⦌) (nerveEquiv.symm (toSub _ (FinPtd.of.{u} 1))) :=
  have h₁ : ((CubeGrid.toCubeFamilies.{u} 0).app (op ⦋0⦌) (nerveEquiv.symm pointGrid)).1 =
      FrOp.vertex (⟨⟨1⟩, fun _ => Sum.inl 1⟩ : FrFam.{u} 0) :=
    congrArg ((FrOp.ofNerve.{u} 0).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have h₂ : (pointFamilies.app (op ⦋0⦌) (nerveEquiv.symm (toSub _ (FinPtd.of.{u} 1)))).1 =
      FrOp.vertex (⟨⟨1⟩, fun _ => Sum.inl 1⟩ : FrFam.{u} 0) :=
    CoherentNerve.vertex_ext rfl
  Subtype.ext (h₁.trans h₂.symm)

/-- **Bifunctors on algebra colours and points are determined at one point.** -/
theorem areNaturallyEquivalentOver_of_point [IsSymmetricMonoidal q]
    (b b' : nerve hasNoModulePoint.{u}.FullSubcategory ⊗ (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V)
    (hb : b ≫ q = smashProj algebraEnvelope (cubeFamilies.proj 0))
    (hb' : b' ≫ q = smashProj algebraEnvelope (cubeFamilies.proj 0))
    (hbc : ∀ e e', IsCoCartesianEdge algebraEnvelope e →
      IsCoCartesianEdge (cubeFamilies.proj 0) e' → IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (hbc' : ∀ e e', IsCoCartesianEdge algebraEnvelope e →
      IsCoCartesianEdge (cubeFamilies.proj 0) e' → IsCoCartesianEdge q (b'.app (op ⦋1⦌) (e, e')))
    (h : AreNaturallyEquivalentOver q
      (nerve hasNoModulePoint.{u}.FullSubcategory ◁ CubeGrid.toCubeFamilies 0 ≫ b)
      (nerve hasNoModulePoint.{u}.FullSubcategory ◁ CubeGrid.toCubeFamilies 0 ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have hS : IsSymmetricMonoidal q := ‹_›
  have hq := hS.isCoCartesianFibration
  have := hq.1
  let A := nerve hasNoModulePoint.{u}.FullSubcategory
  let β := smashProj algebraEnvelope.{u} (𝟙 NFin.{u})
  have hW : IsSymmetricMonoidal (powers.proj q β) :=
    isSymmetricMonoidal_powers hS (isPartitionFamily_smashProj _)
  have hWc := hW.isCoCartesianFibration
  have := hWc.1
  have lifts : ∀ c : A ⊗ (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V,
      c ≫ q = smashProj algebraEnvelope (cubeFamilies.proj 0) →
      (∀ e e', IsCoCartesianEdge algebraEnvelope e → IsCoCartesianEdge (cubeFamilies.proj 0) e' →
        IsCoCartesianEdge q (c.app (op ⦋1⦌) (e, e'))) →
      ∃ m : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ powers q β,
        IsSymMonFunctor (cubeFamilies.proj 0) (powers.proj q β) m ∧
        A ◁ m ≫ powers.eval q β = c := fun c hc hcc => by
    obtain ⟨m, hm, he⟩ := exists_powers_hom q β (cubeFamilies.proj 0) c
      (by rw [hc, whiskerLeft_smashProj])
    exact ⟨m, ⟨hm, fun e hec => isCoCartesianEdge_powers hq fun a =>
      (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌))
        ((A.σ 0 a, e) : (A ⊗ (cubeFamilies.{u} 0 : SSet.{u}) : SSet.{u}) _⦋1⦌))).mpr
        (hcc _ e (isCoCartesianEdge_σ_zero (D := FinPtd.{u}) (innerFibration_nerveMap _) a) hec)⟩,
      he⟩
  obtain ⟨m, hm, he⟩ := lifts b hb hbc
  obtain ⟨m', hm', he'⟩ := lifts b' hb' hbc'
  -- the values at the point
  let g₀ : (nerve (CubeGrid.{u} 0)) _⦋0⦌ := nerveEquiv.symm pointGrid
  let k : (Δ[0] : SSet.{u}) ⟶ (cubeFamilies.{u} 0 : SSet.{u}) :=
    SSet.const g₀ ≫ CubeGrid.toCubeFamilies 0
  have hk : AreNaturallyEquivalentOver (powers.proj q β) (k ≫ m) (k ≫ m') := by
    refine areNaturallyEquivalentOver_of_eval hq
      ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (hm.1.trans hm'.1.symm)).trans
        (Category.assoc _ _ _).symm)) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc _ k m,
      MonoidalCategory.whiskerLeft_comp_assoc _ k m', he, he',
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := hk.exists_invertibleTransformation
  let o₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let t := pointFamilies ≫ m
  let t' := pointFamilies ≫ m'
  let x₁ : (nerve (Sub FinPtd.semiInert.{u})) _⦋0⦌ := nerveEquiv.symm (toSub _ (FinPtd.of 1))
  have hval : ∀ l : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ powers q β,
      (k ≫ l).app _ o₀ = (pointFamilies ≫ l).app _ x₁ := fun l => by
    refine Eq.trans ?_ (congrArg (l.app _) toCubeFamilies_pointGrid)
    exact congrArg (fun z => l.app _ ((CubeGrid.toCubeFamilies 0).app _ z))
      (InfinityCat.const_app_vertex g₀ o₀)
  let f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const o₀) (𝟙 Δ[1]) ≫ H))
  have hf : IsInvertibleEdge f := isInvertibleEdge_of_edge_eq rfl (hHi o₀)
  have hsrc : (powers q β).δ 1 f.edge = t.app _ x₁ := by
    refine (δ_one_component H o₀).trans ?_
    rw [h₀]; exact hval m
  have htgt : (powers q β).δ 0 f.edge = t'.app _ x₁ := by
    refine (δ_zero_component H o₀).trans ?_
    rw [h₁]; exact hval m'
  have hpt : (powers.proj q β).app _ ((k ≫ m).app _ o₀) = nerveEquiv.symm (FinPtd.of.{u} 1) := by
    rw [hval]
    refine (congrArg (fun φ => φ.app _ x₁) (show (pointFamilies ≫ m) ≫ powers.proj q β =
      nerveMap (subIncl FinPtd.semiInert.{u}) by
        rw [Category.assoc, hm.1, pointFamilies_comp_proj])).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hdeg : (powers.proj q β).app _ f.edge =
      NFin.{u}.σ 0 (nerveEquiv.symm (FinPtd.of.{u} 1)) := by
    change (H ≫ powers.proj q β).app _ (SSet.yonedaEquiv (lift (SSet.const o₀) (𝟙 Δ[1]))) = _
    rw [hH, ← hpt]
    refine Eq.trans ?_ (σ_naturality_apply ((k ≫ m) ≫ powers.proj q β) 0 o₀)
    exact congrArg (((k ≫ m) ≫ powers.proj q β).app (op ⦋1⦌))
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[0] : SSet.{u}).map r.op o₀) (Subsingleton.elim _ _))
  obtain ⟨e₁, he₁, hinv⟩ := exists_invertible_fibre_edge hf hdeg
  -- algebras over semi-inert maps
  have hcart : ∀ {l : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ powers q β},
      IsSymMonFunctor (cubeFamilies.proj 0) (powers.proj q β) l →
      homVertexEquiv _ _ (pointFamilies ≫ l) ∈ cartesianCondition
        (powers.proj q β : _ ⟶ nerve FinPtd.{u}) (nerveMap (subIncl _)) FinPtd.inertMaps :=
    fun {l} hl z hz => by
      rw [Equiv.symm_apply_apply]
      exact hl.2 _ (isCoCartesianEdge_pointFamilies z hz)
  have hover : ∀ {l : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ powers q β},
      IsSymMonFunctor (cubeFamilies.proj 0) (powers.proj q β) l →
      (pointFamilies ≫ l) ≫ powers.proj q β = nerveMap (subIncl FinPtd.semiInert.{u}) :=
    fun hl => by rw [Category.assoc, hl.1, pointFamilies_comp_proj]
  have hm₀ := areNaturallyEquivalentOver_semiInert hW
    (fun _ hx => hW.isFinalOver_of_app_eq_zero hx)
    (hasInitialUnits_powers (algebraInclusion ⋙ ModuleFamily.indexFunctor) hS
      isInitialEmptyAlgebraFamily rfl)
    (hover hm) (hover hm') (hcart hm) (hcart hm') (a := (fibre _ _ : SSet.{u}).δ 1 e₁)
    (a' := (fibre _ _ : SSet.{u}).δ 0 e₁) ((congrArg ((powers q β).δ 1) he₁).trans hsrc)
    ((congrArg ((powers q β).δ 0) he₁).trans htgt) (Edge.mk' e₁) hinv
  have hfin := areNaturallyEquivalentOver_eval
    (areNaturallyEquivalentOver_of_pointFamilies hWc hm hm' hm₀)
  rwa [he, he'] at hfin

end FieldTheoryResults.DefectTriple

end
