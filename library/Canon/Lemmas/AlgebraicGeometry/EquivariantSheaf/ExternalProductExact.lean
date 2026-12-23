/-
Exactness of external products of equivariant sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.ExternalProduct
import Canon.Lemmas.Algebra.Homology.BiexactTotal
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Mathlib.RingTheory.Flat.Basic

/-!
# External products are exact in each variable

Over the complex numbers tensor products are exact, and the part of a given weight of the tensor
product of all sections is a direct summand, so external products are exact in each variable.
Hence their totalisations keep quasi-isomorphisms of unbounded complexes in both variables.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.quasiIso_externalTotal_map`
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct Limits ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace External

variable (M : X.Modules) (N : Y.Modules)

open scoped Classical in
/-- The projection to the tensors with weights adding up to `k`. -/
def weightProj (U : P × Q) (k : ℤ) : PairTot M N U →ₗ[ℂ] PairTot M N U :=
  TensorProduct.lift (DirectSum.toModule ℂ ℤ _ fun i =>
    (DirectSum.toModule ℂ ℤ (M.obj.obj (⟨U.1, i⟩ : X.Site) →ₗ[ℂ] PairTot M N U) fun j =>
      if i + j = k then
        ((TensorProduct.mk ℂ (Tot M U.1) (Tot N U.2) ∘ₗ totOf M U.1 i).flip ∘ₗ totOf N U.2 j)
      else 0).flip)

open scoped Classical in
theorem weightProj_totOf (U : P × Q) (k i j : ℤ) (x : M.obj.obj (⟨U.1, i⟩ : X.Site))
    (y : N.obj.obj (⟨U.2, j⟩ : Y.Site)) :
    weightProj M N U k (totOf M U.1 i x ⊗ₜ totOf N U.2 j y) =
      if i + j = k then totOf M U.1 i x ⊗ₜ totOf N U.2 j y else 0 := by
  rw [weightProj, TensorProduct.lift.tmul, DirectSum.toModule_lof, LinearMap.flip_apply,
    DirectSum.toModule_lof]
  split_ifs
  · rfl
  · rfl

/-- Induction on tensors of sections of given weights. -/
theorem pairTot_induction {U : P × Q} {motive : PairTot M N U → Prop}
    (htmul : ∀ i j (x : M.obj.obj (⟨U.1, i⟩ : X.Site)) (y : N.obj.obj (⟨U.2, j⟩ : Y.Site)),
      motive (totOf M U.1 i x ⊗ₜ totOf N U.2 j y))
    (hadd : ∀ z z', motive z → motive z' → motive (z + z')) (z : PairTot M N U) : motive z := by
  have h0 : motive 0 := by simpa using htmul 0 0 0 0
  induction z using TensorProduct.induction_on with
  | zero => exact h0
  | add z z' hz hz' => exact hadd z z' hz hz'
  | tmul x y =>
    induction x using DirectSum.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add x x' hx hx' => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hx'
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact h0
      | add y y' hy hy' => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hy'
      | of j y => exact htmul i j x y

theorem weightProj_mem (A : (X.prod Y).Site) (z : PairTot M N A.pos) :
    weightProj M N A.pos A.wt z ∈ weightPart M N A := by
  induction z using pairTot_induction with
  | hadd z z' hz hz' => rw [map_add]; exact add_mem hz hz'
  | htmul i j x y =>
    rw [weightProj_totOf]
    split_ifs with h
    · exact Submodule.subset_span ⟨i, j, x, y, h, rfl⟩
    · exact zero_mem _

theorem weightProj_eq_self {A : (X.prod Y).Site} {z : PairTot M N A.pos}
    (hz : z ∈ weightPart M N A) : weightProj M N A.pos A.wt z = z := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add z z' _ _ hz hz' => rw [map_add, hz, hz']
  | smul c z _ hz => rw [map_smul, hz]
  | mem z hz =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := hz
    rw [weightProj_totOf, if_pos hij]

variable {M N} {M' : X.Modules} {N' : Y.Modules}

theorem weightProj_pairTotMap (φ : M ⟶ M') (ψ : N ⟶ N') (U : P × Q) (k : ℤ)
    (z : PairTot M N U) :
    weightProj M' N' U k (pairTotMap φ ψ U z) = pairTotMap φ ψ U (weightProj M N U k z) := by
  induction z using pairTot_induction with
  | hadd z z' hz hz' => simp only [map_add, hz, hz']
  | htmul i j x y =>
    rw [pairTotMap_totOf, weightProj_totOf, weightProj_totOf]
    split_ifs
    · rw [pairTotMap_totOf]
    · rw [map_zero]

/-- A short complex whose middle term is reached on all sections is exact on weight parts. -/
theorem exists_mem_weightPart {M'' : X.Modules} {N'' : Y.Modules} {φ : M ⟶ M'} {φ' : M' ⟶ M''}
    {ψ : N ⟶ N'} {ψ' : N' ⟶ N''} {A : (X.prod Y).Site}
    (h : Function.Exact (pairTotMap φ ψ A.pos) (pairTotMap φ' ψ' A.pos))
    {z : PairTot M' N' A.pos} (hz : z ∈ weightPart M' N' A)
    (hz' : pairTotMap φ' ψ' A.pos z = 0) :
    ∃ w ∈ weightPart M N A, pairTotMap φ ψ A.pos w = z := by
  obtain ⟨w, hw⟩ := (h z).1 hz'
  exact ⟨_, weightProj_mem M N A w, by
    rw [← weightProj_pairTotMap, hw, weightProj_eq_self M' N' hz]⟩

theorem totMapLin_id (M : X.Modules) (U : P) : totMapLin U (𝟙 M) = LinearMap.id :=
  LinearMap.ext fun y => DirectSum.ext_component ℂ fun d => totMapLin_apply (𝟙 M) y d

/-- An exact sequence of modules is exact on all sections. -/
theorem exact_totMapLin {S : ShortComplex X.Modules} (hS : S.Exact) (U : P) :
    Function.Exact (totMapLin U S.f) (totMapLin U S.g) :=
  LinearMap.exact_iff.2
    (SetLike.ext fun y => by
      have := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (exact_map_totFunctor U S hS)
      exact (SetLike.ext_iff.1 this y).symm)

end External

open External

instance : (externalProduct X Y).Additive where
  map_add {M M' φ φ'} := NatTrans.ext <| funext fun N => External.hom_ext fun A i j x y _ =>
    Subtype.ext <|
      (pairTotMap_totOf (φ + φ') (𝟙 N) A.pos i j x y).trans
        ((congrArg₂ (· ⊗ₜ[ℂ] ·) (map_add (totOf M' A.pos.1 i) _ _) rfl).trans
          ((TensorProduct.add_tmul _ _ _).trans
            (congrArg₂ (· + ·) (pairTotMap_totOf φ (𝟙 N) A.pos i j x y).symm
              (pairTotMap_totOf φ' (𝟙 N) A.pos i j x y).symm)))

instance (M : X.Modules) : ((externalProduct X Y).obj M).Additive where
  map_add {N N' ψ ψ'} := External.hom_ext fun A i j x y _ => Subtype.ext <|
    (pairTotMap_totOf (𝟙 M) (ψ + ψ') A.pos i j x y).trans
      ((congrArg₂ (· ⊗ₜ[ℂ] ·) rfl (map_add (totOf N' A.pos.2 j) _ _)).trans
        ((TensorProduct.tmul_add _ _ _).trans
          (congrArg₂ (· + ·) (pairTotMap_totOf (𝟙 M) ψ A.pos i j x y).symm
            (pairTotMap_totOf (𝟙 M) ψ' A.pos i j x y).symm)))

instance (N : Y.Modules) : ((externalProduct X Y).flip.obj N).Additive where
  map_add := by
    intros
    simp [Functor.map_add]

instance preservesHomology_externalProduct_obj (M : X.Modules) :
    ((externalProduct X Y).obj M).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => RightModule.exact_of_evaluation fun A =>
    (ShortComplex.moduleCat_exact_iff _).2 fun (z : weightPart M S.X₂ A) hz => by
      have h : Function.Exact (pairTotMap (𝟙 M) S.f A.pos) (pairTotMap (𝟙 M) S.g A.pos) := by
        simp only [pairTotMap, totMapLin_id]
        exact Module.Flat.lTensor_exact _ (exact_totMapLin hS A.pos.2)
      obtain ⟨w, hw, hw'⟩ := exists_mem_weightPart h z.2 (congrArg Subtype.val hz)
      exact ⟨⟨w, hw⟩, Subtype.ext hw'⟩

instance preservesHomology_externalProduct_flip_obj (N : Y.Modules) :
    ((externalProduct X Y).flip.obj N).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => RightModule.exact_of_evaluation fun A =>
    (ShortComplex.moduleCat_exact_iff _).2 fun (z : weightPart S.X₂ N A) hz => by
      have h : Function.Exact (pairTotMap S.f (𝟙 N) A.pos) (pairTotMap S.g (𝟙 N) A.pos) := by
        simp only [pairTotMap, totMapLin_id]
        exact Module.Flat.rTensor_exact _ (exact_totMapLin hS A.pos.1)
      obtain ⟨w, hw, hw'⟩ := exists_mem_weightPart h z.2 (congrArg Subtype.val hz)
      exact ⟨⟨w, hw⟩, Subtype.ext hw'⟩

variable (X Y) in
/-- The external product of complexes: the total complex of the external products of their
terms. -/
def externalTotal :
    CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ ⥤
      CochainComplex (X.prod Y).Modules ℤ :=
  (externalProduct X Y).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor (X.prod Y).Modules (up ℤ) (up ℤ) (up ℤ))

/-- The external product of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_externalTotal_map {K K' : CochainComplex X.Modules ℤ} (φ : K ⟶ K') [QuasiIso φ]
    {L L' : CochainComplex Y.Modules ℤ} (ψ : L ⟶ L') [QuasiIso ψ] :
    QuasiIso (HomologicalComplex.mapBifunctorMap φ ψ (externalProduct X Y) (up ℤ)) := by
  have : ∀ A M, ((externalProduct X Y).obj M ⋙ RightModule.valueAt ℂ A).PreservesHomology :=
    fun A M => Functor.preservesHomology_of_map_exact _ fun S hS =>
      (hS.map ((externalProduct X Y).obj M)).map (RightModule.valueAt ℂ A)
  have : ∀ A N, ((externalProduct X Y).flip.obj N ⋙ RightModule.valueAt ℂ A).PreservesHomology :=
    fun A N => Functor.preservesHomology_of_map_exact _ fun S hS =>
      (hS.map ((externalProduct X Y).flip.obj N)).map (RightModule.valueAt ℂ A)
  exact CochainComplex.quasiIso_mapBifunctorMap_of_detect inferInstance inferInstance
    (externalProduct X Y) (RightModule.valueAt ℂ (C := (X.prod Y).Site))
    (fun f h => RightModule.quasiIso_of_valueAt f h) φ ψ

end AlgebraicGeometry.GradedRingDiagram

end
