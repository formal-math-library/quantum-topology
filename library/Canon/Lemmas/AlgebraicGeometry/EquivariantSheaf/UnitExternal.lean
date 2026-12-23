/-
The external product with the structure sheaf, on the diagonal.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.RingHom.Flat

/-!
# The external product with the structure sheaf, on the diagonal

On a square `U × U` the sum of the weights of `O ⊠ M` is the extension of that of `M` along
`b ↦ 1 ⊗ b`, a flat section of multiplication; multiplication takes it to the sum of the weights
of `M` at `U`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.mulTot`, `diagValue`
* `AlgebraicGeometry.GradedRingDiagram.totUnitExternalIso`
-/

open CategoryTheory TensorProduct DirectSum LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open External

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

variable (X) in
/-- The external product with the structure sheaf on the left. -/
abbrev unitExternal : X.Modules ⥤ (X.prod X).Modules :=
  (externalProduct X X).obj (unitSheaf X)

variable (M : X.Modules) (U : P)

/-- The multiplication of the functions of a square, the pullback along the diagonal. -/
abbrev mulFunctions : X.ring U ⊗[ℂ] X.ring U →ₐ[ℂ] X.ring U :=
  (Map.diagonal X).app U

theorem mulFunctions_tmul (a b : X.ring U) : mulFunctions U (a ⊗ₜ[ℂ] b) = a * b :=
  Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ (X.ring U)) (AlgHom.id ℂ (X.ring U))
    (fun _ _ => Commute.all _ _) a b

/-- A function times a section. -/
def mulTot : PairTot (unitSheaf X) M (U, U) →ₗ[ℂ] Tot M U :=
  TensorProduct.lift ((LinearMap.lsmul (X.ring U) (Tot M U)).restrictScalars₁₂ ℂ ℂ ∘ₗ
    totUnitValue U)

theorem mulTot_tmul (a : Tot (unitSheaf X) U) (m : Tot M U) :
    mulTot M U (a ⊗ₜ m) = totUnitValue U a • m :=
  rfl

theorem mulTot_pairAct (s : X.ring U ⊗[ℂ] X.ring U) (z : PairTot (unitSheaf X) M (U, U)) :
    mulTot M U (pairAct (unitSheaf X) M (U, U) s z) =
      mulFunctions U s • mulTot M U z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
  | tmul a m =>
    induction s using TensorProduct.induction_on with
    | zero =>
      erw [map_zero, map_zero]
      simp
    | add s s' hs hs' =>
      erw [map_add, map_add]
      rw [hs, hs', map_add (mulFunctions U), add_smul]
    | tmul f g =>
      rw [pairAct_tmul, TensorProduct.map_tmul, mulTot_tmul, mulTot_tmul, mulFunctions_tmul,
        show (act (unitSheaf X) U f) a = f • a from rfl, show (act M U g) m = g • m from rfl,
        totUnitValue_smul, smul_smul, smul_smul]
      congr 1
      ring

theorem mulTot_pairRes {U V : P} (h : U ≤ V) (z : PairTot (unitSheaf X) M (U, U)) :
    mulTot M V (pairRes (unitSheaf X) M (show (U, U) ≤ (V, V) from ⟨h, h⟩) z) =
      totRes M h (mulTot M U z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero (totRes M h)).symm
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a m =>
    rw [pairRes_tmul, mulTot_tmul, mulTot_tmul, totUnitValue_totRes]
    exact ((totRes M h).map_smulₛₗ _ _).symm

theorem pairRes_pairRes {N : X.Modules} {U V W : P × P} (h : U ≤ V) (h' : V ≤ W)
    (z : PairTot N M U) :
    pairRes N M h' (pairRes N M h z) = pairRes N M (h.trans h') z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => simp only [pairRes_tmul, totRes_trans]

open scoped Classical in
/-- A section of `O ⊠ M` restricted to `U × U` and multiplied, zero unless that lies in its
open. -/
def diagValue (A : (X.prod X).Site) : ((unitExternal X).obj M).obj.obj A →ₗ[ℂ] Tot M U :=
  if h : A.pos ≤ (U, U) then
    mulTot M U ∘ₗ pairRes (unitSheaf X) M h ∘ₗ (External.weightPart (unitSheaf X) M A).subtype
  else 0

theorem diagValue_of_le {A : (X.prod X).Site} (h : A.pos ≤ (U, U))
    (z : ((unitExternal X).obj M).obj.obj A) :
    diagValue M U A z = mulTot M U (pairRes (unitSheaf X) M h z.1) := by
  rw [diagValue, dif_pos h]
  rfl

theorem totRes_diagValue {U V : P} (hUV : U ≤ V) {A : (X.prod X).Site} (h : A.pos ≤ (U, U))
    (z : ((unitExternal X).obj M).obj.obj A) :
    totRes M hUV (diagValue M U A z) = diagValue M V A z := by
  rw [diagValue_of_le M U h, diagValue_of_le M V (h.trans ⟨hUV, hUV⟩), ← mulTot_pairRes M hUV,
    pairRes_pairRes]

theorem diagValue_map {A' A : (X.prod X).Site} (f : A' ⟶ A) (h : A'.pos ≤ A.pos)
    (hA : A.pos ≤ (U, U)) (z : ((unitExternal X).obj M).obj.obj A') :
    diagValue M U A (((unitExternal X).obj M).obj.map f z) =
      (Map.diagonal X).app U ((X.prod X).res hA f.1) • diagValue M U A' z := by
  rw [diagValue_of_le M U hA, diagValue_of_le M U (h.trans hA)]
  show mulTot M U (pairRes _ M hA (pairMap (unitSheaf X) M f z.1)) = _
  rw [pairMap_of_le _ M f h]
  exact (congrArg (mulTot M U)
    (pairRes_pairAct (unitSheaf X) M hA f.1 (pairRes (unitSheaf X) M h z.1))).trans
      ((mulTot_pairAct M U _ _).trans
        (congrArg (fun w => mulFunctions U _ • mulTot M U w) (pairRes_pairRes M h hA z.1)))

theorem totUnitValue_totRes_totOf {U V : P} (h : U ≤ V) (i : ℤ)
    (g : (unitSheaf X).obj.obj (⟨U, i⟩ : X.Site)) :
    totUnitValue V (totRes (unitSheaf X) h (totOf _ U i g)) ∈ X.piece V i := by
  rw [totUnitValue_totRes, totUnitValue_totOf]
  exact res_mem_piece h (unitValue_mem _ g)

/-- Multiplication is natural in the module. -/
theorem diagValue_unitExternal_map {N : X.Modules} (ψ : M ⟶ N) (A : (X.prod X).Site)
    (z : ((unitExternal X).obj M).obj.obj A) :
    diagValue N U A (((unitExternal X).map ψ).hom.app A z) = totMap U ψ (diagValue M U A z) := by
  by_cases h : A.pos ≤ (U, U)
  swap
  · rw [diagValue, dif_neg h, diagValue, dif_neg h]
    exact (map_zero (totMap U ψ)).symm
  rw [diagValue_of_le N U h, diagValue_of_le M U h]
  show mulTot N U (pairRes _ N h (pairTotMap (𝟙 (unitSheaf X)) ψ A.pos z.1)) = _
  generalize z.1 = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a m =>
    rw [pairTotMap, TensorProduct.map_tmul, totMapLin_id, pairRes_tmul, pairRes_tmul, mulTot_tmul,
      mulTot_tmul, map_smul, totRes_totMap]
    rfl

/-- Multiplication keeps the weight. -/
theorem exists_totOf_eq_diagValue (A : (X.prod X).Site)
    (z : ((unitExternal X).obj M).obj.obj A) :
    ∃ x, totOf M U A.wt x = diagValue M U A z := by
  suffices h : diagValue M U A z ∈ LinearMap.range (totOf M U A.wt) from h
  by_cases h : A.pos ≤ (U, U)
  swap
  · rw [diagValue, dif_neg h]
    exact zero_mem _
  rw [diagValue_of_le M U h]
  obtain ⟨z, hz⟩ := z
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add, map_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hz
  | mem z hz =>
    obtain ⟨i, j, g, x, hij, rfl⟩ := hz
    rw [pairRes_tmul, mulTot_tmul,
      show totRes M h.2 (totOf M A.pos.2 j x) = totOf M U j (M.obj.map (homComponent h.2 j j 1) x)
        from DirectSum.toModule_lof _ _ _,
      smul_totOf (show j + i = A.wt by omega) (totUnitValue_totRes_totOf h.1 i g)]
    exact LinearMap.mem_range_self _ _

/-! ### The sum of the weights on a square -/

/-- A section of `M` on `U` as one of `O ⊠ M` on `U × U`. -/
def oneTmul (e : ℤ) : M.obj.obj (⟨U, e⟩ : X.Site) →ₗ[ℂ]
    ((unitExternal X).obj M).obj.obj (⟨(U, U), e⟩ : (X.prod X).Site) :=
  LinearMap.codRestrict (External.weightPart (unitSheaf X) M ⟨(U, U), e⟩)
    (TensorProduct.mk ℂ _ _ (totOf (unitSheaf X) U 0 (unitOne U)) ∘ₗ totOf M U e)
    fun x => Submodule.subset_span ⟨0, e, unitOne U, x, zero_add e, rfl⟩

theorem oneTmul_coe (e : ℤ) (x : M.obj.obj (⟨U, e⟩ : X.Site)) :
    (oneTmul M U e x).1 = totOf (unitSheaf X) U 0 (unitOne U) ⊗ₜ totOf M U e x :=
  rfl

theorem diagValue_oneTmul (e : ℤ) (x : M.obj.obj (⟨U, e⟩ : X.Site)) :
    diagValue M U (⟨(U, U), e⟩ : (X.prod X).Site) (oneTmul M U e x) = totOf M U e x := by
  rw [diagValue_of_le M U (A := (⟨(U, U), e⟩ : (X.prod X).Site)) le_rfl, oneTmul_coe, pairRes_tmul,
    totRes_self, totRes_self, mulTot_tmul, totUnitValue_totOf, unitValue_unitOne, one_smul]

/-- A morphism inside a square acts on tensors of sections as its function. -/
theorem unitExternal_map_coe {d e : ℤ} (f : (⟨(U, U), d⟩ : (X.prod X).Site) ⟶ ⟨(U, U), e⟩)
    (z : ((unitExternal X).obj M).obj.obj (⟨(U, U), d⟩ : (X.prod X).Site)) :
    (((unitExternal X).obj M).obj.map f z).1 = pairAct (unitSheaf X) M (U, U) f.1 z.1 := by
  show pairMap (unitSheaf X) M f z.1 = _
  rw [pairMap_of_le _ M f le_rfl]
  exact congrArg (pairAct (unitSheaf X) M (U, U) f.1) (pairRes_refl (unitSheaf X) M (U, U) z.1)

/-- `totToPairTot` for `O ⊠ M` on a square. -/
abbrev squareIncl : Tot ((unitExternal X).obj M) (U, U) →ₗ[ℂ] PairTot (unitSheaf X) M (U, U) :=
  totToPairTot (unitSheaf X) M (U, U)

theorem squareIncl_totOf (d : ℤ)
    (z : ((unitExternal X).obj M).obj.obj (⟨(U, U), d⟩ : (X.prod X).Site)) :
    squareIncl M U (totOf _ (U, U) d z) = z.1 :=
  totToPairTot_totOf _ M (U, U) d z

theorem squareIncl_smul (s : (X.prod X).ring (U, U)) (w : Tot ((unitExternal X).obj M) (U, U)) :
    squareIncl M U (s • w) = pairAct (unitSheaf X) M (U, U) s (squareIncl M U w) :=
  totToPairTot_smul _ M (U, U) s w

open scoped Classical in
/-- `y ↦ 1 ⊗ y` on sums of sections of all weights. -/
def oneTmulTot : Tot M U →ₗ[ℂ] Tot ((unitExternal X).obj M) (U, U) :=
  DirectSum.toModule ℂ ℤ _ fun e => totOf _ (U, U) e ∘ₗ oneTmul M U e

theorem oneTmulTot_totOf (e : ℤ) (x : M.obj.obj (⟨U, e⟩ : X.Site)) :
    oneTmulTot M U (totOf M U e x) = totOf _ (U, U) e (oneTmul M U e x) :=
  DirectSum.toModule_lof _ _ _

theorem squareIncl_oneTmulTot (m : Tot M U) :
    squareIncl M U (oneTmulTot M U m) = totOf (unitSheaf X) U 0 (unitOne U) ⊗ₜ m := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', TensorProduct.tmul_add]
  | of e x =>
    show squareIncl M U (oneTmulTot M U (totOf M U e x)) = _
    rw [oneTmulTot_totOf, squareIncl_totOf, oneTmul_coe]
    rfl

theorem squareIncl_injective : Function.Injective (squareIncl M U) :=
  (totToPairTot_bijective _ M (U, U)).1

theorem oneTmulTot_smul (b : X.ring U) (m : Tot M U) :
    oneTmulTot M U (b • m) =
      (show (X.prod X).ring (U, U) from (1 : X.ring U) ⊗ₜ[ℂ] b) • oneTmulTot M U m := by
  refine squareIncl_injective M U ?_
  rw [squareIncl_smul, squareIncl_oneTmulTot, squareIncl_oneTmulTot]
  erw [pairAct_tmul, TensorProduct.map_tmul]
  rw [act_one]
  rfl

/-- The functions of the second factor inside those of a square. -/
abbrev sndFunctions : X.ring U →+* (X.prod X).ring (U, U) :=
  (Algebra.TensorProduct.includeRight (R := ℂ) (A := X.ring U) (B := X.ring U)).toRingHom

theorem diagonal_comp_sndFunctions :
    ((Map.diagonal X).app U).toRingHom.comp (sndFunctions U) = RingHom.id _ :=
  RingHom.ext fun b => (mulFunctions_tmul U 1 b).trans (one_mul b)

theorem flat_sndFunctions : (sndFunctions (X := X) U).Flat := by
  have h₁ : (algebraMap (X.ring U) (X.ring U ⊗[ℂ] X.ring U)).Flat :=
    RingHom.flat_algebraMap_iff.2 inferInstance
  exact h₁.comp (RingHom.Flat.of_bijective
    (f := (Algebra.TensorProduct.comm ℂ (X.ring U) (X.ring U)).toRingEquiv.toRingHom)
    (Algebra.TensorProduct.comm ℂ (X.ring U) (X.ring U)).bijective)

/-- `y ↦ 1 ⊗ y`, over the functions on `U`. -/
def oneTmulHom : (totFunctor U).obj M ⟶ (ModuleCat.restrictScalars (sndFunctions U)).obj
    ((totFunctor (U, U)).obj ((unitExternal X).obj M)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (sndFunctions U)).obj
      ((totFunctor (U, U)).obj ((unitExternal X).obj M)))
    { toFun := oneTmulTot M U
      map_add' := map_add _
      map_smul' := oneTmulTot_smul M U }

/-- The comparison with the extension of scalars. -/
def squareHom : (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M) ⟶
    (totFunctor (U, U)).obj ((unitExternal X).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj (sndFunctions U)).homEquiv _ _).symm (oneTmulHom M U)

theorem squareHom_tmul (r : (X.prod X).ring (U, U)) (m : Tot M U) :
    letI := (sndFunctions (X := X) U).toAlgebra
    squareHom M U (show (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M) from
      r ⊗ₜ[X.ring U] m) = r • oneTmulTot M U m :=
  rfl

/-- An elementary tensor of the extension of scalars. -/
def squareTmul (r : (X.prod X).ring (U, U)) :
    Tot M U →+ (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M) :=
  letI := (sndFunctions (X := X) U).toAlgebra
  show Tot M U →+ (X.prod X).ring (U, U) ⊗[X.ring U] Tot M U from
    (TensorProduct.mk (X.ring U) ((X.prod X).ring (U, U)) (Tot M U) r).toAddMonoidHom

theorem squareTmul_add (r r' : (X.prod X).ring (U, U)) :
    squareTmul M U (r + r') = squareTmul M U r + squareTmul M U r' :=
  letI := (sndFunctions (X := X) U).toAlgebra
  AddMonoidHom.ext fun m => TensorProduct.add_tmul r r' m

theorem squareTmul_zero : squareTmul M U 0 = 0 :=
  letI := (sndFunctions (X := X) U).toAlgebra
  AddMonoidHom.ext fun m => TensorProduct.zero_tmul _ m

theorem squareTmul_mul (b : X.ring U) (r : (X.prod X).ring (U, U)) (m : Tot M U) :
    squareTmul M U (sndFunctions U b * r) m = squareTmul M U r (b • m) :=
  letI := (sndFunctions (X := X) U).toAlgebra
  TensorProduct.smul_tmul b r m

theorem squareIncl_squareHom_squareTmul (r : (X.prod X).ring (U, U)) (m : Tot M U) :
    squareIncl M U (squareHom M U (squareTmul M U r m)) =
      pairAct (unitSheaf X) M (U, U) r (totOf (unitSheaf X) U 0 (unitOne U) ⊗ₜ m) :=
  (congrArg (squareIncl M U) (squareHom_tmul M U r m)).trans
    ((squareIncl_smul M U r _).trans (congrArg _ (squareIncl_oneTmulTot M U m)))

/-- A function of the first factor inside those of a square. -/
def fstFunction (a : X.ring U) : (X.prod X).ring (U, U) :=
  a ⊗ₜ[ℂ] (1 : X.ring U)

theorem sndFunctions_mul_fstFunction (a b : X.ring U) :
    sndFunctions U b * fstFunction U a = (show (X.prod X).ring (U, U) from a ⊗ₜ[ℂ] b) := by
  show ((1 : X.ring U) ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] (1 : X.ring U)) = a ⊗ₜ[ℂ] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Tensors of sections inside the extension of scalars. -/
def squareBack : PairTot (unitSheaf X) M (U, U) →+
    (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => squareTmul M U (fstFunction U (totUnitValue U a))) fun a a' => by
      rw [map_add, ← squareTmul_add]
      exact congrArg (squareTmul M U) (TensorProduct.add_tmul _ _ _))
    fun c a m => by
      show squareTmul M U (fstFunction U (totUnitValue U (c • a))) m =
        squareTmul M U (fstFunction U (totUnitValue U a)) (c • m)
      rw [map_smul, ← IsScalarTower.algebraMap_smul (X.ring U) c m, ← squareTmul_mul,
        sndFunctions_mul_fstFunction]
      refine congrArg (squareTmul M U · m) ?_
      show (c • totUnitValue U a) ⊗ₜ[ℂ] (1 : X.ring U) = totUnitValue U a ⊗ₜ[ℂ] algebraMap ℂ _ c
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem squareBack_tmul (a : Tot (unitSheaf X) U) (m : Tot M U) :
    squareBack M U (a ⊗ₜ m) = squareTmul M U (fstFunction U (totUnitValue U a)) m :=
  rfl

theorem squareIncl_squareHom_squareBack (z : PairTot (unitSheaf X) M (U, U)) :
    squareIncl M U (squareHom M U (squareBack M U z)) = z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (fun v => squareIncl M U (squareHom M U v)) (map_zero (squareBack M U))).trans
      ((congrArg (squareIncl M U) (map_zero _)).trans (map_zero _))
  | add z z' hz hz' =>
    exact (congrArg (fun v => squareIncl M U (squareHom M U v))
      (map_add (squareBack M U) z z')).trans
      ((congrArg (squareIncl M U) (map_add _ _ _)).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) hz hz')))
  | tmul a m =>
    rw [squareBack_tmul, squareIncl_squareHom_squareTmul]
    refine (LinearMap.congr_fun (pairAct_tmul (unitSheaf X) M (U, U) (totUnitValue U a) 1)
      _).trans ?_
    rw [TensorProduct.map_tmul, act_one]
    exact congrArg (· ⊗ₜ[ℂ] m) ((totUnitEquiv U).symm_apply_apply a)

theorem squareBack_squareHom
    (w : (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M)) :
    squareBack M U (squareIncl M U (squareHom M U w)) = w := by
  let := (sndFunctions (X := X) U).toAlgebra
  change (X.prod X).ring (U, U) ⊗[X.ring U] Tot M U at w
  induction w using TensorProduct.induction_on with
  | zero => exact (congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans (map_zero _)
  | add w w' hw hw' =>
    exact (congrArg _ ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _))).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) hw hw'))
  | tmul r m =>
    show squareBack M U (squareIncl M U (squareHom M U (squareTmul M U r m))) = squareTmul M U r m
    rw [squareIncl_squareHom_squareTmul]
    have key : ∀ s : X.ring U ⊗[ℂ] X.ring U,
        squareBack M U (pairAct (unitSheaf X) M (U, U) s
          (totOf (unitSheaf X) U 0 (unitOne U) ⊗ₜ m)) = squareTmul M U s m := fun s => by
      induction s using TensorProduct.induction_on with
      | zero =>
        refine (congrArg (squareBack M U) (LinearMap.congr_fun
          (map_zero (pairAct (unitSheaf X) M (U, U))) _)).trans ((map_zero _).trans ?_)
        exact (DFunLike.congr_fun (squareTmul_zero M U) m).symm
      | add s t hs ht =>
        refine (congrArg (squareBack M U) (LinearMap.congr_fun
          (map_add (pairAct (unitSheaf X) M (U, U)) s t) _)).trans ((map_add _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) hs ht).trans (DFunLike.congr_fun (squareTmul_add M U s t) m).symm
      | tmul a b =>
        rw [pairAct_tmul, TensorProduct.map_tmul, squareBack_tmul,
          show (act (unitSheaf X) U a) (totOf (unitSheaf X) U 0 (unitOne U)) =
            a • totOf (unitSheaf X) U 0 (unitOne U) from rfl,
          show (act M U b) m = b • m from rfl, totUnitValue_smul, totUnitValue_totOf,
          unitValue_unitOne, mul_one, ← squareTmul_mul, sndFunctions_mul_fstFunction]
    exact key r

theorem squareHom_surjective : Function.Surjective (squareHom M U) := fun w =>
  ⟨squareBack M U (squareIncl M U w),
    squareIncl_injective M U (squareIncl_squareHom_squareBack M U _)⟩

/-- **On a square the sum of the weights of `O ⊠ M` is extended from `U`.** -/
def totUnitExternalIso : (totFunctor (U, U)).obj ((unitExternal X).obj M) ≅
    (ModuleCat.extendScalars (sndFunctions U)).obj ((totFunctor U).obj M) :=
  have : IsIso (squareHom M U) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Function.LeftInverse.injective (g := fun w => squareBack M U (squareIncl M U w))
      (squareBack_squareHom M U), squareHom_surjective M U⟩
  (asIso (squareHom M U)).symm

end AlgebraicGeometry.GradedRingDiagram

end
