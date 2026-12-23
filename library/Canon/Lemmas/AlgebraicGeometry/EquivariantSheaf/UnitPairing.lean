/-
The pullback along the diagonal of the external product with the structure sheaf.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitExternal

/-!
# The pullback along the diagonal of `O ⊠ M`

Multiplying a function with a section makes `M` the pullback of `O ⊠ M` along the diagonal,
naturally in `M`; the bar complex computing the derived pullback is exact away from degree zero.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.unitExternalTensorIso`
* `AlgebraicGeometry.GradedRingDiagram.exactAt_bar_unitExternal`
-/

open CategoryTheory CategoryTheory.Linear.RightModule TensorProduct LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules)

/-- A section of `O ⊠ M` and a function on an open of `X`, multiplied in `M`. -/
def diagPairApp (A : (X.prod X).Site) (B : X.Site) :
    ((unitExternal X).obj M).obj.obj A →ₗ[ℂ]
      ((Map.diagonal X).bimodule.obj (Opposite.op A)).obj.obj B →ₗ[ℂ] M.obj.obj B :=
  LinearMap.mk₂ ℂ
    (fun z (y : (Map.diagonal X).homTo A B) =>
      DirectSum.component ℂ ℤ _ B.wt (y.1 • diagValue M B.pos A z))
    (fun _ _ y => (congrArg (DirectSum.component ℂ ℤ _ B.wt)
      ((congrArg (y.1 • ·) (map_add _ _ _)).trans (smul_add _ _ _))).trans (map_add _ _ _))
    (fun c z y => (congrArg (DirectSum.component ℂ ℤ _ B.wt)
      ((congrArg (y.1 • ·) (map_smul _ c z)).trans (smul_comm _ c _))).trans (map_smul _ c _))
    (fun _ y y' => (congrArg (DirectSum.component ℂ ℤ _ B.wt)
      (add_smul y.1 y'.1 _)).trans (map_add _ _ _))
    fun c _ y => (congrArg (DirectSum.component ℂ ℤ _ B.wt)
      (smul_assoc c y.1 _)).trans (map_smul _ c _)

/-- The product is homogeneous. -/
theorem totOf_diagPairApp (A : (X.prod X).Site) (B : X.Site)
    (z : ((unitExternal X).obj M).obj.obj A) (y : (Map.diagonal X).homTo A B) :
    totOf M B.pos B.wt (diagPairApp M A B z y) = y.1 • diagValue M B.pos A z := by
  classical
  obtain ⟨x, hx⟩ := exists_totOf_eq_diagValue M B.pos A z
  have h := smul_totOf (show A.wt + (B.wt - A.wt) = B.wt by ring) y.2.1 x
  show totOf M B.pos B.wt (DirectSum.component ℂ ℤ _ B.wt (y.1 • diagValue M B.pos A z)) = _
  rw [← hx, h]
  exact congrArg (totOf M B.pos B.wt) (DirectSum.component.lof_self ℂ B.wt _)

theorem totOf_injective (U : P) (d : ℤ) : Function.Injective (totOf M U d) := by
  classical
  exact DirectSum.of_injective (β := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) d

theorem map_diagPairApp_zero (A : (X.prod X).Site) (B : X.Site)
    (z : ((unitExternal X).obj M).obj.obj A) :
    diagPairApp M A B z (0 : (Map.diagonal X).homTo A B) = 0 :=
  map_zero (diagPairApp M A B z)

/-- **The pairing of `O ⊠ M` with the bimodule of the diagonal.** -/
def diagPairing : Pairing (Map.diagonal X).bimodule ((unitExternal X).obj M) M where
  app := diagPairApp M
  naturality A {B B'} g z y := by
    change (Map.diagonal X).homTo A B at y
    refine totOf_injective M B'.pos B'.wt ((totOf_diagPairApp M A B' z _).trans ?_)
    show Map.resMul g y.1 • diagValue M B'.pos A z = _
    by_cases h : B.pos ≤ B'.pos
    · refine Eq.trans ?_ (smul_totRes_totOf h (w := B.wt) (e := B'.wt) g
        (diagPairApp M A B z y))
      rw [totOf_diagPairApp, LinearMap.map_smulₛₗ, Map.resMul_apply g h, mul_comm, mul_smul]
      by_cases hA : A.pos ≤ (B.pos, B.pos)
      · rw [totRes_diagValue M h hA]
        rfl
      · simp [y.2.2 hA]
    · obtain rfl : g = 0 := Subtype.ext (g.2.2 h)
      rw [Map.resMul, dif_neg h, LinearMap.zero_apply, zero_smul]
      exact (map_zero (totOf M B'.pos B'.wt)).symm.trans (congrArg (totOf M B'.pos B'.wt)
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.obj.map_zero B B')) _).symm)
  balanced {A' A} f B z y := by
    change (Map.diagonal X).homTo A B at y
    refine totOf_injective M B.pos B.wt ((totOf_diagPairApp M A B _ y).trans
      (Eq.trans ?_ (totOf_diagPairApp M A' B z _).symm))
    show y.1 • diagValue M B.pos A (((unitExternal X).obj M).obj.map f z) =
      ((Map.diagonal X).pullFun f B.pos * y.1) • diagValue M B.pos A' z
    by_cases hA : A.pos ≤ (B.pos, B.pos)
    · by_cases h : A'.pos ≤ A.pos
      · rw [diagValue_map M B.pos f h hA, (Map.diagonal X).pullFun_of_le f hA, mul_comm, mul_smul]
        rfl
      · obtain rfl : f = 0 := Subtype.ext (f.2.2 h)
        rw [show ((unitExternal X).obj M).obj.map (0 : A' ⟶ A) z = 0 from
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
              (((unitExternal X).obj M).obj.map_zero A' A)) z,
          map_zero, (Map.diagonal X).pullFun_of_le _ hA]
        show y.1 • 0 = (mulFunctions B.pos ((X.prod X).res hA 0) * y.1) • _
        erw [map_zero]
        rw [zero_mul, zero_smul, smul_zero]
    · rw [y.2.2 hA]
      simp

/-- A section of `M` from one of `O ⊠ M` on the square and the unit. -/
def diagLift (B : X.Site) : M.obj.obj B →ₗ[ℂ]
    ((bimoduleSum (Map.diagonal X).bimodule).obj ((unitExternal X).obj M)).obj.obj B :=
  incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) ((unitExternal X).obj M)
      (⟨(B.pos, B.pos), B.wt⟩ : (X.prod X).Site) B ∘ₗ
    (TensorProduct.mk ℂ _ _).flip (BarOpen.one (Map.diagonal X) B.pos B.wt) ∘ₗ
      oneTmul M B.pos B.wt

theorem diagPairing_desc_diagLift (B : X.Site) (x : M.obj.obj B) :
    (diagPairing M).desc.hom.app B (diagLift M B x) = x := by
  refine ((diagPairing M).desc_app_incl _ _ _ _).trans (totOf_injective M B.pos B.wt ?_)
  refine (totOf_diagPairApp M _ B _ _).trans ?_
  show (1 : X.ring B.pos) • _ = _
  rw [one_smul]
  exact diagValue_oneTmul M B.pos B.wt x

/-- Linear maps out of `O ⊠ M` at an open and weight agree if they do on tensors. -/
theorem weightPart_hom_ext {A : (X.prod X).Site} {W : Type} [AddCommGroup W] [Module ℂ W]
    {L₁ L₂ : ((unitExternal X).obj M).obj.obj A →ₗ[ℂ] W}
    (h : ∀ i j g x (hij : i + j = A.wt),
      L₁ ⟨totOf (unitSheaf X) A.pos.1 i g ⊗ₜ totOf M A.pos.2 j x,
          Submodule.subset_span ⟨i, j, g, x, hij, rfl⟩⟩ =
        L₂ ⟨totOf (unitSheaf X) A.pos.1 i g ⊗ₜ totOf M A.pos.2 j x,
          Submodule.subset_span ⟨i, j, g, x, hij, rfl⟩⟩) : L₁ = L₂ := by
  refine LinearMap.ext fun ⟨z, hz⟩ => ?_
  induction hz using Submodule.span_induction with
  | zero => exact (map_zero L₁).trans (map_zero L₂).symm
  | add z z' hz₁ hz₁' hz hz' =>
    exact (map_add L₁ ⟨z, hz₁⟩ ⟨z', hz₁'⟩).trans
      ((congrArg₂ (· + ·) hz hz').trans (map_add L₂ ⟨z, hz₁⟩ ⟨z', hz₁'⟩).symm)
  | smul c z hz₁ hz =>
    exact (map_smul L₁ c ⟨z, hz₁⟩).trans
      ((congrArg (c • ·) hz).trans (map_smul L₂ c ⟨z, hz₁⟩).symm)
  | mem z hz₁ =>
    obtain ⟨i, j, g, x, hij, rfl⟩ := hz₁
    exact h i j g x hij

theorem fstFunction_mem {U : P} {a : X.ring U} {i : ℤ} (ha : a ∈ X.piece U i) :
    fstFunction U a ∈ (X.prod X).piece (U, U) i :=
  (mem_piece _).2 ((prodCoaction_tmul (X := X) (Y := X) (U := (U, U)) ha (one_mem_piece U)).trans
    (by rw [add_zero]; rfl))

theorem sndFunctions_mem {U : P} {b : X.ring U} {i : ℤ} (hb : b ∈ X.piece U i) :
    sndFunctions U b ∈ (X.prod X).piece (U, U) i :=
  (mem_piece _).2 ((prodCoaction_tmul (X := X) (Y := X) (U := (U, U)) (one_mem_piece U) hb).trans
    (by rw [zero_add]; rfl))

/-- On a square, a tensor of sections is congruent to one with the unit. -/
theorem tensorProj_incl_generator (U : P) (e k i j : ℤ) (hij : i + j = k)
    (g : (unitSheaf X).obj.obj (⟨U, i⟩ : X.Site)) (x : M.obj.obj (⟨U, j⟩ : X.Site))
    (y : (Map.diagonal X).homTo (⟨(U, U), k⟩ : (X.prod X).Site) (⟨U, e⟩ : X.Site)) :
    let z : ((unitExternal X).obj M).obj.obj (⟨(U, U), k⟩ : (X.prod X).Site) :=
      ⟨totOf (unitSheaf X) U i g ⊗ₜ totOf M U j x,
        Submodule.subset_span ⟨i, j, g, x, hij, rfl⟩⟩
    ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site)
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ _ _ (z ⊗ₜ y)) =
      ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site) (diagLift M ⟨U, e⟩ (diagPairApp M _ _ z y)) := by
  intro z
  let B : X.Site := ⟨U, e⟩
  let A₁ : (X.prod X).Site := ⟨(U, U), k⟩
  let p : ((bimoduleSum (Map.diagonal X).bimodule).obj ((unitExternal X).obj M)).obj.obj B →ₗ[ℂ]
      ((tensorWith (Map.diagonal X).bimodule).obj ((unitExternal X).obj M)).obj.obj B :=
    (((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app B).hom
  let a : X.ring U := unitValue (⟨U, i⟩ : X.Site) g
  have ha : a ∈ X.piece U i := unitValue_mem _ g
  let A' : (X.prod X).Site := ⟨(U, U), j⟩
  let f : A' ⟶ A₁ := Site.homMk le_rfl
    (show fstFunction U a ∈ (X.prod X).piece (U, U) (k - j) by
      rw [show k - j = i by omega]
      exact fstFunction_mem ha)
  have hz : ((unitExternal X).obj M).obj.map f (oneTmul M U j x) =
      ⟨totOf (unitSheaf X) U i g ⊗ₜ totOf M U j x,
        Submodule.subset_span ⟨i, j, g, x, hij, rfl⟩⟩ := by
    refine Subtype.ext ((unitExternal_map_coe M U f _).trans ?_)
    refine (LinearMap.congr_fun (External.pairAct_tmul (unitSheaf X) M (U, U) a 1) _).trans ?_
    rw [oneTmul_coe, TensorProduct.map_tmul, act_one]
    refine congrArg (· ⊗ₜ[ℂ] totOf M U j x) ((totUnitEquiv U).injective ?_)
    show totUnitValue U (a • totOf (unitSheaf X) U 0 (unitOne U)) = totUnitValue U (totOf _ U i g)
    rw [totUnitValue_smul, totUnitValue_totOf, totUnitValue_totOf, unitValue_unitOne, mul_one]
  have hy : y.1 ∈ X.piece U (e - k) := y.2.1
  let c : X.ring U := a * y.1
  have hc : c ∈ X.piece U (e - j) := by
    rw [show e - j = i + (e - k) by omega]
    exact mul_mem_piece ha hy
  let h : A' ⟶ (⟨(U, U), e⟩ : (X.prod X).Site) := Site.homMk le_rfl
    (show sndFunctions U c ∈ (X.prod X).piece (U, U) (e - j) from sndFunctions_mem hc)
  let m : M.obj.obj B := M.obj.map
    (Site.homMk le_rfl hc : (⟨U, j⟩ : X.Site) ⟶ ⟨U, e⟩) x
  have hm : ((unitExternal X).obj M).obj.map h (oneTmul M U j x) = oneTmul M U e m := by
    refine Subtype.ext ((unitExternal_map_coe M U h _).trans ?_)
    refine (LinearMap.congr_fun (External.pairAct_tmul (unitSheaf X) M (U, U) 1 c) _).trans ?_
    rw [oneTmul_coe, oneTmul_coe, TensorProduct.map_tmul, act_one]
    exact congrArg (totOf (unitSheaf X) U 0 (unitOne U) ⊗ₜ[ℂ] ·)
      (act_totOf (show j + (e - j) = e by omega) hc x)
  have happ : diagPairApp M A₁ B (((unitExternal X).obj M).obj.map f (oneTmul M U j x)) y = m := by
    refine totOf_injective M U e ((totOf_diagPairApp M A₁ B _ y).trans ?_)
    show y.1 • diagValue M U A₁ _ = _
    rw [diagValue_map M U f le_rfl le_rfl, diagValue_oneTmul, smul_smul]
    refine Eq.trans (congrArg (· • totOf M U j x) ?_) (smul_totOf (by omega) hc x)
    show y.1 * (Map.diagonal X).app U ((X.prod X).res le_rfl (a ⊗ₜ[ℂ] (1 : X.ring U))) = a * y.1
    refine (congrArg (fun s => y.1 * (Map.diagonal X).app U s)
      ((X.prod X).res_self (U, U) (a ⊗ₜ[ℂ] (1 : X.ring U)))).trans ?_
    show y.1 * mulFunctions U (a ⊗ₜ[ℂ] (1 : X.ring U)) = a * y.1
    rw [mulFunctions_tmul, mul_one, mul_comm]
  have h₁ := tensorProj_incl_map (Map.diagonal X).bimodule ((unitExternal X).obj M) f B
    (oneTmul M U j x) y
  have h₂ := tensorProj_incl_map (Map.diagonal X).bimodule ((unitExternal X).obj M) h B
    (oneTmul M U j x) (BarOpen.one (Map.diagonal X) U e)
  rw [hm] at h₂
  rw [show z = ((unitExternal X).obj M).obj.map f (oneTmul M U j x) from hz.symm]
  refine h₁.trans (Eq.trans ?_ (congrArg (fun m => p (diagLift M B m)) happ).symm)
  refine Eq.trans (congrArg (fun w : (Map.diagonal X).homTo A' B =>
    p (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ A' B
      (oneTmul M U j x ⊗ₜ[ℂ] w))) (Subtype.ext ?_)) h₂.symm
  show (Map.diagonal X).pullFun f U * y.1 = (Map.diagonal X).pullFun h U * 1
  rw [(Map.diagonal X).pullFun_of_le f le_rfl, (Map.diagonal X).pullFun_of_le h le_rfl, mul_one]
  refine (congrArg (fun s => (Map.diagonal X).app U s * y.1)
    ((X.prod X).res_self _ f.1)).trans (Eq.trans ?_
      (congrArg ((Map.diagonal X).app U) ((X.prod X).res_self _ h.1)).symm)
  show mulFunctions U (a ⊗ₜ[ℂ] (1 : X.ring U)) * y.1 = mulFunctions U ((1 : X.ring U) ⊗ₜ[ℂ] c)
  rw [mulFunctions_tmul, mulFunctions_tmul, mul_one, one_mul]

/-- The congruence for all sections on a square. -/
theorem tensorProj_incl_square (U : P) (e k : ℤ)
    (z : ((unitExternal X).obj M).obj.obj (⟨(U, U), k⟩ : (X.prod X).Site))
    (y : (Map.diagonal X).homTo (⟨(U, U), k⟩ : (X.prod X).Site) (⟨U, e⟩ : X.Site)) :
    ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site)
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ _ _ (z ⊗ₜ y)) =
      ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site) (diagLift M ⟨U, e⟩ (diagPairApp M _ _ z y)) :=
  LinearMap.congr_fun (weightPart_hom_ext M
    (A := (⟨(U, U), k⟩ : (X.prod X).Site))
    (L₁ := (((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site)).hom ∘ₗ
      incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ _ _ ∘ₗ
        (TensorProduct.mk ℂ _ ((Map.diagonal X).homTo _ _)).flip y)
    (L₂ := (((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app
        (⟨U, e⟩ : X.Site)).hom ∘ₗ diagLift M ⟨U, e⟩ ∘ₗ (diagPairApp M _ (⟨U, e⟩ : X.Site)).flip y)
    fun i j g x hij => tensorProj_incl_generator M U e k i j hij g x y) z

theorem tensorProj_incl_eq_diagLift (A : (X.prod X).Site) (B : X.Site)
    (z : ((unitExternal X).obj M).obj.obj A) (y : (Map.diagonal X).homTo A B) :
    ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app B
        (incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) _ A B (z ⊗ₜ y)) =
      ((tensorProj (Map.diagonal X).bimodule).app ((unitExternal X).obj M)).hom.app B
        (diagLift M B (diagPairApp M A B z y)) := by
  by_cases h : A.pos ≤ (B.pos, B.pos)
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
    rw [map_diagPairApp_zero, map_zero, map_zero]
    exact ((((tensorProj (Map.diagonal X).bimodule).app _).hom.app B).hom ∘ₗ
      incl (fun A => (Map.diagonal X).bimodule.obj (Opposite.op A)) ((unitExternal X).obj M) A B ∘ₗ
        TensorProduct.mk ℂ _ ((Map.diagonal X).homTo A B) z).map_zero
  obtain ⟨U, e⟩ := B
  let t : A ⟶ (⟨(U, U), A.wt⟩ : (X.prod X).Site) := toOpen (U, U) h
  let y₁ : (Map.diagonal X).homTo (⟨(U, U), A.wt⟩ : (X.prod X).Site) (⟨U, e⟩ : X.Site) :=
    ⟨y.1, y.2.1, fun hn => absurd le_rfl hn⟩
  have hK : ((Map.diagonal X).bimodule.map t.op).hom.app (⟨U, e⟩ : X.Site) y₁ = y :=
    Subtype.ext <| by
    show (Map.diagonal X).pullFun t U * y.1 = y.1
    rw [(Map.diagonal X).pullFun_of_le t le_rfl]
    exact (congrArg (· * y.1) ((congrArg ((Map.diagonal X).app U)
      (((X.prod X).res_self _ _).trans (toOpen_coe _ h))).trans (map_one _))).trans (one_mul _)
  have h₁ := tensorProj_incl_map (Map.diagonal X).bimodule ((unitExternal X).obj M) t
    (⟨U, e⟩ : X.Site) z y₁
  have h₂ := (diagPairing M).balanced t (⟨U, e⟩ : X.Site) z y₁
  rw [hK] at h₁ h₂
  exact h₁.symm.trans ((tensorProj_incl_square M U e A.wt _ y₁).trans
    (congrArg (fun m => ((tensorProj (Map.diagonal X).bimodule).app _).hom.app _
      (diagLift M _ m)) h₂))

instance isIso_descTensor_diagPairing : IsIso (diagPairing M).descTensor :=
  (diagPairing M).isIso_descTensor (diagLift M) (diagPairing_desc_diagLift M)
    (tensorProj_incl_eq_diagLift M)

variable (X) in
/-- **`M` is the pullback of `O ⊠ M` along the diagonal.** -/
def unitExternalTensorIso :
    unitExternal X ⋙ tensorWith (Map.diagonal X).bimodule ≅ 𝟭 X.Modules :=
  NatIso.ofComponents
      (fun M => @asIso _ _ _ _ (diagPairing M).descTensor (isIso_descTensor_diagPairing M))
      fun {M N} ψ =>
    (diagPairing M).map_comp_descTensor (diagPairing N) ((unitExternal X).map ψ) ψ
      fun A B z y => by
        change (Map.diagonal X).homTo A B at y
        refine totOf_injective N B.pos B.wt ((totOf_diagPairApp N A B _ y).trans ?_)
        refine Eq.trans ?_ (totMapLin_totOf ψ B.wt _)
        refine Eq.trans ?_ (congrArg (totMap B.pos ψ) (totOf_diagPairApp M A B z y)).symm
        rw [map_smul, diagValue_unitExternal_map]

/-- The bar complex of `O ⊠ M` along the diagonal is exact away from degree zero. -/
theorem exactAt_bar_unitExternal {n : ℤ} (hn : n ≠ 0) :
    ((bar (Map.diagonal X).bimodule).obj ((unitExternal X).obj M)).ExactAt n :=
  exactAt_bar_of_section (Map.diagonal X) (fun U => sndFunctions U)
    (fun U => diagonal_comp_sndFunctions U) (fun U => flat_sndFunctions U)
    (fun U => (totFunctor U).obj M) (fun U => totUnitExternalIso M U) hn

end AlgebraicGeometry.GradedRingDiagram

end
