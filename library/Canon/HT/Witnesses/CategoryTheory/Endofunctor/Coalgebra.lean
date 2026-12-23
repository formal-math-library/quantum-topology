import Canon.CategoryTheory.Endofunctor.Coalgebra
import Canon.CategoryTheory.Endofunctor.Coalgebra.Sanity
import Mathlib.Data.Nat.Nth

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory

noncomputable section

namespace HT.Witnesses.CategoryTheory.Endofunctor.Coalgebra

open SSet SSet.Endofunctor SSet.Endofunctor.CoalgebraSanity

namespace Model

/-- The ∞-category `C = N(ℕ∞)`, the nerve of the complete lattice `[0, ∞]`. -/
abbrev C : SSet.{0} := nerve ℕ∞

/-- `C` is thin. -/
abbrev TC : Thin C := thinNerve ℕ∞

/-- The value in `ℕ∞` of a vertex of `C`. -/
abbrev val (a : C _⦋0⦌) : ℕ∞ := nerveEquiv a

/-- The doubling endofunctor `F(x) = 2x` (it preserves all colimits, i.e. all suprema). -/
def F : C ⟶ C :=
  TC.lift (fun a : C _⦋0⦌ => (nerveEquiv.symm (2 * val a) : C _⦋0⦌)) fun e => by
    change 2 * val (vtx e 0) ≤ 2 * val (vtx e 1)
    exact mul_le_mul_right (TC.rel e) 2

theorem val_F (a : C _⦋0⦌) : val (F.app _ a) = 2 * val a := by
  rw [F]; erw [Thin.lift_app]; exact nerveEquiv.apply_symm_apply _

/-- Evaluation of arrows of `C`. -/
abbrev EC : ExpData ((ihom Δ[1]).obj C) Δ[1] C := expIhom Δ[1] C

/-- `CoAlg_F(C)`. -/
abbrev D : SSet.{0} := coalgebras F

/-- `CoAlg_F(C)` is thin. -/
def TD : Thin D := thinPullback _ _ TC (EC.thin TC) (sep_tensor TC.sep TC.sep)

/-- The underlying object of a coalgebra. -/
abbrev obj (v : D _⦋0⦌) : C _⦋0⦌ := (pullback.fst _ _ : D ⟶ C).app _ v

/-- The structure arrow of a coalgebra. -/
abbrev arr (v : D _⦋0⦌) : ((ihom Δ[1]).obj C) _⦋0⦌ := (pullback.snd _ _ : D ⟶ _).app _ v

theorem ev_arr (v : D _⦋0⦌) : EC.ev (stdSimplex.obj₀Equiv.symm 0) (arr v) = obj v ∧
    EC.ev (stdSimplex.obj₀Equiv.symm 1) (arr v) = F.app _ (obj v) := by
  have h := pullback_cond_app _ _ v
  exact ⟨((congrArg Prod.fst h).trans (lift_const_ev_app _ _)).symm,
    ((congrArg Prod.snd h).trans (lift_const_ev_app _ _)).symm⟩

theorem D_ext {v w : D _⦋0⦌} (h : val (obj v) = val (obj w)) : v = w := by
  have h' : obj v = obj w := nerveEquiv.injective h
  refine pullback_ext' h' (EC.ext₀ TC.sep fun k => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [(ev_arr v).1, (ev_arr w).1, h']
  · rw [(ev_arr v).2, (ev_arr w).2, h']

theorem TD_R_iff {v w : D _⦋0⦌} : TD.R v w ↔ val (obj v) ≤ val (obj w) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun k => ?_⟩⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · change val _ ≤ val _; rw [(ev_arr v).1, (ev_arr w).1]; exact h
  · change val _ ≤ val _; rw [(ev_arr v).2, (ev_arr w).2, val_F, val_F]
    exact mul_le_mul_right h 2

/-- `F̄ : CoAlg_F ⟶ CoAlg_F`. -/
abbrev Fbar : D ⟶ D := coalgebraEndofunctor F

theorem val_Fbar (v : D _⦋0⦌) : val (obj (Fbar.app _ v)) = 2 * val (obj v) := by
  rw [← val_F]
  exact congrArg val (ConcreteCategory.congr_hom
    (NatTrans.congr_app (CoalgebraSanity.coalgebraEndofunctor_fst F) _) v)

theorem val_Fbar_pow (n : ℕ) (v : D _⦋0⦌) :
    val (obj ((@HPow.hPow (End D) ℕ (End D) _ Fbar n).app _ v)) = 2 ^ n * val (obj v) := by
  induction n generalizing v with
  | zero => simp only [pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ, End.mul_def, comp_app_apply, ih, val_Fbar, pow_succ, mul_assoc]

/-- The unit `μ : id ⟶ F̄`, whose component at `(X, φ)` is `φ : X ⟶ 2X`. -/
def unitApp : D ⟶ (ihom Δ[1]).obj D :=
  ((expIhom Δ[1] D).thin TD).lift
    (fun v => (expIhom Δ[1] D).vert (edgeMap TD (TD_R_iff.2 (by
      rw [val_Fbar]; exact le_mul_of_one_le_left' (by norm_num)) : TD.R v (Fbar.app _ v))))
    fun e k => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      rw [ExpData.ev_vert, ExpData.ev_vert]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [edgeMap_zero, edgeMap_zero]; exact TD.rel e
      · rw [edgeMap_one, edgeMap_one]; exact TD.rel_app Fbar e

theorem unitApp_ev (v : D _⦋0⦌) : (expIhom Δ[1] D).ev (stdSimplex.obj₀Equiv.symm 0)
      (unitApp.app _ v) = v ∧
    (expIhom Δ[1] D).ev (stdSimplex.obj₀Equiv.symm 1) (unitApp.app _ v) = Fbar.app _ v := by
  rw [unitApp]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_one]
  exact ⟨rfl, rfl⟩

theorem obj_le_F (y : C _⦋0⦌) : TC.R y (F.app _ y) := by
  change val y ≤ val (F.app _ y)
  rw [val_F]; exact le_mul_of_one_le_left' (by norm_num)

/-- The transformation `μ : id ⟶ F̄` of the model. -/
def unit : CoalgebraUnit F where
  comp := thinUnitComp TC obj_le_F
  comp_δ₂ := thinUnitComp_δ₂ TC obj_le_F
  comp_δ₀ := thinUnitComp_δ₀ TC obj_le_F
  app_comp := thin_app_comp TC obj_le_F _ unitApp_ev
  app := unitApp
  app_zero := TD.sep _ _ fun v => by
    rw [comp_app_apply, evalArrow, lift_const_ev_app]; exact (unitApp_ev v).1
  app_one := TD.sep _ _ fun v => by
    rw [comp_app_apply, evalArrow, lift_const_ev_app]; exact (unitApp_ev v).2
  app_fst := ((expIhom Δ[1] C).thin TC).sep _ _ fun v =>
    EC.ext₀ TC.sep fun k => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      rw [comp_app_apply]
      erw [expIhom_ev_map]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [(unitApp_ev v).1]; exact (ev_arr v).1.symm
      · rw [(unitApp_ev v).2]
        exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (CoalgebraSanity.coalgebraEndofunctor_fst F) _) v)).trans (ev_arr v).2.symm

theorem unit_app : unit.app = unitApp := rfl

/-- `Fun(CoAlg_F, CoAlg_F)` is thin. -/
abbrev EX : ExpData ((ihom D).obj D) D D := expIhom D D

/-- `Fun(CoAlg_F, CoAlg_F)` is thin. -/
def TX : Thin ((ihom D).obj D) := EX.thin TD

/-- `F̄ⁿ`. -/
abbrev pw (n : ℕ) : D ⟶ D := @HPow.hPow (End D) ℕ (End D) _ Fbar n

theorem pw_le {a b : ℕ} (h : a ≤ b) (v : D _⦋0⦌) : TD.R ((pw a).app _ v) ((pw b).app _ v) := by
  rw [TD_R_iff, val_Fbar_pow, val_Fbar_pow]
  gcongr
  norm_num

/-- The tower `id → F̄ → F̄² → ⋯` in `Fun(CoAlg_F, CoAlg_F)`. -/
def tower : seqIndex.{0} ⟶ (ihom D).obj D :=
  TX.lift (fun n : seqIndex.{0} _⦋0⦌ => EX.vert (pw (nerveEquiv n).down)) fun e v => by
    rw [ExpData.ev_vert, ExpData.ev_vert]
    exact pw_le ((thinNerve (ULift.{0} ℕ)).rel e) v

theorem tower_app (n : seqIndex.{0} _⦋0⦌) : tower.app _ n = EX.vert (pw (nerveEquiv n).down) := by
  rw [tower]; erw [Thin.lift_app]

theorem tower_edge (n : ℕ) : tower.app _ (nerve.edgeMk (homOfLE
    (show (⟨n⟩ : ULift.{0} ℕ) ≤ ⟨n + 1⟩ from Nat.le_succ n))).edge = unit.towerEdge n := by
  refine TX.sep.ext fun i => EX.ext₀ TD.sep fun v => D_ext ?_
  rw [← vtx_app, tower_app, ExpData.ev_vert, CoalgebraUnit.towerEdge, vtx_yonedaEquiv,
    expIhom_ev_curry, comp_app_apply, comp_app_apply]
  change _ = val (obj ((pw n).app _ ((uncurry unit.app).app _
    (pair (stdSimplex.obj₀Equiv.symm i) v))))
  rw [uncurry_app_pair, unit_app]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [(unitApp_ev v).1]; rfl
  · rw [(unitApp_ev v).2]
    change val (obj ((pw (n + 1)).app _ v)) = _
    rw [val_Fbar_pow, val_Fbar_pow, val_Fbar, pow_succ, mul_assoc]

/-- The coalgebra `(y, y ⟶ 2y)`. -/
def coalgVert (y : C _⦋0⦌) : D _⦋0⦌ :=
  pullbackVertex (f := lift (𝟙 C) F) (g := lift (evalArrow C 0) (evalArrow C 1)) y
    (EC.vert (edgeMap TC (obj_le_F y))) (Prod.ext
      ((evalArrow_vert _ _).trans (edgeMap_zero _ _)).symm
      ((evalArrow_vert _ _).trans (edgeMap_one _ _)).symm)

theorem obj_coalgVert (y : C _⦋0⦌) : obj (coalgVert y) = y := pullbackVertex_fst _ _ _

/-- The vertex of `C` with value `x`. -/
def ofVal (x : ℕ∞) : C _⦋0⦌ := nerveEquiv.symm x

theorem val_ofVal (x : ℕ∞) : val (ofVal x) = x := nerveEquiv.apply_symm_apply x

/-- The vertex `m` of `N(ℤ≥0)`. -/
def seqV (m : ℕ) : seqIndex.{0} _⦋0⦌ := nerveEquiv.symm ⟨m⟩

/-- `F̄∞` on values: `0 ↦ 0`, `x ≠ 0 ↦ ∞`. -/
def ell (x : ℕ∞) : ℕ∞ := if x = 0 then 0 else ⊤

theorem ell_mono {x y : ℕ∞} (h : x ≤ y) : ell x ≤ ell y := by
  unfold ell; split_ifs <;> simp_all

/-- `F̄∞ = colim F̄ⁿ : CoAlg_F ⟶ CoAlg_F`, onto the fixed points `0` and `∞` of `F`. -/
def Finf : D ⟶ D :=
  TD.lift (fun v : D _⦋0⦌ => coalgVert (ofVal (ell (val (obj v))))) fun e => by
    rw [TD_R_iff, obj_coalgVert, obj_coalgVert, val_ofVal, val_ofVal]
    exact ell_mono (TD_R_iff.1 (TD.rel e))

theorem val_Finf (v : D _⦋0⦌) : val (obj (Finf.app _ v)) = ell (val (obj v)) := by
  rw [Finf]; erw [Thin.lift_app]
  rw [obj_coalgVert, val_ofVal]

theorem tower_le_Finf (n : seqIndex.{0} _⦋0⦌) : TX.R (tower.app _ n) (EX.vert Finf) := by
  intro v
  rw [tower_app, ExpData.ev_vert, ExpData.ev_vert, TD_R_iff, val_Fbar_pow, val_Finf]
  unfold ell; split_ifs with h
  · rw [h, mul_zero]
  · exact le_top

/-- The colimit cocone of the tower, with apex `F̄∞`. -/
def cocone : (coconeSpace tower) _⦋0⦌ := mkCocone tower TX (EX.vert Finf) tower_le_Finf

theorem eq_top_of_forall_pow_le {x y : ℕ∞} (hx : x ≠ 0) (h : ∀ m : ℕ, 2 ^ m * x ≤ y) :
    y = ⊤ := by
  by_contra hy
  obtain ⟨N, rfl⟩ := ENat.ne_top_iff_exists.mp hy
  have h1 : (1 : ℕ∞) ≤ x := Order.one_le_iff_ne_zero.mpr hx
  have h2 : (2 : ℕ∞) ^ N ≤ N := le_trans (le_mul_of_one_le_right' h1) (h N)
  have h3 : ((2 ^ N : ℕ) : ℕ∞) ≤ (N : ℕ∞) := by exact_mod_cast h2
  exact absurd (Nat.cast_le.mp h3) (not_le.mpr (Nat.lt_two_pow_self))

theorem isColimit : IsColimitCocone cocone := by
  refine isColimitCocone_of_thin tower TX cocone fun w v => ?_
  rw [cocone, coconeApex_mkCocone, ExpData.ev_vert, TD_R_iff, val_Finf]
  have hm (m : ℕ) : 2 ^ m * val (obj v) ≤ val (obj (EX.ev v (coconeApex w))) := by
    have hl := cocone_leg tower w (seqV m)
    have he := ExpData.rel_ev (expSHom Δ[1] _) TX
      ((expIhom seqIndex.{0} _).ev (seqV m) (coconeLegs w)) (yonedaEquiv (𝟙 Δ[1]))
    rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at he
    erw [hl.1, hl.2] at he
    have := TD_R_iff.1 (he v)
    rwa [tower_app, ExpData.ev_vert, val_Fbar_pow] at this
  unfold ell; split_ifs with h
  · exact bot_le
  · exact (eq_top_of_forall_pow_le h hm).ge

/-- The coalgebra `(1, 1 ⟶ 2)` of `F = 2 · -`. -/
def coalgebra : Coalgebra F :=
  let v := coalgVert (ofVal 1)
  ⟨obj v, (Edge.mk' (structureEdge F v)).ofEq
    ((δ_one_eq_vtx _).trans (vtx_structureEdge v).1)
    ((δ_zero_eq_vtx _).trans (vtx_structureEdge v).2)⟩

theorem val_coalgebra_obj : val coalgebra.obj = 1 := by
  change val (obj (coalgVert (ofVal 1))) = 1
  rw [obj_coalgVert, val_ofVal]

/-- Multiplication `k · -`, an endofunctor of `C` preserving all suprema. -/
def mul (k : ℕ) : C ⟶ C :=
  TC.lift (fun a : C _⦋0⦌ => (nerveEquiv.symm ((k : ℕ∞) * val a) : C _⦋0⦌)) fun e => by
    change (k : ℕ∞) * val (vtx e 0) ≤ (k : ℕ∞) * val (vtx e 1)
    exact mul_le_mul_right (TC.rel e) _

theorem val_mul (k : ℕ) (a : C _⦋0⦌) : val ((mul k).app _ a) = k * val a := by
  rw [mul]; erw [Thin.lift_app]; exact nerveEquiv.apply_symm_apply _

/-- The family `F i = pᵢ · -`, `pᵢ` the `i`-th prime: the action of `(ℕ_{>0}, ·) ≅ ⊕_ℕ ℕ`. -/
def primeFamily : CommutingFamily C where
  F i := mul (Nat.nth Nat.Prime i)
  comm i j := TC.sep _ _ fun a => nerveEquiv.injective (by
    change val ((mul _).app _ ((mul _).app _ a)) = val ((mul _).app _ ((mul _).app _ a))
    rw [val_mul, val_mul, val_mul, val_mul, mul_left_comm])

theorem val_primeFamily (i : ℕ) (a : C _⦋0⦌) :
    val ((primeFamily.F i).app _ a) = (Nat.nth Nat.Prime i : ℕ∞) * val a :=
  val_mul _ a

end Model

/-- The coalgebra `(1, 1 ⟶ 2)` for the doubling endofunctor `F = 2 · -` of `C = N(ℕ∞)` (a
presentable poset; `F` preserves all suprema): its structure map is not invertible (`1 < 2`). -/
def inhabitant_Coalgebra : Coalgebra Model.F := Model.coalgebra

/-- The transformation `μ : id ⟶ F̄` for `F = 2 · -` on `C = N(ℕ∞)`: the component at `(x, φ)`
is `(x, φ) ⟶ (2x, 2φ)`, lying over `φ : x ⟶ 2x`; it is not the identity at `x ≠ 0, ∞`. -/
def inhabitant_CoalgebraUnit : CoalgebraUnit Model.F := Model.unit

/-- The strictly commuting family `F i = pᵢ · -` (`pᵢ` the `i`-th prime) of endofunctors of
`C = N(ℕ∞)`: the action of `(ℕ_{>0}, ·) ≅ ⊕_ℕ ℕ` by multiplication, each `F i` preserving all
suprema, pairwise distinct. -/
def inhabitant_CommutingFamily : CommutingFamily Model.C := Model.primeFamily

/-- The localization `F̄∞ = colim(id → F̄ → F̄² → ⋯)` for the doubling endofunctor `F = 2 · -`
of `C = N(ℕ∞)` (a presentable poset; `F` preserves all suprema). Every object is a coalgebra
`x ⟶ 2x`; the fixed points are `0` and `∞`; the tower `x ≤ 2x ≤ 4x ≤ ⋯` has colimit `F̄∞`,
sending `0 ↦ 0` and `x ≠ 0 ↦ ∞`, which no finite stage reaches. -/
def inhabitant_FixedPointLocalization : FixedPointLocalization Model.unit where
  tower := Model.tower
  tower_edge := Model.tower_edge
  cocone := Model.cocone
  isColimit := Model.isColimit

end HT.Witnesses.CategoryTheory.Endofunctor.Coalgebra
