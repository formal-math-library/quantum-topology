import Canon.Lemmas.MatrixFactorization.CopyMapHom
import Canon.Lemmas.OblomkovRozansky.LocusSpace
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# The correspondence between `𝒳_2` and the reduced space

The points of `𝒳_2` where `Ad_{g₁}⁻¹ X` is upper triangular lie over the reduced space `𝔟 × G × 𝔫`
by the projection `π_y`, which forgets `g₁` and `Y₁`, and factorizations pull back along it.

## Main definitions

* `FurtherTheory.upperSpace n`: the space of these points, with its inclusion `upperInclusion n`
  in `𝒳_2` and its projection `upperProjection n`.
* `FurtherTheory.upperPullback n`: the pullback along the projection.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ}

/-- The matrix `Ad_{g₁}⁻¹ X` of a point of `𝒳_2`. -/
def slicedMatrix (z : ConfigPoint n 2) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 0)⁻¹).val * z.X * (z.g 0).val

theorem slicedMatrix_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    slicedMatrix (h • z) = ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin n) ℂ).val * slicedMatrix z * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) := by
  simp only [slicedMatrix, smul_X, smul_g, _root_.mul_inv_rev, inv_inv, Units.val_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem inv_g_mul_g_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    ((h • z).g 0)⁻¹ * (h • z).g 1 =
      (h.2.1 0 : GL (Fin n) ℂ) * ((z.g 0)⁻¹ * z.g 1) * (h.2.1 1 : GL (Fin n) ℂ)⁻¹ := by
  simp [smul_g, mul_assoc]

/-- The points of `𝒳_2` where `Ad_{g₁}⁻¹ X` is upper triangular. -/
def upperLocus (n : ℕ) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z : ConfigPoint n 2 | (slicedMatrix z).BlockTriangular id}
  smul_mem' h z hz := fun i j hij => by
    have e : slicedMatrix (h • z : ConfigPoint n 2) i j = _ :=
      congrFun (congrFun (slicedMatrix_smul h z) i) j
    exact e.trans (by
      rw [Matrix.smul_apply, blockTriangular_conj_borel (h.2.1 0) hz hij, smul_zero])

theorem g_inv_mem_configRing (k : Fin 2) (i j : Fin n) :
    (fun z : ConfigPoint n 2 => ((z.g k)⁻¹).val i j) ∈ configRing n 2 := by
  simpa [Matrix.coe_units_inv] using
    matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j

theorem slicedMatrix_mem (i j : Fin n) :
    (fun z : ConfigPoint n 2 => slicedMatrix z i j) ∈ configRing n 2 :=
  matrixMul_mem (matrixMul_mem (g_inv_mem_configRing 0) X_mem_configRing) (g_mem_configRing 0) i j

instance : Fact ((configurationSpace n 2).IsClosedLocus (upperLocus n)) :=
  ⟨fun _ h i j hij => h _ (slicedMatrix_mem i j) fun _ hy => hy hij⟩

/-- The space of the points of `𝒳_2` where `Ad_{g₁}⁻¹ X` is upper triangular. -/
abbrev upperSpace (n : ℕ) : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2 :=
  (configurationSpace n 2).restrictSpace (upperLocus n)

/-- The inclusion of this space in `𝒳_2`. -/
abbrev upperInclusion (n : ℕ) : Morphism (upperSpace n) (configurationSpace n 2) :=
  (configurationSpace n 2).inclusion (upperLocus n)

/-- The point `(Ad_{g₁}⁻¹ X, g₁⁻¹ g₂, Y₂)` of the reduced space. -/
def reducedPoint (z : (upperSpace n).Point) : (reducedSpace n).Point :=
  ReducedPoint.mk (slicedMatrix z.1) ((ConfigPoint.g z.1 0)⁻¹ * ConfigPoint.g z.1 1)
    (ConfigPoint.Y z.1 1) z.2 (ConfigPoint.Y_strict z.1 1)

/-- The projection `(X, g₁, Y₁, g₂, Y₂) ↦ (Ad_{g₁}⁻¹ X, g₁⁻¹ g₂, Y₂)` to the reduced space, on which
`G` acts trivially. -/
def upperProjection (n : ℕ) : CopyMap (upperSpace n) (reducedSpace n) where
  toFun := reducedPoint
  copies := id
  groupPart := 1
  groupPart_regular a _ := Subalgebra.algebraMap_mem _ (a 1)
  regular a ha := by
    have hr : ∀ {b : ConfigPoint n 2 → ℂ}, b ∈ configRing n 2 →
        (fun z : (upperSpace n).Point => b z.1) ∈ (upperSpace n).ring := fun hb => ⟨_, hb, rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
      · exact hr (slicedMatrix_mem p.1 p.2)
      · exact hr (matrixMul_mem (g_inv_mem_configRing 0) (g_mem_configRing 1) p.1 p.2)
      · convert hr (mul_mem (matrixDet_mem (g_mem_configRing 0)) (detInv_mem_configRing 1)) using 1
        funext z
        show ((((ConfigPoint.g z.1 0)⁻¹ * ConfigPoint.g z.1 1 : GL (Fin n) ℂ)).val.det)⁻¹ =
          (ConfigPoint.g z.1 0).val.det * ((ConfigPoint.g z.1 1).val.det)⁻¹
        simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
      · exact hr (Y_mem_configRing 1 p.1 p.2)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul h z := ReducedPoint.ext (slicedMatrix_smul h z.1) (inv_g_mul_g_smul h z.1) rfl

/-- Each of these points is the translate by `g₁` of one of the slice `g₁ = 1`. -/
theorem groupIncl_smul_slicePoint (z : (upperSpace n).Point) :
    (groupIncl (ConfigPoint.g z.1 0) : EquivGroup (GL (Fin n) ℂ) n 2) •
      (slicePoint ((upperProjection n).toFun z)
        ⟨ConfigPoint.Y z.1 0, ConfigPoint.Y_strict z.1 0⟩ : ConfigPoint n 2) = z.1 := by
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · refine (smul_X _ _).trans ?_
    show ((1⁻¹ ^ 2 : ℂˣ) : ℂ) • ((ConfigPoint.g z.1 0).val * slicedMatrix z.1 *
      ((ConfigPoint.g z.1 0)⁻¹).val) = ConfigPoint.X z.1
    simp only [slicedMatrix, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    simp
  · refine (smul_g _ _ k).trans ?_
    fin_cases k
    · show ConfigPoint.g z.1 0 * 1 * (1 : GL (Fin n) ℂ)⁻¹ = ConfigPoint.g z.1 0
      simp
    · show ConfigPoint.g z.1 0 * ((ConfigPoint.g z.1 0)⁻¹ * ConfigPoint.g z.1 1) *
        (1 : GL (Fin n) ℂ)⁻¹ = ConfigPoint.g z.1 1
      simp
  · refine (smul_Y _ _ k).trans ?_
    fin_cases k
    · show ((1 ^ 2 * 1 ^ 2 : ℂˣ) : ℂ) • ((1 : GL (Fin n) ℂ).val * ConfigPoint.Y z.1 0 *
        ((1 : GL (Fin n) ℂ)⁻¹).val) = ConfigPoint.Y z.1 0
      simp
    · show ((1 ^ 2 * 1 ^ 2 : ℂˣ) : ℂ) • ((1 : GL (Fin n) ℂ).val * ConfigPoint.Y z.1 1 *
        ((1 : GL (Fin n) ℂ)⁻¹).val) = ConfigPoint.Y z.1 1
      simp

/-- On these points the potential is minus the reduced potential. -/
theorem potential_upperInclusion (z : (upperSpace n).Point) :
    potential n ((upperInclusion n).toFun z) =
      -reducedPotential n ((upperProjection n).toFun z) := by
  show potential n z.1 = _
  rw [← potential_slicePoint _ ⟨ConfigPoint.Y z.1 0, ConfigPoint.Y_strict z.1 0⟩]
  conv_lhs => rw [← groupIncl_smul_slicePoint z]
  refine (potential_smul _ _).trans ?_
  show ((1 : ℂˣ) : ℂ) ^ 2 * _ = _
  simp

section Pullback

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

theorem upperProjection_pull (m : Finset (Root n 2) → (reducedSpace n).Point → W) :
    (upperProjection n).pull m = fun T z => m T ((upperProjection n).toFun z) :=
  Forms.reindex_id fun T z => m T ((upperProjection n).toFun z)

theorem isHomogeneous_upperProjection {ρ : Representation ℂ (EquivGroup Unit n 2) W}
    {ρ' : Representation ℂ (EquivGroup Unit n 2) V} {σ : W →ₗ[ℂ] W} {σ' : V →ₗ[ℂ] V} {p : ℤ}
    {f : (reducedSpace n).Field W V} (hf : (reducedSpace n).IsHomogeneous ρ σ ρ' σ' p f) :
    (upperSpace n).IsHomogeneous ((upperProjection n).pullRep ρ) σ ((upperProjection n).pullRep ρ')
      σ' p fun T z => f T ((upperProjection n).toFun z) := by
  have h := (upperProjection n).isHomogeneous_pull hf
  rwa [upperProjection_pull] at h

end Pullback

variable {E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}

theorem exists_fixed_lift (w : E.carrier) : ∃ f ∈ regularMaps (reducedSpace n).ring E.carrier,
    (∀ (r : Root n 2) t, (reducedSpace n).mapRep E.rep ((upperProjection n).rootPart r t) f = f) ∧
      ∀ z, f ((upperProjection n).toFun z) = w :=
  ⟨fun _ => w, const_mem_regularMaps w, fun r t => by
    rw [show ((upperProjection n).rootPart r t : EquivGroup Unit n 2) = 1 from rfl, map_one]
    rfl, fun _ => rfl⟩

variable (E) in
/-- The pullback of a factorization along the projection, on which `G` acts trivially. -/
def upperPullbackObj :
    MixedFactorization (upperSpace n) fun z => potential n ((upperInclusion n).toFun z) where
  carrier := E.carrier
  rep := E.rep.comp (MonoidHom.prodMap 1 (MonoidHom.id _))
  rational := (upperProjection n).isRationalRep_pullRep E.rational
  sign := E.sign
  sign_sign := E.sign_sign
  sign_rep h w := E.sign_rep _ w
  diff T z := E.diff T (reducedPoint z)
  homogeneous := isHomogeneous_upperProjection E.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := E.filtered
    exact ⟨N, Φ, h0, hN, ha, fun k h => hr k _, hs, fun T hT z => hd T hT _⟩
  total_total m hm := by
    have h := ((upperProjection n).pullbackObj E exists_fixed_lift).total_total m hm
    rw [show ((upperProjection n).pullbackObj E exists_fixed_lift).diff = _ from
      upperProjection_pull E.diff] at h
    exact h.trans (congrArg (fun F => (upperSpace n).potentialMul F m)
      (funext potential_upperInclusion).symm)

/-- The pullback of a map. -/
def upperPullbackMap (f : E ⟶ E') : upperPullbackObj E ⟶ upperPullbackObj E' where
  field T z := f.field T (reducedPoint z)
  homogeneous := isHomogeneous_upperProjection f.homogeneous
  comm m hm := by
    have h := ((upperProjection n).pullbackHom exists_fixed_lift exists_fixed_lift f).comm m hm
    simp only [EquivariantFactorization.total] at h
    rw [show ((upperProjection n).pullbackHom exists_fixed_lift exists_fixed_lift f).field = _ from
        upperProjection_pull f.field,
      show ((upperProjection n).pullbackObj E exists_fixed_lift).diff = _ from
        upperProjection_pull E.diff,
      show ((upperProjection n).pullbackObj E' exists_fixed_lift).diff = _ from
        upperProjection_pull E'.diff] at h
    exact h

/-- Pulled back cochains have pulled back totals. -/
theorem totalOp_upperProjection {m : Finset (Root n 2) → (reducedSpace n).Point → E.carrier}
    (hm : m ∈ (reducedSpace n).cochains E.carrier) :
    (upperSpace n).totalOp ((upperProjection n).pullRep E.rep) E.sign
      ((upperProjection n).pull E.diff) ((upperProjection n).pull m) =
        (upperProjection n).pull (E.total m) :=
  (upperProjection n).totalOp_pull E ((upperProjection n).isRationalRep_pullRep E.rational)
    (fun _ _ _ => rfl) rfl hm fun r t T => by
      rw [show ((upperProjection n).rootPart r t : EquivGroup Unit n 2) = 1 from rfl, map_one]
      rfl

/-- Homotopic maps have homotopic pullbacks. -/
theorem homotopic_upperPullbackMap {f g : E ⟶ E'}
    (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (upperPullbackMap f) (upperPullbackMap g) := by
  obtain ⟨k, hk, e⟩ := h
  have hfg := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg
  let φ := upperProjection n
  have hk' := φ.isHomogeneous_pull hk
  refine ⟨φ.pull k, hk', fun m hm => ?_⟩
  have key := EquivariantFactorization.homotopy_of_const (φ.isRationalRep_pullRep E.rational)
    (φ.isRationalRep_pullRep E'.rational) E.sign_sign E'.sign_sign (φ.isHomogeneous_pull hfg).parity
    hk'.regular hk'.parity (φ.isHomogeneous_pull E.homogeneous).parity
    (φ.isHomogeneous_pull E'.homogeneous).parity (fun (v : E.carrier) => by
      have hv := const_mem_cochains (S := reducedSpace n) v
      have key := congrArg φ.pull (e _ hv)
      rw [map_add, ← totalOp_upperProjection (act_mem_cochains hk.regular hv), ← φ.act_pull rfl,
        ← φ.act_pull rfl, ← φ.act_pull rfl, ← totalOp_upperProjection hv, CopyMap.pull,
        Forms.reindex_single_empty] at key
      exact key) m hm
  rw [upperProjection_pull E.diff, upperProjection_pull E'.diff,
    upperProjection_pull (f.field - g.field)] at key
  exact key

theorem upperPullbackMap_id : upperPullbackMap (𝟙 E) = 𝟙 (upperPullbackObj E) :=
  EquivariantFactorization.Hom.ext (by
    show (fun T z => (reducedSpace n).idField E.carrier T ((upperProjection n).toFun z)) = _
    rw [← upperProjection_pull, idField, Forms.reindex_single_empty]
    rfl)

variable (n) in
/-- The pullback `π_y^*` of factorizations along the projection, on the homotopy categories. -/
def upperPullback :
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false) ⥤
      LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) :=
  CategoryTheory.Quotient.lift _
    ({ obj := upperPullbackObj
       map := upperPullbackMap
       map_id := fun _ => upperPullbackMap_id
       map_comp := fun _ _ => rfl } ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_upperPullbackMap h)

end FurtherTheory
