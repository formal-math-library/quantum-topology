/-
The push-forward of a graded module, at a chart of the point.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.EquivariantPush
import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedFamilyMaps
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistedTensor

/-!
# The push-forward of a graded module at a chart

Let `C` be a quotient of the functions at the point by the complement of an idempotent `ε`, as
for a chart in an atlas, `C₁` the functions on the arrows with both ends in the chart, and `b`
sections of a bundle `E` spanning it over the chart.  For a graded module `M` over `C[x₁, …, xₙ]`
the value at the point of the push-forward maps onto the twisted tensor product `C₁ ⊗ M`, with
kernel what `ε` kills.  So every finite set of elements of this twisted tensor product lies in a
finitely generated homogeneous submodule coming from an equivariant graded submodule, which
vanishes above the degrees of `M`.

## Main definitions and results

* `DerivedGeometry.SupportConditions.pushTwist`, with `pushTwist_surjective`,
  `pushTwist_eq_zero_iff` and `pushTwist_mem`: the value at the chart.
* `DerivedGeometry.SupportConditions.exists_push_stage`: the finitely generated stages.
* `DerivedGeometry.SupportConditions.TwistedTensor.smul_eq_zero_of_twistHom_mem`: what the
  arrows carry into the equations killing `M` kills the twisted tensor product.
-/

open CategoryTheory Limits Opposite FintypeCat
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule ChangeOfRings ModuleCat

/-- **Equations along the arrows.**  A polynomial whose transport along the arrows lies in the
ideal of equations killing `N` kills the twisted tensor product. -/
theorem TwistedTensor.smul_eq_zero_of_twistHom_mem {C C₁ : Type u} [CommRing C] [CommRing C₁]
    [Algebra C C₁] {n : ℕ} {σ : C →+* C₁} {g : Fin n → Fin n → C₁}
    {T : Type u} [AddCommGroup T] [Module C₁ T]
    [Module C T] [IsScalarTower C C₁ T] {N : Type u} [AddCommGroup N] [Module C N]
    [Module (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N]
    {ι : Type*} (f : ι → MvPolynomial (Fin n) C) (hf : ∀ i (v : N), f i • v = 0)
    {p : MvPolynomial (Fin n) C} (hinv : TwistedTensor.twistHom σ g p ∈
      Ideal.span (Set.range fun l => (1 : C₁) ⊗ₜ[C] f l))
    (z : TwistedTensor σ g T N) : p • z = 0 := by
  apply (TwistedTensor.toTensor σ g T N).injective
  rw [TwistedTensor.toTensor_smul, map_zero]
  generalize TwistedTensor.toTensor σ g T N z = t
  generalize TwistedTensor.twistHom σ g p = q at hinv ⊢
  induction hinv using Submodule.span_induction generalizing t with
  | mem q hq =>
    obtain ⟨l, rfl⟩ := hq
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul a v => rw [TwistedTensor.action_tmul, hf, TensorProduct.tmul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add q q' _ _ hq hq' => rw [map_add, LinearMap.add_apply, hq, hq', add_zero]
  | smul r q _ hq => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hq, map_zero]

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E : NerveModule U} (hE : IsCartesian E)
  (hU : IsGroupoidNerve U) {n : ℕ} (b : Fin n → (eval U point).obj E)
  (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)

/-- The arrows, as a set. -/
abbrev arrowSet : FintypeCat.{0} :=
  (appendRight point).obj point

/-- A linear form on the sections as a semilinear map to the functions on arrows. -/
def formPullHom (j : Fin n) :
    (eval U point).obj E ⟶ (restrictScalars (U.map (inrHom point point)).hom).obj
      (ModuleCat.of (U.obj arrowSet) (U.obj arrowSet)) :=
  ofSemilinearAddHom ((U.map (inrHom point point)).hom.toAddMonoidHom.comp
    (ξ j).toAddMonoidHom) fun r e => by
      change U.map (inrHom point point) (ξ j (r • e)) =
        U.map (inrHom point point) r * U.map (inrHom point point) (ξ j e)
      rw [map_smul, smul_eq_mul, map_mul]

/-- A linear form pulled back to the arrows. -/
def formPull (j : Fin n) :
    Extend (inrHom point point) ((eval U point).obj E) →+ U.obj arrowSet :=
  liftAddHom (formPullHom ξ j)

theorem formPull_tmul (j : Fin n) (a : U.obj arrowSet) (e : (eval U point).obj E) :
    formPull ξ j (extTmul (inrHom point point) a e) =
      a * U.map (inrHom point point) (ξ j e) :=
  liftAddHom_tmul (formPullHom ξ j) a e

variable {C C₁ : Type u} [CommRing C] [CommRing C₁] [Algebra (U.obj point) C] [Algebra C C₁]
  (σ : C →+* C₁) (ρ : U.obj arrowSet →+* C₁)

/-- The matrix changing coordinates along the arrows with both ends in the chart. -/
def arrowMatrix (i j : Fin n) : C₁ :=
  ρ (formPull ξ j (pointCoords hE point (b i)))

variable {M : Type u} [AddCommGroup M] [Module C M] [Module (U.obj point) M]
  [IsScalarTower (U.obj point) C M]
  [Module (MvPolynomial (Fin n) C) M] [IsScalarTower C (MvPolynomial (Fin n) C) M]
  (G : PolyGrading C n M)
  (hin : ∀ c, ρ (U.map (inlHom point point) c) = σ (algebraMap (U.obj point) C c))
  (hout : ∀ c, ρ (U.map (inrHom point point) c) = algebraMap C C₁ (algebraMap (U.obj point) C c))

/-- The sum of the pieces of the push-forward at the point. -/
abbrev pushTotal : Type u :=
  ((pushPoly hE hU ξ G).family (S := point) ⟨PUnit.unit⟩ b).Total

/-- The inclusion of a piece at the point. -/
def pushOf (m : ℤ) : Extend (inrHom point point) (pieceModule U G m) →+ pushTotal hE hU b ξ G :=
  (((pushPoly hE hU ξ G).family (S := point) ⟨PUnit.unit⟩ b).of m).toAddMonoidHom

/-- Induction on the sum of the pieces at the point. -/
theorem pushTotal_induction {p : pushTotal hE hU b ξ G → Prop} (z : pushTotal hE hU b ξ G)
    (zero : p 0) (of : ∀ m w, p (pushOf hE hU b ξ G m w))
    (add : ∀ y y', p y → p y' → p (y + y')) : p z :=
  DirectSum.induction_on z zero of add

theorem X_smul_pushOf (i : Fin n) (m : ℤ) (w : Extend (inrHom point point) (pieceModule U G m)) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (U.obj point)) • pushOf hE hU b ξ G m w =
      pushOf hE hU b ξ G (m - 2) (extendPairing (inrHom point point) (polyPairing ξ G m)
        (pointCoords hE point (b i)) w) :=
  ((pushPoly hE hU ξ G).family (S := point) ⟨PUnit.unit⟩ b).X_smul_of i m w

theorem smul_pushOf (c : U.obj point) (m : ℤ)
    (w : Extend (inrHom point point) (pieceModule U G m)) :
    c • pushOf hE hU b ξ G m w =
      pushOf hE hU b ξ G m (U.map (inlHom point point) c • w) :=
  ((((pushPoly hE hU ξ G).family (S := point) ⟨PUnit.unit⟩ b).of m).map_smul c w).symm

/-- The unit into the tensor product, as a semilinear map. -/
def twistUnitHom (m : ℤ) :
    pieceModule U G m ⟶ (restrictScalars (U.map (inrHom point point)).hom).obj
      ((restrictScalars ρ).obj (ModuleCat.of C₁ (C₁ ⊗[C] M))) :=
  ofSemilinearAddHom
    ((TensorProduct.mk C C₁ M 1).toAddMonoidHom.comp (G.piece m).subtype.toAddMonoidHom)
    fun r v => by
      change (1 : C₁) ⊗ₜ[C] (r • v.1) = ρ (U.map (inrHom point point) r) • ((1 : C₁) ⊗ₜ[C] v.1)
      rw [hout, algebraMap_smul, ← algebraMap_smul C r v.1, TensorProduct.tmul_smul]

/-- A piece at the point into the tensor product. -/
def toTwistPiece (m : ℤ) :
    Extend (inrHom point point) (pieceModule U G m) →+ C₁ ⊗[C] M :=
  liftAddHom (twistUnitHom ρ G hout m)

omit [IsScalarTower C (MvPolynomial (Fin n) C) M] in
theorem toTwistPiece_smul (m : ℤ) (a : U.obj arrowSet)
    (w : Extend (inrHom point point) (pieceModule U G m)) :
    toTwistPiece ρ G hout m (a • w) = ρ a • toTwistPiece ρ G hout m w :=
  liftAddHom_smul (twistUnitHom ρ G hout m) a w

omit [IsScalarTower C (MvPolynomial (Fin n) C) M] in
theorem toTwistPiece_tmul (m : ℤ) (a : U.obj arrowSet) (v : pieceModule U G m) :
    toTwistPiece ρ G hout m (extTmul (inrHom point point) a v) = ρ a ⊗ₜ[C] v.1 := by
  refine (liftAddHom_tmul (twistUnitHom ρ G hout m) a v).trans ?_
  change ρ a • ((1 : C₁) ⊗ₜ[C] v.1) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A piece at the point as an extension of scalars. -/
def pushPieceHom (m : ℤ) : ((pushPoly hE hU ξ G).family (S := point) ⟨PUnit.unit⟩ b).obj m →+
    Extend (inrHom point point) (pieceModule U G m) :=
  AddMonoidHom.mk' (fun w => w) fun _ _ => rfl

/-- The pieces at the point, in the tensor product. -/
def toTwistSum : pushTotal hE hU b ξ G →+ C₁ ⊗[C] M :=
  DirectSum.toAddMonoid fun m => (toTwistPiece ρ G hout m).comp (pushPieceHom hE hU b ξ G m)

theorem toTwistSum_pushOf (m : ℤ) (w : Extend (inrHom point point) (pieceModule U G m)) :
    toTwistSum hE hU b ξ ρ G hout (pushOf hE hU b ξ G m w) = toTwistPiece ρ G hout m w :=
  DirectSum.toAddMonoid_of
    (fun m => (toTwistPiece ρ G hout m).comp (pushPieceHom hE hU b ξ G m)) m w

/-- The pairing on the pieces, in the tensor product. -/
theorem toTwistPiece_pairing (m : ℤ) (z : Extend (inrHom point point) ((eval U point).obj E))
    (w : Extend (inrHom point point) (pieceModule U G m)) :
    toTwistPiece ρ G hout (m - 2) (extendPairing (inrHom point point) (polyPairing ξ G m) z w) =
      TwistedTensor.action C C₁ n C₁ M (∑ j, ρ (formPull ξ j z) ⊗ₜ MvPolynomial.X j)
        (toTwistPiece ρ G hout m w) := by
  induction z using extend_induction _ with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | tmul a e =>
    induction w using extend_induction _ with
    | zero =>
      simp only [map_zero]
    | tmul c v =>
      rw [extendPairing_tmul, toTwistPiece_tmul, toTwistPiece_tmul, polyPairing_apply]
      simp only [map_sum, LinearMap.sum_apply, TwistedTensor.action_tmul, formPull_tmul]
      rw [← Submodule.subtype_apply, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ρ (a * c) ⊗ₜ[C] (ξ j e • ((MvPolynomial.X j : MvPolynomial (Fin n) C) • v.1)) = _
      rw [← algebraMap_smul C (ξ j e), ← TensorProduct.smul_tmul, Algebra.smul_def, ← hout,
        smul_eq_mul, map_mul, map_mul]
      congr 1
      ring
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, map_add, map_add]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, TensorProduct.add_tmul,
      Finset.sum_add_distrib]

/-- The pieces at the point, in the twisted tensor product. -/
def toTwist : pushTotal hE hU b ξ G →+
    TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M :=
  (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).symm.toAddMonoidHom.comp
    (toTwistSum hE hU b ξ ρ G hout)

include hin in
/-- A scalar at the other end, on the pieces. -/
theorem toTwistSum_smul (c : U.obj point) (z : pushTotal hE hU b ξ G) :
    toTwistSum hE hU b ξ ρ G hout (c • z) = TwistedTensor.action C C₁ n C₁ M
      (σ (algebraMap (U.obj point) C c) ⊗ₜ 1) (toTwistSum hE hU b ξ ρ G hout z) := by
  induction z using pushTotal_induction hE hU b ξ G with
  | zero =>
    rw [smul_zero, map_zero, map_zero]
  | of m w =>
    rw [smul_pushOf, toTwistSum_pushOf, toTwistSum_pushOf, toTwistPiece_smul, hin]
    induction w using extend_induction _ with
    | zero =>
      rw [map_zero, map_zero, smul_zero]
    | tmul a v =>
      rw [toTwistPiece_tmul, TwistedTensor.action_tmul, one_smul, TensorProduct.smul_tmul']
    | add p q hp hq =>
      rw [map_add, smul_add, map_add, hp, hq]
  | add y y' hy hy' =>
    rw [smul_add, map_add, map_add, map_add, hy, hy']

/-- A variable on the pieces. -/
theorem toTwistSum_X_smul (i : Fin n) (z : pushTotal hE hU b ξ G) :
    toTwistSum hE hU b ξ ρ G hout
        ((MvPolynomial.X i : MvPolynomial (Fin n) (U.obj point)) • z) =
      TwistedTensor.action C C₁ n C₁ M (∑ j, arrowMatrix hE b ξ ρ i j ⊗ₜ MvPolynomial.X j)
        (toTwistSum hE hU b ξ ρ G hout z) := by
  induction z using pushTotal_induction hE hU b ξ G with
  | zero =>
    rw [smul_zero, map_zero, map_zero]
  | of m w =>
    rw [X_smul_pushOf, toTwistSum_pushOf, toTwistSum_pushOf]
    exact toTwistPiece_pairing ξ ρ G hout m (pointCoords hE point (b i)) w
  | add y y' hy hy' =>
    rw [smul_add, map_add, map_add, map_add, hy, hy']

include hin in
/-- The map to the twisted tensor product respects the polynomials. -/
theorem toTwist_smul (p : MvPolynomial (Fin n) (U.obj point)) (z : pushTotal hE hU b ξ G) :
    toTwist hE hU b ξ σ ρ G hout (p • z) =
      MvPolynomial.map (algebraMap (U.obj point) C) p • toTwist hE hU b ξ σ ρ G hout z := by
  induction p using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    apply (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).injective
    rw [TwistedTensor.toTensor_smul_base]
    exact toTwistSum_smul hE hU b ξ σ ρ G hin hout c z
  | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, mul_smul, mul_smul, hp]
    congr 1
    apply (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).injective
    rw [TwistedTensor.toTensor_smul, TwistedTensor.twistHom, MvPolynomial.eval₂Hom_X']
    exact toTwistSum_X_smul hE hU b ξ ρ G hout i z

/-- **The value of the push-forward at the chart.** -/
def pushTwist : pushTotal hE hU b ξ G
    →ₛₗ[MvPolynomial.map (σ := Fin n) (algebraMap (U.obj point) C)]
    TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M where
  toFun := toTwist hE hU b ξ σ ρ G hout
  map_add' := map_add _
  map_smul' := toTwist_smul hE hU b ξ σ ρ G hin hout

/-- The map to the chart keeps the degrees. -/
theorem pushTwist_mem {m : ℤ} {z : pushTotal hE hU b ξ G}
    (hz : z ∈ ((pushPoly hE hU ξ G).family ⟨PUnit.unit⟩ b).grading.piece m) :
    pushTwist hE hU b ξ σ ρ G hin hout z ∈
      (TwistedTensor.grading σ (arrowMatrix hE b ξ ρ) C₁ G).piece m := by
  obtain ⟨w, rfl⟩ := hz
  refine (TwistedTensor.mem_piece G).2 ?_
  let w' : Extend (inrHom point point) (pieceModule U G m) := w
  change toTwistSum hE hU b ξ ρ G hout (pushOf hE hU b ξ G m w') ∈ _
  rw [toTwistSum_pushOf]
  induction w' using extend_induction _ with
  | zero =>
    rw [map_zero]; exact zero_mem _
  | tmul a v =>
    rw [toTwistPiece_tmul]; exact ⟨ρ a ⊗ₜ (v : G.piece m), rfl⟩
  | add p q hp hq =>
    rw [map_add]; exact add_mem hp hq

variable (ε : U.obj point) (hε : algebraMap (U.obj point) C ε = 1)
  (hsurj : Function.Surjective (algebraMap (U.obj point) C)) (hρ : Function.Surjective ρ)
  (hker : ∀ a, ρ a = 0 ↔
    U.map (inlHom point point) ε * U.map (inrHom point point) ε * a = 0)

/-- A lift of a function on the arrows in the chart. -/
def chartLift (a : C₁) : U.obj arrowSet :=
  U.map (inlHom point point) ε * U.map (inrHom point point) ε * Function.surjInv hρ a

include hker in
theorem chartLift_apply (a : U.obj arrowSet) :
    chartLift ρ ε hρ (ρ a) =
      U.map (inlHom point point) ε * U.map (inrHom point point) ε * a := by
  rw [chartLift, ← sub_eq_zero, ← mul_sub, ← hker, map_sub, Function.surjInv_eq hρ, sub_self]

/-- A pure tensor with a piece, at the point. -/
def spreadPiece (a : C₁) (m : ℤ) : G.piece m →+ pushTotal hE hU b ξ G :=
  (pushOf hE hU b ξ G m).comp
    (AddMonoidHom.mk'
      (fun v : pieceModule U G m => extTmul (inrHom point point) (chartLift ρ ε hρ a) v)
      fun v w => extTmul_add (P := pieceModule U G m) (inrHom point point) _ v w)

/-- A pure tensor, spread over the pieces at the point. -/
def spread (a : C₁) : M →+ pushTotal hE hU b ξ G :=
  (DirectSum.toAddMonoid (spreadPiece hE hU b ξ ρ G ε hρ a)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm.toAddMonoidHom

omit [Algebra C C₁] in
theorem spread_coe (a : C₁) (m : ℤ) (v : pieceModule U G m) :
    spread hE hU b ξ ρ G ε hρ a v.1 =
      pushOf hE hU b ξ G m (extTmul (inrHom point point) (chartLift ρ ε hρ a) v) := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm v.1 =
      DirectSum.of (fun m => G.piece m) m v := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of G.piece m v).symm
  exact (congrArg (DirectSum.toAddMonoid (spreadPiece hE hU b ξ ρ G ε hρ a)) h).trans
    (DirectSum.toAddMonoid_of (spreadPiece hE hU b ξ ρ G ε hρ a) m v)

omit [IsScalarTower C (MvPolynomial (Fin n) C) M] in
/-- Induction on the homogeneous parts. -/
theorem piece_induction {p : M → Prop} (v : M) (zero : p 0)
    (mem : ∀ m (w : pieceModule U G m), p w.1) (add : ∀ y y', p y → p y' → p (y + y')) : p v :=
  Submodule.iSup_induction _ (motive := p)
    (G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top (x := v))
    (fun m y hy => mem m ⟨y, hy⟩) zero add

include hsurj hout hker in
theorem exists_fromTwistSum :
    ∃ f : C₁ ⊗[C] M →+ pushTotal hE hU b ξ G,
      ∀ a v, f (a ⊗ₜ v) = spread hE hU b ξ ρ G ε hρ a v := by
  refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' (spread hE hU b ξ ρ G ε hρ) fun a a' =>
    AddMonoidHom.ext fun v => ?_) fun r a v => ?_, fun _ _ => rfl⟩
  · rw [AddMonoidHom.add_apply]
    obtain ⟨a, rfl⟩ := hρ a
    obtain ⟨a', rfl⟩ := hρ a'
    refine piece_induction (U := U) G (p := fun v => spread hE hU b ξ ρ G ε hρ (ρ a + ρ a') v =
      spread hE hU b ξ ρ G ε hρ (ρ a) v + spread hE hU b ξ ρ G ε hρ (ρ a') v) v
      (by simp only [map_zero, add_zero]) (fun m w => ?_) fun y y' h h' => by
        rw [map_add, map_add, map_add, h, h']; abel
    rw [← map_add ρ, spread_coe, spread_coe, spread_coe, ← map_add (pushOf hE hU b ξ G m),
      chartLift_apply ρ ε hρ hker, chartLift_apply ρ ε hρ hker, chartLift_apply ρ ε hρ hker,
      mul_add]
    let := Module.compHom (U.obj arrowSet) (U.map (inrHom point point)).hom
    exact congrArg _ (TensorProduct.add_tmul _ _ w)
  · obtain ⟨r, rfl⟩ := hsurj r
    obtain ⟨a, rfl⟩ := hρ a
    change spread hE hU b ξ ρ G ε hρ (algebraMap (U.obj point) C r • ρ a) v =
      spread hE hU b ξ ρ G ε hρ (ρ a) (algebraMap (U.obj point) C r • v)
    rw [Algebra.smul_def, ← hout, ← map_mul, algebraMap_smul]
    refine piece_induction (U := U) G
      (p := fun v => spread hE hU b ξ ρ G ε hρ (ρ (U.map (inrHom point point) r * a)) v =
        spread hE hU b ξ ρ G ε hρ (ρ a) (r • v)) v (by simp only [smul_zero, map_zero])
      (fun m w => ?_) fun y y' h h' => by rw [smul_add, map_add, map_add, h, h']
    rw [show r • w.1 = (r • w : pieceModule U G m).1 from rfl, spread_coe, spread_coe,
      chartLift_apply ρ ε hρ hker, chartLift_apply ρ ε hρ hker, extTmul_smul, smul_extTmul,
      mul_left_comm]

include hρ in
/-- The map to the chart is surjective. -/
theorem pushTwist_surjective : Function.Surjective (pushTwist hE hU b ξ σ ρ G hin hout) := by
  intro t
  obtain ⟨w, rfl⟩ := (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).symm.surjective t
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | tmul a v =>
    obtain ⟨a, rfl⟩ := hρ a
    refine piece_induction (U := U) G (p := fun v => ∃ z, pushTwist hE hU b ξ σ ρ G hin hout z =
      (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).symm (ρ a ⊗ₜ v)) v
      ⟨0, by rw [map_zero, TensorProduct.tmul_zero, map_zero]⟩ (fun m w => ?_) fun y y' h h' => ?_
    · exact ⟨pushOf hE hU b ξ G m (extTmul (inrHom point point) a w),
        congrArg (TwistedTensor.toTensor σ (arrowMatrix hE b ξ ρ) C₁ M).symm
          ((toTwistSum_pushOf hE hU b ξ ρ G hout m _).trans (toTwistPiece_tmul ρ G hout m a w))⟩
    · obtain ⟨z, hz⟩ := h
      obtain ⟨z', hz'⟩ := h'
      exact ⟨z + z', by rw [map_add, TensorProduct.tmul_add, map_add, hz, hz']⟩

include hε hsurj hρ hker in
/-- The kernel of the map to the chart is what the idempotent of the chart kills. -/
theorem pushTwist_eq_zero_iff (z : pushTotal hE hU b ξ G) :
    pushTwist hE hU b ξ σ ρ G hin hout z = 0 ↔ ε • z = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_fromTwistSum hE hU b ξ ρ G hout ε hsurj hρ hker
    have key : ∀ z, f (toTwistSum hE hU b ξ ρ G hout z) = ε • z := fun z => by
      induction z using pushTotal_induction hE hU b ξ G with
      | zero =>
        rw [map_zero, map_zero, smul_zero]
      | of m w =>
        rw [toTwistSum_pushOf, smul_pushOf]
        induction w using extend_induction _ with
        | zero =>
          rw [map_zero, map_zero, smul_zero, map_zero]
        | tmul a v =>
          rw [toTwistPiece_tmul, hf, spread_coe, chartLift_apply ρ ε hρ hker, smul_extTmul]
          have hv : ε • v = v := Subtype.ext (by
            change ε • v.1 = v.1
            rw [← algebraMap_smul C ε v.1, hε, one_smul])
          conv_rhs => rw [← hv, extTmul_smul, smul_extTmul]
          rw [mul_left_comm, mul_assoc]
        | add p q hp hq =>
          rw [map_add, map_add, smul_add, map_add, hp, hq]
      | add y y' hy hy' =>
        rw [map_add, map_add, smul_add, hy, hy']
    have h0 : toTwistSum hE hU b ξ ρ G hout z = 0 := h
    rw [← key, h0, map_zero]
  · intro h
    have h1 := (pushTwist hE hU b ξ σ ρ G hin hout).map_smulₛₗ (MvPolynomial.C ε) z
    rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul, h, map_zero,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, hε, map_one, one_smul] at h1
    exact h1.symm

omit [Algebra (U.obj point) C] in
/-- The inclusion of a piece at the point into the sum. -/
def pointOf (P : EquivariantGraded E) (m : ℤ) :
    (eval U point).obj (P.piece m) →ₗ[U.obj point] (P.family (S := point) ⟨PUnit.unit⟩ b).Total :=
  (P.family (S := point) ⟨PUnit.unit⟩ b).of m

theorem X_smul_pointOf (P : EquivariantGraded E) (i : Fin n) (m : ℤ)
    (v : (eval U point).obj (P.piece m)) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (U.obj point)) • pointOf b P m v =
      pointOf b P (m - 2) (P.act m point ⟨PUnit.unit⟩ (b i) v) :=
  (P.family (S := point) ⟨PUnit.unit⟩ b).X_smul_of i m v

/-- Cut by the idempotent, an element of a finitely generated equivariant submodule is in the span
of the generators. -/
theorem smul_pointOf_mem_span_generators (hidem : IsIdempotentElem ε)
    (hgen : ∀ e : (eval U point).obj E, ∃ c : Fin n → U.obj point, ε • e = ∑ i, c i • b i)
    (P : EquivariantGraded E)
    {K : ∀ m, Submodule (U.obj point) ((eval U point).obj (P.piece m))} {m : ℤ}
    {v : (eval U point).obj (P.piece m)} (hv : v ∈ P.closure K m) :
    ε • pointOf b P m v ∈ Submodule.span (MvPolynomial (Fin n) (U.obj point))
      (⋃ e, pointOf b P e '' (K e : Set ((eval U point).obj (P.piece e)))) := by
  have h : ∀ {m : ℤ} {v : (eval U point).obj (P.piece m)}, P.Generated K m v →
      ε • pointOf b P m v ∈ Submodule.span (MvPolynomial (Fin n) (U.obj point))
        (⋃ e, pointOf b P e '' (K e : Set ((eval U point).obj (P.piece e)))) := fun {m v} hv => by
    induction hv with
    | @mem m v hv =>
      exact Submodule.smul_of_tower_mem _ ε
        (Submodule.subset_span (Set.mem_iUnion.2 ⟨m, v, hv, rfl⟩))
    | @act m e v _ ih =>
      obtain ⟨c, hc⟩ := hgen e
      have h' : ε • pointOf b P (m - 2) (P.act m point ⟨PUnit.unit⟩ e v) =
          ∑ i, c i • ((MvPolynomial.X i : MvPolynomial (Fin n) (U.obj point)) •
            (ε • pointOf b P m v)) := by
        calc ε • pointOf b P (m - 2) (P.act m point ⟨PUnit.unit⟩ e v)
            = ε • pointOf b P (m - 2) (P.act m point ⟨PUnit.unit⟩ (ε • e) v) := by
              rw [map_smul, LinearMap.smul_apply, map_smul, smul_smul, hidem.eq]
          _ = _ := by
              rw [hc, map_sum, LinearMap.sum_apply, map_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, LinearMap.smul_apply, map_smul, ← X_smul_pointOf, smul_comm,
                smul_comm (MvPolynomial.X i : MvPolynomial (Fin n) (U.obj point)) ε]
      rw [h']
      exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ ih)
  induction hv using Submodule.span_induction with
  | mem v hv => exact h hv
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, smul_comm]; exact Submodule.smul_of_tower_mem _ r hx

/-- The generators of an equivariant submodule, pulled back to it, generate it. -/
theorem exists_generators_of_range {L P : EquivariantGraded E} (ι : ∀ m, L.piece m ⟶ P.piece m)
    [∀ m, Mono (ι m)]
    (hact : ∀ m e v, (eval U point).map (ι (m - 2)) (L.act m point ⟨PUnit.unit⟩ e v) =
      P.act m point ⟨PUnit.unit⟩ e ((eval U point).map (ι m) v))
    (K : ∀ m, Submodule (U.obj point) ((eval U point).obj (P.piece m))) (hfg : ∀ m, (K m).FG)
    (hbdd : {m | K m ≠ ⊥}.Finite)
    (hrange : ∀ m, LinearMap.range ((eval U point).map (ι m)).hom = P.closure K m) :
    ∃ K' : ∀ m, Submodule (U.obj point) ((eval U point).obj (L.piece m)),
      (∀ m, (K' m).FG) ∧ {m | K' m ≠ ⊥}.Finite ∧ ∀ m, L.closure K' m = ⊤ := by
  let φ := fun m => ((eval U point).map (ι m)).hom
  have hinj : ∀ m, Function.Injective (φ m) := fun m => injective_eval_map (ι m) point
  have hle : ∀ m, K m ≤ LinearMap.range (φ m) := fun m v hv =>
    (hrange m).ge (Submodule.subset_span (EquivariantGraded.Generated.mem hv))
  let K' := fun m => (K m).comap (φ m)
  have hmap : ∀ m, (K' m).map (φ m) = K m := fun m => Submodule.map_comap_eq_self (hle m)
  refine ⟨K', fun m => Submodule.fg_of_fg_map_injective _ (hinj m) ((hmap m).symm ▸ hfg m),
    hbdd.subset fun m hm h => hm ?_, fun m => eq_top_iff.2 fun y _ => ?_⟩
  · change K m = ⊥ at h
    change (K m).comap (φ m) = ⊥
    rw [h, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.2 (hinj m)
  · have h : ∀ {m : ℤ} {v}, P.Generated K m v → ∃ z, φ m z = v ∧ L.Generated K' m z :=
      fun {m v} hv => by
      induction hv with
      | @mem m v hv =>
        obtain ⟨z, hz⟩ := hle m hv
        exact ⟨z, hz, .mem (show φ m z ∈ K m from hz ▸ hv)⟩
      | @act m e v _ ih =>
        obtain ⟨z, hz, hg⟩ := ih
        exact ⟨_, (hact m e z).trans (congrArg _ hz), hg.act e⟩
    obtain ⟨z, hz, hzy⟩ : φ m y ∈ (L.closure K' m).map (φ m) := by
      refine Submodule.span_le.2 (fun v hv => ?_) ((hrange m).le (LinearMap.mem_range_self _ y))
      obtain ⟨z, hz, hg⟩ := h hv
      exact ⟨z, Submodule.subset_span hg, hz⟩
    rwa [hinj m hzy] at hz

variable [IsNoetherianRing (U.obj point)] [Module.Finite (MvPolynomial (Fin n) C) M]

include hsurj hρ hker hε in
/-- **The stages.**  Finitely many elements of the twisted tensor product lie in the image at the
chart of an equivariant graded submodule of the push-forward, finitely generated at the chart and
generated by finitely many finitely generated pieces, vanishing in high degrees. -/
theorem exists_push_stage (hidem : IsIdempotentElem ε)
    (hgen : ∀ e : (eval U point).obj E, ∃ c : Fin n → U.obj point, ε • e = ∑ i, c i • b i)
    (s : Finset (TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M)) :
    ∃ (L : EquivariantGraded E) (ι : ∀ m, L.piece m ⟶ (pushPoly hE hU ξ G).piece m)
      (τ : (L.family ⟨PUnit.unit⟩ b).Total
        →ₛₗ[MvPolynomial.map (σ := Fin n) (algebraMap (U.obj point) C)]
        TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M)
      (N : Submodule (MvPolynomial (Fin n) C) (TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M)),
      (∀ m, Mono (ι m)) ∧
      (∀ m (S : FintypeCat.{0}) (hS : Nonempty S) e v, (eval U S).map (ι (m - 2))
        (L.act m S hS e v) = (pushPoly hE hU ξ G).act m S hS e ((eval U S).map (ι m) v)) ∧
      (∀ (m : ℤ) (v : (eval U point).obj (L.piece m)),
        τ ((L.family ⟨PUnit.unit⟩ b).of m v) = pushTwist hE hU b ξ σ ρ G hin hout
          (((pushPoly hE hU ξ G).family ⟨PUnit.unit⟩ b).of m ((eval U point).map (ι m) v))) ∧
      (∀ z, τ z = 0 ↔ ε • z = 0) ∧
      (∀ (m : ℤ) (z : (L.family (S := point) ⟨PUnit.unit⟩ b).Total),
        z ∈ (L.family (S := point) ⟨PUnit.unit⟩ b).grading.piece m →
          τ z ∈ (TwistedTensor.grading σ (arrowMatrix hE b ξ ρ) C₁ G).piece m) ∧
      (N : Set (TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M)) = Set.range τ ∧
      (TwistedTensor.grading σ (arrowMatrix hE b ξ ρ) C₁ G).IsHomogeneous N ∧
      (∀ x ∈ s, x ∈ N) ∧ N.FG ∧
      (∃ K : ∀ m, Submodule (U.obj point) ((eval U point).obj (L.piece m)),
        (∀ m, (K m).FG) ∧ {m | K m ≠ ⊥}.Finite ∧ ∀ m, L.closure K m = ⊤) ∧
      ∃ B : ℤ, ∀ m, B < m → ∀ (S : FintypeCat.{0}) (y : (eval U S).obj (L.piece m)), y = 0 := by
  classical
  have : RingHomSurjective (MvPolynomial.map (σ := Fin n) (algebraMap (U.obj point) C)) :=
    ⟨MvPolynomial.map_surjective _ hsurj⟩
  let P := pushPoly hE hU ξ G
  let F := P.family (S := point) ⟨PUnit.unit⟩ b
  let Φ := pushTwist hE hU b ξ σ ρ G hin hout
  let TG := TwistedTensor.grading σ (arrowMatrix hE b ξ ρ) C₁ G
  choose pre hpre using pushTwist_surjective hE hU b ξ σ ρ G hin hout hρ
  choose t ht using fun x => F.grading.exists_sum_component x
  choose w hw using fun (m : ℤ) (x : F.Total) => F.grading.component_mem m x
  let d : ∀ m, Finset ((eval U point).obj (P.piece m)) := fun m =>
    (s.filter fun x => m ∈ t (pre x)).image fun x => w m (pre x)
  have hd : {m | (d m).Nonempty}.Finite := by
    refine (s.biUnion fun x => t (pre x)).finite_toSet.subset fun m hm => ?_
    obtain ⟨y, hy⟩ := hm
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hy
    exact Finset.mem_biUnion.2 ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  obtain ⟨L, ι, K, hmono, hfg, hbdd, hsub, hrange, hact⟩ := P.exists_finite_sub hE hU d hd
  let FL := L.family (S := point) ⟨PUnit.unit⟩ b
  let φ : ∀ m, FL.obj m →ₗ[U.obj point] F.obj m := fun m => ((eval U point).map (ι m)).hom
  let j : FL.Total →ₗ[MvPolynomial (Fin n) (U.obj point)] F.Total :=
    { toFun := GradedFamily.totalMap φ
      map_add' := map_add _
      map_smul' := GradedFamily.totalMap_smul φ fun i m v =>
        hact m point ⟨PUnit.unit⟩ (b i) v }
  let τ := Φ.comp j
  have hof : ∀ m, ∀ v ∈ P.closure K m, F.of m v ∈ LinearMap.range j := fun m v hv => by
    obtain ⟨y, rfl⟩ := (hrange m).ge hv
    exact ⟨FL.of m y, GradedFamily.totalMap_of φ m y⟩
  have hK : ∀ m, ∀ v ∈ K m, v ∈ P.closure K m := fun m v hv =>
    Submodule.subset_span (EquivariantGraded.Generated.mem hv)
  have hτ : ∀ m, ∀ z ∈ FL.grading.piece m, τ z ∈ TG.piece m := fun m z hz =>
    pushTwist_mem hE hU b ξ σ ρ G hin hout (GradedFamily.totalMap_mem φ hz)
  refine ⟨L, ι, τ, LinearMap.range τ, hmono, hact,
    fun m v => congrArg Φ (GradedFamily.totalMap_of φ m v), fun z => ?_, hτ,
    LinearMap.coe_range τ, ?_, fun x hx => ?_, ?_,
    exists_generators_of_range ι (fun m e v => hact m point _ e v) K hfg hbdd hrange, ?_⟩
  · have hj : Function.Injective j :=
      GradedFamily.totalMap_injective φ fun m => injective_eval_map (ι m) point
    refine (pushTwist_eq_zero_iff hE hU b ξ σ ρ G hin hout ε hε hsurj hρ hker (j z)).trans ?_
    rw [← LinearMap.map_smul_of_tower, map_eq_zero_iff j hj]
  · rintro _ ⟨z, rfl⟩ m
    obtain ⟨r, hr⟩ := FL.grading.exists_sum_component z
    rw [← hr, map_sum, map_sum]
    refine sum_mem fun e he => ?_
    rw [TG.component_of_mem (hτ e _ (FL.grading.component_mem e z))]
    split_ifs
    · exact LinearMap.mem_range_self τ _
    · exact zero_mem _
  · obtain ⟨y, hy⟩ : pre x ∈ LinearMap.range j := by
      rw [← ht (pre x)]
      refine sum_mem fun m hm => ?_
      rw [← hw m (pre x)]
      exact hof m _ (hK m _ (hsub m (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hm⟩, rfl⟩)))
    exact ⟨y, (congrArg Φ hy).trans (hpre x)⟩
  · choose g hg using hfg
    let T : Finset (TwistedTensor σ (arrowMatrix hE b ξ ρ) C₁ M) :=
      hbdd.toFinset.biUnion fun m => (g m).image fun u => Φ (F.of m u)
    refine ⟨T, le_antisymm (Submodule.span_le.2 fun z hz => ?_) ?_⟩
    · obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨y, hy⟩ := hof m u (hK m u ((hg m).le (Submodule.subset_span hu)))
      exact ⟨y, congrArg Φ hy⟩
    · rintro _ ⟨z, rfl⟩
      induction (z : DirectSum ℤ fun m => FL.obj m) using DirectSum.induction_on with
      | zero => change τ (0 : FL.Total) ∈ _; rw [map_zero]; exact zero_mem _
      | add p q hp hq =>
        let p' : FL.Total := p
        let q' : FL.Total := q
        change τ (p' + q') ∈ _
        rw [map_add]
        exact add_mem hp hq
      | of m v =>
        let Q : Submodule (MvPolynomial (Fin n) (U.obj point)) F.Total :=
          (Submodule.span (MvPolynomial (Fin n) C) (↑T : Set _)).comap Φ
        have hQ : ε • pointOf b P m (φ m v) ∈ Q := by
          refine Submodule.span_le.2 ?_ (smul_pointOf_mem_span_generators b ε hidem hgen P
            ((hrange m).le (LinearMap.mem_range_self _ v)))
          rintro _ hz
          obtain ⟨e, u, hu, rfl⟩ := Set.mem_iUnion.1 hz
          clear hz
          rw [SetLike.mem_coe, ← hg e] at hu
          induction hu using Submodule.span_induction with
          | mem u hu =>
            by_cases h0 : K e = ⊥
            · have hu0 : u ∈ K e := (hg e).le (Submodule.subset_span hu)
              rw [h0, Submodule.mem_bot] at hu0
              rw [hu0, map_zero]
              exact zero_mem _
            · exact Submodule.subset_span (Finset.mem_biUnion.2
                ⟨e, hbdd.mem_toFinset.2 h0, Finset.mem_image.2 ⟨u, hu, rfl⟩⟩)
          | zero => rw [map_zero]; exact zero_mem _
          | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
          | smul r p _ hp => rw [map_smul]; exact Submodule.smul_of_tower_mem _ r hp
        have heq : τ (FL.of m v) = Φ (ε • pointOf b P m (φ m v)) := by
          rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (U.obj point)) ε,
            map_smulₛₗ, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, hε, map_one, one_smul]
          exact congrArg Φ (GradedFamily.totalMap_of φ m v)
        change τ (FL.of m v) ∈ _
        rw [heq]
        exact hQ
  · obtain ⟨B, hB⟩ := G.exists_piece_eq_bot_above
    refine ⟨B, fun m hm S y => injective_eval_map (ι m) S ?_⟩
    rw [map_zero]
    let z : Extend (inrHom S point) (pieceModule U G m) := (eval U S).map (ι m) y
    change z = 0
    refine extend_induction _ (p := fun z => z = 0) z rfl (fun a v => ?_) fun p q hp hq => by
      rw [hp, hq, add_zero]
    have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (hB m hm) v.1 v.2)
    rw [hv]
    let := Module.compHom (U.obj ((appendRight point).obj S)) (U.map (inrHom S point)).hom
    exact TensorProduct.tmul_zero _ a

end DerivedGeometry.SupportConditions
