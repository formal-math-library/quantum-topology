import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCoordinates

/-!
# Sections of the transfer bimodule on affine opens

A differential operator `f⁻¹O_Y → O_X` on an open `U` is determined by its value on the functions
of any affine open `V` whose preimage contains `U`.  When `V` has coordinates and `U` is
quasi-compact these values are exactly the operators `∑ bₘ (f^♯ ∘ ∂ᵐ)`, so the sections of the
transfer bimodule over `U` are the polynomials in the coordinate derivations with coefficients
in the functions on `U`.

## Main results

* `ClassicalLanglands.functionSetting_eq_zero_of_affine`, `functionSetting_ext_affine`.
* `ClassicalLanglands.exists_isOrderLE_value`: the values have finite order.
* `ClassicalLanglands.transferSection`, `transferSection_bijective`: the sections in coordinates.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry MvPolynomial

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Order

variable {k : Type*} [CommRing k] {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [CommRing C] [Algebra k C] [Algebra A C]
  [IsScalarTower k A C]

/-- For two algebras over `A`, orders with respect to the multiplications are the orders of
operators between modules over `A`. -/
theorem isOrderLE_lmul_iff {n : ℕ} {φ : B →ₗ[k] C} :
    IsOrderLE ((Algebra.lmul k B).comp (IsScalarTower.toAlgHom k A B))
        ((Algebra.lmul k C).comp (IsScalarTower.toAlgHom k A C)) n φ ↔
      IsDifferentialOperatorLE A n φ := by
  induction n generalizing φ with
  | zero => simp [isOrderLE_zero_iff, Algebra.smul_def]
  | succ n ih =>
    rw [isOrderLE_succ_iff, isDifferentialOperatorLE_succ_iff]
    refine forall_congr' fun a => ?_
    rw [ih, show φ ∘ₗ (Algebra.lmul k B).comp (IsScalarTower.toAlgHom k A B) a -
        (Algebra.lmul k C).comp (IsScalarTower.toAlgHom k A C) a ∘ₗ φ = scalarCommutator φ a from
      LinearMap.ext fun b => by simp [Algebra.smul_def]]

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {qM : A →ₐ[k] Module.End k M} {qN : A →ₐ[k] Module.End k N}

/-- A linear map has order at most `n` when its composites with a jointly injective family of
semilinear maps do. -/
theorem IsOrderLE.of_jointly_injective {ι : Type*} {L : ι → Type*} [∀ j, AddCommGroup (L j)]
    [∀ j, Module k (L j)] {qL : ∀ j, A →ₐ[k] Module.End k (L j)} (r : ∀ j, N →ₗ[k] L j)
    (hr : ∀ j a x, r j (qN a x) = qL j a (r j x)) (hinj : ∀ x, (∀ j, r j x = 0) → x = 0) {n : ℕ}
    {φ : M →ₗ[k] N} (h : ∀ j, IsOrderLE qM (qL j) n (r j ∘ₗ φ)) : IsOrderLE qM qN n φ := by
  induction n generalizing φ with
  | zero =>
    refine isOrderLE_zero_iff.2 fun a m => sub_eq_zero.1 (hinj _ fun j => ?_)
    rw [map_sub, hr, sub_eq_zero]
    exact isOrderLE_zero_iff.1 (h j) a m
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun a => ih fun j => ?_
    rw [show r j ∘ₗ (φ ∘ₗ qM a - qN a ∘ₗ φ) = (r j ∘ₗ φ) ∘ₗ qM a - qL j a ∘ₗ r j ∘ₗ φ from
      LinearMap.ext fun m => by simp [hr]]
    exact isOrderLE_succ_iff.1 (h j) a

end Order

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The functions on an open of the source as an algebra over those of an open of the target. -/
@[implicit_reducible]
def pullAlgebra {U : X.left.Opens} {V : Y.left.Opens} (hUV : U ≤ f.left ⁻¹ᵁ V) :
    Algebra Γ(Y.left, V) Γ(X.left, U) :=
  (pullbackSections f hUV).toRingHom.toAlgebra

lemma pullAlgebra_isScalarTower {U : X.left.Opens} {V : Y.left.Opens} (hUV : U ≤ f.left ⁻¹ᵁ V) :
    letI := pullAlgebra f hUV
    IsScalarTower k Γ(Y.left, V) Γ(X.left, U) :=
  letI := pullAlgebra f hUV
  .of_algebraMap_eq fun c => ((pullbackSections f hUV).commutes c).symm

/-- An operator to the functions on an open of the source which kills the functions of an affine
open of the target kills those of its basic opens. -/
theorem eq_zero_basicOpen_of_isOrderLE {V : Y.left.Opens} (hV : IsAffineOpen V)
    (g : Γ(Y.left, V)) {W : X.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ Y.left.basicOpen g) {n : ℕ}
    {φ : Γ(Y.left, Y.left.basicOpen g) →ₗ[k] Γ(X.left, W)}
    (hφ : IsOrderLE (mulHom Y (Y.left.basicOpen g)) ((mulHom X W).comp (pullbackSections f hW))
      n φ)
    (h : ∀ a : Γ(Y.left, V), φ (restrictSections Y (Y.left.basicOpen_le g) a) = 0) : φ = 0 := by
  have hWV : W ≤ f.left ⁻¹ᵁ V := hW.trans fun _ hy => Y.left.basicOpen_le g hy
  let r := restrictSections Y (Y.left.basicOpen_le g)
  let _ : Algebra Γ(Y.left, V) Γ(Y.left, Y.left.basicOpen g) := r.toRingHom.toAlgebra
  have : IsScalarTower k Γ(Y.left, V) Γ(Y.left, Y.left.basicOpen g) :=
    .of_algebraMap_eq fun c => (r.commutes c).symm
  have : IsLocalization (Submonoid.powers g) Γ(Y.left, Y.left.basicOpen g) :=
    hV.isLocalization_basicOpen g
  let _ := pullAlgebra f hWV
  have := pullAlgebra_isScalarTower f hWV
  have hN : ∀ a, pullbackSections f hWV a = pullbackSections f hW (r a) := fun a =>
    pullbackSections_restrict f hW (Y.left.basicOpen_le g) a
  have h0 : IsDifferentialOperatorLE Γ(Y.left, V) n φ :=
    isOrderLE_lmul_iff.1 (IsOrderLE.change r (fun _ => rfl)
      (fun a => congrArg (mulHom X W) (hN a)) hφ)
  refine IsDifferentialOperatorLE.eq_zero_of_localization (Submonoid.powers g)
    (B := Γ(Y.left, Y.left.basicOpen g)) (fun s hs m hm => ?_) h0 h
  have hu : IsUnit (pullbackSections f hW (r s)) :=
    (IsLocalization.map_units Γ(Y.left, Y.left.basicOpen g) (⟨s, hs⟩ : Submonoid.powers g)).map _
  rw [← hN] at hu
  exact hu.mul_right_eq_zero.1 hm

/-- **An operator `f⁻¹O_Y → O_X` which is zero on the functions of an affine open whose preimage
contains `U` is zero on `U`.** -/
theorem functionSetting_eq_zero_of_affine {U : X.left.Opens} {V : Y.left.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ f.left ⁻¹ᵁ V) (φ : (functionSetting f).operators U)
    (h : φ.1 ⟨(V, U), le_rfl, hUV⟩ = 0) : φ = 0 := by
  refine OperatorSetting.operators_ext fun p m => ?_
  have hloc : ∀ x : p.1.2, ∃ (W : X.left.Opens) (hW : W ≤ p.1.2), x.1 ∈ W ∧
      (functionSetting f).resN hW (φ.1 p m) = 0 := by
    intro x
    obtain ⟨W₀, hxW₀, n, hn⟩ := φ.2.2 x.1 (p.2.1 x.2)
    obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le (V := p.1.1) ⟨f.left x.1, p.2.2 x.2⟩
      (hUV (p.2.1 x.2))
    let W : X.left.Opens := p.1.2 ⊓ W₀ ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
    have hWp : W ≤ p.1.2 := inf_le_left.trans inf_le_left
    let q : OperatorIndex f.left.base U :=
      ⟨(Y.left.basicOpen g, W), hWp.trans p.2.1, inf_le_right⟩
    refine ⟨W, hWp, ⟨⟨x.2, hxW₀⟩, hxg⟩, (φ.2.1 p q hg hWp m).trans ?_⟩
    have hq : φ.1 q = 0 := eq_zero_basicOpen_of_isOrderLE f hV g q.2.2
      (hn q (inf_le_left.trans inf_le_right)) fun a => by
        refine (φ.2.1 ⟨(V, U), le_rfl, hUV⟩ q (Y.left.basicOpen_le g) q.2.1 a).symm.trans ?_
        exact (congrArg _ (LinearMap.congr_fun h _)).trans (map_zero _)
    rw [hq]
    rfl
  choose W hW hx hW0 using hloc
  exact X.left.sheaf.eq_of_locally_eq' W p.1.2 (fun x => homOfLE (hW x))
    (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩) (φ.1 p m) 0
    fun x => (hW0 x).trans (map_zero (restrictSections X (hW x))).symm

/-- Operators `f⁻¹O_Y → O_X` on `U` with the same value on the functions of an affine open whose
preimage contains `U` are equal. -/
theorem functionSetting_ext_affine {U : X.left.Opens} {V : Y.left.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ f.left ⁻¹ᵁ V) {φ ψ : (functionSetting f).operators U}
    (h : φ.1 ⟨(V, U), le_rfl, hUV⟩ = ψ.1 ⟨(V, U), le_rfl, hUV⟩) : φ = ψ :=
  sub_eq_zero.1 (functionSetting_eq_zero_of_affine f hV hUV (φ - ψ) (sub_eq_zero.2 h))

/-- **On a quasi-compact open the values of a section have finite order.** -/
theorem exists_isOrderLE_value {U : X.left.Opens} (hU : IsCompact (U : Set X.left))
    {V : Y.left.Opens} (hUV : U ≤ f.left ⁻¹ᵁ V) (φ : (functionSetting f).operators U) :
    ∃ n, IsOrderLE (mulHom Y V) ((mulHom X U).comp (pullbackSections f hUV)) n
      (φ.1 ⟨(V, U), le_rfl, hUV⟩) := by
  choose W hx n hn using fun x : U => φ.2.2 x.1 x.2
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x : U => (W x : Set X.left))
    (fun x => (W x).isOpen) fun x hx' => Set.mem_iUnion.2 ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩
  refine ⟨t.sup n, IsOrderLE.of_jointly_injective
    (qL := fun j : t => (mulHom X (U ⊓ W j.1)).comp
      (pullbackSections f (inf_le_left.trans hUV)))
    (fun j => (restrictSections X (inf_le_left : U ⊓ W j.1 ≤ U)).toLinearMap)
    (fun j a x => ?_) (fun x h0 => ?_) fun j => ?_⟩
  · change restrictSections X inf_le_left (pullbackSections f hUV a * x) =
      pullbackSections f _ a * restrictSections X inf_le_left x
    rw [map_mul, restrict_pullbackSections]
  · exact X.left.sheaf.eq_of_locally_eq' (fun j : t => U ⊓ W j.1) U
      (fun j => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨z, hzt, hz⟩ := Set.mem_iUnion₂.1 (ht hy)
        exact Opens.mem_iSup.2 ⟨⟨z, hzt⟩, hy, hz⟩) x 0
      fun j => (h0 j).trans (map_zero (restrictSections X inf_le_left)).symm
  · have e := hn j.1 ⟨(V, U ⊓ W j.1), inf_le_left, inf_le_left.trans hUV⟩ inf_le_right
    have e' : (restrictSections X (inf_le_left : U ⊓ W j.1 ≤ U)).toLinearMap ∘ₗ
        φ.1 ⟨(V, U), le_rfl, hUV⟩ = φ.1 ⟨(V, U ⊓ W j.1), inf_le_left, inf_le_left.trans hUV⟩ :=
      LinearMap.ext fun m => (φ.2.1 ⟨(V, U), le_rfl, hUV⟩
        ⟨(V, U ⊓ W j.1), inf_le_left, inf_le_left.trans hUV⟩ le_rfl inf_le_left m).trans
          (congrArg _ (restrictSections_self Y V m))
    exact e' ▸ e.mono (Finset.le_sup (f := n) j.2)

/-- The pullback of functions, as a section of the transfer bimodule. -/
def pullbackOperator (U : X.left.Opens) : (functionSetting f).operators U :=
  ⟨fun p => (pullbackSections f p.2.2).toLinearMap,
    fun p q hV hU m => (restrict_pullbackSections f p.2.2 hU m).trans
      (pullbackSections_restrict f q.2.2 hV m),
    fun _ _ => ⟨⊤, trivial, 0, fun p _ =>
      isOrderLE_zero_iff.2 fun a m => map_mul (pullbackSections f p.2.2) a m⟩⟩

@[simp]
lemma pullbackOperator_apply {U : X.left.Opens} (p : OperatorIndex f.left.base U)
    (m : Γ(Y.left, p.1.1)) : (pullbackOperator f U).1 p m = pullbackSections f p.2.2 m :=
  rfl

lemma transferPrecompose_one {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (φ : (functionSetting f).operators U) : transferPrecompose f h 1 φ = φ :=
  LinearMap.congr_fun (map_one ((transferBimodule f).act (V := V) h)) φ

lemma transferPrecompose_mul {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P Q : differentialOperatorsOn Y V) (φ : (functionSetting f).operators U) :
    transferPrecompose f h (P * Q) φ = transferPrecompose f h Q (transferPrecompose f h P φ) :=
  LinearMap.congr_fun (map_mul ((transferBimodule f).act (V := V) h) (MulOpposite.op Q)
    (MulOpposite.op P)) φ

section Coordinates

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n))

/-- A monomial in the lifts acts on the chart by the monomial in the coordinate derivations. -/
theorem opMonomial_apply (m : Fin n →₀ ℕ) :
    ((differentialFrameOn Y hV c).opMonomial m).1 ⟨V, le_rfl⟩ = c.derivMonomial m := by
  have e := DifferentialFrame.map_monomialHom (D := differentialOperatorsOn Y V)
    (E := differentialOperators k Γ(Y.left, V)) (evalOperators Y hV.isCompact).toRingHom
    (differentialFrameOn Y hV c).op (differentialFrameOn Y hV c).op_commute (Multiplicative.ofAdd m)
  have hop :
      (fun i => (evalOperators Y hV.isCompact).toRingHom ((differentialFrameOn Y hV c).op i)) =
      c.derivOperator := funext fun i =>
    (AlgEquiv.ofBijective _ (evalOperators_bijective Y hV c)).apply_symm_apply _
  simp only [hop] at e
  exact (congrArg Subtype.val e).trans (c.coe_monomialHom m)

/-- The sections `θ ∂ᵐ` over the inverse image of the chart. -/
def transferMonomial (W : X.left.Opens) (h : W ≤ f.left ⁻¹ᵁ V) (m : Fin n →₀ ℕ) :
    (functionSetting f).operators W :=
  transferPrecompose f h ((differentialFrameOn Y hV c).opMonomial m) (pullbackOperator f W)

/-- The section `∑ bₘ · θ ∂ᵐ` of a polynomial with coefficients on `W`. -/
def transferSection (W : X.left.Opens) (h : W ≤ f.left ⁻¹ᵁ V) :
    MvPolynomial (Fin n) Γ(X.left, W) →+ (functionSetting f).operators W :=
  (Finsupp.liftAddHom fun m => AddMonoidHom.mk'
    (fun b => transferLeftAction f W (mulOn X W b) (transferMonomial f hV c W h m))
    fun b b' => by simp only [map_add]; rfl).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem transferSection_monomial {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (m : Fin n →₀ ℕ)
    (b : Γ(X.left, W)) :
    transferSection f hV c W h (monomial m b) =
      transferLeftAction f W (mulOn X W b) (transferMonomial f hV c W h m) :=
  Finsupp.liftAddHom_apply_single _ m b

/-- The value of a section in coordinates. -/
theorem transferSection_apply {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (q : MvPolynomial (Fin n) Γ(X.left, W)) (a : Γ(Y.left, V)) :
    letI := pullAlgebra f h
    haveI := pullAlgebra_isScalarTower f h
    (transferSection f hV c W h q).1 ⟨(V, W), le_rfl, h⟩ a =
      c.transferOperator Γ(X.left, W) q a := by
  let := pullAlgebra f h
  have := pullAlgebra_isScalarTower f h
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [transferSection_monomial, CoordinateSystem.transferOperator_monomial]
    let P := (differentialFrameOn Y hV c).opMonomial m
    show restrictSections X le_rfl b * pullbackSections f _
        (P.1 ⟨V ⊓ V, inf_le_right⟩ (restrictSections Y inf_le_left a)) =
      b * pullbackSections f h (c.derivMonomial m a)
    rw [restrictSections_self, ← P.2.1 ⟨V, le_rfl⟩ ⟨V ⊓ V, inf_le_right⟩ inf_le_left,
      opMonomial_apply]
    exact congrArg (b * ·) (pullbackSections_restrict f _ (inf_le_left : V ⊓ V ≤ V) _).symm
  | add p q hp hq =>
    exact (congrArg (fun φ : (functionSetting f).operators W => φ.1 ⟨(V, W), le_rfl, h⟩ a)
      (map_add (transferSection f hV c W h) p q)).trans
        ((congrArg₂ (· + ·) hp hq).trans
          (LinearMap.congr_fun (map_add (c.transferOperator Γ(X.left, W)) p q) a).symm)

/-- **The sections of the transfer bimodule in coordinates.** Over a quasi-compact open of a
chart they are uniquely `∑ bₘ · θ ∂ᵐ`. -/
theorem transferSection_bijective {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (hW : IsCompact (W : Set X.left)) : Function.Bijective (transferSection f hV c W h) := by
  let := pullAlgebra f h
  have := pullAlgebra_isScalarTower f h
  refine ⟨fun p q hpq => c.transferOperator_injective _ (LinearMap.ext fun a => ?_), fun φ => ?_⟩
  · rw [← transferSection_apply f hV c h p a, hpq, transferSection_apply f hV c h q a]
  · obtain ⟨N, hN⟩ := exists_isOrderLE_value f hW h φ
    obtain ⟨q, hq⟩ := c.exists_transferOperator_eq Γ(X.left, W) (n := N)
      (P := φ.1 ⟨(V, W), le_rfl, h⟩)
      (isOrderLE_lmul_iff.1 (IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) hN))
    exact ⟨q, functionSetting_ext_affine f hV h (LinearMap.ext fun a =>
      (transferSection_apply f hV c h q a).trans (LinearMap.congr_fun hq a))⟩

end Coordinates

end ClassicalLanglands
