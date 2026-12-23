import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Untwist
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedAdjunctIso
import Canon.Lemmas.ClassicalLanglands.Fourier.Untwist
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.ConnectionAction

/-!
# The direct image of a module with connection along the base

A connection along `p : Z ⟶ X` on a module `P` makes `p_* P` a left D-module on `X`.  If the
monomials in the covariant derivatives on `ι(P₀)` present `P`, for `p = ρ ≫ p'`, this D-module is
induced from `p'_* P₀`: the Fourier transform of functions on the universal vector extension over an
affine open of the dual abelian variety.

## Main results

* `ClassicalLanglands.ConnectionAlong.pushforwardConnection`: the flat connection on `p_* P`.
* `DifferentialFrame.bijective_opMonomial_smul`: left monomials from right monomials.
* `ClassicalLanglands.ConnectionAlong.isIso_induceAction_adjunct_pushforward`: the D-module is
  induced.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {N : Type u} [AddCommGroup N] [Module R N] [Module D N] {nabla : Fin n → N →+ N}
  (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))
  (hop : ∀ i (s : N), Φ.op i • s = nabla i s)

include hop in
/-- A monomial acts by its right action, up to the sign of its degree. -/
theorem opMonomial_smul_eq (α : Fin n →₀ ℕ) (s : N) :
    Φ.opMonomial α • s = (-1 : ℤ) ^ α.degree • Φ.rightAct hleib hcomm (Φ.opMonomial α) s := by
  induction hd : α.degree generalizing α s with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff α).1 hd, opMonomial_zero, one_smul, pow_zero, one_smul,
      ← map_one Φ.coeff, rightAct_coeff, one_smul]
  | succ d ih =>
    obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    rw [opMonomial_add, opMonomial_single, mul_smul, hop, ih β _ (by omega), rightAct_mul,
      rightAct_op, pow_succ, mul_neg_one, neg_smul]
    have hc : nabla i (Φ.rightAct hleib hcomm (Φ.opMonomial β) s) =
        -Φ.rightAct hleib hcomm (Φ.op i) (Φ.rightAct hleib hcomm (Φ.opMonomial β) s) := by
      rw [rightAct_op, neg_neg]
    have hm : Φ.opMonomial β * Φ.op i = Φ.op i * Φ.opMonomial β := by
      rw [← opMonomial_single, ← opMonomial_add, ← opMonomial_add, add_comm]
    have hs : Φ.rightAct hleib hcomm (Φ.opMonomial β) (nabla i s) =
        nabla i (Φ.rightAct hleib hcomm (Φ.opMonomial β) s) := by
      refine Eq.trans ?_ hc.symm
      rw [← rightAct_mul, hm, rightAct_mul, rightAct_op, map_neg, neg_neg]
    rw [hs, smul_neg, neg_neg]

variable {N₀ : Type u} [AddCommGroup N₀] [Module R N₀] (ι : N₀ →ₗ[R] N)

include hop in
/-- **Left monomials from right monomials.**  If the monomials in the `-∇ i` present `N`, so do
the monomials in the operators of the frame. -/
theorem bijective_opMonomial_smul (hι : Function.Bijective (Φ.rightMonomials hleib hcomm ι)) :
    Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      AddMonoidHom.mk' (fun m => Φ.opMonomial α • ι m)
        fun m m' => (congrArg (Φ.opMonomial α • ·) (map_add ι m m')).trans (smul_add _ _ _)) := by
  let σ : ((Fin n →₀ ℕ) →₀ N₀) →+ ((Fin n →₀ ℕ) →₀ N₀) := Finsupp.liftAddHom fun α =>
    (-1 : ℤ) ^ α.degree • Finsupp.singleAddHom α
  have hσ : Function.Involutive σ := fun x => by
    refine DFunLike.congr_fun (?_ : σ.comp σ = AddMonoidHom.id _) x
    refine Finsupp.addHom_ext fun α m => ?_
    simp [σ, Finsupp.smul_single, ← mul_smul, ← mul_pow]
  refine Eq.mp (congrArg Function.Bijective ?_) (hι.comp hσ.bijective)
  refine funext fun x => DFunLike.congr_fun
    (?_ : (Φ.rightMonomials hleib hcomm ι).comp σ = _) x
  refine Finsupp.addHom_ext fun α m => ?_
  rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply,
    Φ.opMonomial_smul_eq hleib hcomm hop]
  simp [σ, rightMonomials, map_zsmul]

end DifferentialFrame

namespace ClassicalLanglands.ConnectionAlong

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))}

/-- Functions pulled back to the whole preimage. -/
theorem pullSection_le_rfl (p : Z ⟶ X) (W : X.left.Opens) (a : Γ(X.left, W)) :
    pullSection p (le_refl (p.left ⁻¹ᵁ W)) a = p.left.app W a := by
  rw [Scheme.Hom.app_eq_appLE]

/-- Linearity over functions on the preimage of an open. -/
theorem act_smul_preimage {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) {W : X.left.Opens} (a : Γ(X.left, W)) (v : vectorFields X W)
    (s : Γ(P, p.left ⁻¹ᵁ W)) :
    C.act (le_refl (p.left ⁻¹ᵁ W)) (a • v) s =
      p.left.app W a • C.act (le_refl (p.left ⁻¹ᵁ W)) v s := by
  exact (C.act_smul (le_refl (p.left ⁻¹ᵁ W)) a v s).trans
    (congrArg (fun b : Γ(Z.left, p.left ⁻¹ᵁ W) => b • C.act (le_refl (p.left ⁻¹ᵁ W)) v s)
      (pullSection_le_rfl p W a))

/-- The Leibniz rule over the preimage of an open. -/
theorem act_leibniz_preimage {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) {W : X.left.Opens} (v : vectorFields X W) (a : Γ(X.left, W))
    (s : Γ(P, p.left ⁻¹ᵁ W)) :
    C.act (le_refl (p.left ⁻¹ᵁ W)) v (p.left.app W a • s) =
      p.left.app W (vectorFieldApply v a) • s +
        p.left.app W a • C.act (le_refl (p.left ⁻¹ᵁ W)) v s := by
  refine Eq.trans ?_ ((C.act_leibniz (le_refl (p.left ⁻¹ᵁ W)) a v s).trans
    (congrArg₂ (fun b b' : Γ(Z.left, p.left ⁻¹ᵁ W) =>
        b • s + b' • C.act (le_refl (p.left ⁻¹ᵁ W)) v s)
      (pullSection_le_rfl p W _) (pullSection_le_rfl p W a)))
  exact congrArg (fun b : Γ(Z.left, p.left ⁻¹ᵁ W) => C.act (le_refl (p.left ⁻¹ᵁ W)) v (b • s))
    (pullSection_le_rfl p W a).symm

/-- The Leibniz rule after restricting the functions to a smaller open. -/
theorem act_leibniz_res {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) {U : X.left.Opens} {V V' : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (i : V' ≤ V) (a : Γ(X.left, U)) (v : vectorFields X U) (s : Γ(P, V')) :
    C.act (i.trans h) v (Z.left.presheaf.map (homOfLE i).op (pullSection p h a) • s) =
      Z.left.presheaf.map (homOfLE i).op (pullSection p h (vectorFieldApply v a)) • s +
        Z.left.presheaf.map (homOfLE i).op (pullSection p h a) • C.act (i.trans h) v s := by
  refine Eq.trans ?_ ((C.act_leibniz (i.trans h) a v s).trans
    (congrArg₂ (fun b b' : Γ(Z.left, V') => b • s + b' • C.act (i.trans h) v s)
      (InvariantFrame.map_pullSection p h i _).symm
      (InvariantFrame.map_pullSection p h i a).symm))
  exact congrArg (fun b : Γ(Z.left, V') => C.act (i.trans h) v (b • s))
    (InvariantFrame.map_pullSection p h i a)

/-- Linearity over pulled back constants after restricting them to a smaller open. -/
theorem act_const_res {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) {U : X.left.Opens} {V V' : Z.left.Opens} {W : S.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (hW : V ≤ q.left ⁻¹ᵁ W) (i : V' ≤ V) (r : Γ(S.left, W))
    (v : vectorFields X U) (s : Γ(P, V')) :
    C.act (i.trans h) v (Z.left.presheaf.map (homOfLE i).op (pullSection q hW r) • s) =
      Z.left.presheaf.map (homOfLE i).op (pullSection q hW r) • C.act (i.trans h) v s := by
  refine Eq.trans ?_ ((C.act_const (i.trans h) (i.trans hW) r v s).trans
    (congrArg (fun b : Γ(Z.left, V') => b • C.act (i.trans h) v s)
      (InvariantFrame.map_pullSection q hW i r).symm))
  exact congrArg (fun b : Γ(Z.left, V') => C.act (i.trans h) v (b • s))
    (InvariantFrame.map_pullSection q hW i r)

/-- **The flat connection on a direct image along the base.** -/
def pushforwardConnection {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) :
    FlatConnection ((Scheme.Modules.pushforward p.left).obj P) where
  app W v hv := C.act (le_refl (p.left ⁻¹ᵁ W)) (show vectorFields X W from ⟨v, hv⟩)
  res {W W'} h v hv s :=
    (C.act_map (le_refl (p.left ⁻¹ᵁ W)) (p.left.preimage_mono h) ⟨v, hv⟩ s).trans
      (C.act_restrict h (le_refl (p.left ⁻¹ᵁ W')) ⟨v, hv⟩ _).symm
  app_add {W v w} hv hw s :=
    DFunLike.congr_fun
      (map_add (C.act (le_refl (p.left ⁻¹ᵁ W))) (⟨v, hv⟩ : vectorFields X W) ⟨w, hw⟩) s
  app_mulOn {_} c {v} hv s := C.act_smul_preimage c ⟨v, hv⟩ s
  leibniz {_ v} hv a s := C.act_leibniz_preimage ⟨v, hv⟩ a s
  flat {W v w} hv hw s := (C.act_lie (le_refl (p.left ⁻¹ᵁ W)) ⟨v, hv⟩ ⟨w, hw⟩ s).symm

/-- **A connection on the extension from an open.** -/
def extendConnection {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}
    (C : ConnectionAlong p q P) (Ω : Z.left.Opens) :
    ConnectionAlong p q ((extendFromOpen Ω Z.left.ringCatSheaf).obj P) where
  isPullback := C.isPullback
  act {_ V} h := C.act ((inf_le_right : Ω ⊓ V ≤ V).trans h)
  act_map {_ V _} h i v s :=
    C.act_map ((inf_le_right : Ω ⊓ V ≤ V).trans h) (inf_le_inf_left Ω i) v s
  act_restrict {_ _ V} hU h v s := C.act_restrict hU ((inf_le_right : Ω ⊓ V ≤ V).trans h) v s
  act_smul {_ V} h a v s :=
    (C.act_smul ((inf_le_right : Ω ⊓ V ≤ V).trans h) a v s).trans
      (congrArg (fun b : Γ(Z.left, Ω ⊓ V) => b • C.act ((inf_le_right : Ω ⊓ V ≤ V).trans h) v s)
        (InvariantFrame.map_pullSection p h inf_le_right a).symm)
  act_leibniz {_ _} h a v s := C.act_leibniz_res h inf_le_right a v s
  act_const {_ _ _} h hW r v s := C.act_const_res h hW inf_le_right r v s
  act_lie {_ V} h v w s := C.act_lie ((inf_le_right : Ω ⊓ V ≤ V).trans h) v w s

variable [CharZero k] [Smooth X.hom] (p : Y ⟶ X) (ρ : Z ⟶ Y) {P₀ : Y.left.Modules}
  {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P) {q : Z ⟶ S}
  (C : ConnectionAlong (ρ ≫ p) q P) (Ω : Y.left.Opens)

/-- The generators over an open `Ω`, as a map on `Y`. -/
def openGenerators : (extendFromOpen Ω Y.left.ringCatSheaf).obj P₀ ⟶
    (Scheme.Modules.pushforward ρ.left).obj
      ((extendFromOpen (ρ.left ⁻¹ᵁ Ω) Z.left.ringCatSheaf).obj P) :=
  Scheme.Modules.homOfSections (fun V => (ι.app (Ω ⊓ V)).hom)
    (fun {_ _} h s => (Scheme.Modules.res_app ι (inf_le_inf_left Ω h) s).symm)
    fun V r s => (ι.app_smul
      (Y.left.presheaf.map (homOfLE (inf_le_right : Ω ⊓ V ≤ V)).op r)
      (show Γ(P₀, Ω ⊓ V) from s)).trans
      (congrArg (fun b : Γ(Z.left, ρ.left ⁻¹ᵁ (Ω ⊓ V)) =>
          b • (show Γ(P, ρ.left ⁻¹ᵁ (Ω ⊓ V)) from (ι.app (Ω ⊓ V)).hom s))
        (ConcreteCategory.congr_hom
          (ρ.left.naturality (homOfLE (inf_le_right : Ω ⊓ V ≤ V)).op) r))

/-- The generators of the direct image of the part over an open. -/
def pushforwardGenerators :
    (Scheme.Modules.pushforward p.left).obj ((extendFromOpen Ω Y.left.ringCatSheaf).obj P₀) ⟶
    (forgetAction X).obj (C.extendConnection (ρ.left ⁻¹ᵁ Ω)).pushforwardConnection.toDModule :=
  (Scheme.Modules.pushforward p.left).map (openGenerators ρ ι Ω) ≫
    (Scheme.Modules.pushforwardComp ρ.left p.left).hom.app _ ≫
      (C.extendConnection (ρ.left ⁻¹ᵁ Ω)).pushforwardConnection.forgetIso.inv

/-- **The direct image of the part over an open is induced.**  If near every point of the base the
monomials in the covariant derivatives on `ι(P₀)` present `P` over the meets of `Ω` with the
preimages of affine opens, then the direct image of the part of `P` over `Ω` with its connection is
the D-module induced from that of `P₀`. -/
theorem isIso_induceAction_adjunct_pushforward
    [((Scheme.Modules.pushforward p.left).obj
      ((extendFromOpen Ω Y.left.ringCatSheaf).obj P₀)).IsQuasicoherent]
    (h : ∀ (x : X.left) (W : X.left.Opens), x ∈ W → ∃ U : X.left.Opens,
      (IsAffineOpen U ∧ ∃ (n : ℕ)
        (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
        (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
        (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1),
        IsMonomialPresentation p ρ ι (inf_le_right : Ω ⊓ p.left ⁻¹ᵁ U ≤ p.left ⁻¹ᵁ U) Φ hΦ F hv C) ∧
      x ∈ U ∧ U ≤ W) :
    IsIso (((induceActionAdjunction X).homEquiv _ _).symm (C.pushforwardGenerators p ρ ι Ω)) := by
  refine isIso_induceAction_adjunct_of_monomials _ fun x W hx => ?_
  obtain ⟨U, ⟨hU, n, Φ, hΦ, F, hv, hι⟩, hxU, hUW⟩ := h x W hx
  refine ⟨U, ⟨hU, n, Φ, hΦ, ?_⟩, hxU, hUW⟩
  let D := Ω ⊓ p.left ⁻¹ᵁ U
  let c := (C.extendConnection (ρ.left ⁻¹ᵁ Ω)).pushforwardConnection
  have hD : ρ.left ⁻¹ᵁ D ≤ (ρ ≫ p).left ⁻¹ᵁ U := preimage_le_comp_preimage p ρ inf_le_right
  exact @DifferentialFrame.bijective_opMonomial_smul _ _ _ _ n Φ Γ(P, ρ.left ⁻¹ᵁ D) _
    (pulledModule (ρ ≫ p) P hD) (c.actModule U) _
    (C.act_frame_smul Φ hΦ hv hD) (C.act_frame_comm Φ hv hD)
    (fun j s => (congrArg (c.act · s) (hv j)).trans
      (c.act_vectorField (restrictVectorField le_top (F j)).2 s))
    Γ(P₀, D) _ (pulledModule p P₀ inf_le_right) (pushLinear p ρ ι inf_le_right) hι

end ClassicalLanglands.ConnectionAlong

end
