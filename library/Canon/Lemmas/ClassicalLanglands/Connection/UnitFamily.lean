import Canon.Lemmas.ClassicalLanglands.Connection.TensorFamily
import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection

/-!
# The unit and the inverse of a family of line bundles with connection

A pairing of invertible modules divides: a linear family on the first factor with values in the
target is the product with exactly one section of the second. So a connection on the first factor
and one on the target give one on the second, and the dual of a family is a family inverse to it for
the tensor product, whose neutral element is the structure sheaf with `d`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_apply_eq`: division.
* `ClassicalLanglands.exists_connectionAlong_of_pairing_right`: the connection on the second factor.
* `ClassicalLanglands.ConnectionLineBundle.exists_unit`, `exists_inverse`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M₁ M₂ M : X.Modules}
  {β : ∀ W : X.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W)}

/-- A linear family on the first factor is the product with exactly one section of the second,
if near each point the product with a generator of the first factor is bijective. -/
theorem existsUnique_apply_eq
    (hres : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      M.res h (β W s t) = β W' (M₁.res h s) (M₂.res h t))
    (hsmul : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      β W (r • s) t = r • β W s t)
    (hloc : ∀ x : X, ∃ (W : X.Opens) (e : Γ(M₁, W)), x ∈ W ∧ IsGenerator M₁ e ∧
      ∀ (W' : X.Opens) (h : W' ≤ W), Function.Bijective (β W' (M₁.res h e)))
    {V : X.Opens} (F : ∀ W : X.Opens, W ≤ V → Γ(M₁, W) →+ Γ(M, W))
    (hFres : ∀ {W W' : X.Opens} (hW : W ≤ V) (h : W' ≤ W) (s : Γ(M₁, W)),
      M.res h (F W hW s) = F W' (h.trans hW) (M₁.res h s))
    (hFsmul : ∀ (W : X.Opens) (hW : W ≤ V) (r : Γ(X, W)) (s : Γ(M₁, W)),
      F W hW (r • s) = r • F W hW s) :
    ∃! ψ : Γ(M₂, V), ∀ (W : X.Opens) (hW : W ≤ V) (s : Γ(M₁, W)),
      β W s (M₂.res hW ψ) = F W hW s := by
  choose U e hxU he hbij using hloc
  -- a value right on one generator is right on every section over its open
  have key : ∀ (x : X) (W : X.Opens) (hW : W ≤ V) (hx : W ≤ U x) (t : Γ(M₂, W)),
      β W (M₁.res hx (e x)) t = F W hW (M₁.res hx (e x)) → ∀ s, β W s t = F W hW s := by
    intro x W hW hx t h s
    obtain ⟨r, rfl⟩ := (he x W hx).2 s
    dsimp only
    rw [hsmul, hFsmul, h]
  have hcov : V ≤ ⨆ x : X, V ⊓ U x := fun x hx => Opens.mem_iSup.2 ⟨x, hx, hxU x⟩
  choose ψ hψ using fun x : X => (hbij x (V ⊓ U x) inf_le_right).2
    (F (V ⊓ U x) inf_le_left (M₁.res inf_le_right (e x)))
  have hψs : ∀ (x : X) (W : X.Opens) (hW : W ≤ V ⊓ U x) (s : Γ(M₁, W)),
      β W s (M₂.res hW (ψ x)) = F W (hW.trans inf_le_left) s := fun x W hW =>
    key x W _ (hW.trans inf_le_right) _ (by
      have h := congrArg (M.res hW) (hψ x)
      rw [hres, hFres] at h
      simpa only [res_res] using h)
  obtain ⟨σ, hσ, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M₂.presheaf, M₂.isSheaf⟩
    (fun x => V ⊓ U x) V (fun _ => homOfLE inf_le_left) hcov ψ fun x y => by
      refine (hbij x _ (inf_le_left.trans inf_le_right)).1 ?_
      exact (hψs x _ inf_le_left _).trans (hψs y _ inf_le_right _).symm
  refine ⟨σ, fun W hW s => ?_, fun σ' hσ' => ?_⟩
  · refine eq_of_forall_res_eq (fun x : X => W ⊓ (V ⊓ U x)) (fun _ => inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ⟨x, hx, hW hx, hxU x⟩) fun x => ?_
    rw [hres, hFres, res_res, ← res_res inf_le_left (inf_le_right : W ⊓ (V ⊓ U x) ≤ V ⊓ U x),
      show M₂.res inf_le_left σ = ψ x from hσ x, hψs]
  · refine eq_of_forall_res_eq (fun x : X => V ⊓ U x) (fun _ => inf_le_left) hcov fun x => ?_
    refine (hbij x _ inf_le_right).1 ?_
    rw [show M₂.res inf_le_left σ = ψ x from hσ x]
    exact (hσ' _ inf_le_left _).trans (hψ x).symm

/-- Products with a generator are bijective near each point. -/
theorem IsGeneratorPairing.exists_bijective (hβ : IsGeneratorPairing β) (hM₁ : M₁.IsInvertible)
    (hM₂ : M₂.IsInvertible) (x : X) :
    ∃ (W : X.Opens) (e : Γ(M₁, W)), x ∈ W ∧ IsGenerator M₁ e ∧
      ∀ (W' : X.Opens) (h : W' ≤ W), Function.Bijective (β W' (M₁.res h e)) := by
  obtain ⟨W, -, e₁, e₂, hx, he₁, he₂⟩ :=
    IsGeneratorPairing.exists_generators hM₁ hM₂ (W := ⊤) (x := x) trivial
  refine ⟨W, e₁, hx, he₁, fun W' h => (Function.Bijective.of_comp_iff _ (he₂ W' h)).1 ?_⟩
  convert hβ.isGenerator he₁ he₂ W' h using 1
  funext r
  rw [Function.comp_apply, hβ.smul_right, hβ.res]

/-- An invertible module pairs with its dual into the structure sheaf. -/
theorem exists_dualPairing (hM : M.IsInvertible) :
    ∃ β : ∀ W : X.Opens, Γ(M, W) →+ Γ(Scheme.Modules.dual M, W) →+ Γ(structureModule X, W),
      IsGeneratorPairing β := by
  have := isIso_dualEval (M := M) hM.exists_frame
  let q : ∀ W : X.Opens, Γ(Scheme.Modules.tensorObj M (Scheme.Modules.dual M), W) →+
      Γ(structureModule X, W) := fun W => ((dualEval M).app W).hom
  have hq : ∀ {W W' : X.Opens} (h : W' ≤ W) x,
      (structureModule X).res h (q W x) = q W' (Modules.res _ h x) := fun h x =>
    (ConcreteCategory.congr_hom ((dualEval M).mapPresheaf.naturality (homOfLE h).op) x).symm
  have hqs : ∀ (W : X.Opens) (r : Γ(X, W)) x, q W (r • x) = r • q W x := fun W r x =>
    Hom.app_smul (dualEval M) r x
  refine ⟨fun W => AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun φ => q W (tmul s φ))
    fun φ φ' => by rw [tmul_add_right, map_add]) fun s s' => AddMonoidHom.ext fun φ => by
      change q W (tmul (s + s') φ) = q W (tmul s φ) + q W (tmul s' φ)
      rw [add_tmul_left, map_add], ⟨fun h s φ => ?_, fun W r s φ => ?_, fun W r s φ => ?_,
        fun {W s φ} hs hφ V hV => ?_⟩⟩
  · exact (hq h _).trans (congrArg (q _) (res_tmul h s φ))
  · exact (congrArg (q W) (smul_tmul_left r s φ)).trans (hqs W r _)
  · exact (congrArg (q W) (tmul_smul_right r s φ)).trans (hqs W r _)
  · have : IsIso ((dualEval M).app V) := Hom.isIso_iff_isIso_app.1 inferInstance V
    convert (ConcreteCategory.bijective_of_isIso ((dualEval M).app V)).comp
      ((isGeneratorPairing_tmul M (Scheme.Modules.dual M)).isGenerator hs hφ V hV) using 1
    funext r
    exact ((hqs V r _).trans (congrArg (r • ·) (hq hV (tmul s φ)).symm)).symm

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))}

variable {M₁ M₂ M : (A ⊗ T).left.Modules}
  {β : ∀ W : (A ⊗ T).left.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W)} (hβ : IsGeneratorPairing β)
  (hM₁ : M₁.IsInvertible) (hM₂ : M₂.IsInvertible)
  (C₁ : ConnectionAlong (fst A T) (snd A T) M₁) (C : ConnectionAlong (fst A T) (snd A T) M)

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
include hβ hM₁ hM₂ in
/-- Connections on the first factor and on the target of a pairing derive each section of the
second factor along each vector field in exactly one way. -/
theorem existsUnique_derivative_of_pairing {U : A.left.Opens} {V : (A ⊗ T).left.Opens}
    (h : V ≤ (fst A T).left ⁻¹ᵁ U) (P : vectorFields A U) (t : Γ(M₂, V)) :
    ∃! ψ : Γ(M₂, V), ∀ (W : (A ⊗ T).left.Opens) (i : W ≤ V) (s : Γ(M₁, W)),
      β W s (M₂.res i ψ) = C.act (i.trans h) P (β W s (M₂.res i t)) -
        β W (C₁.act (i.trans h) P s) (M₂.res i t) := by
  obtain ⟨d, -, hd⟩ := exists_connectionAlong_unit A T
  refine existsUnique_apply_eq (β := β) (fun h s t => hβ.res h s t) hβ.smul_left
    (hβ.exists_bijective hM₁ hM₂)
    (fun W i => (C.act (i.trans h) P).comp ((β W).flip (M₂.res i t)) -
      ((β W).flip (M₂.res i t)).comp (C₁.act (i.trans h) P))
    (fun {W W'} i j s => ?_) fun W i r s => ?_
  · change M.presheaf.map (homOfLE j).op (C.act _ P (β W s _) - β W (C₁.act _ P s) _) =
      C.act _ P (β W' _ _) - β W' (C₁.act _ P _) _
    rw [map_sub]
    refine congrArg₂ (· - ·) ((C.act_map (i.trans h) j P _).trans (congrArg _ ?_))
      ((hβ.res j _ _).trans ?_)
    · exact (hβ.res j _ _).trans (congrArg (β W' _) (res_res i j t))
    · exact congrArg₂ (fun x y => β W' x y) (C₁.act_map (i.trans h) j P s) (res_res i j t)
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
      hβ.smul_left, hd C _ _ (i.trans h), hd C₁ _ _ (i.trans h), map_add, smul_sub]
    abel

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
include hβ hM₁ hM₂ in
/-- A connection on the first factor of a pairing and one on the target give one on the second,
by the Leibniz rule. -/
theorem exists_connectionAlong_of_pairing_right :
    ∃ C₂ : ConnectionAlong (fst A T) (snd A T) M₂,
      ∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
        (P : vectorFields A U) (s : Γ(M₁, V)) (t : Γ(M₂, V)),
        C.act h P (β V s t) = β V (C₁.act h P s) t + β V s (C₂.act h P t) := by
  have hdiv := fun {V} => existsUnique_apply_eq (β := β) (V := V) (fun h s t => hβ.res h s t)
    hβ.smul_left (hβ.exists_bijective hM₁ hM₂)
  choose ψ hψ using fun U V h P t =>
    (existsUnique_derivative_of_pairing hβ hM₁ hM₂ C₁ C (U := U) (V := V) h P t).exists
  have hcongr : ∀ {V : (A ⊗ T).left.Opens} (x y : Γ(M₂, V)),
      (∀ (W : (A ⊗ T).left.Opens) (i : W ≤ V) (s : Γ(M₁, W)),
        β W s (M₂.res i x) = β W s (M₂.res i y)) → x = y := fun {V} x y h =>
    (hdiv (fun W i => (β W).flip (M₂.res i y))
      (fun {W W'} i j s => (hβ.res j s _).trans (congrArg (β W' _) (res_res i j y)))
      (fun W i r s => hβ.smul_left W r s _)).unique h fun _ _ _ => rfl
  have hpull : ∀ {Y : Over (Spec (CommRingCat.of k))} (p : A ⊗ T ⟶ Y) {U : Y.left.Opens}
      {V W : (A ⊗ T).left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (i : W ≤ V) (a : Γ(Y.left, U))
      (x : Γ(M₂, V)), M₂.res i (pullSection p h a • x) =
        pullSection p (i.trans h) a • M₂.res i x := fun p _ _ _ h i a x =>
    (res_smul i _ x).trans (congrArg (· • M₂.res i x)
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) a))
  refine ⟨{
    isPullback := C.isPullback
    act := fun {U V} h => AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (ψ U V h P) fun t t' =>
        hcongr _ _ fun W i s => by
          rw [hψ, res_add, res_add, map_add, map_add, map_add, map_add, hψ, hψ]
          abel)
      fun P Q => AddMonoidHom.ext fun t => hcongr _ _ fun W i s => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        simp only [hψ, map_add, AddMonoidHom.add_apply]
        abel
    act_map := fun {U V V'} h i P t => hcongr _ _ fun W j s => by
      change β W s (M₂.res j (M₂.res i (ψ U V h P t))) =
        β W s (M₂.res j (ψ U V' _ P (M₂.res i t)))
      rw [res_res, hψ, hψ, res_res]
    act_restrict := fun {U U' V} hU h P t => hcongr _ _ fun W i s => by
      simp only [AddMonoidHom.mk'_apply]
      rw [hψ, hψ, C.act_restrict, C₁.act_restrict]
    act_smul := fun {U V} h a P t => hcongr _ _ fun W i s => by
      simp only [AddMonoidHom.mk'_apply]
      simp only [hψ, hpull, hβ.smul_right, C.act_smul, C₁.act_smul, hβ.smul_left, smul_sub]
    act_leibniz := fun {U V} h a P t => hcongr _ _ fun W i s => by
      simp only [AddMonoidHom.mk'_apply]
      simp only [hψ, hpull, map_add, hβ.smul_right, C.act_leibniz, smul_sub]
      abel
    act_const := fun {U V R} h hR r P t => hcongr _ _ fun W i s => by
      simp only [AddMonoidHom.mk'_apply]
      simp only [hψ, hpull, hβ.smul_right, C.act_const _ (i.trans hR), smul_sub]
    act_lie := fun {U V} h P Q t => hcongr _ _ fun W i s => by
      simp only [AddMonoidHom.mk'_apply]
      rw [show ∀ x y, M₂.res i (x - y) = M₂.res i x - M₂.res i y from
        map_sub (M₂.presheaf.map (homOfLE i).op).hom]
      simp only [map_sub, hψ, C.act_lie, C₁.act_lie, AddMonoidHom.sub_apply]
      abel }, fun U V h P s t => ?_⟩
  change C.act h P (β V s t) = β V (C₁.act h P s) t + β V s (ψ U V h P t)
  have e := hψ U V h P t V le_rfl s
  rw [res_self, res_self] at e
  rw [e]
  abel

variable [GrpObj A]

namespace ConnectionLineBundle

/-- The structure sheaf with `d` is neutral for the tensor product. -/
theorem exists_unit : ∃ O : ConnectionLineBundle A T,
    O.obj = structureModule (A ⊗ T).left ∧ ∀ L : ConnectionLineBundle A T, IsTensor O L L := by
  obtain ⟨C, -, hC⟩ := exists_connectionAlong_unit A T
  let ρ : structureModule (A ⊗ T).left ⟶ (Scheme.Modules.pushforward (zeroSection A T).left).obj
      (SheafOfModules.unit T.left.ringCatSheaf) :=
    Scheme.Modules.unitToPushforward (zeroSection A T).left
  have hO : (structureModule (A ⊗ T).left).IsInvertible := isInvertible_of_isGenerator fun _ =>
    ⟨⊤, trivial, (1 : Γ((A ⊗ T).left, ⊤)), isGenerator_unit_iff.2 isUnit_one⟩
  have hiso := isIso_adjoint_of_isGenerator (zeroSection A T).left ρ hO fun z =>
    ⟨⊤, (1 : Γ((A ⊗ T).left, ⊤)), trivial, isGenerator_unit_iff.2 isUnit_one,
      isGenerator_unit_iff.2 (by
        change IsUnit ((zeroSection A T).left.app ⊤ 1)
        rw [map_one]
        exact isUnit_one)⟩
  refine ⟨⟨structureModule (A ⊗ T).left, hO, C, ρ, hiso⟩, rfl, fun L => ?_⟩
  refine isTensor_of_pairing (L₁ := ⟨structureModule (A ⊗ T).left, hO, C, ρ, hiso⟩)
    (β := fun V => (smulAddHom Γ((A ⊗ T).left, V) Γ(L.obj, V) :
      Γ(structureModule (A ⊗ T).left, V) →+ Γ(L.obj, V) →+ Γ(L.obj, V)))
    ⟨fun h r s => res_smul h _ s, fun V a r s => mul_smul a _ s, fun V a r s => smul_comm _ a s,
      fun {V r s} hr hs W hW => ?_⟩
    (fun U V h P r s => hC L.connection U V h P r s) fun V r s => L.atZero_smul _ s
  convert (hs W hW).comp (IsUnit.isUnit_iff_mulRight_bijective.1
    ((isGenerator_unit_iff.1 hr).map ((A ⊗ T).left.presheaf.map (homOfLE hW).op).hom)) using 1
  funext a
  exact (congrArg (a • ·) (res_smul hW _ s)).trans (smul_smul a _ _)

/-- Every family has an inverse for the tensor product. -/
theorem exists_inverse (L : ConnectionLineBundle A T) :
    ∃ L' O : ConnectionLineBundle A T, IsTensor L L' O ∧
      ∀ M : ConnectionLineBundle A T, IsTensor O M M := by
  obtain ⟨O, hO, hneutral⟩ := exists_unit (A := A) (T := T)
  obtain ⟨β, hβ⟩ : ∃ β : ∀ W, Γ(L.obj, W) →+ Γ(Scheme.Modules.dual L.obj, W) →+ Γ(O.obj, W),
      IsGeneratorPairing β := hO ▸ exists_dualPairing L.isInvertible
  obtain ⟨C, hC⟩ := exists_connectionAlong_of_pairing_right hβ L.isInvertible L.isInvertible.dual
    L.connection O.connection
  -- the rigidification is determined by that of the product
  let z := (zeroSection A T).left
  let N := (Scheme.Modules.pushforward z).obj (SheafOfModules.unit T.left.ringCatSheaf)
  let γ : ∀ V : (A ⊗ T).left.Opens, Γ(L.obj, V) →+ Γ(N, V) →+ Γ(N, V) := fun V =>
    (AddMonoidHom.mul : Γ(T.left, z ⁻¹ᵁ V) →+ _).comp (L.atZero V)
  have hγ : ∀ V s (v : Γ(T.left, z ⁻¹ᵁ V)),
      (show Γ(T.left, z ⁻¹ᵁ V) from γ V s v) = L.atZero V s * v := fun _ _ _ => rfl
  have hγres : ∀ {W W' : (A ⊗ T).left.Opens} (h : W' ≤ W) s t,
      N.res h (γ W s t) = γ W' (L.obj.res h s) (N.res h t) := fun {W W'} h s t => by
    refine (map_mul (T.left.presheaf.map (homOfLE (z.preimage_mono h)).op).hom _ _).trans ?_
    exact congrArg (· * _) (L.atZero_res h s)
  have hγsmul : ∀ (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) s t,
      γ W (r • s) t = r • γ W s t := fun W r s (t : Γ(T.left, z ⁻¹ᵁ W)) =>
    (congrArg (· * t) (L.atZero_smul r s)).trans (_root_.mul_assoc _ _ _)
  have hdiv := fun {V} => existsUnique_apply_eq (β := γ) (V := V) hγres hγsmul fun x => by
    obtain ⟨W, hx, e, he⟩ := L.isInvertible.exists_isGenerator x
    refine ⟨W, e, hx, he, fun W' h => ?_⟩
    have := IsUnit.isUnit_iff_mulLeft_bijective.1 (L.isUnit_atZero (he.res h))
    exact this
  have hex : ∀ V (φ : Γ(Scheme.Modules.dual L.obj, V)), ∃! v : Γ(N, V),
      ∀ (W : (A ⊗ T).left.Opens) (i : W ≤ V) (s : Γ(L.obj, W)),
        γ W s (N.res i v) = O.atZero W (β W s ((Scheme.Modules.dual L.obj).res i φ)) := fun V φ =>
    hdiv (fun W i => (O.atZero W).comp ((β W).flip ((Scheme.Modules.dual L.obj).res i φ)))
      (fun {W W'} i j s => (O.atZero_res j _).trans (congrArg (O.atZero W')
        ((hβ.res j s _).trans (congrArg (β W' _) (res_res i j φ)))))
      fun W i r s => (congrArg (O.atZero W) (hβ.smul_left W r s _)).trans (O.atZero_smul r _)
  choose v hv using fun V φ => (hex V φ).exists
  have huniq : ∀ V φ {a b}, _ → _ → a = b := fun V φ {_ _} => (hex V φ).unique
  let ρ : Scheme.Modules.dual L.obj ⟶ N :=
    ⟨{ app := fun V => ModuleCat.ofHom (X := (Scheme.Modules.dual L.obj).val.obj V)
        (Y := N.val.obj V)
        { toFun := fun φ : Γ(Scheme.Modules.dual L.obj, V.unop) => v V.unop φ
          map_add' := fun φ φ' => huniq _ _ (hv _ _) fun W i s => by
            rw [res_add, res_add, map_add, map_add, map_add, hv, hv]
          map_smul' := fun (r : Γ((A ⊗ T).left, V.unop)) φ => huniq _ _ (hv _ _) fun W i s => by
            change γ W s (N.res i (r • v V.unop φ)) = _
            rw [res_smul, res_smul, hβ.smul_right, O.atZero_smul, ← hv]
            exact @mul_left_comm Γ(T.left, z ⁻¹ᵁ W) _ _ _ _ }
       naturality := fun {V V'} i => ModuleCat.hom_ext <| LinearMap.ext
        fun (φ : Γ(Scheme.Modules.dual L.obj, V.unop)) => huniq _ _ (hv _ _) fun W j s => by
          change γ W s (N.res j (N.res i.unop.le (v V.unop φ))) =
            O.atZero W (β W s ((Scheme.Modules.dual L.obj).res j ((Scheme.Modules.dual L.obj).res i.unop.le φ)))
          rw [res_res, res_res, hv] }⟩
  have hρ : ∀ V s (φ : Γ(Scheme.Modules.dual L.obj, V)),
      O.atZero V (β V s φ) = L.atZero V s * (show Γ(T.left, z ⁻¹ᵁ V) from pushApp z ρ V φ) :=
    fun V s φ => by
      have e := hv V φ V le_rfl s
      rw [res_self, res_self] at e
      exact e.symm
  have hiso := isIso_adjoint_of_isGenerator z ρ L.isInvertible.dual fun x => by
    obtain ⟨W, -, e₁, e₂, hx, he₁, he₂⟩ := IsGeneratorPairing.exists_generators L.isInvertible
      L.isInvertible.dual (W := ⊤) (x := z x) trivial
    refine ⟨W, e₂, hx, he₂, isGenerator_unit_iff.2 (isUnit_of_mul_isUnit_right
      (x := L.atZero W e₁) ?_)⟩
    rw [← hρ]
    exact O.isUnit_atZero (hβ.isGenerator he₁ he₂)
  exact ⟨⟨Scheme.Modules.dual L.obj, L.isInvertible.dual, C, ρ, hiso⟩, O,
    isTensor_of_pairing (L₂ := ⟨Scheme.Modules.dual L.obj, L.isInvertible.dual, C, ρ, hiso⟩)
      hβ hC hρ, hneutral⟩

end ConnectionLineBundle

end ClassicalLanglands

end
