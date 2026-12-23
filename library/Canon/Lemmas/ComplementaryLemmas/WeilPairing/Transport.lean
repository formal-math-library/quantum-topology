import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Descent.Linearisation
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong

/-!
# Maps of a line bundle over a symmetry commute with their powers

Let `M` be a line bundle on a scheme `X` and `s : X ⟶ X` a morphism that fixes the global functions.
An isomorphism `φ : s^*M ≅ M` carries a section `m` to the section `φ(s^*m)`. Its `n`-th power lies
over `s^n`, where it is unique up to a global function, so every map `ρ : (s^n)^*M ⟶ M` commutes
with `φ`.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.transport`: the section `φ(s^*m)`.
* `ComplementaryLemmas.WeilPairing.transport_comm`: maps over a power of `s` commute with those over `s`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M : X.Modules} {s t : X ⟶ X}

/-- The section `φ(s^*m)` of a section `m`, for a map `φ : s^*M ⟶ M`. -/
def transport (φ : (pullback s).obj M ⟶ M) {U V : X.Opens} (h : V ≤ s ⁻¹ᵁ U) :
    Γ(M, U) →+ Γ(M, V) :=
  (φ.app V).hom.comp (pullbackSectionHom s M h)

theorem transport_smul (φ : (pullback s).obj M ⟶ M) {U V : X.Opens} (h : V ≤ s ⁻¹ᵁ U)
    (r : Γ(X, U)) (m : Γ(M, U)) :
    transport φ h (r • m) = s.appLE U V h r • transport φ h m :=
  (congrArg (φ.app V) (pullbackSection_smul M h r m)).trans (Hom.app_smul _ _ _)

theorem res_transport (φ : (pullback s).obj M ⟶ M) {U V V' : X.Opens} (h : V ≤ s ⁻¹ᵁ U)
    (hV : V' ≤ V) (m : Γ(M, U)) : M.res hV (transport φ h m) = transport φ (hV.trans h) m := by
  refine Eq.trans ?_ (congrArg (φ.app V') (res_pullbackSection M h hV m))
  exact (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op)
    (pullbackSectionHom s M h m)).symm

theorem transport_res (φ : (pullback s).obj M ⟶ M) {U U' V : X.Opens} (h : V ≤ s ⁻¹ᵁ U')
    (hU : U' ≤ U) (m : Γ(M, U)) :
    transport φ h (M.res hU m) = transport φ (h.trans (s.preimage_mono hU)) m :=
  congrArg (φ.app V) (pullbackSection_res M h hU m)

/-- The intermediate open does not matter. -/
theorem transport_transport_congr (φ : (pullback s).obj M ⟶ M) (ψ : (pullback t).obj M ⟶ M)
    {U V W W' : X.Opens} (h₁ : W ≤ t ⁻¹ᵁ U) (h₂ : V ≤ s ⁻¹ᵁ W) (h₁' : W' ≤ t ⁻¹ᵁ U)
    (h₂' : V ≤ s ⁻¹ᵁ W') (m : Γ(M, U)) :
    transport φ h₂ (transport ψ h₁ m) = transport φ h₂' (transport ψ h₁' m) := by
  rw [← res_transport ψ le_rfl h₁, ← res_transport ψ le_rfl h₁', transport_res, transport_res]

/-- The composite of a map over `s` and a map over `t`. -/
def compMap (φ : (pullback s).obj M ⟶ M) (ψ : (pullback t).obj M ⟶ M) :
    (pullback (s ≫ t)).obj M ⟶ M :=
  (pullbackComp s t).inv.app M ≫ (pullback s).map ψ ≫ φ

theorem transport_compMap (φ : (pullback s).obj M ⟶ M) (ψ : (pullback t).obj M ⟶ M)
    {U V W : X.Opens} (h₁ : W ≤ t ⁻¹ᵁ U) (h₂ : V ≤ s ⁻¹ᵁ W) (h : V ≤ (s ≫ t) ⁻¹ᵁ U)
    (m : Γ(M, U)) : transport (compMap φ ψ) h m = transport φ h₂ (transport ψ h₁ m) := by
  have e : ((pullbackComp s t).inv.app M).app V (pullbackSectionHom (s ≫ t) M h m) =
      pullbackSectionHom s ((pullback t).obj M) h₂ (pullbackSectionHom t M h₁ m) := by
    refine (congrArg (((pullbackComp s t).inv.app M).app V)
      (pullbackComp_hom_pullbackSection s t M h₁ h₂ m).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f V)
      ((pullbackComp s t).app M).hom_inv_id) _
  refine (congrArg (fun y => φ.app V (((pullback s).map ψ).app V y)) e).trans ?_
  exact congrArg (φ.app V) (pullbackSection_naturality ψ h₂ _)

/-- Two maps over the same morphism, the first an isomorphism, differ by a global function. -/
theorem exists_transport_eq_smul (hM : M.IsInvertible) (φ : (pullback s).obj M ≅ M)
    (ψ : (pullback s).obj M ⟶ M) : ∃ f : Γ(X, ⊤), ∀ {U V : X.Opens} (h : V ≤ s ⁻¹ᵁ U) (m : Γ(M, U)),
      transport ψ h m =
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op f • transport φ.hom h m := by
  obtain ⟨f, hf⟩ := exists_eq_smul_of_linear (a := fun W => ((φ.inv ≫ ψ).app W).hom) hM
    (fun h m => (ConcreteCategory.congr_hom
      ((φ.inv ≫ ψ).mapPresheaf.naturality (homOfLE h).op) m).symm)
    fun W r m => Hom.app_smul (φ.inv ≫ ψ) r m
  refine ⟨f, fun {U V} h m => (hf V (transport φ.hom h m)).symm.trans ?_ |>.symm⟩
  exact congrArg (ψ.app V) (ConcreteCategory.congr_hom (congrArg (fun g => Hom.app g V)
    φ.hom_inv_id) (pullbackSectionHom s M h m))

variable (s) in
/-- The power `s^(n+1)`. -/
def iter : ℕ → (X ⟶ X)
  | 0 => s
  | n + 1 => s ≫ iter n

theorem iter_comp (n : ℕ) : iter s n ≫ s = s ≫ iter s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, Category.assoc, ih]

/-- The powers of an isomorphism over `s`. -/
def iterIso (φ : (pullback s).obj M ≅ M) : ∀ n : ℕ, (pullback (iter s n)).obj M ≅ M
  | 0 => φ
  | n + 1 => ((pullbackComp s (iter s n)).app M).symm ≪≫ (pullback s).mapIso (iterIso φ n) ≪≫ φ

/-- An isomorphism over `s` commutes with its powers. -/
theorem transport_iterIso_comm (φ : (pullback s).obj M ≅ M) (n : ℕ) {U V W W' : X.Opens}
    (h₁ : W ≤ s ⁻¹ᵁ U) (h₂ : V ≤ iter s n ⁻¹ᵁ W) (h₃ : W' ≤ iter s n ⁻¹ᵁ U) (h₄ : V ≤ s ⁻¹ᵁ W')
    (m : Γ(M, U)) :
    transport (iterIso φ n).hom h₂ (transport φ.hom h₁ m) =
      transport φ.hom h₄ (transport (iterIso φ n).hom h₃ m) := by
  induction n generalizing U V W W' with
  | zero => exact transport_transport_congr φ.hom φ.hom h₁ h₂ h₃ h₄ m
  | succ n ih =>
    have hle : iter s n ⁻¹ᵁ W ≤ s ⁻¹ᵁ (iter s n ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, ← iter_comp, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono _ h₁
    refine (transport_compMap φ.hom (iterIso φ n).hom (le_refl (iter s n ⁻¹ᵁ W)) h₂ h₂ _).trans ?_
    rw [ih h₁ le_rfl le_rfl hle]
    refine (transport_transport_congr φ.hom φ.hom hle h₂ h₃ h₄ _).trans ?_
    exact congrArg (transport φ.hom h₄)
      (transport_compMap φ.hom (iterIso φ n).hom (le_refl (iter s n ⁻¹ᵁ U)) h₃ h₃ m).symm

/-- **Maps over a power of `s` commute with isomorphisms over `s`**, if `s` fixes the global
functions. -/
theorem transport_comm (hM : M.IsInvertible) (hs : ∀ f : Γ(X, ⊤), s.appTop f = f)
    (φ : (pullback s).obj M ≅ M) {n : ℕ} (ht : iter s n = t) (ρ : (pullback t).obj M ⟶ M)
    {U V W W' : X.Opens} (h₁ : W ≤ s ⁻¹ᵁ U) (h₂ : V ≤ t ⁻¹ᵁ W) (h₃ : W' ≤ t ⁻¹ᵁ U)
    (h₄ : V ≤ s ⁻¹ᵁ W') (m : Γ(M, U)) :
    transport ρ h₂ (transport φ.hom h₁ m) = transport φ.hom h₄ (transport ρ h₃ m) := by
  subst ht
  obtain ⟨f, hf⟩ := exists_transport_eq_smul hM (iterIso φ n) ρ
  have hsf : s.appLE W' V h₄ (X.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op f) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op f := by
    conv_rhs => rw [← hs f]
    change (X.presheaf.map _ ≫ s.appLE _ _ _) f = (s.appTop ≫ X.presheaf.map _) f
    rw [Scheme.Hom.map_appLE]
    rfl
  rw [hf, hf, transport_iterIso_comm φ n h₁ h₂ h₃ h₄, transport_smul, hsf]

end ComplementaryLemmas.WeilPairing
