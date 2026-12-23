import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection

/-!
# A connection identifies pullbacks of a sheaf along infinitely close morphisms

Let `f g : T ⟶ X` agree on points, `nabla i` additive operators on the sections of a module `M`
compatible with restriction and `t i` functions on `T` with `t i t j = 0`. If
`x ↦ g^* x + ∑ t i g^* (nabla i x)` is semilinear over pullback of functions along `f`, the
pullbacks of `M` along `f` and along `g` are isomorphic. Semilinearity is checked on generators of
the functions on affine opens covering `X`, so the derivations of `X` need not be given. For the
invariant frame of an abelian variety this says that translations by infinitely close points fix a
bundle with a connection, which needs neither integrability nor a finiteness condition.

## Main results

* `AlgebraicGeometry.Scheme.Modules.displacedPullback_smul`: one function with a Leibniz rule.
* `AlgebraicGeometry.Scheme.Modules.displacedPullback_smul_of_generators`: reduction to generators.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_of_connection`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X T : Scheme.{u}} (f g : T ⟶ X) {ι : Type} [Fintype ι] (M : X.Modules)
  (nabla : ι → ∀ U : X.Opens, Γ(M, U) →+ Γ(M, U))
  (t : ι → Γ(T, ⊤))

/-- A function on `T` restricted to an open. -/
abbrev coefficient (i : ι) (W : T.Opens) : Γ(T, W) :=
  T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (t i)

/-- The displaced pullback of a section: `g^* x + ∑ t i g^* (nabla i x)`. -/
def displacedPullback (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U) (U : X.Opens) :
    Γ(M, U) →+ Γ((pullback g).obj M, f ⁻¹ᵁ U) :=
  AddMonoidHom.mk' (fun x => pullbackSectionHom g M (hfg U) x +
    ∑ i, coefficient t i (f ⁻¹ᵁ U) • pullbackSectionHom g M (hfg U) (nabla i U x)) fun x y => by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    abel

variable {f g M nabla t}

/-- The displaced pullback commutes with restriction. -/
theorem displacedPullback_res (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    (hres : ∀ i {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)),
      M.res h (nabla i U x) = nabla i V (M.res h x))
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    displacedPullback f g M nabla t hfg V (M.res h x) =
      ((pullback g).obj M).res (f.preimage_mono h) (displacedPullback f g M nabla t hfg U x) := by
  have hp : ∀ y : Γ(M, U), pullbackSectionHom g M (hfg V) (M.res h y) =
      ((pullback g).obj M).res (f.preimage_mono h) (pullbackSectionHom g M (hfg U) y) := fun y => by
    rw [pullbackSection_res, res_pullbackSection]
  change pullbackSectionHom g M (hfg V) (M.res h x) + _ = ((pullback g).obj M).res _ (_ + _)
  simp only [res, map_add, map_sum]
  refine congrArg₂ _ (hp x) (Finset.sum_congr rfl fun i _ => ?_)
  change _ = ((pullback g).obj M).res _ (_ • _)
  rw [res_smul, ← hp, hres, coefficient, coefficient, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The Leibniz rule for a function makes the displaced pullback commute with multiplication by
that function. -/
theorem displacedPullback_smul (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    (ht : ∀ i j, t i * t j = 0) {U : X.Opens} {r : Γ(X, U)} (d : ι → Γ(X, U))
    (hnabla : ∀ i (x : Γ(M, U)), nabla i U (r • x) = d i • x + r • nabla i U x)
    (hd : f.app U r = g.appLE U (f ⁻¹ᵁ U) (hfg U) r +
      ∑ i, coefficient t i (f ⁻¹ᵁ U) * g.appLE U (f ⁻¹ᵁ U) (hfg U) (d i))
    (x : Γ(M, U)) :
    displacedPullback f g M nabla t hfg U (r • x) =
      f.app U r • displacedPullback f g M nabla t hfg U x := by
  let W := f ⁻¹ᵁ U
  let gr : Γ(X, U) → Γ(T, W) := fun s => g.appLE U W (hfg U) s
  let p : Γ(M, U) → Γ((pullback g).obj M, W) := fun y => pullbackSectionHom g M (hfg U) y
  let c : ι → Γ(T, W) := fun i => coefficient t i W
  have hc : ∀ i j, c i * c j = 0 := fun i j => by
    simp only [c, coefficient, ← map_mul, ht, map_zero]
  have hkill : ∀ j, f.app U r * c j = gr r * c j := fun j => by
    rw [hd, add_mul, Finset.sum_mul]
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    change c i * _ * c j = 0
    rw [mul_right_comm, hc, zero_mul]
  change p (r • x) + ∑ i, c i • p (nabla i U (r • x)) =
    f.app U r • (p x + ∑ i, c i • p (nabla i U x))
  have hp : ∀ s y, p (s • y) = gr s • p y := fun s y => pullbackSection_smul M (hfg U) s y
  have hpa : ∀ y z, p (y + z) = p y + p z := fun y z => map_add _ y z
  simp only [hnabla, hpa, hp, smul_add, Finset.sum_add_distrib, smul_smul, Finset.smul_sum, hkill]
  rw [← add_assoc, ← Finset.sum_smul, ← add_smul, show gr r + ∑ i, c i * gr (d i) = f.app U r
    from hd.symm]
  simp only [mul_comm (gr r)]

/-- Semilinearity of the displaced pullback follows from that for generators of the functions on
affine opens covering the scheme. -/
theorem displacedPullback_smul_of_generators (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    (hres : ∀ i {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)),
      M.res h (nabla i U x) = nabla i V (M.res h x))
    (hgen : ∀ x : X, ∃ V₀ : X.Opens, IsAffineOpen V₀ ∧ x ∈ V₀ ∧ ∃ G : Set Γ(X, V₀),
      Subring.closure G = ⊤ ∧ ∀ r ∈ G, ∀ (V : X.Opens) (h : V ≤ V₀) (y : Γ(M, V)),
        displacedPullback f g M nabla t hfg V (X.presheaf.map (homOfLE h).op r • y) =
          f.app V (X.presheaf.map (homOfLE h).op r) • displacedPullback f g M nabla t hfg V y)
    (U : X.Opens) (r : Γ(X, U)) (y : Γ(M, U)) :
    displacedPullback f g M nabla t hfg U (r • y) =
      f.app U r • displacedPullback f g M nabla t hfg U y := by
  let δ := displacedPullback f g M nabla t hfg
  have hbasic : ∀ x ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), x ∈ V ∧ ∀ z : Γ(M, V),
      δ V (X.presheaf.map (homOfLE hV).op r • z) =
        f.app V (X.presheaf.map (homOfLE hV).op r) • δ V z := by
    intro x hxU
    obtain ⟨V₀, hV₀, hx₀, G, hG, hGr⟩ := hgen x
    obtain ⟨s, hsU, hxs⟩ := hV₀.exists_basicOpen_le ⟨x, hxU⟩ hx₀
    let ρ : Γ(X, V₀) →+* Γ(X, X.basicOpen s) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
    let S : Subring Γ(X, X.basicOpen s) :=
      { carrier := {a | ∀ z : Γ(M, X.basicOpen s),
          δ (X.basicOpen s) (a • z) = f.app (X.basicOpen s) a • δ (X.basicOpen s) z}
        one_mem' := fun z => by rw [one_smul, map_one, one_smul]
        zero_mem' := fun z => by rw [zero_smul, map_zero, map_zero, zero_smul]
        add_mem' := fun {a b} ha hb z => by rw [add_smul, map_add, ha, hb, map_add, add_smul]
        neg_mem' := fun {a} ha z => by rw [neg_smul, map_neg, ha, map_neg, neg_smul]
        mul_mem' := fun {a b} ha hb z => by rw [mul_smul, ha, hb, map_mul, mul_smul] }
    have hρ : ∀ a, ρ a ∈ S := fun a => by
      have hle : Subring.closure G ≤ S.comap ρ :=
        Subring.closure_le.2 fun r hr => hGr r hr _ (X.basicOpen_le s)
      exact hle (hG ▸ Subring.mem_top a)
    let := ρ.toAlgebra
    have : IsLocalization.Away s Γ(X, X.basicOpen s) := hV₀.isLocalization_basicOpen s
    refine ⟨X.basicOpen s, hsU, hxs, ?_⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers s) (X.presheaf.map (homOfLE hsU).op r)
    obtain ⟨u, hu⟩ := IsLocalization.map_units Γ(X, X.basicOpen s)
      (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
    have hus : (u : Γ(X, X.basicOpen s)) ∈ S := hu ▸ hρ _
    have hinv : (↑u⁻¹ : Γ(X, X.basicOpen s)) ∈ S := fun z => by
      have h := hus ((↑u⁻¹ : Γ(X, X.basicOpen s)) • z)
      rw [smul_smul, Units.mul_inv, one_smul] at h
      rw [h, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
    have hr : X.presheaf.map (homOfLE hsU).op r = ρ a * ↑u⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, hu]
      exact ha
    exact hr ▸ S.mul_mem (hρ a) hinv
  choose V hVU hxV hV using hbasic
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨((pullback g).obj M).presheaf, ((pullback g).obj M).isSheaf⟩
    (fun x : U => f ⁻¹ᵁ V x x.2) (f ⁻¹ᵁ U) (fun x => homOfLE (f.preimage_mono (hVU x x.2)))
    (fun p hp => Opens.mem_iSup.2 ⟨⟨f p, hp⟩, hxV (f p) hp⟩) _ _ fun x => ?_
  change ((pullback g).obj M).res _ (δ U (r • y)) = ((pullback g).obj M).res _ (_ • δ U y)
  rw [← displacedPullback_res hfg hres (hVU x x.2), res_smul, res_smul, hV,
    displacedPullback_res hfg hres (hVU x x.2)]
  congr 1
  exact ConcreteCategory.congr_hom (f.naturality (homOfLE (hVU x x.2)).op) r


/-- The morphism of pullbacks given by a connection. -/
theorem exists_hom_pullback_of_connection (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    (hres : ∀ i {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)),
      M.res h (nabla i U x) = nabla i V (M.res h x))
    (hsemi : ∀ U (r : Γ(X, U)) (x : Γ(M, U)), displacedPullback f g M nabla t hfg U (r • x) =
      f.app U r • displacedPullback f g M nabla t hfg U x) :
    ∃ φ : (pullback f).obj M ⟶ (pullback g).obj M, ∀ (U : X.Opens) (x : Γ(M, U)),
      φ.app (f ⁻¹ᵁ U) (pullbackSectionHom f M le_rfl x) =
        displacedPullback f g M nabla t hfg U x := by
  let ψ : M ⟶ (pushforward f).obj ((pullback g).obj M) :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (displacedPullback f g M nabla t hfg U.unop)
        naturality := fun U V i => by
          ext x
          exact displacedPullback_res hfg hres i.unop.le x }
      fun U r x => hsemi U.unop r x⟩
  refine ⟨((pullbackPushforwardAdjunction f).homEquiv _ _).symm ψ, fun U x => ?_⟩
  have h := congr(($(((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply ψ)).app U x)
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans ?_ h
  exact congrArg _ (res_self _)

/-- Two endomorphisms of a pullback agree when they agree on pulled back sections. -/
theorem pullback_hom_ext {N : T.Modules} {φ ψ : (pullback f).obj M ⟶ N}
    (h : ∀ (U : X.Opens) (x : Γ(M, U)), φ.app (f ⁻¹ᵁ U) (pullbackSectionHom f M le_rfl x) =
      ψ.app (f ⁻¹ᵁ U) (pullbackSectionHom f M le_rfl x)) : φ = ψ := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  refine hom_ext _ _ fun U => ?_
  ext x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h' := h U x
  simp only [pullbackSectionHom, AddMonoidHom.mk'_apply, res_self] at h'
  exact h'

/-- Pullbacks of a module with connection along two morphisms that agree on points are isomorphic
if the displaced pullbacks in both directions are semilinear. -/
theorem exists_iso_pullback_of_connection (hfg : ∀ U : X.Opens, f ⁻¹ᵁ U = g ⁻¹ᵁ U)
    (hres : ∀ i {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)),
      M.res h (nabla i U x) = nabla i V (M.res h x))
    (ht : ∀ i j, t i * t j = 0)
    (hsemi : ∀ U (r : Γ(X, U)) (x : Γ(M, U)),
      displacedPullback f g M nabla t (fun U => (hfg U).le) U (r • x) =
        f.app U r • displacedPullback f g M nabla t (fun U => (hfg U).le) U x)
    (hsemi' : ∀ U (r : Γ(X, U)) (x : Γ(M, U)),
      displacedPullback g f M nabla (-t) (fun U => (hfg U).ge) U (r • x) =
        g.app U r • displacedPullback g f M nabla (-t) (fun U => (hfg U).ge) U x) :
    ∃ e : (pullback f).obj M ≅ (pullback g).obj M, ∀ (U : X.Opens) (x : Γ(M, U)),
      e.hom.app (f ⁻¹ᵁ U) (pullbackSectionHom f M le_rfl x) =
        displacedPullback f g M nabla t (fun U => (hfg U).le) U x := by
  obtain ⟨φ, hφ⟩ := exists_hom_pullback_of_connection (fun U => (hfg U).le) hres hsemi
  obtain ⟨ψ, hψ⟩ := exists_hom_pullback_of_connection (fun U => (hfg U).ge) hres hsemi'
  have key : ∀ {f g : T ⟶ X} (t : ι → Γ(T, ⊤)) (φ : (pullback f).obj M ⟶ (pullback g).obj M)
      (ψ : (pullback g).obj M ⟶ (pullback f).obj M) (h₁ : ∀ U, f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
      (h₂ : ∀ U, g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U), (∀ i j, t i * t j = 0) →
      (∀ U x, φ.app (f ⁻¹ᵁ U) (pullbackSectionHom f M le_rfl x) =
        displacedPullback f g M nabla t h₁ U x) →
      (∀ U x, ψ.app (g ⁻¹ᵁ U) (pullbackSectionHom g M le_rfl x) =
        displacedPullback g f M nabla (-t) h₂ U x) → φ ≫ ψ = 𝟙 _ := by
    intro f g t φ ψ h₁ h₂ ht hφ hψ
    refine pullback_hom_ext fun U x => ?_
    have hψ' : ∀ y, ψ.app (f ⁻¹ᵁ U) (pullbackSectionHom g M (h₁ U) y) =
        pullbackSectionHom f M le_rfl y + ∑ i, (-coefficient t i (f ⁻¹ᵁ U)) •
          pullbackSectionHom f M le_rfl (nabla i U y) := fun y => by
      have h := congrArg (((pullback f).obj M).res (h₁ U)) (hψ U y)
      rw [res_app, res_pullbackSection] at h
      rw [h]
      change ((pullback f).obj M).res _ (pullbackSectionHom f M (h₂ U) y + _) = _
      simp only [res, map_add, map_sum]
      refine congrArg₂ _ (res_pullbackSection _ _ _ _) (Finset.sum_congr rfl fun i _ => ?_)
      change ((pullback f).obj M).res _ (_ • _) = _
      rw [res_smul, res_pullbackSection, coefficient, coefficient, Pi.neg_apply, map_neg, map_neg,
        ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [Hom.comp_app, ConcreteCategory.comp_apply, hφ, Hom.id_app, ConcreteCategory.id_apply]
    change ψ.app (f ⁻¹ᵁ U) (pullbackSectionHom g M (h₁ U) x + _) = _
    rw [map_add, map_sum, hψ']
    have hc : ∀ i j, coefficient t i (f ⁻¹ᵁ U) * coefficient t j (f ⁻¹ᵁ U) = 0 := fun i j => by
      simp only [coefficient, ← map_mul, ht, map_zero]
    have hsum : ∀ i, coefficient t i (f ⁻¹ᵁ U) • ψ.app (f ⁻¹ᵁ U)
        (pullbackSectionHom g M (h₁ U) (nabla i U x)) =
          coefficient t i (f ⁻¹ᵁ U) • pullbackSectionHom f M le_rfl (nabla i U x) := fun i => by
      rw [hψ', smul_add, Finset.smul_sum]
      refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
      rw [smul_smul, mul_neg, hc, neg_zero, zero_smul]
    simp only [Hom.app_smul, hsum, add_assoc, ← Finset.sum_add_distrib]
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    rw [← add_smul, neg_add_cancel, zero_smul]
  refine ⟨⟨φ, ψ, key t φ ψ _ _ ht hφ hψ, ?_⟩, hφ⟩
  exact key (-t) ψ φ _ _ (fun i j => by simp [ht]) hψ (by simpa using hφ)

end AlgebraicGeometry.Scheme.Modules
