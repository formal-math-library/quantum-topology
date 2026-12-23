import Canon.ClassicalLanglands.DetCohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Criterion
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line

/-!
# The Čech complex as a map of modules

Over an open `V` of `S` the truncated Čech complex of a module `E` on `X × S` is the linear map
from cochains of degree `0` to cocycles of degree `1`. A frame over `V` is an approximation of
this map, a quasi-isomorphism exactly when the approximation is bijective on cohomology, and
transitions of frames are the transition scalars of approximations.

## Main statements

* `AlgebraicGeometry.DetCohomology.Frame.IsQuasiIso.isQuis_approx`.
* `AlgebraicGeometry.DetCohomology.eq_transition_of_isTransition`.
* `AlgebraicGeometry.DetCohomology.isTransition_transition`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- Sections over `U × V` as a module over the functions on `V`. -/
instance moduleBox (U : X.Opens) (V : S.left.Opens) :
    Module Γ(S.left, V) Γ(E, box f S U V) :=
  Module.compHom _ ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)).hom

theorem act_eq_smul {U : X.Opens} {V : S.left.Opens} (r : Γ(S.left, V))
    (m : Γ(E, box f S U V)) : act r m = r • m :=
  rfl

variable {V W : S.left.Opens}

/-- Restriction in the curve direction is linear. -/
theorem resSec_box_smul {U U' : X.Opens} (h : box f S U' V ≤ box f S U V) (r : Γ(S.left, V))
    (m : Γ(E, box f S U V)) : resSec E h (r • m) = r • resSec E h m := by
  refine (E.map_smul (homOfLE h) _ _).trans ?_
  refine congrArg (· • _) (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (pullback.snd f S.hom) (box_le_preimage U V) (homOfLE h).op) r)

/-- Restriction from `U × V` to `U' × V`. -/
def resBox {U U' : X.Opens} (h : U' ≤ U) :
    Γ(E, box f S U V) →ₗ[Γ(S.left, V)] Γ(E, box f S U' V) where
  toFun := resSec E (box_mono h le_rfl)
  map_add' := map_add _
  map_smul' r m := resSec_box_smul _ r m

theorem resBox_resBox {U U' U'' : X.Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (m : Γ(E, box f S U V)) : resBox h' (resBox h m) = resBox (h'.trans h) m :=
  resSec_resSec E _ _ m

variable (E V) in
/-- The cocycles of degree `1`. -/
def cocycles : Submodule Γ(S.left, V) (Cochain₁ E V) where
  carrier := {s | IsCocycle s}
  add_mem' {s t} hs ht U U' U'' := by
    simp only [Pi.add_apply, map_add, hs U U' U'', ht U U' U'']
    abel
  zero_mem' U U' U'' := by simp
  smul_mem' r s hs U U' U'' := by
    simp only [Pi.smul_apply, resSec_box_smul, ← smul_add, hs U U' U'']

/-- Differentials are cocycles. -/
theorem isCocycle_differential (c : Cochain₀ E V) : IsCocycle (differential c) := fun U U' U'' => by
  simp only [differential, map_sub, resSec_resSec]
  abel

variable (E V) in
/-- The differential, into the cocycles. -/
def cechDiff : Cochain₀ E V →ₗ[Γ(S.left, V)] cocycles E V where
  toFun c := ⟨differential c, isCocycle_differential c⟩
  map_add' c c' := Subtype.ext <| funext₂ fun U U' => by
    simp only [differential, Pi.add_apply, map_add, Submodule.coe_add]
    abel
  map_smul' r c := Subtype.ext <| funext₂ fun U U' => by
    simp only [differential, Pi.smul_apply, resSec_box_smul, smul_sub, Submodule.coe_smul,
      RingHom.id_apply]

theorem coe_cechDiff (c : Cochain₀ E V) : (cechDiff E V c : Cochain₁ E V) = differential c :=
  rfl

theorem combination₀_eq {n : ℕ} (e : Fin n → Cochain₀ E V) (x : Fin n → Γ(S.left, V)) :
    combination₀ e x = ofColumns (R := Γ(S.left, V)) e x := by
  funext U
  simp [combination₀, ofColumns, Module.Basis.constr_apply_fintype, act_eq_smul]

theorem combination₁_eq {n : ℕ} (e : Fin n → Cochain₁ E V) (x : Fin n → Γ(S.left, V)) :
    combination₁ e x = ofColumns (R := Γ(S.left, V)) e x := by
  funext U U'
  simp [combination₁, ofColumns, Module.Basis.constr_apply_fintype, act_eq_smul]

theorem coe_ofColumns_cocycles {n : ℕ} (e : Fin n → cocycles E V) (x : Fin n → Γ(S.left, V)) :
    (ofColumns (R := Γ(S.left, V)) e x : Cochain₁ E V) =
      ofColumns (R := Γ(S.left, V)) (fun i => (e i : Cochain₁ E V)) x :=
  LinearMap.congr_fun (ext_single (f := (cocycles E V).subtype.comp (ofColumns e))
    (g := ofColumns fun i => (e i : Cochain₁ E V)) fun i => by simp [ofColumns_single]) x

/-- A frame compatible with the differentials, as an approximation of the Čech complex. -/
@[reducible] def Frame.approx (a : Frame E V) (hc : ∀ j, IsCocycle (a.gen₁ j))
    (hd : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i) :
    Approx (cechDiff E V) where
  cx := ⟨a.rank₀, a.rank₁, a.d⟩
  ψ₀ := ofColumns a.gen₀
  ψ₁ := ofColumns fun j => (⟨a.gen₁ j, hc j⟩ : cocycles E V)
  comm x := LinearMap.congr_fun (ext_single (f := (cechDiff E V).comp (ofColumns a.gen₀))
    (g := (ofColumns fun j => (⟨a.gen₁ j, hc j⟩ : cocycles E V)).comp (toLin' a.d)) fun i =>
      Subtype.ext <| by
        simp only [LinearMap.comp_apply, toLin'_apply, ofColumns_single, coe_cechDiff, hd i,
          coe_ofColumns_cocycles, ← combination₁_eq, mulVec_single_one]
        rfl) x

/-- The approximation of a quasi-isomorphic frame. -/
@[reducible] def Frame.IsQuasiIso.approx {a : Frame E V} (h : a.IsQuasiIso) :
    Approx (cechDiff E V) :=
  a.approx h.cocycle h.comm

theorem Frame.coe_approx_ψ₁ (a : Frame E V) (hc : ∀ j, IsCocycle (a.gen₁ j))
    (hd : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i)
    (y : Fin a.rank₁ → Γ(S.left, V)) :
    ((a.approx hc hd).ψ₁ y : Cochain₁ E V) = combination₁ a.gen₁ y := by
  simp only [coe_ofColumns_cocycles, combination₁_eq]

/-- A quasi-isomorphic frame gives a resolution of the Čech complex. -/
theorem Frame.IsQuasiIso.isQuis_approx {a : Frame E V} (h : a.IsQuasiIso) : h.approx.IsQuis := by
  refine ⟨fun x hx hx' => h.injective₀ x hx (by rwa [combination₀_eq]), fun c hc => ?_,
    fun y c hy => h.injective₁ y c ?_, fun s => ?_⟩
  · obtain ⟨x, hx, hxc⟩ := h.surjective₀ c (congrArg Subtype.val hc)
    exact ⟨x, hx, by rw [← hxc, combination₀_eq]⟩
  · rw [← a.coe_approx_ψ₁ h.cocycle h.comm, hy]
    rfl
  · obtain ⟨y, c, hy⟩ := h.surjective₁ s.1 s.2
    refine ⟨y, c, Subtype.ext ?_⟩
    rw [Submodule.coe_add, a.coe_approx_ψ₁, coe_cechDiff, hy]

/-- A quasi-isomorphic frame as a resolution of the Čech complex. -/
@[reducible] def Frame.IsQuasiIso.res {a : Frame E V} (h : a.IsQuasiIso) : Res (cechDiff E V) :=
  ⟨h.approx, h.isQuis_approx⟩

/-- The frame of an approximation. -/
abbrev ofApprox (p : Approx (cechDiff E V)) : Frame E V :=
  ⟨p.cx.rk₀, p.cx.rk₁, p.cx.d, fun i => p.ψ₀ (Pi.single i 1),
    fun j => (p.ψ₁ (Pi.single j 1) : Cochain₁ E V)⟩

theorem combination₀_ofApprox (p : Approx (cechDiff E V)) (x : Fin p.cx.rk₀ → Γ(S.left, V)) :
    combination₀ (ofApprox p).gen₀ x = p.ψ₀ x := by
  rw [combination₀_eq]
  exact LinearMap.congr_fun (ext_single (f := ofColumns fun i => p.ψ₀ (Pi.single i 1)) (g := p.ψ₀)
    fun i => by rw [ofColumns_single]) x

theorem combination₁_ofApprox (p : Approx (cechDiff E V)) (y : Fin p.cx.rk₁ → Γ(S.left, V)) :
    combination₁ (ofApprox p).gen₁ y = (p.ψ₁ y : Cochain₁ E V) := by
  rw [combination₁_eq]
  exact LinearMap.congr_fun (ext_single
    (f := ofColumns fun j => (p.ψ₁ (Pi.single j 1) : Cochain₁ E V))
    (g := (cocycles E V).subtype.comp p.ψ₁) fun i => by rw [ofColumns_single]; rfl) y

/-- The frame of a resolution of the Čech complex is quasi-isomorphic. -/
theorem isQuasiIso_ofApprox {p : Approx (cechDiff E V)} (hp : p.IsQuis) :
    (ofApprox p).IsQuasiIso where
  cocycle j := (p.ψ₁ _).2
  comm i := by
    rw [combination₁_ofApprox, ← coe_cechDiff, p.comm, mulVec_single_one]
    rfl
  injective₀ x hx hx' := hp.inj₀ x hx (by rwa [combination₀_ofApprox] at hx')
  surjective₀ c hc := by
    obtain ⟨x, hx, hxc⟩ := hp.surj₀ c (Subtype.ext hc)
    exact ⟨x, hx, by rw [combination₀_ofApprox, hxc]⟩
  injective₁ y c hy := hp.inj₁ y c (Subtype.ext (by rwa [combination₁_ofApprox] at hy))
  surjective₁ s hs := by
    obtain ⟨y, c, hy⟩ := hp.surj₁ ⟨s, hs⟩
    exact ⟨y, c, by rw [combination₁_ofApprox, ← coe_cechDiff, ← Submodule.coe_add, ← hy]⟩

/-- A lift of frames is a lift of their approximations. -/
theorem IsLift.isLift_approx {a b : Frame E V} (ha : a.IsQuasiIso) (hb : b.IsQuasiIso)
    {f₀ : Matrix (Fin b.rank₀) (Fin a.rank₀) Γ(S.left, V)}
    {f₁ : Matrix (Fin b.rank₁) (Fin a.rank₁) Γ(S.left, V)} {t : Fin a.rank₁ → Cochain₀ E V}
    (hl : IsLift a b f₀ f₁ t) :
    Approx.IsLift ha.approx hb.approx ⟨f₀, f₁, hl.comm⟩ (ofColumns t) := by
  constructor
  · refine LinearMap.congr_fun (ext_single (f := hb.approx.ψ₀.comp (toLin' f₀))
      (g := ha.approx.ψ₀ + (ofColumns t).comp (toLin' a.d)) fun i => ?_)
    have := hl.deg₀ i
    rw [combination₀_eq, combination₀_eq] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, toLin'_apply, mulVec_single_one,
      ofColumns_single]
    exact this
  · refine LinearMap.congr_fun (ext_single (f := hb.approx.ψ₁.comp (toLin' f₁))
      (g := ha.approx.ψ₁ + (cechDiff E V).comp (ofColumns t)) fun i => Subtype.ext ?_)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, toLin'_apply, mulVec_single_one,
      ofColumns_single, Submodule.coe_add, coe_cechDiff]
    rw [b.coe_approx_ψ₁]
    exact hl.deg₁ i

/-- A lift of approximations is a lift of frames. -/
theorem isLift_of_approx {a b : Frame E V} (ha : a.IsQuasiIso) (hb : b.IsQuasiIso)
    {g : TwoTerm.Hom ha.approx.cx hb.approx.cx}
    {h : (Fin a.rank₁ → Γ(S.left, V)) →ₗ[Γ(S.left, V)] Cochain₀ E V}
    (hl : Approx.IsLift ha.approx hb.approx g h) :
    IsLift a b g.f₀ g.f₁ fun j => h (Pi.single j 1) where
  comm := g.comm
  deg₀ i := by
    have e := hl.1 (Pi.single i 1)
    simp only [mulVec_single_one, ofColumns_single] at e
    rw [combination₀_eq, combination₀_eq]
    refine e.trans (congrArg (a.gen₀ i + ·) ?_)
    exact LinearMap.congr_fun (ext_single (f := h) (g := ofColumns fun j => h (Pi.single j 1))
      fun j => by rw [ofColumns_single]) _
  deg₁ i := by
    have e := congrArg Subtype.val (hl.2 (Pi.single i 1))
    simp only [mulVec_single_one, ofColumns_single, Submodule.coe_add, coe_cechDiff] at e
    rw [b.coe_approx_ψ₁] at e
    exact e

/-- A transition of quasi-isomorphic frames is the transition scalar. -/
theorem eq_transition_of_isTransition {a b : Frame E V} (ha : a.IsQuasiIso) (hb : b.IsQuasiIso)
    {δ : Γ(S.left, V)} (h : IsTransition a b δ) : δ = transition ha.res hb.res := by
  obtain ⟨f₀, f₁, t, hl, hdet⟩ := h
  rw [← det_eq_transition (a := ha.res) (b := hb.res) (hl.isLift_approx ha hb)]
  exact ((TwoTerm.Hom.isQuis_and_det_eq_of_isTwoTermDet
    (⟨f₀, f₁, hl.comm⟩ : TwoTerm.Hom ha.approx.cx hb.approx.cx) hdet).2).symm

/-- Over a nontrivial ring the transition scalar is a transition of frames. -/
theorem isTransition_transition [Nontrivial Γ(S.left, V)] {a b : Frame E V} (ha : a.IsQuasiIso)
    (hb : b.IsQuasiIso) : IsTransition a b (transition ha.res hb.res) := by
  obtain ⟨g, h, hl⟩ := Approx.exists_lift ha.approx hb.approx hb.isQuis_approx
  have hq := Approx.isQuis_of_isLift ha.isQuis_approx hb.isQuis_approx hl
  refine ⟨g.f₀, g.f₁, _, isLift_of_approx ha hb hl, ?_⟩
  rw [← det_eq_transition (a := ha.res) (b := hb.res) hl]
  obtain ⟨s⟩ := hq
  exact TwoTerm.Hom.isTwoTermDet_det g ⟨s⟩ s.rank_eq

/-- A relation holding for every transition holds for the transition scalar. -/
theorem eq_transition_mul {a b : Frame E V} (ha : a.IsQuasiIso) (hb : b.IsQuasiIso)
    {x y : Γ(S.left, V)} (h : ∀ δ, IsTransition a b δ → x = δ * y) :
    x = transition ha.res hb.res * y := by
  cases subsingleton_or_nontrivial Γ(S.left, V)
  · exact Subsingleton.elim _ _
  · exact h _ (isTransition_transition ha hb)

end AlgebraicGeometry.DetCohomology
