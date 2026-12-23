import Canon.ClassicalLanglands.WeilPairing.Natural
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxKernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BundleEvaluation
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.FromCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.Modules

/-!
# Duality of determinants of cohomology from a duality on boxes

Let a bundle `ω` on a curve with a cover by two charts come with a functional on its sections on
the overlap which, extended to every base, makes the functions on the boxes dual to the sections
of the pullback of `ω`. Then the determinants of cohomology of a bundle `E` and of `E^∨ ⊗ ω` are
isomorphic, naturally in isomorphisms of `E` and in the base.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_isNaturalDuality_of_isBoxForm`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.Picard ClassicalLanglands.CurveBridge
open ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- The twisted transpose of an isomorphism. -/
def twistDualIso {M N : X.Modules} (e : M ≅ N) (W : X.Modules) :
    tensorObj (dual M) W ≅ tensorObj (dual N) W :=
  tensorMapIso (dualMapIso e).symm (Iso.refl W)

theorem twistDualIso_hom {M N : X.Modules} (e : M ≅ N) (W : X.Modules) :
    (twistDualIso e W).hom = tensorMap (dualMap e.inv) (𝟙 W) := by
  refine (tensorMap_comp _ _ _ _).symm.trans ?_
  exact congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _)

theorem twistDualIso_inv {M N : X.Modules} (e : M ≅ N) (W : X.Modules) :
    (twistDualIso e W).inv = tensorMap (dualMap e.hom) (𝟙 W) := by
  refine (tensorMap_comp _ _ _ _).symm.trans ?_
  exact congrArg₂ tensorMap (Category.id_comp _) (Category.comp_id _)

/-- The composite of an invertible map and a tensor product of two invertible maps. -/
theorem asIso_trans_tensorMapIso_hom {A A' B B' P : X.Modules} (a : P ⟶ tensorObj A B) [IsIso a]
    (d : A ⟶ A') [IsIso d] (e : B ≅ B') {c : B ⟶ B'} (hc : e.hom = c) :
    (asIso a ≪≫ tensorMapIso (asIso d) e).hom = a ≫ tensorMap d c := by
  subst hc
  refine congrArg (a ≫ ·) ?_
  refine (tensorMap_comp _ _ _ _).symm.trans ?_
  exact congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _)

/-- An additive map into the sections of a module over an open followed by a map of modules. -/
def appComp {M N : X.Modules} (χ : M ⟶ N) {U : X.Opens} {A : Type u} [AddCommGroup A]
    (P : A →+ Γ(M, U)) : A →+ Γ(N, U) :=
  (χ.app U).hom.comp P

theorem appComp_apply {M N : X.Modules} (χ : M ⟶ N) {U : X.Opens} {A : Type u} [AddCommGroup A]
    (P : A →+ Γ(M, U)) (x : A) : appComp χ P x = χ.app U (P x) :=
  rfl

/-- Pulled back sections under a map that is the identification along a composite, with the
objects and maps given up to equality. -/
theorem app_pullbackSection_of_heq {W Y Z : Scheme.{u}} {g₁ : W ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : W ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) (M : Z.Modules) {U : Z.Opens} {V : Y.Opens} {V' : W.Opens}
    (h₂ : V ≤ g₂ ⁻¹ᵁ U) (h₁ : V' ≤ g₁ ⁻¹ᵁ V) (h₃ : V' ≤ g₃ ⁻¹ᵁ U) {N₀ : Y.Modules}
    (hN₀ : N₀ = (pullback g₂).obj M) {N : W.Modules} (hN : N = (pullback g₃).obj M)
    {χ : (pullback g₁).obj N₀ ⟶ N} (hχ : HEq χ (pullbackCompCongrIso e M).hom)
    {P : Γ(N₀, V) →+ Γ((pullback g₁).obj N₀, V')} (hP : P = pullbackSectionHom g₁ N₀ h₁)
    (x : Γ(M, U)) {y : Γ(N₀, V)} (hy : HEq y (pullbackSectionHom g₂ M h₂ x))
    {z : Γ(N, V')} (hz : HEq z (pullbackSectionHom g₃ M h₃ x)) :
    χ.app V' (P y) = z := by
  subst hN₀ hN hP
  cases hχ
  cases hy
  cases hz
  exact pullbackCompCongr_app_pullbackSection e M h₂ h₁ h₃ x

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

/-- Restriction along a map of bases fixes the constants. -/
theorem appLE_constants (φ : S' ⟶ S) {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (c : k) :
    φ.left.appLE V V' h (constants S.hom V c) = constants S'.hom V' c := by
  have h₁ := Scheme.Hom.appLE_comp_appLE φ.left S.hom ⊤ V V' le_top h
  simp -implicitDefEqProofs only [constants, ← Over.w φ, CommRingCat.hom_comp, RingHom.comp_apply]
  refine (ConcreteCategory.congr_hom (?_ : (S.left.presheaf.map (homOfLE le_top).op ≫
      φ.left.appLE V V' h : _ ⟶ Γ(S'.left, V')) = φ.left.appTop ≫
        S'.left.presheaf.map (homOfLE le_top).op) _).trans rfl
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE]

/-- The bundle on `X × S` of a bundle on the curve changes with the base. -/
def fromCurveIso (φ : S' ⟶ S) (M : X.Modules) :
    (Scheme.Modules.pullback (totalMap f φ)).obj (fromCurve f S M) ≅ fromCurve f S' M :=
  Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ) M

theorem fromCurveIso_hom (φ : S' ⟶ S) (M : X.Modules) :
    (fromCurveIso (f := f) φ M).hom = fromCurvePullback φ M :=
  (fromCurvePullback_eq φ M).symm

/-- Pullbacks of sections from the curve change with the base to such pullbacks. -/
theorem fromCurvePullback_pullbackFst (φ : S' ⟶ S) (M : X.Modules) (U : X.Opens)
    {V : S.left.Opens} {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) (w : Γ(M, U)) :
    (fromCurvePullback (f := f) φ M).app (box f S' U V')
        (pullbackSectionHom φ (fromCurve f S M) h (pullbackFst M U V w)) =
      pullbackFst M U V' w := by
  exact Scheme.Modules.app_pullbackSection_of_heq (totalMap_fst (f := f) φ) M
    (box_le_preimage_fst U V) (box_le_preimage_totalMap φ U h) (box_le_preimage_fst U V')
    (N₀ := fromCurve f S M) rfl (N := fromCurve f S' M) rfl
    (χ := fromCurvePullback φ M) (heq_of_eq (fromCurvePullback_eq φ M))
    (P := pullbackSectionHom φ (fromCurve f S M) h) rfl
    w (y := pullbackFst M U V w)
    (heq_of_eq (DFunLike.congr_fun (rfl : pullbackFst (f := f) (S := S) M U V =
      Scheme.Modules.pullbackSectionHom (pullback.fst f S.hom) M (box_le_preimage_fst U V)) w))
    (z := pullbackFst M U V' w)
    (heq_of_eq (DFunLike.congr_fun (rfl : pullbackFst (f := f) (S := S') M U V' =
      Scheme.Modules.pullbackSectionHom (pullback.fst f S'.hom) M (box_le_preimage_fst U V')) w))

/-- A map of modules commutes with the action of the functions on the base. -/
theorem app_smul_box {E E' : (Total f S).Modules} (χ : E ⟶ E') {U : X.Opens} {V : S.left.Opens}
    (r : Γ(S.left, V)) (m : Γ(E, box f S U V)) :
    χ.app (box f S U V) (r • m) = r • χ.app (box f S U V) m :=
  ((congrArg _ (act_eq_smul r m).symm).trans (app_act χ r m)).trans (act_eq_smul r _)

/-- Pullback of sections along a map of bases followed by a map of modules. -/
def pullbackMapHom (φ : S' ⟶ S) {E : (Limits.pullback f S.hom).Modules}
    {E' : (Limits.pullback f S'.hom).Modules}
    (χ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E') {U : X.Opens} {V : S.left.Opens}
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) :
    Γ(E, box f S U V) →+ Γ(E', box f S' U V') :=
  appComp χ (pullbackSectionHom φ E h)

theorem pullbackMapHom_apply (φ : S' ⟶ S) {E : (Limits.pullback f S.hom).Modules}
    {E' : (Limits.pullback f S'.hom).Modules}
    (χ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E') {U : X.Opens} {V : S.left.Opens}
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) (x : Γ(E, box f S U V)) :
    pullbackMapHom φ χ h x = χ.app (box f S' U V') (pullbackSectionHom φ E h x) :=
  appComp_apply _ _ x

/-- Pullback of sections followed by a map of modules is semilinear. -/
theorem pullbackMapHom_smul (φ : S' ⟶ S) {E : (Limits.pullback f S.hom).Modules}
    {E' : (Limits.pullback f S'.hom).Modules}
    (χ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E') {U : X.Opens} {V : S.left.Opens}
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) {ψ : Γ(S.left, V) →+* Γ(S'.left, V')}
    (hψ : ψ = (φ.left.appLE V V' h).hom) (c : Γ(S.left, V)) (x : Γ(E, box f S U V)) :
    pullbackMapHom φ χ h (c • x) = ψ c • pullbackMapHom φ χ h x := by
  subst hψ
  exact
  (pullbackMapHom_apply φ χ h (c • x)).trans
    ((congrArg _ (pullbackSectionHom_smul φ E h c x)).trans
      ((app_smul_box χ _ _).trans (congrArg _ (pullbackMapHom_apply φ χ h x).symm)))

/-- Functionals that agree on sections pulled back from the curve commute with pullback of
sections along a map of bases, for modules given up to equality. -/
theorem map_apply_pullbackSectionHom (φ : S' ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.left.Opens} (hV : IsAffineOpen V)
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V)
    {E : (Total f S).Modules} (hE : E = (Scheme.Modules.pullback (pullback.fst f S.hom)).obj M)
    {E' : (Total f S').Modules}
    (hE' : E' = (Scheme.Modules.pullback (pullback.fst f S'.hom)).obj M)
    (χ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E') {ρ : Γ(M, U) → k}
    {r : Γ(E, box f S U V) →ₗ[Γ(S.left, V)] Γ(S.left, V)}
    {r' : Γ(E', box f S' U V') →ₗ[Γ(S'.left, V')] Γ(S'.left, V')}
    (hr : ∀ w (y : Γ(E, box f S U V)), HEq y (pullbackFst (f := f) (S := S) M U V w) →
      r y = constants S.hom V (ρ w))
    (hr' : ∀ w (z : Γ(E', box f S' U V')), HEq z (pullbackFst (f := f) (S := S') M U V' w) →
      r' z = constants S'.hom V' (ρ w))
    (hχ : ∀ w (y : Γ(E, box f S U V)) (z : Γ(E', box f S' U V')),
      HEq y (pullbackFst (f := f) (S := S) M U V w) →
      HEq z (pullbackFst (f := f) (S := S') M U V' w) →
      χ.app (box f S' U V') (pullbackSectionHom φ E h y) = z)
    (x : Γ(E, box f S U V)) :
    r' (χ.app (box f S' U V') (pullbackSectionHom φ E h x)) = φ.left.appLE V V' h (r x) := by
  subst hE hE'
  exact (congrArg r' (pullbackMapHom_apply φ χ h x).symm).trans (map_apply_of_pullbackFst M hU hV
    (ψ := (φ.left.appLE V V' h).hom) (appLE_constants φ h) (fun w => hr w _ HEq.rfl)
    (fun w => hr' w _ HEq.rfl) (pullbackMapHom φ χ h) (pullbackMapHom_smul φ χ h rfl)
    (fun w => (pullbackMapHom_apply φ χ h _).trans (hχ w _ _ HEq.rfl HEq.rfl)) x)

variable {C : TwoChartCover f}

/-- A functional on the sections of `ω` on the overlap that extends on every base to a duality
of functions and sections of `ω` on boxes. -/
def IsBoxForm (u : Γ(X, C.U₀ ⊓ C.U₁)ˣ) (ω : X.Modules) (ρ : Γ(ω, C.U₀ ⊓ C.U₁) → k) : Prop :=
  ∀ (S : Over (Spec (.of k))) (V : S.left.affineOpens),
    ∃ P : ChartDuality (unitEquiv (R := Γ(S.left, V.1))
        (M := Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V.1)) (boxUnit (f := f) u V.1))
      (resFunBox (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).toLinearMap
      (resFunBox (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).toLinearMap
      (resBox (E := fromCurve f S ω) (V := V.1) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀))
      (resBox (E := fromCurve f S ω) (V := V.1) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)),
      (∀ a w, P.B a w = P.B 1 (a • w)) ∧
        ∀ w, P.B 1 (pullbackFst ω (C.U₀ ⊓ C.U₁) V.1 w) = constants S.hom V.1 (ρ w)

variable {u : Γ(X, C.U₀ ⊓ C.U₁)ˣ} {ω : X.Modules} {ρ : Γ(ω, C.U₀ ⊓ C.U₁) → k}

/-- The functional on a box. -/
def IsBoxForm.form (hρ : IsBoxForm u ω ρ) (V : S.left.affineOpens) :
    Γ(fromCurve f S ω, box f S (C.U₀ ⊓ C.U₁) V.1) →ₗ[Γ(S.left, V.1)] Γ(S.left, V.1) :=
  (hρ S V).choose.B 1

/-- The functional on boxes changes with the base. -/
theorem IsBoxForm.form_pullback (hρ : IsBoxForm u ω ρ) (hω : ω.IsVectorBundle) (φ : S' ⟶ S)
    (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    (x : Γ(fromCurve f S ω, box f S (C.U₀ ⊓ C.U₁) V.1)) :
    hρ.form V' ((fromCurvePullback φ ω).app _ (pullbackSectionHom φ (fromCurve f S ω) h x)) =
      φ.left.appLE V.1 V'.1 h (hρ.form V x) := by
  have := hω.isQuasicoherent
  rewrite [IsBoxForm.form, IsBoxForm.form]
  exact map_apply_pullbackSectionHom φ ω (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2 h
    (E := fromCurve f S ω) rfl (E' := fromCurve f S' ω) rfl (fromCurvePullback φ ω)
    (fun w y hy => (congrArg _ (eq_of_heq hy)).trans ((hρ S V).choose_spec.2 w))
    (fun w z hz => (congrArg _ (eq_of_heq hz)).trans ((hρ S' V').choose_spec.2 w))
    (fun w y z hy hz => (eq_of_heq hy) ▸ (eq_of_heq hz) ▸
      fromCurvePullback_pullbackFst φ ω (C.U₀ ⊓ C.U₁) h w) x

/-- The functional on boxes commutes with restriction in the base. -/
theorem IsBoxForm.form_resSec (hρ : IsBoxForm u ω ρ) (hω : ω.IsVectorBundle)
    (V W : S.left.affineOpens) (h : W.1 ≤ V.1)
    (x : Γ(fromCurve f S ω, box f S (C.U₀ ⊓ C.U₁) V.1)) :
    hρ.form W (resSec (fromCurve f S ω) (box_mono le_rfl h) x) = resFun h (hρ.form V x) := by
  have := hω.isQuasicoherent
  refine map_apply_of_pullbackFst ω (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2
    (ψ := resFun h) (fun c => map_constants S.hom h c)
    (hρ S V).choose_spec.2 (hρ S W).choose_spec.2
    (resSec (fromCurve f S ω) (box_mono le_rfl h)) (fun c y => resSec_act h c y) (fun w => ?_) x
  exact Scheme.Modules.res_pullbackSection ω _ _ w

variable (hu : (u : Γ(X, C.U₀ ⊓ C.U₁)) = X.presheaf.map (homOfLE inf_le_left).op C.t)
  (hρ : IsBoxForm u ω ρ) (hω : ω.IsVectorBundle) {E : (Total f S).Modules} (hE : E.IsVectorBundle)

include hu hρ hω hE in
/-- The forms of a bundle and its twisted dual exist. -/
theorem exists_twistForm (V : S.left.affineOpens) :
    haveI := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
    ∃ Q : ChartDuality (unitEquiv (R := Γ(S.left, V.1))
        (M := Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1)) (boxUnit (f := f) u V.1))
      (resBox (E := E) (V := V.1) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀))
      (resBox (E := E) (V := V.1) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁))
      (resBox (E := tensorObj (dual E) (fromCurve f S ω)) (V := V.1)
        (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀))
      (resBox (E := tensorObj (dual E) (fromCurve f S ω)) (V := V.1)
        (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)),
      ∀ m n, Q.B m n = hρ.form V (twistEval hE
        (isAffineOpen_box (f := f) (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2) m n) := by
  have := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
  have := hE.isQuasicoherent
  have hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have hs : X.presheaf.map (homOfLE (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).op C.s = ↑u⁻¹ := by
    rw [← Units.mul_right_inj u, Units.mul_inv, hu]
    exact C.mul_eq_one
  exact exists_sheafDuality C.isAffineOpen₀ C.isAffineOpen₁ hU V.2 C.basicOpen_t C.basicOpen_s
    hu.symm hs (hρ S V).choose (hρ S V).choose_spec.1
    (twistEval hE (isAffineOpen_box hU V.2))
    (twistEval hE (isAffineOpen_box C.isAffineOpen₀ V.2))
    (twistEval hE (isAffineOpen_box C.isAffineOpen₁ V.2))
    (hE.bijective_twistEval _) (hE.bijective_twistEval _) (hE.bijective_twistEval _)
    (fun p n => twistEval_res hE _ _ (box_mono inf_le_left le_rfl) p n)
    (fun p n => twistEval_res hE _ _ (box_mono inf_le_right le_rfl) p n)

/-- The forms of a bundle and its twisted dual. -/
def twistForms : BoxDualities C u E (tensorObj (dual E) (fromCurve f S ω)) :=
  fun V => (exists_twistForm hu hρ hω hE V).choose

theorem twistForms_apply (V : S.left.affineOpens) (m : Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1))
    (n : Γ(tensorObj (dual E) (fromCurve f S ω), box f S (C.U₀ ⊓ C.U₁) V.1)) :
    haveI := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
    (twistForms hu hρ hω hE V).B m n = hρ.form V (twistEval hE
      (isAffineOpen_box (f := f) (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2) m n) :=
  (exists_twistForm hu hρ hω hE V).choose_spec m n

/-- The forms commute with restriction in the base. -/
theorem restricts_twistForms : (twistForms hu hρ hω hE).Restricts := fun V W h m n => by
  have := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
  rw [twistForms_apply, twistForms_apply, ← hρ.form_resSec hω V W h]
  exact congrArg (hρ.form W) (twistEval_res hE _ _ (box_mono le_rfl h) m n)

/-- The forms commute with isomorphisms of the bundle. -/
theorem twistForms_map {E₂ : (Total f S).Modules} (hE₂ : E₂.IsVectorBundle) (e : E ≅ E₂)
    (V : S.left.affineOpens) (m : Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1))
    (n : Γ(tensorObj (dual E₂) (fromCurve f S ω), box f S (C.U₀ ⊓ C.U₁) V.1)) :
    (twistForms hu hρ hω hE₂ V).B (e.hom.app (box f S (C.U₀ ⊓ C.U₁) V.1) m) n =
      (twistForms hu hρ hω hE V).B m
        ((twistDualIso e (fromCurve f S ω)).inv.app (box f S (C.U₀ ⊓ C.U₁) V.1) n) := by
  have := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
  rw [twistForms_apply, twistForms_apply, twistDualIso_inv]
  exact congrArg (hρ.form V) (twistEval_dualMap hE _ hE₂ e.hom m n).symm

/-- The twisted dual of a bundle is a bundle. -/
theorem isVectorBundle_twistDual (hE : E.IsVectorBundle) (hω : ω.IsVectorBundle) :
    (tensorObj (dual E) (fromCurve f S ω)).IsVectorBundle :=
  hE.dual.tensorObj (hω.pullback _)

/-- The identification of the pullback of `E^∨ ⊗ ω` with the twisted dual of the pullback. -/
def twistBaseChangeIso (φ : S' ⟶ S) (hE : E.IsVectorBundle) (hω : ω.IsVectorBundle) :
    (Scheme.Modules.pullback (totalMap f φ)).obj (tensorObj (dual E) (fromCurve f S ω)) ≅
      tensorObj (dual ((Scheme.Modules.pullback (totalMap f φ)).obj E)) (fromCurve f S' ω) :=
  haveI := hE.dual.isIso_tensorPullback (totalMap f φ) (hω.pullback (pullback.fst f S.hom))
  haveI := hE.isIso_dualPullback (totalMap f φ)
  asIso (tensorPullback (totalMap f φ) (dual E) (fromCurve f S ω)) ≪≫
    tensorMapIso (asIso (dualPullback (totalMap f φ) E)) (fromCurveIso φ ω)

theorem twistBaseChangeIso_hom (φ : S' ⟶ S) :
    (twistBaseChangeIso φ hE hω).hom = tensorPullback (totalMap f φ) _ _ ≫
      tensorMap (dualPullback (totalMap f φ) E) (fromCurvePullback φ ω) := by
  rewrite [twistBaseChangeIso]
  have := hE.dual.isIso_tensorPullback (totalMap f φ) (hω.pullback (pullback.fst f S.hom))
  have := hE.isIso_dualPullback (totalMap f φ)
  exact asIso_trans_tensorMapIso_hom _ _ _ (fromCurveIso_hom φ ω)

/-- The forms commute with change of base. -/
theorem twistForms_pullback (φ : S' ⟶ S)
    (hEφ : ((Scheme.Modules.pullback (totalMap f φ)).obj E).IsVectorBundle)
    (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    (m : Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1))
    (n : Γ(tensorObj (dual E) (fromCurve f S ω), box f S (C.U₀ ⊓ C.U₁) V.1)) :
    (twistForms hu hρ hω hEφ V').B (pullbackSectionHom φ E h m)
        ((twistBaseChangeIso φ hE hω).hom.app (box f S' (C.U₀ ⊓ C.U₁) V'.1)
          (pullbackSectionHom φ (tensorObj (dual E) (fromCurve f S ω)) h n)) =
      φ.left.appLE V.1 V'.1 h ((twistForms hu hρ hω hE V).B m n) := by
  have := (hω.pullback (pullback.fst f S.hom)).isQuasicoherent
  have := (hω.pullback (pullback.fst f S'.hom)).isQuasicoherent
  have := ((hω.pullback (pullback.fst f S.hom)).pullback (totalMap f φ)).isQuasicoherent
  have hv : (twistBaseChangeIso φ hE hω).hom = twistPullback (totalMap f φ) E (fromCurve f S ω) ≫
      tensorMap (𝟙 _) (fromCurvePullback φ ω) := by
    rw [twistBaseChangeIso_hom, twistPullback, Category.assoc, ← tensorMap_comp, Category.comp_id,
      Category.id_comp]
  rw [twistForms_apply, twistForms_apply, ← hρ.form_pullback hω φ V V' h, hv]
  refine congrArg (hρ.form V') ?_
  refine (twistEval_map hEφ _ (fromCurvePullback φ ω) _ _).trans ?_
  refine congrArg _ ?_
  exact twistEval_pullbackSection hE _ (totalMap f φ) hEφ _ (box_le_preimage_totalMap φ _ h) m n

variable [IsIntegral X] [IsSeparated f]

/-- The identification `D(E) ≅ D(E^∨ ⊗ ω)`. -/
def twistedDuality : detCohomology f S E ≅
    detCohomology f S (tensorObj (dual E) (fromCurve f S ω)) :=
  ((boxKernel hu hE (isVectorBundle_twistDual hE hω) (twistForms hu hρ hω hE)
    (restricts_twistForms hu hρ hω hE)).iso
      (exists_resolution_nhds C (isVectorBundle_twistDual hE hω)) (exists_resolution_nhds C hE)).symm

/-- The identifications are natural in isomorphisms. -/
theorem twistedDuality_natural {E₂ : (Total f S).Modules} (hE₂ : E₂.IsVectorBundle)
    (e : E ≅ E₂) :
    detCohomologyMap e ≫ (twistedDuality hu hρ hω hE₂).hom =
      (twistedDuality hu hρ hω hE).hom ≫
        detCohomologyMap (twistDualIso e (fromCurve f S ω)) := by
  let A := (detCohomologyIso (twistDualIso e (fromCurve f S ω))).symm ≪≫
    (twistedDuality hu hρ hω hE).symm ≪≫ detCohomologyIso e
  have hA : A = (twistedDuality hu hρ hω hE₂).symm := by
    refine Iso.ext ?_
    exact DetKernel.hom_natural _ (exists_resolution_nhds C (isVectorBundle_twistDual hE hω)) e
      (twistDualIso e (fromCurve f S ω)).symm _
      (exists_resolution_nhds C (isVectorBundle_twistDual hE₂ hω)) fun a b =>
        boxKernel_val_map hu hE (isVectorBundle_twistDual hE hω) hE₂ (isVectorBundle_twistDual hE₂ hω) e
          (twistDualIso e (fromCurve f S ω)).symm _ _ _ _
          (fun V m n => twistForms_map hu hρ hω hE hE₂ e V m n) a b
  rw [show (twistedDuality hu hρ hω hE₂).hom = A.inv from (congrArg Iso.inv hA).symm]
  simp -implicitDefEqProofs only [A, Iso.trans_inv, Iso.symm_inv, detCohomologyIso_hom,
    Category.assoc]
  rw [← detCohomologyIso_hom e, Iso.hom_inv_id_assoc]

/-- The identifications commute with change of base. -/
theorem twistedDuality_pullback (φ : S' ⟶ S)
    (hEφ : ((Scheme.Modules.pullback (totalMap f φ)).obj E).IsVectorBundle)
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β)
    {β' : (Scheme.Modules.pullback φ.left).obj
        (detCohomology f S (tensorObj (dual E) (fromCurve f S ω))) ⟶
      detCohomology f S'
        ((Scheme.Modules.pullback (totalMap f φ)).obj (tensorObj (dual E) (fromCurve f S ω)))}
    (hβ' : IsDetBaseChange φ (tensorObj (dual E) (fromCurve f S ω)) β') :
    (Scheme.Modules.pullback φ.left).map (twistedDuality hu hρ hω hE).inv ≫ β =
      (β' ≫ detCohomologyMap (twistBaseChangeIso φ hE hω)) ≫
        (twistedDuality hu hρ hω hEφ).inv := by
  have hT := isVectorBundle_twistDual (ω := ω) hE hω
  have hTφ := isVectorBundle_twistDual (ω := ω) hEφ hω
  let adj := Scheme.Modules.pullbackPushforwardAdjunction φ.left
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left _ _).trans ?_
  rw [Category.assoc]
  refine Eq.trans ?_ (adj.homEquiv_naturality_right _ _).symm
  rw [(isDetBaseChange_iff (exists_resolution_nhds C hE) φ
      (isQuasiIso_pullback_resolution C hE φ) β).1 hβ,
    (isDetBaseChange_iff (exists_resolution_nhds C hT) φ
      (isQuasiIso_pullback_resolution C hT φ) β').1 hβ']
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext ω₀
  exact DetKernel.IsTransferSection.eq_transfer _ (exists_resolution_nhds C hTφ)
    (DetKernel.IsTransferSection.pullback (twistBaseChangeIso φ hE hω)
      (DetKernel.isTransferSection_transfer _ (exists_resolution_nhds C hT) (U := U) ω₀)
      (isPullbackSection_pullbackSections (exists_resolution_nhds C hT) φ
        (isQuasiIso_pullback_resolution C hT φ) _)
      (isPullbackSection_pullbackSections (exists_resolution_nhds C hE) φ
        (isQuasiIso_pullback_resolution C hE φ) _)
      (exists_resolution_nhds C hE) (exists_resolution_nhds C hT)
      (isQuasiIso_pullback_resolution C hE φ) (isQuasiIso_pullback_resolution C hT φ)
      fun a b V' h => boxKernel_val_pullback hu hE hT φ (twistBaseChangeIso φ hE hω) hEφ hTφ _ _ _
        (restricts_twistForms hu hρ hω hEφ) (twistForms_pullback hu hρ hω hE φ hEφ) a b
        (isQuasiIso_pullback_resolution C hE φ _ a) (isQuasiIso_pullback_resolution C hT φ _ b)
        V' h)

include hu hρ hω in
omit hE in
/-- **Duality from a form on boxes.** -/
theorem exists_isNaturalDuality_of_isBoxForm : ∃ ν, IsNaturalDuality f ω ν := by
  refine ⟨fun S E hE => twistedDuality hu hρ hω hE, fun S E E' h h' e =>
    ⟨twistDualIso e _, twistDualIso_hom e _, twistedDuality_natural hu hρ hω h h' e⟩,
    fun S S' φ E h h' => ?_⟩
  have hT := isVectorBundle_twistDual (ω := ω) h hω
  obtain ⟨β, hβ, -⟩ := existsUnique_isDetBaseChange (exists_resolution_nhds C h) φ
    (isQuasiIso_pullback_resolution C h φ)
  obtain ⟨β', hβ', -⟩ := existsUnique_isDetBaseChange (exists_resolution_nhds C hT) φ
    (isQuasiIso_pullback_resolution C hT φ)
  have := isIso_of_isDetBaseChange (exists_resolution_nhds C h) φ
    (isQuasiIso_pullback_resolution C h φ) hβ
  have := isIso_of_isDetBaseChange (exists_resolution_nhds C hT) φ
    (isQuasiIso_pullback_resolution C hT φ) hβ'
  refine ⟨asIso β, asIso β' ≪≫ detCohomologyIso (twistBaseChangeIso φ h hω), hβ,
    ⟨twistBaseChangeIso φ h hω, β', twistBaseChangeIso_hom hω h φ, hβ', rfl⟩, ?_⟩
  have key := twistedDuality_pullback hu hρ hω h φ h' hβ hβ'
  rw [asIso_hom, Iso.trans_hom, asIso_hom, detCohomologyIso_hom]
  refine (cancel_epi ((Scheme.Modules.pullback φ.left).map
    (twistedDuality hu hρ hω h).inv)).1 ?_
  rw [← Category.assoc, key, Category.assoc, Category.assoc]
  simp -implicitDefEqProofs only [Iso.inv_hom_id, ← Functor.map_comp_assoc,
    CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

end DetCohomology

end AlgebraicGeometry

end
