/-
The exponential map of a complex group scheme is holomorphic and unique.
-/
import Canon.AlgebraicGeometry.AbelianVariety.ExponentialMap
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.DualNumber

/-!
# The exponential map of a complex group scheme

A family of points along which the regular functions are differentiable at `0` is a morphism from
the spectrum of the ring of all functions that are differentiable at `0`.  Differences of points are
then differences of morphisms, which gives the derivative of a difference of exponential maps.

* `ComplementaryLemmas.ExponentialMap.differentiableAt`: the exponential map is holomorphic.
* `ComplementaryLemmas.ExponentialMap.eq_of_isExponentialMap`: it is unique.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace
open scoped Topology

namespace ComplementaryLemmas.ExponentialMap

section Points

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

/-- The values at an `R`-point of the functions on an open set containing it. -/
def evalHom (P : Spec (.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

/-- The value at a point where the function is defined. -/
theorem pointValue_of_le {P : Spec (.of R) ⟶ X} {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (f : Γ(X, U)) :
    pointValue P f = evalHom P h f :=
  dif_pos h

/-- The value of a function at the image of a point is that of its pullback. -/
theorem pointValue_comp (P : Spec (.of R) ⟶ X) (m : X ⟶ Y) {U : Y.Opens} (f : Γ(Y, U)) :
    pointValue (P ≫ m) f = pointValue P (m.app U f) := by
  by_cases h : ⊤ ≤ (P ≫ m) ⁻¹ᵁ U
  · rw [pointValue_of_le h, pointValue_of_le (P := P) (U := m ⁻¹ᵁ U) h]
    have e : (P ≫ m).appLE U ⊤ h = m.app U ≫ P.appLE (m ⁻¹ᵁ U) ⊤ h :=
      Scheme.Hom.comp_appLE P m U ⊤ _
    show (Scheme.ΓSpecIso (.of R)).hom ((P ≫ m).appLE U ⊤ h f) = _
    rw [e]
    rfl
  · unfold pointValue
    rw [dif_neg h, dif_neg (show ¬⊤ ≤ P ⁻¹ᵁ m ⁻¹ᵁ U from h)]

/-- The values of a restriction. -/
theorem evalHom_res (P : Spec (.of R) ⟶ X) {U U' : X.Opens} (i : U' ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ U')
    (f : Γ(X, U)) : evalHom P h (X.presheaf.map (homOfLE i).op f) =
      evalHom P (h.trans ((Opens.map P.base).map (homOfLE i)).le) f := by
  show (Scheme.ΓSpecIso (.of R)).hom ((X.presheaf.map (homOfLE i).op ≫ P.appLE U' ⊤ h).hom f) = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- A point of an affine open set is given by the values of the functions. -/
theorem specMap_evalHom (P : Spec (.of R) ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ P ⁻¹ᵁ U) : Spec.map (CommRingCat.ofHom (evalHom P h)) ≫ hU.fromSpec = P := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top] at e
  show Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, e, ← Category.assoc]
  have : Spec.map (Scheme.ΓSpecIso (.of R)).hom = (Spec (CommRingCat.of R)).isoSpec.hom :=
    (Scheme.isoSpec_Spec_hom _).symm
  rw [this, Iso.hom_inv_id, Category.id_comp]

/-- The values of the functions on an affine scheme at the point of a ring map. -/
theorem evalHom_specMap (φ : R →+* S) (h : ⊤ ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤)
    (s : Γ(Spec (.of R), ⊤)) : evalHom (Spec.map (CommRingCat.ofHom φ)) h s =
      φ ((Scheme.ΓSpecIso (.of R)).hom s) := by
  have e : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ h = (Spec.map (CommRingCat.ofHom φ)).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [evalHom, e, Scheme.ΓSpecIso_naturality]
  rfl

/-- A point at which a function has an invertible value lies in its basic open set. -/
theorem le_preimage_basicOpen (P : Spec (.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) {g : Γ(X, U)}
    (hg : IsUnit (evalHom P h g)) : ⊤ ≤ P ⁻¹ᵁ X.basicOpen g := by
  have hu : IsUnit ((P.appLE U ⊤ h).hom g) := by
    have h1 := hg.map (Scheme.ΓSpecIso (.of R)).inv.hom
    simpa [evalHom] using h1
  have h2 := Scheme.basicOpen_of_isUnit _ hu
  rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
    ← Scheme.preimage_basicOpen] at h2
  exact h2.ge.trans inf_le_right

/-- A function is invertible at the points of its basic open set. -/
theorem isUnit_evalHom (P : Spec (.of R) ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U)
    {g : Γ(X, U)} (hg : ⊤ ≤ P ⁻¹ᵁ X.basicOpen g) : IsUnit (evalHom P h g) := by
  have := hU.isLocalization_basicOpen g
  have h1 := (IsLocalization.Away.algebraMap_isUnit g (S := Γ(X, X.basicOpen g))).map (evalHom P hg)
  rwa [show evalHom P hg (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) = evalHom P h g from
    evalHom_res P (X.basicOpen_le g) hg g] at h1

/-- The values at a point after a change of the ring. -/
theorem pointValue_specMap_comp (φ : R →+* S) (P : Spec (.of R) ⟶ X) {U : X.Opens}
    (h : ⊤ ≤ P ⁻¹ᵁ U) (f : Γ(X, U)) :
    pointValue (Spec.map (CommRingCat.ofHom φ) ≫ P) f = φ (pointValue P f) := by
  have h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ P) ⁻¹ᵁ U := fun x _ =>
    h (show (Spec.map (CommRingCat.ofHom φ)) x ∈ ⊤ from trivial)
  rw [pointValue_of_le h', pointValue_of_le h]
  have e := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ)) P U ⊤ ⊤ h le_top
  rw [evalHom, ← e]
  exact evalHom_specMap φ le_top (P.appLE U ⊤ h f)

end Points

section Functions

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The functions on `V` that are differentiable at `0`. -/
def functions : Subalgebra ℂ (V → ℂ) where
  carrier := {b | DifferentiableAt ℂ b 0}
  mul_mem' hb hc := hb.mul hc
  add_mem' hb hc := hb.add hc
  algebraMap_mem' c := differentiableAt_const c

variable {V}

/-- The value of such a function at `v`. -/
def value (v : V) : functions V →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) v).comp (functions V).val

/-- The value of such a function at `0`, with its derivative in the direction `v`. -/
def jet (v : V) : functions V →ₐ[ℂ] DualNumber ℂ where
  toFun b := (b.1 0, fderiv ℂ b.1 0 v)
  map_one' := TrivSqZeroExt.ext rfl (by
    change fderiv ℂ (fun _ : V => (1 : ℂ)) 0 v = 0
    rw [fderiv_fun_const]
    rfl)
  map_mul' b c := TrivSqZeroExt.ext rfl (by
    change fderiv ℂ (b.1 * c.1) 0 v = b.1 0 • fderiv ℂ c.1 0 v + MulOpposite.op (c.1 0) •
      fderiv ℂ b.1 0 v
    rw [fderiv_mul b.2 c.2, op_smul_eq_smul]
    rfl)
  map_zero' := TrivSqZeroExt.ext rfl (by
    change fderiv ℂ (fun _ : V => (0 : ℂ)) 0 v = 0
    rw [fderiv_fun_const]
    rfl)
  map_add' b c := TrivSqZeroExt.ext rfl (by
    change fderiv ℂ (b.1 + c.1) 0 v = fderiv ℂ b.1 0 v + fderiv ℂ c.1 0 v
    rw [fderiv_add b.2 c.2]
    rfl)
  commutes' c := TrivSqZeroExt.ext rfl (by
    change fderiv ℂ (fun _ : V => c) 0 v = 0
    rw [fderiv_fun_const]
    rfl)

/-- The point over `ℂ` of the family of all points of `V`. -/
abbrev point (v : V) : Spec (.of ℂ) ⟶ Spec (.of (functions V)) :=
  Spec.map (CommRingCat.ofHom (value v).toRingHom)

/-- The point over `ℂ[ε]` at `0` in the direction `v`. -/
abbrev vector (v : V) : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of (functions V)) :=
  Spec.map (CommRingCat.ofHom (jet v).toRingHom)

/-- A regular function near `0` on the spectrum of `functions V` is a quotient. -/
theorem exists_mul_eq {O : (Spec (.of (functions V))).Opens} (f : Γ(Spec (.of (functions V)), O))
    (h : ⊤ ≤ point (0 : V) ⁻¹ᵁ O) :
    ∃ b c : functions V, b.1 0 ≠ 0 ∧ (∀ v, b.1 v ≠ 0 → pointValue (point v) f * b.1 v = c.1 v) ∧
      ∀ v, pointValue (vector v) f * jet v b = jet v c := by
  let top := isAffineOpen_top (Spec (.of (functions V)))
  let x : Spec (.of (functions V)) := (point (0 : V)).base default
  obtain ⟨g, hgO, hg⟩ := top.exists_basicOpen_le (V := O) ⟨x, h (show default ∈ ⊤ from trivial)⟩
    trivial
  have := top.isLocalization_basicOpen g
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj g
    ((Spec (.of (functions V))).presheaf.map (homOfLE hgO).op f)
  have key {R : Type} [CommRing R] (φ : functions V →+* R)
      (hφ : IsUnit (φ ((Scheme.ΓSpecIso (.of (functions V))).hom g))) :
      pointValue (Spec.map (CommRingCat.ofHom φ)) f *
        φ ((Scheme.ΓSpecIso (.of (functions V))).hom g) ^ n =
        φ ((Scheme.ΓSpecIso (.of (functions V))).hom r) := by
    rw [← evalHom_specMap φ le_top g] at hφ
    have hP := le_preimage_basicOpen _ le_top hφ
    have hres (s : Γ(Spec (.of (functions V)), ⊤)) :
        evalHom (Spec.map (CommRingCat.ofHom φ)) hP
          (algebraMap _ Γ(_, (Spec (.of (functions V))).basicOpen g) s) =
        φ ((Scheme.ΓSpecIso (.of (functions V))).hom s) :=
      (evalHom_res _ ((Spec (.of (functions V))).basicOpen_le g) hP s).trans
        (evalHom_specMap φ le_top s)
    have h1 := congrArg (evalHom (Spec.map (CommRingCat.ofHom φ)) hP) hr
    rw [map_mul, map_pow, hres, hres, evalHom_res] at h1
    rw [pointValue_of_le]
    exact h1
  have hg' : ⊤ ≤ point (0 : V) ⁻¹ᵁ (Spec (.of (functions V))).basicOpen g := fun y _ => by
    have hy : y = default := @Subsingleton.elim (PrimeSpectrum ℂ) _ y _
    rw [hy]
    exact hg
  set G : functions V := (Scheme.ΓSpecIso (.of (functions V))).hom g
  set R : functions V := (Scheme.ΓSpecIso (.of (functions V))).hom r
  have h0 : IsUnit (value (0 : V) G) :=
    (evalHom_specMap (value (0 : V)).toRingHom le_top g) ▸ isUnit_evalHom _ top le_top hg'
  refine ⟨G ^ (n + 1), R * G, pow_ne_zero _ h0.ne_zero, fun v hv => ?_, fun v => ?_⟩
  · have h1 := key (value v).toRingHom (isUnit_iff_ne_zero.2
      ((pow_ne_zero_iff n.succ_ne_zero).1 hv))
    change _ * value v (G ^ (n + 1)) = value v (R * G)
    rw [map_mul, map_pow, pow_succ, ← _root_.mul_assoc]
    exact congrArg (· * value v G) h1
  · have h1 := key (jet v).toRingHom (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h0)
    rw [map_mul, map_pow, pow_succ, ← _root_.mul_assoc]
    exact congrArg (· * jet v G) h1

/-- **Regular functions are differentiable along such a family of points.** Let `m` be a morphism
to a scheme from the spectrum of the ring of functions on `V` that are differentiable at `0`.  A
regular function near the point of `m` at `0` is differentiable at `0` along the points of `m`, and
its derivative in the direction `v` is the coefficient of `ε` in its value at the `ℂ[ε]`-point for
`v`. -/
theorem exists_hasFDerivAt {X : Scheme.{0}} (m : Spec (.of (functions V)) ⟶ X) {U : X.Opens}
    (f : Γ(X, U)) (h : ⊤ ≤ (point (0 : V) ≫ m) ⁻¹ᵁ U) :
    ∃ D : V →L[ℂ] ℂ, (∀ v, D v = (pointValue (vector v ≫ m) f).snd) ∧
      HasFDerivAt (fun v => pointValue (point v ≫ m) f) D 0 := by
  simp only [pointValue_comp]
  obtain ⟨b, c, hb, hbc, hj⟩ := exists_mul_eq (m.app U f) h
  set F : V → ℂ := fun v => pointValue (point v) (m.app U f) with hF
  have hev : ∀ᶠ v in 𝓝 (0 : V), b.1 v ≠ 0 := b.2.continuousAt.eventually_ne hb
  have hFd : DifferentiableAt ℂ F 0 := by
    refine (DifferentiableAt.mul c.2 (DifferentiableAt.inv b.2 hb)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with v hv
    exact (eq_mul_inv_iff_mul_eq₀ hv).2 (hbc v hv)
  refine ⟨fderiv ℂ F 0, fun v => ?_, hFd.hasFDerivAt⟩
  have hmul : jet v ⟨F, hFd⟩ * jet v b = jet v c := by
    rw [← map_mul]
    refine TrivSqZeroExt.ext (hbc 0 hb) ?_
    change fderiv ℂ (F * b.1) 0 v = fderiv ℂ c.1 0 v
    rw [Filter.EventuallyEq.fderiv_eq]
    filter_upwards [hev] with v hv
    exact hbc v hv
  have hu : IsUnit (jet v b) := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 hb)
  have := hu.mul_right_cancel (hmul.trans (hj v).symm)
  exact congrArg TrivSqZeroExt.snd this

end Functions

section Families

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : Over (Spec (.of ℂ))}

variable (V) in
/-- The spectrum of the functions differentiable at `0`, over `ℂ`. -/
abbrev base : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions V))))

/-- The point of `base V` at `v`. -/
def pointOver (v : V) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ base V :=
  Over.homMk (point v) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl)

/-- The point of `base V` over `ℂ[ε]` at `0` in the direction `v`. -/
def vectorOver (v : V) : dualNumberPoint ℂ ⟶ base V :=
  Over.homMk (vector v) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (jet v).comp_algebraMap)

/-- A family of points in an affine open set whose functions are differentiable at `0` is a morphism
from `base V`. -/
theorem exists_family {U : G.left.Opens} (hU : IsAffineOpen U)
    (P : V → (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)) (hP : ∀ v, ⊤ ≤ (P v).left ⁻¹ᵁ U)
    (hd : ∀ f : Γ(G.left, U), DifferentiableAt ℂ (fun v => pointValue (P v).left f) 0) :
    ∃ J : base V ⟶ G, (∀ v, pointOver v ≫ J = P v) ∧ ∀ (t : dualNumberPoint ℂ ⟶ G) (v : V),
      (∀ f : Γ(G.left, U), pointValue t.left f =
        (pointValue (P 0).left f, fderiv ℂ (fun v => pointValue (P v).left f) 0 v)) →
      vectorOver v ≫ J = t := by
  let j : Γ(G.left, U) →+* functions V :=
    (RingHom.pi fun v => evalHom (P v).left (hP v)).codRestrict (functions V) fun f => by
      have := hd f
      simp only [pointValue_of_le (hP _)] at this
      exact this
  let J : Spec (.of (functions V)) ⟶ G.left := Spec.map (CommRingCat.ofHom j) ≫ hU.fromSpec
  have hpt (v : V) : point v ≫ J = (P v).left := by
    rw [← specMap_evalHom (P v).left hU (hP v), ← Category.assoc, ← Spec.map_comp]
    rfl
  have hJ : J ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions V))) := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (J ≫ G.hom)
    rw [← hψ]
    congr 1
    ext c v
    have h1 : Spec.map (ψ ≫ CommRingCat.ofHom (value v).toRingHom) = Spec.map (𝟙 (.of ℂ)) := by
      rw [Spec.map_comp, hψ, ← Category.assoc, hpt, Spec.map_id]
      exact (P v).w
    exact congrArg (fun φ => φ.hom c) (Spec.map_injective h1)
  refine ⟨Over.homMk J hJ, fun v => Over.OverMorphism.ext (hpt v), fun t v ht =>
    Over.OverMorphism.ext ?_⟩
  have htU : ⊤ ≤ t.left ⁻¹ᵁ U := by
    by_contra h
    have h1 := congrArg TrivSqZeroExt.fst (ht 1)
    rw [pointValue, dif_neg h, pointValue_of_le (hP 0), map_one] at h1
    exact zero_ne_one h1
  rw [← specMap_evalHom t.left hU htU]
  change vector v ≫ J = _
  rw [← Category.assoc, ← Spec.map_comp]
  refine congrArg (Spec.map · ≫ hU.fromSpec) (CommRingCat.hom_ext (RingHom.ext fun f => ?_))
  have hf : (j f).1 = fun v => pointValue (P v).left f :=
    funext fun v => (pointValue_of_le (hP v) f).symm
  change ((j f).1 0, fderiv ℂ (j f).1 0 v) = evalHom t.left htU f
  rw [hf, ← pointValue_of_le htU, ht]

end Families

section Uniqueness

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : Over (Spec (.of ℂ))} [GrpObj G]
  [IsCommMonObj G] {d : V → tangentSpace G} {e e' : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)}

omit [NormedSpace ℂ V] in
/-- The exponential map sends `0` to `0`. -/
theorem toMul_map_zero (e : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)) :
    (e 0).toMul = η[G] := by
  rw [map_zero, toMul_zero, MonObj.one_eq_one]

/-- The translation `x ↦ P + x` of the group scheme by a complex point. -/
def translation (P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ G) : G ⟶ G := (toUnit G ≫ P) * 𝟙 G

omit [IsCommMonObj G] in
theorem comp_translation (P Q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ G) : Q ≫ translation P = P * Q := by
  rw [translation, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (Q ≫ toUnit G) (𝟙 _), Category.id_comp]

omit [IsCommMonObj G] in
theorem le_preimage_translation {P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ G} {U : G.left.Opens}
    (h : ⊤ ≤ P.left ⁻¹ᵁ U) : ⊤ ≤ η[G].left ⁻¹ᵁ (translation P).left ⁻¹ᵁ U := by
  have h1 : η[G] ≫ translation P = P := by
    rw [comp_translation, MonObj.one_eq_one, _root_.mul_one]
  rwa [← h1] at h

omit [IsCommMonObj G] in
/-- A homomorphism along which regular functions are differentiable at `0` has this property at
every vector. -/
theorem hasFDerivAt_of_zero {φ : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)} {v₀ : V}
    {U : G.left.Opens} {f : Γ(G.left, U)} {D : V →L[ℂ] ℂ}
    (h : HasFDerivAt
      (fun v => pointValue (φ v).toMul.left ((translation (φ v₀).toMul).left.app U f)) D 0) :
    HasFDerivAt (fun v => pointValue (φ v).toMul.left f) D v₀ := by
  have h1 : HasFDerivAt (fun v => pointValue (φ (v₀ + v)).toMul.left f) D 0 := by
    refine h.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp only
    rw [← pointValue_comp, map_add, toMul_add, ← comp_translation]
    rfl
  rw [← add_zero v₀]
  exact (hasFDerivAt_comp_add_left (f := fun v => pointValue (φ v).toMul.left f) v₀).1 h1

/-- **The exponential map is holomorphic**: a regular function is differentiable along it wherever
it is defined. -/
theorem differentiableAt (he : IsExponentialMap d e) {v : V} {U : G.left.Opens}
    (h : ⊤ ≤ (e v).toMul.left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    DifferentiableAt ℂ (fun w => pointValue (e w).toMul.left f) v := by
  obtain ⟨D, -, hD⟩ := he ((translation (e v).toMul).left.app U f) (le_preimage_translation h)
  exact (hasFDerivAt_of_zero hD).differentiableAt

omit [NormedSpace ℂ V] [GrpObj G] [IsCommMonObj G] in
/-- A map to the complex points stays in an open set near a vector where its constant functions are
continuous along the map. -/
theorem eventually_of_continuousAt {φ : V → (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)} {v : V}
    {U : G.left.Opens} (h : ⊤ ≤ (φ v).left ⁻¹ᵁ U)
    (hc : ContinuousAt (fun w => pointValue (φ w).left (1 : Γ(G.left, U))) v) :
    ∀ᶠ w in 𝓝 v, ⊤ ≤ (φ w).left ⁻¹ᵁ U := by
  have h1 : pointValue (φ v).left (1 : Γ(G.left, U)) = 1 := by rw [pointValue_of_le h, map_one]
  filter_upwards [hc.eventually_ne (h1.trans_ne one_ne_zero)] with w hw
  by_contra hU
  exact hw (dif_neg hU)

/-- Near a vector the exponential map stays in an open set. -/
theorem eventually_le_preimage (he : IsExponentialMap d e) {v : V} {U : G.left.Opens}
    (h : ⊤ ≤ (e v).toMul.left ⁻¹ᵁ U) : ∀ᶠ w in 𝓝 v, ⊤ ≤ (e w).toMul.left ⁻¹ᵁ U :=
  eventually_of_continuousAt h (differentiableAt he h 1).continuousAt

/-- The value of a function at the point `0` over `ℂ[ε]` has no part in `ε`. -/
theorem snd_pointValue_one {U : G.left.Opens} (h : ⊤ ≤ η[G].left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    (pointValue (1 : dualNumberPoint ℂ ⟶ G).left f).snd = 0 := by
  have e : (1 : dualNumberPoint ℂ ⟶ G).left =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ η[G].left := by
    rw [Hom.one_def]
    rfl
  rw [e, pointValue_specMap_comp _ _ h]
  rfl

/-- The spectrum of the dual numbers has one point. -/
instance : Subsingleton (PrimeSpectrum (DualNumber ℂ)) := by
  have h (p : PrimeSpectrum (DualNumber ℂ)) :
      p.asIdeal = Ideal.span {(DualNumber.eps : DualNumber ℂ)} := by
    refine ((DualNumber.isMaximal_span_singleton_eps).eq_of_le p.isPrime.ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem]
    exact p.isPrime.mem_of_pow_mem 2 (by rw [pow_two, DualNumber.eps_mul_eps]; exact zero_mem _)
  exact ⟨fun p q => PrimeSpectrum.ext ((h p).trans (h q).symm)⟩

omit [IsCommMonObj G] in
/-- A tangent vector lies in every open set around `0`. -/
theorem le_preimage_tangent (t : tangentSpace G) {U : G.left.Opens} (h : ⊤ ≤ η[G].left ⁻¹ᵁ U) :
    ⊤ ≤ t.1.left ⁻¹ᵁ U := by
  have ht : (dualNumberPoint.closed ℂ).left ≫ t.1.left = η[G].left :=
    congrArg (·.left) (t.2.trans (MonObj.one_eq_one (M := G)).symm)
  rw [← ht] at h
  intro x _
  let y : Spec (.of ℂ) := default
  have hx : x = (dualNumberPoint.closed ℂ).left y :=
    @Subsingleton.elim (PrimeSpectrum (DualNumber ℂ)) _ _ _
  rw [hx]
  exact h (show y ∈ ⊤ from trivial)

omit [IsCommMonObj G] in
/-- The value at `0` of a function is that at a tangent vector for `ε = 0`. -/
theorem fst_pointValue_tangent (t : tangentSpace G) {U : G.left.Opens} (h : ⊤ ≤ η[G].left ⁻¹ᵁ U)
    (f : Γ(G.left, U)) : (pointValue t.1.left f).fst = pointValue η[G].left f := by
  have ht : (dualNumberPoint.closed ℂ).left ≫ t.1.left = η[G].left :=
    congrArg (·.left) (t.2.trans (MonObj.one_eq_one (M := G)).symm)
  rw [← ht]
  exact (pointValue_specMap_comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom _
    (le_preimage_tangent t h) f).symm

/-- An exponential map as a family of points near `0`. -/
theorem exists_family_of_isExponentialMap (he : IsExponentialMap d e) {U : G.left.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ η[G].left ⁻¹ᵁ U) :
    ∃ J : base V ⟶ G, (∀ᶠ v in 𝓝 0, pointOver v ≫ J = (e v).toMul) ∧
      ∀ v, vectorOver v ≫ J = (d v).1 := by
  classical
  let P (v : V) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ G :=
    if ⊤ ≤ (e v).toMul.left ⁻¹ᵁ U then (e v).toMul else η[G]
  have hP (v : V) : ⊤ ≤ (P v).left ⁻¹ᵁ U := by
    by_cases hv : ⊤ ≤ (e v).toMul.left ⁻¹ᵁ U
    · rwa [show P v = (e v).toMul from if_pos hv]
    · rwa [show P v = η[G] from if_neg hv]
  have hPe : ∀ᶠ v in 𝓝 0, P v = (e v).toMul :=
    (eventually_le_preimage he (v := 0) (by rwa [toMul_map_zero])).mono fun v hv => if_pos hv
  have hPf (f : Γ(G.left, U)) :
      (fun v => pointValue (P v).left f) =ᶠ[𝓝 0] fun v => pointValue (e v).toMul.left f :=
    hPe.mono fun v hv => by dsimp only; rw [hv]
  obtain ⟨J, hJ, hJ'⟩ := exists_family hU P hP fun f => by
    obtain ⟨D, -, hD⟩ := he f h
    exact hD.differentiableAt.congr_of_eventuallyEq (hPf f)
  refine ⟨J, hPe.mono fun v hv => (hJ v).trans hv, fun v => hJ' _ _ fun f => ?_⟩
  obtain ⟨D, hD, hD'⟩ := he f h
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_pointValue_tangent _ h]
    change _ = pointValue (P 0).left f
    rw [hPe.self_of_nhds, toMul_map_zero]
  · rw [← hD, ← hD'.fderiv, ← (hPf f).fderiv_eq]
    rfl

omit [IsCommMonObj G] in
variable (G) in
/-- The point `0` lies in an affine open set. -/
theorem exists_isAffineOpen : ∃ W : G.left.Opens, IsAffineOpen W ∧ ⊤ ≤ η[G].left ⁻¹ᵁ W := by
  let y : Spec (.of ℂ) := default
  obtain ⟨W, hW, h0, -⟩ := exists_isAffineOpen_mem_and_subset (X := G.left)
    (x := η[G].left y) (U := ⊤) trivial
  refine ⟨W, hW, fun x _ => ?_⟩
  have hx : x = y := @Subsingleton.elim (PrimeSpectrum ℂ) _ x _
  rw [hx]
  exact h0

/-- The differential of the difference of two exponential maps vanishes. -/
theorem hasFDerivAt_sub (he : IsExponentialMap d e) (he' : IsExponentialMap d e')
    {U : G.left.Opens} (h : ⊤ ≤ η[G].left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    HasFDerivAt (fun v => pointValue ((e - e') v).toMul.left f) (0 : V →L[ℂ] ℂ) 0 := by
  obtain ⟨W, hW, hW'⟩ := exists_isAffineOpen G
  obtain ⟨J, hJ, hJ'⟩ := exists_family_of_isExponentialMap he hW hW'
  obtain ⟨K, hK, hK'⟩ := exists_family_of_isExponentialMap he' hW hW'
  have hpt : ∀ᶠ v in 𝓝 0, pointOver v ≫ (J / K) = ((e - e') v).toMul := by
    filter_upwards [hJ, hK] with v hv hv'
    rw [GrpObj.comp_div, hv, hv']
    rfl
  have hvec (v : V) : vectorOver v ≫ (J / K) = 1 := by
    rw [GrpObj.comp_div, hJ', hK', div_self']
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt (J / K).left f (by
    have h1 : point (0 : V) ≫ (J / K).left = η[G].left :=
      congrArg (·.left) (hpt.self_of_nhds.trans (toMul_map_zero (e - e')))
    rwa [h1])
  have hD0 : D = 0 := by
    ext v
    rw [hD, show vector v ≫ (J / K).left = (1 : dualNumberPoint ℂ ⟶ G).left from
      congrArg (·.left) (hvec v), snd_pointValue_one h]
    rfl
  subst hD0
  refine hD'.congr_of_eventuallyEq (hpt.mono fun v hv => ?_)
  dsimp only
  rw [← hv]
  rfl

/-- **The exponential map is unique**: two homomorphisms with the same differential at `0` agree. -/
theorem eq_of_isExponentialMap (he : IsExponentialMap d e) (he' : IsExponentialMap d e') :
    e = e' := by
  have key {v : V} {U : G.left.Opens} (h : ⊤ ≤ ((e - e') v).toMul.left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
      HasFDerivAt (fun w => pointValue ((e - e') w).toMul.left f) (0 : V →L[ℂ] ℂ) v :=
    hasFDerivAt_of_zero (hasFDerivAt_sub he he' (le_preimage_translation h) _)
  obtain ⟨W, hW, hW'⟩ := exists_isAffineOpen G
  have h0 : ((e - e') 0).toMul = η[G] := toMul_map_zero (e - e')
  have hev : ∀ᶠ v in 𝓝 (0 : V), ⊤ ≤ ((e - e') v).toMul.left ⁻¹ᵁ W :=
    eventually_of_continuousAt (by rwa [h0]) (key (by rwa [h0]) 1).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hzero (v : V) (hv : v ∈ Metric.ball (0 : V) r) : (e - e') v = 0 := by
    have h1 (f : Γ(G.left, W)) : pointValue ((e - e') v).toMul.left f = pointValue η[G].left f := by
      rw [← h0]
      exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
        (f := fun v => pointValue ((e - e') v).toMul.left f) (convex_ball (0 : V) r).isPreconnected
        (fun w hw => (key (hball w hw) f).differentiableAt.differentiableWithinAt)
        (fun w hw => (key (hball w hw) f).fderiv) hv (Metric.mem_ball_self hr)
    have h2 : ((e - e') v).toMul = η[G] := by
      refine Over.OverMorphism.ext ?_
      rw [← specMap_evalHom ((e - e') v).toMul.left hW (hball v hv),
        ← specMap_evalHom η[G].left hW hW']
      congr 3
      ext f
      rw [← pointValue_of_le, ← pointValue_of_le, h1]
    rw [MonObj.one_eq_one] at h2
    exact h2
  refine sub_eq_zero.1 (AddMonoidHom.ext fun v => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / r)
  have hn0 : (0 : ℝ) < n := (div_nonneg (norm_nonneg v) hr.le).trans_lt hn
  have hv : (n : ℂ)⁻¹ • v ∈ Metric.ball (0 : V) r := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hn0]
    exact (div_lt_iff₀ hr).1 hn
  have hv' : v = n • ((n : ℂ)⁻¹ • v) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn0.ne'),
      one_smul]
  rw [hv', map_nsmul, hzero _ hv, smul_zero]
  rfl

/-- The exponential map after a linear change of the tangent space. -/
theorem comp_linear {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (he : IsExponentialMap d e)
    (α : W →L[ℂ] V) : IsExponentialMap (fun w => d (α w)) (e.comp (α : W →+ V)) := by
  intro U f h
  obtain ⟨D, hD, hD'⟩ := he f h
  rw [← map_zero α] at hD'
  exact ⟨D.comp α, fun w => hD (α w), hD'.comp (0 : W) α.hasFDerivAt⟩

end Uniqueness

end ComplementaryLemmas.ExponentialMap
