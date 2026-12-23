import Canon.ClassicalLanglands.DetCohomology
import Canon.ClassicalLanglands.DetCohomology.TwoTerm.Sanity
import Canon.ClassicalLanglands.ProjectiveLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Complex
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.RationalCurve
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Tests for the determinant of cohomology

Where a resolution exists the determinant line is free on it; for the zero module an acyclic
frame with differential `c` has coordinate `-1/c` times that of the empty frame; a scalar
automorphism `r` acts by `r` to the Euler characteristic; homotopic maps of frames are lifts of
one another; base change maps are pinned by their values and are not zero. For a vector bundle on
a smooth projective curve resolutions exist near every point, so the determinant line is a line
bundle with exactly one base change isomorphism along each map. On the projective line the
structure sheaf has a resolution of ranks `1` and `0`, whose coordinate trivialises the line.
-/

noncomputable section

namespace AlgebraicGeometry.DetCohomologySanity

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix
open AlgebraicGeometry.DetCohomology _root_.DetCohomology
open scoped ZeroObject


variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E E' E'' : (Total f S).Modules} {V : S.left.affineOpens}

/-- Restricting a frame to the same open gives the frame back. -/
theorem frame_restrict_self {W : S.left.Opens} (a : Frame E W) : a.restrict le_rfl = a := by
  cases a
  simp only [Frame.restrict, Frame.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, funext fun i => funext fun U => ?_, funext fun i => funext fun U => funext fun U' => ?_⟩
  · ext i j
    exact ConcreteCategory.congr_hom (S.left.presheaf.map_id (op W)) _
  · exact ConcreteCategory.congr_hom (E.presheaf.map_id (op (box f S U.1 W))) _
  · exact ConcreteCategory.congr_hom (E.presheaf.map_id (op (box f S (U.1 ⊓ U'.1) W))) _

/-- A resolution is quasi-isomorphic over its own open. -/
theorem isQuasiIso_self (a : Resolution E V) : a.toFrame.IsQuasiIso := by
  simpa only [frame_restrict_self] using a.isQuasiIso V le_rfl

/-- The transition scalar between two resolutions. -/
def scalar (a b : Resolution E V) : Γ(S.left, V.1) :=
  transition (isQuasiIso_self a).res (isQuasiIso_self b).res

theorem resFun_scalar {W : S.left.affineOpens} (h : W.1 ≤ V.1) (a b : Resolution E V) :
    resFun h (scalar a b) = scalar (a.restrict h) (b.restrict h) := by
  rcases subsingleton_or_nontrivial Γ(S.left, W.1) with hW | hW
  · exact Subsingleton.elim _ _
  · have : Nontrivial Γ(S.left, V.1) := (resFun h).domain_nontrivial
    exact eq_transition_of_isTransition (isQuasiIso_self (a.restrict h))
      (isQuasiIso_self (b.restrict h))
      ((isTransition_transition (isQuasiIso_self a) (isQuasiIso_self b)).restrict h)

/-- A section of the determinant line over an affine open is given freely by its value at any one
resolution there. -/
theorem bijective_value (a : Resolution E V) :
    Function.Bijective fun ω : Γ(detCohomology f S E, V.1) => value ω V le_rfl a := by
  have ha : a.restrict (le_refl V.1) = a := by
    have := frame_restrict_self a.toFrame
    cases a
    simp only [Resolution.restrict, Resolution.mk.injEq]
    exact this
  have key : ∀ (ω : sections E V.1) (W : S.left.affineOpens) (hW : W.1 ≤ V.1)
      (b : Resolution E W),
      ω.1 ⟨W, hW⟩ b = scalar (a.restrict hW) b * resFun hW (ω.1 ⟨V, le_rfl⟩ a) := by
    intro ω W hW b
    rw [ω.2.1 V W le_rfl hW a]
    exact eq_transition_mul (isQuasiIso_self (a.restrict hW)) (isQuasiIso_self b)
      fun δ hδ => ω.2.2 W hW _ b δ hδ
  constructor
  · intro ω ω' h
    refine Subtype.ext (funext₂ fun W b => ?_)
    exact (key ω W.1 W.2 b).trans (((congrArg (fun r => scalar (a.restrict W.2) b *
      resFun W.2 r) h)).trans (key ω' W.1 W.2 b).symm)
  · intro r
    refine ⟨show sections E V.1 from ⟨fun W b => scalar (a.restrict W.2) b * resFun W.2 r,
      fun W W' hW h b => ?_, fun W hW b b' δ hδ => ?_⟩, ?_⟩
    · rw [map_mul, resFun_scalar, Resolution.restrict_restrict, ← RingHom.comp_apply]
      congr 1
      simp only [resFun, ← CommRingCat.hom_comp, ← Functor.map_comp]
      rfl
    · show scalar (a.restrict hW) b' * resFun hW r =
        δ * (scalar (a.restrict hW) b * resFun hW r)
      rw [eq_transition_of_isTransition (isQuasiIso_self b) (isQuasiIso_self b') hδ, ← mul_assoc]
      refine congrArg (· * resFun hW r) ?_
      refine Eq.trans ?_ (mul_comm _ _)
      exact (transition_mul (isQuasiIso_self (a.restrict hW)).res (isQuasiIso_self b).res
        (isQuasiIso_self b').res).symm
    · show scalar (a.restrict le_rfl) a * resFun le_rfl r = r
      rw [ha, scalar, transition_self, one_mul]
      exact ConcreteCategory.congr_hom (S.left.presheaf.map_id (op V.1)) r

/-! ### Modules without sections -/

/-- A matrix with a left inverse is undone by it. -/
theorem mulVec_leftInverse {R : Type u} [CommRing R] {m n : ℕ} {g : Matrix (Fin n) (Fin m) R}
    {d : Matrix (Fin m) (Fin n) R} (h : g * d = 1) (x : Fin n → R) : g *ᵥ (d *ᵥ x) = x := by
  rw [mulVec_mulVec, h, one_mulVec]

/-- The frame of a matrix with zero cochains. -/
abbrev matrixFrame {W : S.left.Opens} {n₀ n₁ : ℕ}
    (d : Matrix (Fin n₁) (Fin n₀) Γ(S.left, W)) : Frame E W :=
  ⟨n₀, n₁, d, 0, 0⟩

/-- For a module without sections an invertible matrix is a resolution. -/
def matrixResolution (hE : ∀ A, Subsingleton Γ(E, A)) {n₀ n₁ : ℕ}
    (d : Matrix (Fin n₁) (Fin n₀) Γ(S.left, V.1)) (g : Matrix (Fin n₀) (Fin n₁) Γ(S.left, V.1))
    (h₁ : d * g = 1) (h₂ : g * d = 1) : Resolution E V where
  toFrame := matrixFrame d
  isQuasiIso W h := by
    have : ∀ A, Subsingleton Γ(E, A) := hE
    have e₁ : d.map (resFun h) * g.map (resFun h) = 1 := by rw [← Matrix.map_mul, h₁]; simp
    have e₂ : g.map (resFun h) * d.map (resFun h) = 1 := by rw [← Matrix.map_mul, h₂]; simp
    refine ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun x hx _ => ?_, fun c _ => ⟨0, mulVec_zero _, Subsingleton.elim _ _⟩,
      fun y _ _ => ⟨g.map (resFun h) *ᵥ y, ?_⟩, fun s _ => ⟨0, 0, Subsingleton.elim _ _⟩⟩
    · exact (mulVec_leftInverse e₂ x).symm.trans ((congrArg _ hx).trans (mulVec_zero _))
    · exact mulVec_leftInverse e₁ y

/-- The empty resolution of a module without sections. -/
def emptyResolution (hE : ∀ A, Subsingleton Γ(E, A)) : Resolution E V :=
  matrixResolution hE (0 : Matrix (Fin 0) (Fin 0) Γ(S.left, V.1)) 0 (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- The resolution by multiplication with an invertible function `c`. -/
def scaledResolution (hE : ∀ A, Subsingleton Γ(E, A)) (c c' : Γ(S.left, V.1)) (h : c * c' = 1) :
    Resolution E V :=
  matrixResolution hE (of fun _ _ => c : Matrix (Fin 1) (Fin 1) Γ(S.left, V.1))
    (of fun _ _ => c')
    (by ext i j; obtain rfl := Subsingleton.elim i j; simp [Matrix.mul_apply, h])
    (by ext i j; obtain rfl := Subsingleton.elim i j; simp [Matrix.mul_apply, mul_comm c', h])

/-- At the resolution `c : O → O` the coordinate is `-1/c` times that at the empty one. -/
theorem value_scaledResolution (hE : ∀ A, Subsingleton Γ(E, A)) {U : S.left.Opens}
    (ω : Γ(detCohomology f S E, U)) (hV : V.1 ≤ U) (c c' : Γ(S.left, V.1)) (h : c * c' = 1) :
    value ω V hV (scaledResolution hE c c' h) = -c' * value ω V hV (emptyResolution hE) :=
  (show sections E U from ω).2.2 V hV (emptyResolution hE) (scaledResolution hE c c' h) (-c')
    ⟨0, 0, fun (i : Fin 0) => (i.elim0 : Cochain₀ E V.1),
      ⟨Matrix.ext fun _ (i : Fin 0) => i.elim0, fun (i : Fin 0) => i.elim0,
        fun (i : Fin 0) => i.elim0⟩,
      TwoTermDetSanity.isTwoTermDet_fromZero c c' h⟩

/-- For a module without sections some section of the determinant line is one at the empty
resolution. -/
theorem exists_value_emptyResolution_eq_one (hE : ∀ A, Subsingleton Γ(E, A)) :
    ∃ ω : Γ(detCohomology f S E, V.1), value ω V le_rfl (emptyResolution hE) = 1 :=
  (bijective_value _).2 1

/-- A lone generator in degree one does not resolve a module without sections. -/
theorem not_isQuasiIso_degreeOne [Nontrivial Γ(S.left, V.1)] (hE : ∀ A, Subsingleton Γ(E, A)) :
    ¬ (matrixFrame (E := E) (0 : Matrix (Fin 1) (Fin 0) Γ(S.left, V.1))).IsQuasiIso := fun h => by
  have : ∀ A, Subsingleton Γ(E, A) := hE
  obtain ⟨x, hx⟩ := h.injective₁ (fun _ : Fin 1 => 1) 0 (Subsingleton.elim _ _)
  exact one_ne_zero ((congrFun hx 0).symm.trans (by simp [matrixFrame, mulVec, dotProduct]))

/-- A lone generator in degree zero does not resolve a module without sections. -/
theorem not_isQuasiIso_degreeZero [Nontrivial Γ(S.left, V.1)] (hE : ∀ A, Subsingleton Γ(E, A)) :
    ¬ (matrixFrame (E := E) (0 : Matrix (Fin 0) (Fin 1) Γ(S.left, V.1))).IsQuasiIso := fun h => by
  have : ∀ A, Subsingleton Γ(E, A) := hE
  exact one_ne_zero (congrFun (h.injective₀ (fun _ : Fin 1 => 1) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)) 0)

/-- Multiplication by two and by one on `O` are not compatible through the identity. -/
theorem not_isLift_differentials {W : S.left.Opens} {c c' : Γ(S.left, W)} (hc : c ≠ c')
    (t : Fin 1 → Cochain₀ E W) :
    ¬ IsLift (matrixFrame (E := E) (of fun _ _ => c : Matrix (Fin 1) (Fin 1) Γ(S.left, W)))
      (matrixFrame (of fun _ _ => c' : Matrix (Fin 1) (Fin 1) Γ(S.left, W))) 1 1 t := fun h =>
  hc (by simpa [matrixFrame] using (congrFun (congrFun h.comm 0) 0).symm)

/-! ### Maps of frames and functoriality -/

/-- A matrix `s` in degree `-1` moves the identity of a frame to a lift of it, with homotopy the
cochains of the columns of `s`. -/
theorem isLift_of_homotopy {W : S.left.Opens} {a : Frame E W} (ha : a.IsQuasiIso)
    (s : Matrix (Fin a.rank₀) (Fin a.rank₁) Γ(S.left, W)) :
    IsLift a a (1 + s * a.d) (1 + a.d * s) fun j => combination₀ a.gen₀ fun i => s i j where
  comm := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  deg₀ i := by
    have e : (fun j => (1 + s * a.d : Matrix (Fin a.rank₀) (Fin a.rank₀) Γ(S.left, W)) j i) =
        Pi.single i 1 + fun j => ∑ l, a.d l i • s j l := by
      funext j
      simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, eq_comm, mul_comm]
    rw [combination₀_eq, e, map_add, ofColumns_single, combination₀_eq]
    congr 1
    rw [show (fun j => ∑ l, a.d l i • s j l) = ∑ l, a.d l i • fun j => s j l from
      funext fun j => by simp [Finset.sum_apply], map_sum]
    simp only [map_smul, ← combination₀_eq]
    rw [combination₀_eq (fun j => combination₀ a.gen₀ fun i => s i j)]
    simp [ofColumns, Module.Basis.constr_apply_fintype]
  deg₁ i := by
    have e : (fun j => (1 + a.d * s : Matrix (Fin a.rank₁) (Fin a.rank₁) Γ(S.left, W)) j i) = Pi.single i 1 + a.d *ᵥ fun l => s l i := by
      funext j
      simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, eq_comm, mulVec, dotProduct]
    rw [combination₁_eq, e, map_add, ofColumns_single, ← combination₁_eq]
    congr 1
    have := congrArg Subtype.val (ha.approx.comm fun l => s l i)
    rw [coe_cechDiff, a.coe_approx_ψ₁ ha.cocycle ha.comm] at this
    simpa [combination₀_eq] using this.symm

/-- The identity induces the identity. -/
theorem detCohomologyMap_refl : detCohomologyMap (Iso.refl E) = 𝟙 (detCohomology f S E) := by
  refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun ω => ?_
  refine Subtype.ext (funext₂ fun W a => congrArg ((show sections E U from ω).1 W) ?_)
  exact Resolution.ext rfl rfl HEq.rfl HEq.rfl HEq.rfl

/-- Composites induce composites. -/
theorem detCohomologyMap_trans (e : E ≅ E') (e' : E' ≅ E'') :
    detCohomologyMap (e ≪≫ e') = detCohomologyMap e ≫ detCohomologyMap e' := by
  refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun ω => ?_
  refine Subtype.ext (funext₂ fun W a => congrArg ((show sections E U from ω).1 W) ?_)
  exact Resolution.ext rfl rfl HEq.rfl HEq.rfl HEq.rfl

/-- A multiple of a standard vector combines cochains of degree zero to that multiple. -/
theorem combination₀_smul_one {W : S.left.Opens} {n : ℕ} (gen : Fin n → Cochain₀ E W)
    (r : Γ(S.left, W)) (i : Fin n) :
    combination₀ gen (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, W))) j i) = r • gen i := by
  rw [combination₀_eq, show (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, W))) j i) =
    r • Pi.single i 1 by funext j; simp [Pi.single_apply, Matrix.one_apply, eq_comm],
    map_smul, ofColumns_single]

/-- A multiple of a standard vector combines cochains of degree one to that multiple. -/
theorem combination₁_smul_one {W : S.left.Opens} {n : ℕ} (gen : Fin n → Cochain₁ E W)
    (r : Γ(S.left, W)) (i : Fin n) :
    combination₁ gen (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, W))) j i) = r • gen i := by
  rw [combination₁_eq, show (fun j => (r • (1 : Matrix (Fin n) (Fin n) Γ(S.left, W))) j i) =
    r • Pi.single i 1 by funext j; simp [Pi.single_apply, Matrix.one_apply, eq_comm],
    map_smul, ofColumns_single]

/-- An automorphism that is multiplication by `r` over `X × V` multiplies the coordinate at a
resolution of ranks `n₀`, `n₁` by `r ^ n₀ / r ^ n₁`. -/
theorem value_detCohomologyMap_scalar (e : E ≅ E) {U : S.left.Opens}
    (ω : Γ(detCohomology f S E, U)) (hV : V.1 ≤ U) (a : Resolution E V)
    (r r' : Γ(S.left, V.1)) (hr : r * r' = 1)
    (he : ∀ (A : X.Opens) (m : Γ(E, box f S A V.1)), e.inv.app (box f S A V.1) m = act r' m) :
    value ((detCohomologyMap e).app U ω) V hV a =
      r ^ a.rank₀ * r' ^ a.rank₁ * value ω V hV a := by
  refine (show sections E U from ω).2.2 V hV a (a.map e.symm) _
    ⟨(r • (1 : Matrix (Fin a.rank₀) (Fin a.rank₀) Γ(S.left, V.1))),
      (r • (1 : Matrix (Fin a.rank₁) (Fin a.rank₁) Γ(S.left, V.1))), 0, ⟨?_, fun i => ?_, fun i => ?_⟩, ?_⟩
  · show a.d * (r • (1 : Matrix (Fin a.rank₀) (Fin a.rank₀) Γ(S.left, V.1))) =
      (r • (1 : Matrix (Fin a.rank₁) (Fin a.rank₁) Γ(S.left, V.1))) * a.d
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · refine (combination₀_smul_one _ r i).trans (Eq.trans ?_
      (add_eq_left.2 (by funext A; simp [combination₀, act])).symm)
    funext A
    show r • e.inv.app _ (a.gen₀ i A) = _
    rw [he, act_eq_smul, ← mul_smul, hr, one_smul]
  · refine (combination₁_smul_one _ r i).trans (Eq.trans ?_
      (add_eq_left.2 (by funext A A'; simp [differential])).symm)
    funext A A'
    show r • e.inv.app _ (a.gen₁ i A A') = _
    rw [he, act_eq_smul, ← mul_smul, hr, one_smul]
  · have h := TwoTermDetSanity.isTwoTermDet_of_iso a.d a.d
      (r • (1 : Matrix (Fin a.rank₀) (Fin a.rank₀) Γ(S.left, V.1))) (r • 1) (r' • 1)
      (by simp)
      (by simp [IsUnit.of_mul_eq_one r' hr |>.pow _])
      (by rw [smul_mul_smul_comm, mul_one, hr, one_smul])
    simp only [det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact h

/-- The sign change of a module acts on its determinant of cohomology by the parity of its Euler
characteristic. -/
theorem value_detCohomologyMap_neg {U : S.left.Opens} (ω : Γ(detCohomology f S E, U))
    (hV : V.1 ≤ U) (a : Resolution E V) :
    value ((detCohomologyMap ⟨-𝟙 E, -𝟙 E, by simp, by simp⟩).app U ω) V hV a =
      (-1) ^ (a.rank₀ + a.rank₁) * value ω V hV a := by
  rw [value_detCohomologyMap_scalar _ ω hV a (-1) (-1) (by simp) (fun A m => ?_), pow_add]
  change (-𝟙 E : E ⟶ E).app _ m = act (-1) m
  rw [act_eq_smul, neg_one_smul]
  rfl

/-! ### Base change -/

/-- A base change map has determined values at every resolution whose pullback resolves. -/
theorem isDetBaseChange_value_unique {S' : Over (Spec (.of k))} {φ : S' ⟶ S}
    {β β' : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) (hβ' : IsDetBaseChange φ E β') {U : S.left.Opens}
    (ω : Γ(detCohomology f S E, U)) (hV : V.1 ≤ U) {V' : S'.left.affineOpens}
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V)
    (ha : (a.toFrame.pullback φ h).IsQuasiIso)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V') :
    value (U := φ.left ⁻¹ᵁ U) ((((Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv
      _ _) β).app U ω) V' (h.trans fun _ hx => hV hx) b =
      value (U := φ.left ⁻¹ᵁ U) ((((Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv
        _ _) β').app U ω) V' (h.trans fun _ hx => hV hx) b := by
  rcases subsingleton_or_nontrivial Γ(S'.left, V'.1) with hs | hs
  · exact Subsingleton.elim _ _
  · have hd := isTransition_transition ha (isQuasiIso_self b)
    rw [hβ U ω V hV V' h a b _ hd, hβ' U ω V hV V' h a b _ hd]

/-- The zero map is not a base change map. -/
theorem not_isDetBaseChange_zero {S' : Over (Spec (.of k))} (φ : S' ⟶ S)
    (hE : ∀ A, Subsingleton Γ(E, A))
    (hE' : ∀ A, Subsingleton Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, A))
    {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) [Nontrivial Γ(S'.left, V'.1)] :
    ¬ IsDetBaseChange φ E 0 := by
  intro hβ
  obtain ⟨ω, hω⟩ := exists_value_emptyResolution_eq_one (V := V) hE
  have := hβ V.1 ω V le_rfl V' h (emptyResolution hE) (emptyResolution hE') 1
    ⟨0, 0, fun (i : Fin 0) => i.elim0,
      ⟨Matrix.ext fun _ (i : Fin 0) => i.elim0, fun (i : Fin 0) => i.elim0,
        fun (i : Fin 0) => i.elim0⟩,
      TwoTermDetSanity.isTwoTermDet_id _⟩
  rw [hω, map_one, one_mul, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at this
  exact zero_ne_one this

/-- Quasi-isomorphy of frames of modules without sections depends on the differential alone. -/
theorem isQuasiIso_of_subsingleton {S' : Over (Spec (.of k))} {E' : (Total f S').Modules}
    {W : S'.left.Opens} {n₀ n₁ : ℕ} {d : Matrix (Fin n₁) (Fin n₀) Γ(S'.left, W)}
    {a : Frame E' W} (hE : ∀ A, Subsingleton Γ(E', A)) (h₀ : a.rank₀ = n₀) (h₁ : a.rank₁ = n₁)
    (hd : a.d = (d.submatrix (Fin.cast h₁) (Fin.cast h₀)))
    (hinj : ∀ x, d *ᵥ x = 0 → x = 0) (hsur : ∀ y, ∃ x, d *ᵥ x = y) : a.IsQuasiIso := by
  have : ∀ A, Subsingleton Γ(E', A) := hE
  subst h₀ h₁
  simp only [Fin.cast_refl, submatrix_id_id] at hd
  subst hd
  exact ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun x hx _ => hinj x hx, fun c _ => ⟨0, mulVec_zero _, Subsingleton.elim _ _⟩,
    fun y _ _ => hsur y, fun s _ => ⟨0, 0, Subsingleton.elim _ _⟩⟩

/-- For a module without sections a frame is quasi-isomorphic exactly when its differential is
bijective. -/
theorem isQuasiIso_iff_bijective {W : S.left.Opens} (hE : ∀ A, Subsingleton Γ(E, A))
    (a : Frame E W) : a.IsQuasiIso ↔ Function.Bijective (a.d *ᵥ ·) := by
  have : ∀ A, Subsingleton Γ(E, A) := hE
  refine ⟨fun h => ⟨fun x y hxy => sub_eq_zero.1 (h.injective₀ (x - y) ?_ (Subsingleton.elim _ _)),
    fun y => h.injective₁ y 0 (Subsingleton.elim _ _)⟩,
    fun h => isQuasiIso_of_subsingleton hE rfl rfl (d := a.d) (by simp)
      (fun x hx => h.1 (hx.trans (mulVec_zero _).symm)) h.2⟩
  rw [mulVec_sub, sub_eq_zero]
  exact hxy

/-- A transition between frames of a module without sections is one for any module without
sections with the same differentials. -/
theorem isTransition_of_subsingleton {E₁ : (Total f S).Modules} {W : S.left.Opens}
    (hE₁ : ∀ A, Subsingleton Γ(E₁, A)) (a b : Frame E W) (δ : Γ(S.left, W))
    (h : IsTransition a b δ) :
    IsTransition (matrixFrame (E := E₁) a.d) (matrixFrame b.d) δ := by
  have : ∀ A, Subsingleton Γ(E₁, A) := hE₁
  obtain ⟨f₀, f₁, t, ⟨hc, -, -⟩, hd⟩ := h
  exact ⟨f₀, f₁, 0, ⟨hc, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, hd⟩

/-- For the zero module a base change map along the identity exists. -/
theorem exists_isDetBaseChange (hE : ∀ A, Subsingleton Γ(E, A))
    (hE' : ∀ A, Subsingleton Γ((Scheme.Modules.pullback (totalMap f (𝟙 S))).obj E, A)) :
    ∃ β, IsDetBaseChange (𝟙 S) E β := by
  let P := (Scheme.Modules.pullback (totalMap f (𝟙 S))).obj E
  let fam : ∀ U : S.left.Opens, sections E U → Family P U := fun U ω W b =>
    scalar (emptyResolution hE') b * ω.1 W (emptyResolution hE)
  have hemp : ∀ (E₁ : (Total f S).Modules) (hE₁ : ∀ A, Subsingleton Γ(E₁, A))
      (W W' : S.left.affineOpens) (h : W'.1 ≤ W.1),
      (emptyResolution (V := W) hE₁).restrict h = emptyResolution (V := W') hE₁ := by
    intro E₁ hE₁ W W' h
    simp only [Resolution.restrict, emptyResolution, matrixResolution, Resolution.mk.injEq]
    exact Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun (i : Fin 0) => i.elim0))
      (heq_of_eq (funext fun (i : Fin 0) => i.elim0)) (heq_of_eq (funext fun (i : Fin 0) => i.elim0))
  have hfam : ∀ U ω, fam U ω ∈ sections P U := by
    refine fun U ω => ⟨fun W W' hW h b => ?_, fun W hW b b' δ hδ => ?_⟩
    · show resFun h (scalar _ b * ω.1 ⟨W, hW⟩ _) =
        scalar _ (b.restrict h) * ω.1 ⟨W', _⟩ _
      rw [map_mul, resFun_scalar, hemp _ hE', ω.2.1 W W' hW h, hemp _ hE]
    · show scalar _ b' * _ = δ * (scalar _ b * _)
      rw [eq_transition_of_isTransition (isQuasiIso_self b) (isQuasiIso_self b') hδ, ← mul_assoc]
      refine congrArg (· * _) (Eq.trans ?_ (mul_comm _ _))
      exact (transition_mul (isQuasiIso_self (emptyResolution hE')).res (isQuasiIso_self b).res
        (isQuasiIso_self b').res).symm
  let Φ : detCohomology f S E ⟶ (Scheme.Modules.pushforward (𝟙 S : S ⟶ S).left).obj
      (detCohomology f S P) :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          (AddMonoidHom.mk' (fun ω : sections E U.unop =>
              (show sections P U.unop from ⟨fam U.unop ω, hfam U.unop ω⟩))
            fun ω η => Subtype.ext (funext₂ fun W b => mul_add _ _ _))
        naturality := fun _ _ _ => rfl }
      fun U r (ω : sections E U.unop) => Subtype.ext (funext₂ fun W b => by
        show scalar _ b * (resFun W.2 r * ω.1 W _) = resFun W.2 r * (scalar _ b * ω.1 W _)
        ring)⟩
  refine ⟨((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm Φ, ?_⟩
  intro U ω W hW W' h a b δ hδ
  rw [Equiv.apply_symm_apply]
  show scalar (emptyResolution hE') b *
      (show sections E U from ω).1 ⟨W', _⟩ (emptyResolution hE) = _
  rcases subsingleton_or_nontrivial Γ(S.left, W'.1) with hs | hs
  · exact Subsingleton.elim _ _
  have hl : (𝟙 S : S ⟶ S).left.appLE W.1 W'.1 h = S.left.presheaf.map (homOfLE h).op := by
    simp [Scheme.Hom.appLE]
    exact Category.id_comp _
  have ha' : ((a.toFrame.pullback (𝟙 S) h)).IsQuasiIso := by
    refine (isQuasiIso_iff_bijective hE' _).2 ?_
    have e := (isQuasiIso_iff_bijective hE _).1 (a.isQuasiIso W' h)
    simp only [Frame.pullback, hl]
    exact e
  have e₁ : (show sections E U from ω).1 ⟨W', h.trans hW⟩ (a.restrict h) =
      scalar (emptyResolution hE) (a.restrict h) *
        (show sections E U from ω).1 ⟨W', h.trans hW⟩ (emptyResolution hE) :=
    (show sections E U from ω).2.2 W' _ _ _ _ (isTransition_transition _ _)
  have e₂ : value ω W hW a = (show sections E U from ω).1 ⟨W, hW⟩ a := rfl
  have e₃ : (show sections E U from ω).1 ⟨W', h.trans hW⟩ (a.restrict h) =
      (𝟙 S : S ⟶ S).left.appLE W.1 W'.1 h (value ω W hW a) := by
    rw [e₂, hl]
    exact ((show sections E U from ω).2.1 W W' hW h a).symm
  have e₄ : scalar (emptyResolution hE) (a.restrict h) =
      transition (isQuasiIso_self (emptyResolution (V := W') hE')).res ha'.res := by
    refine eq_transition_of_isTransition _ _ ?_
    have := isTransition_of_subsingleton (E₁ := P) hE' _ _ _
      (isTransition_transition (isQuasiIso_self (emptyResolution (V := W') hE))
        (isQuasiIso_self (a.restrict h)))
    obtain ⟨f₀, f₁, t, ⟨hc, -, -⟩, hd⟩ := this
    have hsub : ∀ A, Subsingleton Γ(P, A) := hE'
    have hd' : (a.toFrame.pullback (𝟙 S) h).d = (a.restrict h).d := by
      simp only [Frame.pullback, Resolution.restrict, Frame.restrict, hl]
      rfl
    refine ⟨f₀, f₁, 0, ⟨?_, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, ?_⟩
    · rw [hd']; exact hc
    · rw [hd']; exact hd
  rw [eq_transition_of_isTransition ha' (isQuasiIso_self b) hδ, ← e₃, e₁, e₄, ← mul_assoc]
  refine congrArg (· * _) (Eq.trans ?_ (mul_comm _ _))
  exact (transition_mul (isQuasiIso_self (emptyResolution (V := W') hE')).res ha'.res
    (isQuasiIso_self b).res).symm

/-! ### The point -/

variable (k) in
/-- The zero module on the product of the point with itself. -/
def pointZero : (Total (𝟙 (Spec (.of k))) (Over.mk (𝟙 (Spec (.of k))))).Modules :=
  0

theorem subsingleton_of_isZero {Y : Scheme.{u}} {M : Y.Modules} (h : IsZero M) (A : Y.Opens) :
    Subsingleton Γ(M, A) := by
  have h0 : 𝟙 M = 0 := h.eq_of_src _ _
  exact subsingleton_of_forall_eq 0 fun m => congrArg (fun θ : M ⟶ M => θ.app A m) h0

theorem subsingleton_pointZero (A) : Subsingleton Γ(pointZero k, A) :=
  subsingleton_of_isZero (isZero_zero _) A

variable (k) in
/-- On the point the zero module has a base change map along the identity. -/
theorem exists_isDetBaseChange_pointZero : ∃ β, IsDetBaseChange (𝟙 _) (pointZero k) β :=
  exists_isDetBaseChange subsingleton_pointZero
    (subsingleton_of_isZero (Functor.map_isZero _ (isZero_zero _)))

variable (k) in
/-- The whole point, as an affine open. -/
def pointTop : (Over.mk (𝟙 (Spec (.of k)))).left.affineOpens :=
  ⟨⊤, isAffineOpen_top (Spec (.of k))⟩

/-- On the point, the determinant of cohomology of zero has a section that is `1` at the empty
resolution and `-1/2` at the resolution by multiplication with two. -/
theorem pointZero_value [CharZero k] :
    ∃ (c' : Γ((Over.mk (𝟙 (Spec (.of k)))).left, (pointTop k).1)) (h : (1 + 1) * c' = 1)
      (ω : Γ(detCohomology (𝟙 _) _ (pointZero k), (pointTop k).1)),
      value ω (pointTop k) le_rfl (emptyResolution subsingleton_pointZero) = 1 ∧
        value ω (pointTop k) le_rfl
          (scaledResolution subsingleton_pointZero (1 + 1) c' h) = -c' := by
  let i : k →+* Γ((Over.mk (𝟙 (Spec (.of k)))).left, (pointTop k).1) :=
    (Scheme.ΓSpecIso (.of k)).inv.hom
  have h : (1 + 1) * i 2⁻¹ = 1 := by
    rw [one_add_one_eq_two, ← map_ofNat i 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  obtain ⟨ω, hω⟩ := exists_value_emptyResolution_eq_one (V := pointTop k) subsingleton_pointZero
  exact ⟨_, h, ω, hω, by rw [value_scaledResolution _ ω le_rfl, hω, mul_one]⟩


/-! ### The structure sheaf over a point -/

section StructureSheaf

variable {T : Over (Spec (.of k))}

variable (T) in
/-- The structure sheaf of the product of the point with a base. -/
abbrev pointUnit : (Total (𝟙 (Spec (.of k))) T).Modules :=
  SheafOfModules.unit (Total (𝟙 (Spec (.of k))) T).ringCatSheaf

/-- An open of the point is empty or everything. -/
theorem point_opens (U : (Spec (CommRingCat.of k)).Opens) : U = ⊥ ∨ U = ⊤ := by
  rcases (U : Set (Spec (CommRingCat.of k))).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact .inl (SetLike.coe_injective h)
  · have : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact .inr (top_unique fun y _ => Subsingleton.elim x y ▸ hx)

/-- Sections over the product with the empty open vanish. -/
theorem subsingleton_box_bot {U : (Spec (CommRingCat.of k)).Opens} (hU : U = ⊥)
    (W : T.left.Opens) :
    Subsingleton Γ(pointUnit T, box (𝟙 _) T U W) := by
  subst hU
  have h : box (𝟙 (Spec (.of k))) T ⊥ W = ⊥ := bot_unique fun x hx => hx.1.elim
  rw [h]
  exact inferInstanceAs (Subsingleton Γ(Total (𝟙 (Spec (.of k))) T, ⊥))

/-- Over the whole point the functions on the base are the functions on the product. -/
theorem bijective_appLE_top (W : T.left.Opens) :
    Function.Bijective ((pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W
      (box (𝟙 _) T ⊤ W) (box_le_preimage ⊤ W)) := by
  have h : box (𝟙 (Spec (.of k))) T ⊤ W = pullback.snd (𝟙 (Spec (.of k))) T.hom ⁻¹ᵁ W :=
    le_antisymm (fun x hx => hx.2) fun x hx => ⟨trivial, hx⟩
  have : IsIso ((pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W
      (box (𝟙 _) T ⊤ W) (box_le_preimage ⊤ W)) := by
    rw [Scheme.Hom.appLE]
    have : IsIso (homOfLE (box_le_preimage (f := 𝟙 (Spec (.of k))) (S := T) ⊤ W)).op := by
      rw [show homOfLE (box_le_preimage (f := 𝟙 (Spec (.of k))) (S := T) ⊤ W) = eqToHom h from rfl]
      infer_instance
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

variable (T) in
/-- The frame `O → 0` of the structure sheaf, generated by the section one. -/
abbrev unitFrame (W : T.left.Opens) : Frame (pointUnit T) W :=
  ⟨1, 0, 0, fun _ U => (1 : Γ(Total (𝟙 (Spec (.of k))) T, box (𝟙 _) T U.1 W)), Fin.elim0⟩

/-- The structure sheaf over a point is resolved by one generator in degree zero. -/
theorem isQuasiIso_unitFrame (W : T.left.Opens) : (unitFrame T W).IsQuasiIso := by
  have hc : ∀ (x : Fin 1 → Γ(T.left, W)) (U : (Spec (.of k)).affineOpens),
      combination₀ (unitFrame T W).gen₀ x U =
        (pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W (box (𝟙 _) T U.1 W)
          (box_le_preimage U.1 W) (x 0) := fun x U =>
    (Fin.sum_univ_one _).trans
      (mul_one ((pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W (box (𝟙 _) T U.1 W)
        (box_le_preimage U.1 W) (x 0) : Γ(Total (𝟙 (Spec (.of k))) T, box (𝟙 _) T U.1 W)))
  let top : (Spec (CommRingCat.of k)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine ⟨fun j => j.elim0, fun i => ?_, fun x _ hx => ?_, fun c _ => ?_,
    fun y _ _ => ⟨0, funext fun j => j.elim0⟩, fun s hs => ⟨0, 0, ?_⟩⟩
  · funext U U'
    refine Eq.trans (sub_eq_zero.2 ?_) (Finset.sum_empty).symm
    exact (map_one ((Total (𝟙 (Spec (.of k))) T).presheaf.map (homOfLE _).op).hom).trans
      (map_one ((Total (𝟙 (Spec (.of k))) T).presheaf.map (homOfLE _).op).hom).symm
  · have h0 : (pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W (box (𝟙 _) T ⊤ W)
        (box_le_preimage ⊤ W) (x 0) = 0 := (hc x top).symm.trans (congrFun hx top)
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact (bijective_appLE_top W).1 (h0.trans (map_zero _).symm)
  · obtain ⟨r, hr⟩ := (bijective_appLE_top W).2 (c top)
    refine ⟨fun _ => r, funext fun j => j.elim0, funext fun U => ?_⟩
    obtain ⟨U, hA⟩ := U
    rcases point_opens U with rfl | rfl
    · exact (subsingleton_box_bot rfl W).elim _ _
    · exact (hc _ _).trans hr
  · funext U U'
    refine Eq.trans ?_ (show _ = _ from
      (congrArg₂ (· + ·) (Finset.sum_empty (f := fun i : Fin 0 => _))
        ((congrArg₂ (· - ·) (map_zero _) (map_zero _)).trans (sub_zero _))).trans (add_zero _)).symm
    obtain ⟨U, hA⟩ := U
    obtain ⟨U', hA'⟩ := U'
    rcases point_opens U with rfl | rfl
    · exact (subsingleton_box_bot (bot_inf_eq _) W).elim _ _
    rcases point_opens U' with rfl | rfl
    · exact (subsingleton_box_bot (inf_bot_eq _) W).elim _ _
    have h := hs ⟨⊤, hA⟩ ⟨⊤, hA⟩ ⟨⊤, hA⟩
    have h2 := congrArg (resSec (pointUnit T) (B := box (𝟙 _) T (⊤ ⊓ ⊤) W)
      (box_mono (by simp) le_rfl)) h
    simp only [map_add, resSec_resSec] at h2
    have h3 := add_eq_left.1 h2.symm
    change ((pointUnit T).presheaf.map (homOfLE _).op) _ = 0 at h3
    rw [show (homOfLE _).op = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id] at h3
    exact h3

/-- The resolution `O → 0` of the structure sheaf over a point. -/
def unitResolution (V : T.left.affineOpens) : Resolution (pointUnit T) V where
  toFrame := unitFrame T V.1
  isQuasiIso W h := by
    convert isQuasiIso_unitFrame (T := T) W.1
    refine Frame.ext rfl rfl (heq_of_eq (funext fun j => j.elim0)) (heq_of_eq ?_) (heq_of_eq ?_)
    · funext i U
      exact map_one ((Total (𝟙 (Spec (.of k))) T).presheaf.map (homOfLE _).op).hom
    · exact funext fun j => j.elim0

/-- The determinant of cohomology of the structure sheaf over a point is free on its coordinate at
`O → 0`, on which the sign change of the sheaf acts by `-1`. -/
theorem pointUnit_value (V : T.left.affineOpens) :
    Function.Bijective
        (fun ω : Γ(detCohomology (𝟙 _) T (pointUnit T), V.1) =>
          value ω V le_rfl (unitResolution V)) ∧
      ∀ ω : Γ(detCohomology (𝟙 _) T (pointUnit T), V.1),
        value ((detCohomologyMap ⟨-𝟙 (pointUnit T), -𝟙 _, by simp, by simp⟩).app V.1 ω) V le_rfl
          (unitResolution V) = -value ω V le_rfl (unitResolution V) :=
  ⟨bijective_value _, fun ω => by
    rw [value_detCohomologyMap_neg]
    simp [unitResolution]⟩

end StructureSheaf

section Curve

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f] {S' : Over (Spec (.of k))}

/-- For a vector bundle on a smooth projective curve resolutions exist near every point. -/
theorem exists_resolution_near (hE : E.IsVectorBundle) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) :=
  exists_resolution_curve hE x

/-- For a vector bundle on a smooth projective curve the determinant of cohomology is a line
bundle, with exactly one base change isomorphism along each map of bases. -/
theorem isInvertible_and_existsUnique (hE : E.IsVectorBundle) (φ : S' ⟶ S) :
    Scheme.Modules.IsInvertible (detCohomology f S E) ∧
      ∃! β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ≅
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E),
        IsDetBaseChange φ E β.hom :=
  ⟨isInvertible_detCohomology_curve hE, existsUnique_isDetBaseChange_curve hE φ⟩

end Curve

/-! ### The projective line -/

section ProjectiveLine

open ClassicalLanglands.CurveBridge

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over the point the structure sheaf of the projective line is resolved with Euler
characteristic one. -/
theorem exists_resolution_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ a : Resolution (totalUnit (projectiveLine k).hom)
        (⟨⊤, isAffineOpen_top (Spec (.of k))⟩ : (specBase k).left.affineOpens),
      a.rank₀ = 1 ∧ a.rank₁ = 0 := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  let D : ProjectiveChartData (projectiveLine k).hom := projectiveSpaceChartData 1 k
  have hr : (projectiveLine.chart k 0).opensRange = D.chart (0 : Fin 2) := by
    change (Spec.map (projectiveLine.chartEquiv k 0).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 k) (MvPolynomial.X 0) (coordinate_mem 1 k 0) one_pos).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    rfl
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))) := inferInstance
  have : Nonempty (D.chart (0 : Fin 2)) :=
    ⟨⟨projectiveLine.chart k 0 z, hr ▸ ⟨z, rfl⟩⟩⟩
  refine exists_unitResolution _ (bijective_appTop_of_universallyClosed _)
    ⟨_, D.isAffineOpen_chart (0 : Fin 2)⟩ ⟨_, D.isAffineOpen_chart (1 : Fin 2)⟩ ?_
    (t := D.ratio (0 : Fin 2) (1 : Fin 2)) (s := D.ratio (1 : Fin 2) (0 : Fin 2)) ?_
    (D.basicOpen_ratio _ _) ?_
  · refine le_antisymm le_top (D.iSup_chart.ge.trans (iSup_le fun j => ?_))
    change Fin 2 at j
    fin_cases j
    exacts [le_sup_left, le_sup_right]
  · exact (D.ratio_mul (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)).trans
      ((congrArg _ (D.ratio_self (0 : Fin 2))).trans (map_one _))
  · refine eq_top_iff.2 ((D.closure_eq_top (0 : Fin 2)).ge.trans (Subring.closure_le.2 ?_))
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact Subring.subset_closure (.inl ⟨c, rfl⟩)
    · change Fin 2 at j
      fin_cases j
      · exact D.ratio_self (0 : Fin 2) ▸ one_mem _
      · exact Subring.subset_closure (.inr rfl)

/-- On the complex projective line, a smooth projective curve, `H⁰(O) = ℂ` and `H¹(O) = 0`: the
determinant line of `O` over the point is free on its coordinate at a resolution of ranks `1` and
`0`, and the sign change of `O` acts on it by `-1`. -/
theorem projectiveLine_value :
    IsSmoothProjectiveCurve (projectiveLine ℂ).hom ∧
      ∃ a : Resolution (totalUnit (projectiveLine ℂ).hom)
          (⟨⊤, isAffineOpen_top (Spec (.of ℂ))⟩ : (specBase ℂ).left.affineOpens),
        a.rank₀ = 1 ∧ a.rank₁ = 0 ∧
          (Function.Bijective fun ω : Γ(detCohomology (projectiveLine ℂ).hom (specBase ℂ)
            (totalUnit (projectiveLine ℂ).hom), ⊤) => value ω _ le_rfl a) ∧
          ∀ ω : Γ(detCohomology (projectiveLine ℂ).hom (specBase ℂ)
              (totalUnit (projectiveLine ℂ).hom), ⊤),
            value ((detCohomologyMap
              ⟨-𝟙 (totalUnit (projectiveLine ℂ).hom), -𝟙 _, by simp, by simp⟩).app ⊤ ω) _ le_rfl a =
              -value ω _ le_rfl a := by
  obtain ⟨a, h₀, h₁⟩ := exists_resolution_projectiveLine ℂ
  refine ⟨projectiveLine.isSmoothProjectiveCurve_hom ℂ, a, h₀, h₁, bijective_value a, fun ω => ?_⟩
  rw [value_detCohomologyMap_neg, h₀, h₁]
  simp

end ProjectiveLine

end AlgebraicGeometry.DetCohomologySanity


end
