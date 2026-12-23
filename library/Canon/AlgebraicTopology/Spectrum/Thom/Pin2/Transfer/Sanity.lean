import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Circle
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.ContinuousAction
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.FiniteCover
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Identity
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Pin2
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Transfer
import Canon.Models.ThomHPCellsF2
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.FiberBundle.Trivialization

universe w v u t

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace Unitary

/-- `ρ(gh)x = ρ(g)(ρ(h)x)`. -/
theorem transferSanity_ρ_mul_apply {Γ : Type t} [Monoid Γ] (X : Action TopCat.{t} Γ) (g h : Γ)
    (x : X.V) : (X.ρ (g * h)).hom x = (X.ρ g).hom ((X.ρ h).hom x) := by
  rw [map_mul]; rfl

/-- `ρ(1)x = x`. -/
theorem transferSanity_ρ_one_apply {Γ : Type t} [Monoid Γ] (X : Action TopCat.{t} Γ) (x : X.V) :
    (X.ρ 1).hom x = x := by
  rw [map_one]; rfl

/-- The class of `x` in `X/Γ`. -/
def transferSanityOrbitMk {Γ : Type t} [Group Γ] (X : Action TopCat.{t} Γ) (x : X.V) :
    Unitary.orbitQuotient X :=
  Quot.mk _ x

/-- Two points have the same class in `X/Γ` iff they lie in one orbit. -/
theorem transferSanityOrbitMk_eq_iff {Γ : Type t} [Group Γ] (X : Action TopCat.{t} Γ)
    (x y : X.V) :
    transferSanityOrbitMk X x = transferSanityOrbitMk X y ↔ ∃ g, (X.ρ g).hom x = y := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact hab
    | refl a => exact ⟨1, transferSanity_ρ_one_apply X a⟩
    | symm a b _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g⁻¹, by
        rw [← hg, ← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply]⟩
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨g, rfl⟩ := ih₁
      obtain ⟨k, rfl⟩ := ih₂
      exact ⟨k * g, transferSanity_ρ_mul_apply X k g a⟩
  · rintro ⟨g, rfl⟩
    exact Quot.sound ⟨g, rfl⟩

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

/-- Degenerate: for `G = ⊥` only the constant curve exists, so `lieAlgebra ⊥ = ⊥`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem lieAlgebra_bot : lieAlgebra (⊥ : Subgroup (unitary A)) = ⊥ := by
  ext X
  rw [Submodule.mem_bot]
  constructor
  · rintro ⟨γ, -, h⟩
    have hc : (fun t => ((γ t : unitary A) : A)) = fun _ => 1 := by
      funext t
      rw [Subgroup.mem_bot.mp (γ t).2, OneMemClass.coe_one]
    rw [hc] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (1 : A))
  · rintro rfl
    exact zero_mem _

/-- `G` acts on the `G`-space `𝔤` by `X ↦ gXg⋆` in `A`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointSpace_ρ_apply (G : Subgroup (unitary A)) (g : G) (X : (adjointSpace G).V) :
    ((show lieAlgebra G from ((adjointSpace G).ρ g).hom X) : A) =
      ((g : unitary A) : A) * (show lieAlgebra G from X) * star ((g : unitary A) : A) :=
  (mul_assoc _ _ _).symm

/-- Degenerate: for `G = ⊥` the `G`-space `𝔤` is a point.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointSpace_bot_subsingleton :
    Subsingleton (adjointSpace (⊥ : Subgroup (unitary A))).V := by
  have h (X : lieAlgebra (⊥ : Subgroup (unitary A))) : (X : A) = 0 :=
    (Submodule.eq_bot_iff _).1 lieAlgebra_bot (X : A) X.2
  exact ⟨fun X Y => Subtype.ext ((h X).trans (h Y).symm)⟩

section Bundle

open MonoidalCategory

variable (G : Subgroup (unitary A)) (P : Action TopCat.{t} G)

/-- The point `[p, X]` of `Ad(P)`. -/
def transferSanityAdMk (p : P.V) (X : lieAlgebra G) : adjointBundle G P :=
  transferSanityOrbitMk (P ⊗ adjointSpace G) (p, X)

omit [NormedAlgebra ℝ A] in
/-- The quotient `P/G` used here is the object part of the orbit space functor of `G`-spaces. -/
theorem orbitQuotient_eq_orbitSpace : orbitQuotient P = Action.orbitSpace.obj P := rfl

/-- `P ×_G 𝔤` is the balanced product of `P` with the `G`-space `𝔤`. -/
theorem adjointBundle_eq_balancedProduct :
    adjointBundle G P = Action.balancedProduct P (adjointSpace G) := rfl

/-- The projection is the map of orbit spaces induced by the first projection, at each point. -/
theorem adjointBundleProj_mk (p : P.V) (X : lieAlgebra G) :
    adjointBundleProj G P (transferSanityAdMk G P p X) = transferSanityOrbitMk P p := rfl

/-- Degenerate: the adjoint bundle of an empty `G`-space is empty.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundle_isEmpty [IsEmpty P.V] : IsEmpty (adjointBundle G P) :=
  ⟨fun x => Quot.ind (β := fun _ => False) (fun a => isEmptyElim a.1) x⟩

/-- `Ad(P) → P/G` is surjective (through the zero section).
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleProj_surjective : Function.Surjective (adjointBundleProj G P) := fun b =>
  Quot.ind (β := fun b => ∃ v, adjointBundleProj G P v = b)
    (fun p => ⟨transferSanityAdMk G P p 0, rfl⟩) b

/-- The zero section is a section of `adjointBundleProj`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleZero_comp_proj :
    adjointBundleZero G P ≫ adjointBundleProj G P = 𝟙 _ :=
  TopCat.ext (Quot.ind fun _ => rfl)

/-- The zero section sends `[p]` to `[p, 0]`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleZero_mk (p : P.V) :
    adjointBundleZero G P (transferSanityOrbitMk P p) = transferSanityAdMk G P p 0 :=
  rfl

/-- The fibrewise scalar action is a map over `P/G`: `adjointBundleSMul c ≫ adjointBundleProj =
adjointBundleProj`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_comp_proj (c : ℝ) :
    adjointBundleSMul G P c ≫ adjointBundleProj G P = adjointBundleProj G P :=
  TopCat.ext (Quot.ind fun _ => rfl)

/-- Degenerate scalar: `0 · v` is the zero of the fibre of `v`, `adjointBundleSMul 0 =
adjointBundleProj ≫ adjointBundleZero`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_zero :
    adjointBundleSMul G P 0 = adjointBundleProj G P ≫ adjointBundleZero G P :=
  TopCat.ext (Quot.ind fun a => congrArg (Quot.mk _)
    (Prod.ext rfl (zero_smul ℝ (show lieAlgebra G from a.2))))

variable {G P} (hP : ∀ (g : G) (x : P.V), (P.ρ g).hom x = x → g = 1)
include hP

/-- For `G` acting freely on `P`, the fibre of `Ad(P)` over `[p]` is `𝔤`: `X ↦ [p, X]` is a
bijection onto it.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundle_fibre (p : P.V) :
    Function.Bijective (fun X : lieAlgebra G => (⟨transferSanityAdMk G P p X, rfl⟩ :
      {v : adjointBundle G P // adjointBundleProj G P v = transferSanityOrbitMk P p})) := by
  constructor
  · intro X Y h
    obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff _ _ _).1 (congrArg Subtype.val h)
    have h1 : (P.ρ g).hom p = p := congrArg Prod.fst hg
    have h2 : ((adjointSpace G).ρ g).hom X = Y := congrArg Prod.snd hg
    obtain rfl := hP g p h1
    rw [← h2]
    exact (transferSanity_ρ_one_apply (adjointSpace G) X).symm
  · rintro ⟨v, hv⟩
    induction v using Quot.ind with
    | mk a =>
      obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff _ a.1 p).1 hv
      refine ⟨((adjointSpace G).ρ g).hom a.2, Subtype.ext ?_⟩
      change transferSanityOrbitMk _ (p, _) = transferSanityOrbitMk _ a
      rw [← hg]
      exact (Quot.sound ⟨g, rfl⟩).symm

/-- For `G` acting freely on `P`, `X ↦ [p, X]` is `ℝ`-linear into the fibre of `Ad(P)` over `[p]`:
`[p, X] + [p, Y] = [p, X + Y]` and `c · [p, X] = [p, cX]`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundle_mk_linear (p : P.V) (c : ℝ) (X Y : lieAlgebra G) :
    adjointBundleAdd G P hP (transferSanityAdMk G P p X) (transferSanityAdMk G P p Y) rfl =
        transferSanityAdMk G P p (X + Y) ∧
      adjointBundleSMul G P c (transferSanityAdMk G P p X) = transferSanityAdMk G P p (c • X) := by
  refine ⟨?_, rfl⟩
  unfold adjointBundleAdd
  generalize_proofs hE
  obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff (P ⊗ adjointSpace G) _ (p, X)).1
    (Quot.out_eq (transferSanityAdMk G P p X))
  obtain ⟨g', hg'⟩ := (transferSanityOrbitMk_eq_iff (P ⊗ adjointSpace G) _ (p, Y)).1
    (Quot.out_eq (transferSanityAdMk G P p Y))
  have hq := hE.choose_spec
  have hg1 : (P.ρ g).hom (Quot.out (transferSanityAdMk G P p X)).1 = p := congrArg Prod.fst hg
  have hg2 : adjointRep G g (Quot.out (transferSanityAdMk G P p X)).2 = X := congrArg Prod.snd hg
  have hg'1 : (P.ρ g').hom (Quot.out (transferSanityAdMk G P p Y)).1 = p := congrArg Prod.fst hg'
  have hg'2 : adjointRep G g' (Quot.out (transferSanityAdMk G P p Y)).2 = Y :=
    congrArg Prod.snd hg'
  have hfree : g * hE.choose = g' := by
    have h : (P.ρ (g'⁻¹ * (g * hE.choose))).hom (Quot.out (transferSanityAdMk G P p Y)).1 =
        (Quot.out (transferSanityAdMk G P p Y)).1 := by
      have e := congrArg (P.ρ g'⁻¹).hom hg'1
      rw [← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply] at e
      rw [transferSanity_ρ_mul_apply, transferSanity_ρ_mul_apply, hq, hg1]
      exact e.symm
    exact (inv_mul_eq_one.1 (hP _ _ h)).symm
  refine Quot.sound ⟨g, Prod.ext hg1 ?_⟩
  change adjointRep G g (_ + adjointRep G hE.choose _) = X + Y
  rw [map_add, hg2]
  refine congrArg (X + ·) ?_
  have hm := LinearMap.congr_fun (map_mul (adjointRep G) g hE.choose)
    (Quot.out (transferSanityAdMk G P p Y)).2
  rw [hfree] at hm
  exact hm.symm.trans hg'2

/-- For `G` acting freely on `P`, fibrewise addition lands in the fibre of its first argument:
`proj (p + p') = proj p`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleProj_adjointBundleAdd (p p' : adjointBundle G P)
    (h : adjointBundleProj G P p = adjointBundleProj G P p') :
    adjointBundleProj G P (adjointBundleAdd G P hP p p' h) = adjointBundleProj G P p := by
  conv_rhs => rw [← Quot.out_eq p]
  rfl

/-- For `G` acting freely on `P`, the zero section is the additive unit of each fibre:
`v + 0_{proj v} = v`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleAdd_zero (v : adjointBundle G P)
    (h : adjointBundleProj G P v =
      adjointBundleProj G P (adjointBundleZero G P (adjointBundleProj G P v))) :
    adjointBundleAdd G P hP v (adjointBundleZero G P (adjointBundleProj G P v)) h = v := by
  have hz : adjointBundleZero G P (adjointBundleProj G P v) =
      transferSanityAdMk G P (Quot.out v).1 0 :=
    (congrArg (fun w => adjointBundleZero G P (adjointBundleProj G P w)) (Quot.out_eq v)).symm
  obtain ⟨k, hk⟩ := (transferSanityOrbitMk_eq_iff (P ⊗ adjointSpace G) _ _).1
    ((Quot.out_eq (adjointBundleZero G P (adjointBundleProj G P v))).trans hz)
  have hk2 : ((adjointSpace G).ρ k).hom
      (Quot.out (adjointBundleZero G P (adjointBundleProj G P v))).2 = (0 : lieAlgebra G) :=
    congrArg Prod.snd hk
  have h0 : (Quot.out (adjointBundleZero G P (adjointBundleProj G P v))).2 =
      (0 : lieAlgebra G) := by
    have e := congrArg ((adjointSpace G).ρ k⁻¹).hom hk2
    rw [← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply] at e
    rw [e]
    exact map_zero (adjointRep G k⁻¹)
  unfold adjointBundleAdd
  generalize_proofs hE
  change Quot.mk _ ((Quot.out v).1, (show lieAlgebra G from (Quot.out v).2) + adjointRep G
    hE.choose (Quot.out (adjointBundleZero G P (adjointBundleProj G P v))).2) = v
  rw [h0, map_zero, add_zero]
  exact Quot.out_eq v

end Bundle

section Orbit

variable {G K : Subgroup (unitary A)}

omit [NormedAlgebra ℝ A] in
/-- `π : E/K → E/G` is surjective: each `G`-orbit is a union of `K`-orbits.
Catalogue: ht-con-transfer-map-between-thom-spectra-of-adjoint-bundles-for-g-h. -/
theorem orbitRestrictionMap_surjective (hK : K ≤ G) (E : Action TopCat.{t} G) :
    Function.Surjective (orbitRestrictionMap hK E) := fun y =>
  Quot.ind (β := fun y => ∃ x, orbitRestrictionMap hK E x = y)
    (fun x => ⟨transferSanityOrbitMk _ x, rfl⟩) y

omit [NormedAlgebra ℝ A] in
/-- For `K = G` (point fibre) `π : E/G → E/G` is bijective.
Catalogue: ht-con-transfer-map-between-thom-spectra-of-adjoint-bundles-for-g-h. -/
theorem orbitRestrictionMap_bijective_self (E : Action TopCat.{t} G) :
    Function.Bijective (orbitRestrictionMap (le_refl G) E) := by
  refine ⟨fun x y h => ?_, orbitRestrictionMap_surjective _ E⟩
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff E x y).1 h
      exact (transferSanityOrbitMk_eq_iff _ x y).2 ⟨g, hg⟩

end Orbit

end Unitary

namespace Quaternion

/-- The quaternion `i`. -/
def sanityI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def sanityJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

@[simp] theorem sanityI_re : sanityI.re = 0 := rfl
@[simp] theorem sanityI_imI : sanityI.imI = 1 := rfl
@[simp] theorem sanityI_imJ : sanityI.imJ = 0 := rfl
@[simp] theorem sanityI_imK : sanityI.imK = 0 := rfl
@[simp] theorem sanityJ_re : sanityJ.re = 0 := rfl
@[simp] theorem sanityJ_imI : sanityJ.imI = 0 := rfl
@[simp] theorem sanityJ_imJ : sanityJ.imJ = 1 := rfl
@[simp] theorem sanityJ_imK : sanityJ.imK = 0 := rfl

/-- The great circle `t ↦ cos t + sin t · u`. -/
def sanityCurve (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u

theorem sanityCurve_re (u : ℍ[ℝ]) (t : ℝ) :
    (sanityCurve u t).re = Real.cos t * 1 + Real.sin t * u.re := rfl
theorem sanityCurve_imI (u : ℍ[ℝ]) (t : ℝ) :
    (sanityCurve u t).imI = Real.cos t * 0 + Real.sin t * u.imI := rfl
theorem sanityCurve_imJ (u : ℍ[ℝ]) (t : ℝ) :
    (sanityCurve u t).imJ = Real.cos t * 0 + Real.sin t * u.imJ := rfl
theorem sanityCurve_imK (u : ℍ[ℝ]) (t : ℝ) :
    (sanityCurve u t).imK = Real.cos t * 0 + Real.sin t * u.imK := rfl

theorem sanityCurve_zero (u : ℍ[ℝ]) : sanityCurve u 0 = 1 := by
  ext <;> simp [sanityCurve_re, sanityCurve_imI, sanityCurve_imJ, sanityCurve_imK]

theorem sanityCurve_hasDerivAt (u : ℍ[ℝ]) : HasDerivAt (sanityCurve u) u 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).fun_add
    ((Real.hasDerivAt_sin 0).smul_const u)
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h
  exact h

theorem sanityCurve_mem (u : ℍ[ℝ]) (t : ℝ) (hu0 : u.re = 0)
    (hu1 : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) : sanityCurve u t ∈ unitary ℍ[ℝ] := by
  rw [Unitary.mem_iff]
  constructor <;> ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul] <;>
    rw [sanityCurve_re, sanityCurve_imI, sanityCurve_imJ, sanityCurve_imK, hu0] <;>
    first | ring1 | linear_combination (Real.sin t) ^ 2 * hu1 + Real.cos_sq_add_sin_sq t

/-- `cos t + sin t · u` as a curve in `SU(2)`, `u = ai + bj + ck` a unit. -/
def sanitySp1Curve (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (t : ℝ) :
    (⊤ : Subgroup (unitary ℍ[ℝ])) :=
  ⟨⟨sanityCurve ⟨0, a, b, c⟩ t, sanityCurve_mem ⟨0, a, b, c⟩ t rfl h⟩, trivial⟩

theorem sanity_mem_lieAlgebra_sp1 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (⟨0, a, b, c⟩ : ℍ[ℝ]) ∈ Unitary.lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) :=
  ⟨sanitySp1Curve a b c h, Subtype.ext (Subtype.ext (sanityCurve_zero ⟨0, a, b, c⟩)),
    sanityCurve_hasDerivAt _⟩

/-- Characterisation (`𝔰𝔲(2)` is the imaginary quaternions): `X ∈ Lie(SU(2)) ↔ re X = 0`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem mem_lieAlgebra_sp1_iff (X : ℍ[ℝ]) :
    X ∈ Unitary.lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) ↔ X.re = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ⟩
    have hs : HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (2 * inner ℝ (((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ])) X) 0 :=
      hγ.norm_sq.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [CStarRing.norm_coe_unitary])
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique hs
    rw [h0] at this
    simp [Quaternion.inner_def] at this
    linarith
  · intro hX
    have e : X = X.imI • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + X.imJ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        X.imK • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
      ext <;> simp [hX]
    rw [e]
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_) <;> exact sanity_mem_lieAlgebra_sp1 _ _ _ (by norm_num)

/-- `re : ℍ → ℝ` as a linear map. -/
def sanityRe : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `V` has rank 3, `dim 𝔰𝔲(2) = 3`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem finrank_lieAlgebra_sp1 :
    Module.finrank ℝ (Unitary.lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) = 3 := by
  have hk : Unitary.lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) = LinearMap.ker sanityRe := by
    ext X; rw [mem_lieAlgebra_sp1_iff, LinearMap.mem_ker]; exact Iff.rfl
  have h := LinearMap.finrank_range_add_finrank_ker sanityRe
  have hr : LinearMap.range sanityRe = ⊤ := LinearMap.range_eq_top.2 fun r => ⟨⟨r, 0, 0, 0⟩, rfl⟩
  rw [hr, finrank_top, Module.finrank_self, Quaternion.finrank_eq_four, ← hk] at h
  omega

/-- The circle `t ↦ cos t + sin t · i` in `Pin(2)`. -/
def sanityPin2Curve (t : ℝ) : pin2 :=
  ⟨⟨sanityCurve ⟨0, 1, 0, 0⟩ t,
      sanityCurve_mem ⟨0, 1, 0, 0⟩ t rfl (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1)⟩,
    Or.inl ⟨(sanityCurve_imJ _ t).trans (by simp), (sanityCurve_imK _ t).trans (by simp)⟩⟩

theorem sanityI_mem_lieAlgebra_pin2 : sanityI ∈ Unitary.lieAlgebra pin2 :=
  ⟨sanityPin2Curve, Subtype.ext (Subtype.ext (sanityCurve_zero ⟨0, 1, 0, 0⟩)),
    sanityCurve_hasDerivAt _⟩

/-- Test (`dim 𝔭𝔦𝔫(2) = 1`): `i ∈ Lie(Pin(2))` but `j ∉ Lie(Pin(2))`, although `j ∈ Pin(2)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem lieAlgebra_pin2_i_mem_j_not_mem :
    sanityI ∈ Unitary.lieAlgebra pin2 ∧ sanityJ ∉ Unitary.lieAlgebra pin2 := by
  refine ⟨sanityI_mem_lieAlgebra_pin2, ?_⟩
  rintro ⟨γ, h0, hγ⟩
  have hc : ∀ᶠ t in nhds (0 : ℝ), (((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])).re ≠ 0 :=
    (Quaternion.continuous_re.continuousAt.comp hγ.continuousAt).eventually_ne (by simp [h0])
  have hcomm : (fun t => ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ]) * sanityI -
      sanityI * ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])) =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [hc] with t ht
    rcases mem_pin2.1 (γ t).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, h1, h2]
    · exact absurd h1 ht
  have hd := (hγ.mul_const sanityI).sub (hγ.const_mul sanityI)
  have := congrArg QuaternionAlgebra.imK
    (hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq hcomm))
  norm_num [re_mul, imI_mul, imJ_mul, imK_mul] at this

/-- Test (`V_{Pin(2)} = λ`): `Ad(q)i = R̃(q) i` for every `q ∈ Pin(2)`; `j` acts by `-1`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointRep_pin2_eq_sign (q : pin2) :
    ((Unitary.adjointRep pin2 q ⟨sanityI, sanityI_mem_lieAlgebra_pin2⟩ :
      Unitary.lieAlgebra pin2) : ℍ[ℝ]) = pin2Sign q 1 • sanityI := by
  change ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * (sanityI * star ((q : unitary ℍ[ℝ]) : ℍ[ℝ])) = _
  rcases mem_pin2.1 q.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    ext <;> simp [pin2Sign, re_mul, imI_mul, imJ_mul, imK_mul, h1, h2] <;> ring

local notation "SU₂" => (⊤ : Subgroup (unitary ℍ[ℝ]))

/-- Degenerate: `S(H⁰)` is empty.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UnitSphere_zero_isEmpty : IsEmpty (sp1UnitSphere 0).V :=
  ⟨fun x => by
    have h := (x : {x : Fin 0 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}).2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at h⟩

/-- `S(H¹)` is nonempty (it contains `1`).
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UnitSphere_one_nonempty : Nonempty (sp1UnitSphere 1).V :=
  ⟨(⟨fun _ => 1, by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    norm_one, one_pow]⟩ : {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1})⟩

/-- `SU(2)` acts freely on `S(Hⁿ)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UnitSphere_free (n : ℕ) (q : SU₂) (x : {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1})
    (h : TopCat.Hom.hom ((sp1UnitSphere n).ρ q) x = x) : q = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra hc
    push Not at hc
    have := x.2
    simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_ne_one] at this
  have h1 : ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 i = x.1 i :=
    congrArg (fun y : {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1} => y.1 i) h
  exact Subtype.ext (Subtype.ext (mul_right_cancel₀ hi (h1.trans (one_mul _).symm)))

/-- The inclusions `S(Hⁿ) → S(Hⁿ⁺¹)`, `x ↦ (x, 0)`, defining `S(∞H)` (verbatim). -/
def sanitySp1Incl (n : ℕ) : sp1UnitSphere n ⟶ sp1UnitSphere (n + 1) :=
  ⟨TopCat.ofHom ⟨fun x => (⟨Fin.snoc x.1 0, by
      simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩ :
      {y : Fin (n + 1) → ℍ[ℝ] // ∑ i, ‖y i‖ ^ 2 = 1}),
    Continuous.subtype_mk (continuous_pi fun i => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_const
      | cast j =>
        simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_subtype_val)
      fun x => by
        simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩, fun q => by
    have key (y : Fin n → ℍ[ℝ]) (i : Fin (n + 1)) : (Fin.snoc (fun j => (q : ℍ[ℝ]) * y j) 0 :
        Fin (n + 1) → ℍ[ℝ]) i = (q : ℍ[ℝ]) * (Fin.snoc y 0 : Fin (n + 1) → ℍ[ℝ]) i := by
      induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_zero]
    ext x
    exact Subtype.ext (funext fun i => key x.1 i)⟩

/-- `S(∞H)` is the colimit of `sanitySp1Incl`. -/
theorem sp1UniversalSpace_eq :
    sp1UniversalSpace = colimit (Functor.ofSequence sanitySp1Incl) :=
  rfl

/-- `ℍ^ℕ ∖ 0` with `SU(2)` acting by left multiplication on each coordinate. -/
def sanitySp1NzSpace : Action TopCat.{0} SU₂ where
  V := TopCat.of {x : ℕ → ℍ[ℝ] // x ≠ 0}
  ρ :=
    { toFun q := TopCat.ofHom ⟨fun x => ⟨fun i => (q : ℍ[ℝ]) * x.1 i, fun h => x.2 (funext fun i =>
          (mul_eq_zero.1 (congrFun h i)).resolve_left
            (Unitary.isUnit_coe (U := (q : unitary ℍ[ℝ]))).ne_zero)⟩,
        Continuous.subtype_mk (continuous_pi fun i => (continuous_const.mul
          ((continuous_apply i).comp continuous_subtype_val) : Continuous fun y :
            {y : ℕ → ℍ[ℝ] // y ≠ 0} => (q : ℍ[ℝ]) * y.1 i)) _⟩
      map_one' := TopCat.ext fun x => Subtype.ext (funext fun i => one_mul (x.1 i))
      map_mul' _ _ := TopCat.ext fun x => Subtype.ext (funext fun i => mul_assoc _ _ (x.1 i)) }

/-- The equivariant map `S(Hⁿ) → ℍ^ℕ ∖ 0`, extending by zero. -/
def sanitySp1ToNz (n : ℕ) : sp1UnitSphere n ⟶ sanitySp1NzSpace where
  hom := TopCat.ofHom ⟨fun x => ⟨fun i => if h : i < n then x.1 ⟨i, h⟩ else 0, fun h0 => by
      have := x.2
      have hz : ∀ i : Fin n, x.1 i = 0 := fun i => by
        simpa only [i.2, ↓reduceDIte, Fin.eta, Pi.zero_apply] using congrFun h0 i
      simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_ne_one] at this⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      by_cases h : i < n
      · simp only [h, dif_pos]; exact (continuous_apply _).comp continuous_subtype_val
      · simp only [h, dif_neg, not_false_eq_true]; exact continuous_const) _⟩
  comm q := by
    ext x
    refine Subtype.ext (funext fun i => ?_)
    change (if h : i < n then (q : ℍ[ℝ]) * x.1 ⟨i, h⟩ else 0) =
      (q : ℍ[ℝ]) * (if h : i < n then x.1 ⟨i, h⟩ else 0)
    split_ifs <;> simp only [mul_zero]

/-- The cocone `S(Hⁿ) → ℍ^ℕ ∖ 0` under the sequence defining `S(∞H)`. -/
def sanitySp1NzCocone : Cocone (Functor.ofSequence sanitySp1Incl) where
  pt := sanitySp1NzSpace
  ι := NatTrans.ofSequence sanitySp1ToNz fun n => by
    ext x
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine Subtype.ext (funext fun i => ?_)
    change (if h : i < n + 1 then (Fin.snoc x.1 0 : Fin (n + 1) → ℍ[ℝ]) ⟨i, h⟩ else 0) =
      (if h : i < n then x.1 ⟨i, h⟩ else 0)
    rcases lt_trichotomy i n with h | rfl | h
    · rw [dif_pos (by omega), dif_pos h]
      exact Fin.snoc_castSucc (α := fun _ => ℍ[ℝ]) (p := x.1) (x := 0) ⟨i, h⟩
    · rw [dif_pos (by omega), dif_neg (lt_irrefl _)]
      exact Fin.snoc_last (α := fun _ => ℍ[ℝ]) (p := x.1) (x := 0)
    · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The colimit injections `S(Hⁿ) → S(∞H)` are injective.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UniversalSpace_ι_injective (n : ℕ) :
    Function.Injective (colimit.ι (Functor.ofSequence sanitySp1Incl) n).hom := by
  intro x y h
  have h' := congrArg (colimit.desc _ sanitySp1NzCocone).hom h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Action.comp_hom,
    colimit.ι_desc] at h'
  change (sanitySp1ToNz n).hom x = (sanitySp1ToNz n).hom y at h'
  refine Subtype.ext (funext fun i => ?_)
  have := congrArg (fun z : {x : ℕ → ℍ[ℝ] // x ≠ 0} => z.1 i.1) h'
  change (if h : i.1 < n then x.1 ⟨i.1, h⟩ else 0) =
    (if h : i.1 < n then y.1 ⟨i.1, h⟩ else 0) at this
  rwa [dif_pos i.2, dif_pos i.2] at this

/-- `S(∞H)` is nonempty (while `S(H⁰)` is empty).
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UniversalSpace_nonempty : Nonempty sp1UniversalSpace.V :=
  ⟨(colimit.ι (Functor.ofSequence sanitySp1Incl) 1).hom
    (Classical.choice sp1UnitSphere_one_nonempty)⟩

/-- `SU(2)` acts freely on `S(∞H)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1UniversalSpace_free (q : SU₂) (x : sp1UniversalSpace.V)
    (h : TopCat.Hom.hom (sp1UniversalSpace.ρ q) x = x) : q = 1 := by
  let f := colimit.desc _ sanitySp1NzCocone
  have hf : TopCat.Hom.hom (sanitySp1NzSpace.ρ q) (f.hom x) = f.hom x :=
    (ConcreteCategory.congr_hom (f.comm q) x).symm.trans (congrArg f.hom h)
  obtain ⟨i, hi⟩ : ∃ i, (f.hom x).1 i ≠ 0 := by
    by_contra hc; push Not at hc; exact (f.hom x).2 (funext hc)
  have h1 : (q : ℍ[ℝ]) * (f.hom x).1 i = (f.hom x).1 i := congrArg (fun y => y.1 i) hf
  exact Subtype.ext (Subtype.ext (mul_right_cancel₀ hi (h1.trans (one_mul _).symm)))

/-- `S(∞H) → HP^∞` is surjective.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1ClassifyingSpace_mk_surjective :
    Function.Surjective (Unitary.transferSanityOrbitMk sp1UniversalSpace :
      sp1UniversalSpace.V → sp1ClassifyingSpace) := fun b =>
  Quot.ind (β := fun b => ∃ x, Unitary.transferSanityOrbitMk sp1UniversalSpace x = b)
    (fun x => ⟨x, rfl⟩) b

/-- `HP^∞` is nonempty.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1ClassifyingSpace_nonempty : Nonempty sp1ClassifyingSpace :=
  ⟨Unitary.transferSanityOrbitMk sp1UniversalSpace (Classical.choice sp1UniversalSpace_nonempty)⟩

/-- The points of `HP^∞` are the `SU(2)`-orbits in `S(∞H)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1ClassifyingSpace_mk_eq_iff (x y : sp1UniversalSpace.V) :
    (Unitary.transferSanityOrbitMk sp1UniversalSpace x : sp1ClassifyingSpace) =
        Unitary.transferSanityOrbitMk sp1UniversalSpace y ↔
      ∃ q : SU₂, (sp1UniversalSpace.ρ q).hom x = y :=
  Unitary.transferSanityOrbitMk_eq_iff sp1UniversalSpace x y

/-- `colimit.desc` of `sanitySp1NzCocone` after the `n`-th colimit injection. -/
theorem sanitySp1_desc_ι_apply (n : ℕ) (x : (sp1UnitSphere n).V) :
    (colimit.desc _ sanitySp1NzCocone).hom
        ((colimit.ι (Functor.ofSequence sanitySp1Incl) n).hom x) = (sanitySp1ToNz n).hom x :=
  ConcreteCategory.congr_hom (congrArg Action.Hom.hom (colimit.ι_desc sanitySp1NzCocone n)) x

/-- The point `eᵢ` of `S(H²)`, as a point of `S(∞H)`. -/
def sanityHP2Point (i : Fin 2) : sp1UniversalSpace.V :=
  (colimit.ι (Functor.ofSequence sanitySp1Incl) 2).hom (show (sp1UnitSphere 2).V from
    (⟨Pi.single i 1, by fin_cases i <;> simp [Fin.sum_univ_two]⟩ :
      {x : Fin 2 → ℍ[ℝ] // ∑ j, ‖x j‖ ^ 2 = 1}))

/-- `HP^∞` is not a point: the classes of `(1, 0)` and `(0, 1) ∈ S(H²)` differ, because left
multiplication by a unit quaternion keeps a zero coordinate zero.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem sp1ClassifyingSpace_mk_single_ne :
    (Unitary.transferSanityOrbitMk sp1UniversalSpace (sanityHP2Point 0) : sp1ClassifyingSpace) ≠
      Unitary.transferSanityOrbitMk sp1UniversalSpace (sanityHP2Point 1) := by
  intro h
  obtain ⟨q, hq⟩ := (sp1ClassifyingSpace_mk_eq_iff _ _).1 h
  let f := colimit.desc _ sanitySp1NzCocone
  have hf : TopCat.Hom.hom (sanitySp1NzSpace.ρ q) (f.hom (sanityHP2Point 0)) =
      f.hom (sanityHP2Point 1) :=
    (ConcreteCategory.congr_hom (f.comm q) _).symm.trans (congrArg f.hom hq)
  rw [sanityHP2Point, sanityHP2Point, sanitySp1_desc_ι_apply, sanitySp1_desc_ι_apply] at hf
  have h0 := congrArg (fun y : {x : ℕ → ℍ[ℝ] // x ≠ 0} => y.1 0) hf
  change ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) *
      (if h : (0 : ℕ) < 2 then (Pi.single (0 : Fin 2) (1 : ℍ[ℝ]) : Fin 2 → ℍ[ℝ]) ⟨0, h⟩ else 0) =
    (if h : (0 : ℕ) < 2 then (Pi.single (1 : Fin 2) (1 : ℍ[ℝ]) : Fin 2 → ℍ[ℝ]) ⟨0, h⟩ else 0)
    at h0
  rw [dif_pos (by norm_num), dif_pos (by norm_num)] at h0
  have e0 : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
  rw [e0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one] at h0
  exact (Unitary.isUnit_coe (U := (q : unitary ℍ[ℝ]))).ne_zero h0

/-- The projection `V → HP^∞` is surjective.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem hpAdjointBundle_proj_surjective :
    Function.Surjective (Unitary.adjointBundleProj SU₂ sp1UniversalSpace :
      hpAdjointBundle.left → sp1ClassifyingSpace) :=
  Unitary.adjointBundleProj_surjective SU₂ sp1UniversalSpace

/-- The fibre of `V` over `[x] ∈ HP^∞` is `𝔰𝔲(2)`: `X ↦ [x, X]` is a bijection onto it.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem hpAdjointBundle_fibre (x : sp1UniversalSpace.V) :
    Function.Bijective (fun X : Unitary.lieAlgebra SU₂ =>
      (⟨Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x X, rfl⟩ :
        {v : hpAdjointBundle.left // Unitary.adjointBundleProj SU₂ sp1UniversalSpace v =
          Unitary.transferSanityOrbitMk sp1UniversalSpace x})) :=
  Unitary.adjointBundle_fibre sp1UniversalSpace_free x

/-! ### `HP^∞ = BSU(2)` and the bundle `V` in the source's terms -/

/-- The class `[x] ∈ HP^∞` of a point `x` of `S(∞H)`. -/
def sanityHPMk (x : sp1UniversalSpace.V) : sp1ClassifyingSpace :=
  Unitary.transferSanityOrbitMk sp1UniversalSpace x

/-- The point `[x, X]` of `V = S(∞H) ×_{SU(2)} 𝔰𝔲(2)`. -/
def sanityVMk (x : sp1UniversalSpace.V) (X : Unitary.lieAlgebra SU₂) : hpAdjointBundle.left :=
  Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x X

/-- The projection `V → HP^∞`, `[x, X] ↦ [x]`. -/
def sanityVProj : hpAdjointBundle.left ⟶ sp1ClassifyingSpace :=
  hpAdjointBundle.hom

/-- `HP^∞` carries the quotient topology of `S(∞H)`, and every point of it is a class `[x]`. -/
theorem sanityHPMk_isQuotientMap : Topology.IsQuotientMap sanityHPMk :=
  isQuotientMap_quot_mk

/-- Two points of `S(∞H)` have the same class in `HP^∞` exactly when a unit quaternion carries
one to the other. -/
theorem sanityHPMk_eq_iff (x y : sp1UniversalSpace.V) :
    sanityHPMk x = sanityHPMk y ↔ ∃ q : SU₂, (sp1UniversalSpace.ρ q).hom x = y :=
  sp1ClassifyingSpace_mk_eq_iff x y

/-- `S(∞H) → HP^∞` is a principal `SU(2)`-bundle on points: the fibre through `x` is a copy of
`SU(2)`, by `q ↦ q x`. -/
theorem sanityHPMk_fibre (x : sp1UniversalSpace.V) :
    Function.Bijective fun q : SU₂ =>
      (⟨(sp1UniversalSpace.ρ q).hom x, ((sanityHPMk_eq_iff _ _).2 ⟨q, rfl⟩).symm⟩ :
        {y : sp1UniversalSpace.V // sanityHPMk y = sanityHPMk x}) := by
  constructor
  · intro q r h
    have h1 : (sp1UniversalSpace.ρ q).hom x = (sp1UniversalSpace.ρ r).hom x :=
      congrArg Subtype.val h
    have h2 : (sp1UniversalSpace.ρ (r⁻¹ * q)).hom x = x := by
      rw [Unitary.transferSanity_ρ_mul_apply, h1, ← Unitary.transferSanity_ρ_mul_apply,
        inv_mul_cancel, Unitary.transferSanity_ρ_one_apply]
    exact (inv_mul_eq_one.1 (sp1UniversalSpace_free _ x h2)).symm
  · rintro ⟨y, hy⟩
    obtain ⟨q, hq⟩ := (sanityHPMk_eq_iff x y).1 hy.symm
    exact ⟨q, Subtype.ext hq⟩

/-- `HP⁰` is a point: the unit quaternions, the points of `S(H¹)`, all have the same class in
`HP^∞`. -/
theorem sanityHPMk_unitSphere_one (x y : (sp1UnitSphere 1).V) :
    sanityHPMk ((colimit.ι (Functor.ofSequence sanitySp1Incl) 1).hom x) =
      sanityHPMk ((colimit.ι (Functor.ofSequence sanitySp1Incl) 1).hom y) := by
  have hnorm : ∀ z : {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}, star (z.1 0) * z.1 0 = 1 := by
    intro z
    have h := z.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have h1 : ‖z.1 0‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1, mul_one,
      Quaternion.coe_one]
  have hnorm' : ∀ z : {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}, z.1 0 * star (z.1 0) = 1 := by
    intro z
    have h := z.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have h1 : ‖z.1 0‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1, mul_one,
      Quaternion.coe_one]
  let a : ℍ[ℝ] := (show {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1} from x).1 0
  let b : ℍ[ℝ] := (show {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1} from y).1 0
  have hq : b * star a ∈ unitary ℍ[ℝ] := by
    rw [Unitary.mem_iff]
    constructor
    · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star b), hnorm y, one_mul, hnorm' x]
    · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star a), hnorm x, one_mul, hnorm' y]
  let q : SU₂ := ⟨⟨b * star a, hq⟩, trivial⟩
  have hqx : ((sp1UnitSphere 1).ρ q).hom x = y := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show b * star a * a = b
    rw [mul_assoc, hnorm x, mul_one]
  refine (sanityHPMk_eq_iff _ _).2 ⟨q, ?_⟩
  rw [← hqx]
  exact (ConcreteCategory.congr_hom
    ((colimit.ι (Functor.ofSequence sanitySp1Incl) 1).comm q) x).symm

/-- `HP^∞` is not one of its finite stages: for every `n`, some point of `HP^∞` is not the class
of a point of `S(Hⁿ)`. -/
theorem sanityHPMk_unitSphere_not_surjective (n : ℕ) :
    ∃ b : sp1ClassifyingSpace, ∀ x : (sp1UnitSphere n).V,
      sanityHPMk ((colimit.ι (Functor.ofSequence sanitySp1Incl) n).hom x) ≠ b := by
  have he : ∑ j, ‖(Pi.single (Fin.last n) (1 : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ]) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [Pi.single_eq_same, norm_one, one_pow]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, norm_zero, zero_pow two_ne_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let e : (sp1UnitSphere (n + 1)).V :=
    (⟨Pi.single (Fin.last n) 1, he⟩ : {x : Fin (n + 1) → ℍ[ℝ] // ∑ j, ‖x j‖ ^ 2 = 1})
  refine ⟨sanityHPMk ((colimit.ι (Functor.ofSequence sanitySp1Incl) (n + 1)).hom e),
    fun x h => ?_⟩
  obtain ⟨q, hq⟩ := (sanityHPMk_eq_iff _ _).1 h
  let f := colimit.desc _ sanitySp1NzCocone
  have hf : TopCat.Hom.hom (sanitySp1NzSpace.ρ q)
      (f.hom ((colimit.ι (Functor.ofSequence sanitySp1Incl) n).hom x)) =
      f.hom ((colimit.ι (Functor.ofSequence sanitySp1Incl) (n + 1)).hom e) :=
    (ConcreteCategory.congr_hom (f.comm q) _).symm.trans (congrArg f.hom hq)
  rw [sanitySp1_desc_ι_apply, sanitySp1_desc_ι_apply] at hf
  have h0 := congrArg (fun y : {x : ℕ → ℍ[ℝ] // x ≠ 0} => y.1 n) hf
  change ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * (if h : n < n then
      (show {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1} from x).1 ⟨n, h⟩ else 0) =
    (if h : n < n + 1 then (Pi.single (Fin.last n) (1 : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ]) ⟨n, h⟩
      else 0) at h0
  rw [dif_neg (lt_irrefl n), dif_pos (Nat.lt_succ_self n), mul_zero] at h0
  have e0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [e0, Pi.single_eq_same] at h0
  exact zero_ne_one h0

/-- `HP^∞` is more than a point: the classes of `(1, 0)` and `(0, 1) ∈ S(H²)` differ. -/
theorem sanityHPMk_single_ne : sanityHPMk (sanityHP2Point 0) ≠ sanityHPMk (sanityHP2Point 1) :=
  sp1ClassifyingSpace_mk_single_ne

/-- `HP^∞` is not discrete: the point `[(1, 0)]` is not open. The points `(cos t, sin t)` of
`S(H²)` tend to `(1, 0)`, and their classes differ from `[(1, 0)]` as soon as `sin t ≠ 0`. -/
theorem sanityHPMk_not_isOpen_singleton :
    ¬ IsOpen ({sanityHPMk (sanityHP2Point 0)} : Set sp1ClassifyingSpace) := by
  intro hopen
  have hsum : ∀ t : ℝ, ∑ j, ‖(![(Real.cos t : ℍ[ℝ]), (Real.sin t : ℍ[ℝ])] : Fin 2 → ℍ[ℝ]) j‖ ^ 2
      = 1 := by
    intro t
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Quaternion.norm_coe, Quaternion.norm_coe, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, Real.cos_sq_add_sin_sq]
  let γ : ℝ → {x : Fin 2 → ℍ[ℝ] // ∑ j, ‖x j‖ ^ 2 = 1} := fun t =>
    ⟨![(Real.cos t : ℍ[ℝ]), (Real.sin t : ℍ[ℝ])], hsum t⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Quaternion.continuous_coe.comp Real.continuous_cos
    · exact Quaternion.continuous_coe.comp Real.continuous_sin
  let g : {x : Fin 2 → ℍ[ℝ] // ∑ j, ‖x j‖ ^ 2 = 1} → sp1ClassifyingSpace := fun x =>
    sanityHPMk ((colimit.ι (Functor.ofSequence sanitySp1Incl) 2).hom
      (show (sp1UnitSphere 2).V from x))
  have hg : Continuous g :=
    sanityHPMk_isQuotientMap.continuous.comp
      (colimit.ι (Functor.ofSequence sanitySp1Incl) 2).hom.hom.continuous
  have hγ0 : g (γ 0) = sanityHPMk (sanityHP2Point 0) := by
    have e : γ 0 = (⟨Pi.single 0 1, by simp [Fin.sum_univ_two]⟩ :
        {x : Fin 2 → ℍ[ℝ] // ∑ j, ‖x j‖ ^ 2 = 1}) := by
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i <;> simp [γ]
    show sanityHPMk _ = sanityHPMk _
    rw [e]
    rfl
  have hU : IsOpen ((fun t => g (γ t)) ⁻¹' {sanityHPMk (sanityHP2Point 0)}) :=
    hopen.preimage (hg.comp hγ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 hγ0
  let t : ℝ := min (ε / 2) 1
  have ht0 : 0 < t := lt_min (half_pos hε) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsin : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht0 (ht1.trans_lt (by linarith [Real.two_le_pi]))).ne'
  have ht : g (γ t) = sanityHPMk (sanityHP2Point 0) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
  obtain ⟨q, hq⟩ := (sanityHPMk_eq_iff _ _).1 ht
  let f := colimit.desc _ sanitySp1NzCocone
  have hf : TopCat.Hom.hom (sanitySp1NzSpace.ρ q)
      (f.hom ((colimit.ι (Functor.ofSequence sanitySp1Incl) 2).hom
        (show (sp1UnitSphere 2).V from γ t))) = f.hom (sanityHP2Point 0) :=
    (ConcreteCategory.congr_hom (f.comm q) _).symm.trans (congrArg f.hom hq)
  rw [sanityHP2Point, sanitySp1_desc_ι_apply, sanitySp1_desc_ι_apply] at hf
  have h1 := congrArg (fun y : {x : ℕ → ℍ[ℝ] // x ≠ 0} => y.1 1) hf
  change ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) *
      (if h : (1 : ℕ) < 2 then
        (![(Real.cos t : ℍ[ℝ]), (Real.sin t : ℍ[ℝ])] : Fin 2 → ℍ[ℝ]) ⟨1, h⟩ else 0) =
    (if h : (1 : ℕ) < 2 then (Pi.single (0 : Fin 2) (1 : ℍ[ℝ]) : Fin 2 → ℍ[ℝ]) ⟨1, h⟩ else 0)
    at h1
  rw [dif_pos (by norm_num), dif_pos (by norm_num)] at h1
  have e1 : (⟨1, by norm_num⟩ : Fin 2) = 1 := rfl
  rw [e1, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.single_eq_of_ne (by decide)] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left
    (Unitary.isUnit_coe (U := (q : unitary ℍ[ℝ]))).ne_zero
  exact hsin (Quaternion.coe_injective (h2.trans (Quaternion.coe_zero (R := ℝ)).symm))

/-- The projection of `V` sends `[x, X]` to `[x]`, and it is onto `HP^∞`. -/
theorem sanityVProj_mk_and_surjective :
    (∀ x X, sanityVProj (sanityVMk x X) = sanityHPMk x) ∧ Function.Surjective sanityVProj :=
  ⟨fun _ _ => rfl, hpAdjointBundle_proj_surjective⟩

/-- Every point of `V` is a class `[x, X]` with `x ∈ S(∞H)` and `X ∈ 𝔰𝔲(2)`. -/
theorem sanityVMk_surjective (v : hpAdjointBundle.left) : ∃ x X, sanityVMk x X = v :=
  Quot.ind (β := fun v => ∃ x X, sanityVMk x X = v) (fun a => ⟨a.1, a.2, rfl⟩) v

open MonoidalCategory in
/-- The relation that defines `V = ESU(2) ×_{SU(2)} 𝔰𝔲(2)`, with `SU(2)` acting on `𝔰𝔲(2)` by
conjugation: `[x, X] = [y, Y]` exactly when some unit quaternion `q` has `q x = y` and
`q X q⋆ = Y`. -/
theorem sanityVMk_eq_iff (x y : sp1UniversalSpace.V) (X Y : Unitary.lieAlgebra SU₂) :
    sanityVMk x X = sanityVMk y Y ↔ ∃ q : SU₂, (sp1UniversalSpace.ρ q).hom x = y ∧
      ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) * X * star ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) = Y := by
  have key := Unitary.transferSanityOrbitMk_eq_iff
    (sp1UniversalSpace ⊗ Unitary.adjointSpace SU₂) (x, X) (y, Y)
  constructor
  · intro h
    obtain ⟨q, hq⟩ := key.1 h
    have h2 : ((Unitary.adjointSpace SU₂).ρ q).hom X = Y := congrArg Prod.snd hq
    exact ⟨q, congrArg Prod.fst hq, (Unitary.adjointSpace_ρ_apply SU₂ q X).symm.trans
      (congrArg Subtype.val h2)⟩
  · rintro ⟨q, h1, h2⟩
    have h3 : ((Unitary.adjointSpace SU₂).ρ q).hom X = Y :=
      Subtype.ext ((Unitary.adjointSpace_ρ_apply SU₂ q X).trans h2)
    exact key.2 ⟨q, Prod.ext h1 h3⟩

/-- On each fibre of `V` the class `[x, X]` determines `X`: the fibre over `[x]` is not a
point. -/
theorem sanityVMk_injective (x : sp1UniversalSpace.V) : Function.Injective (sanityVMk x) :=
  fun _ _ h => (hpAdjointBundle_fibre x).1 (Subtype.ext h)

/-- `V` has rank 3: each fibre of `V → HP^∞` is a real vector space of dimension 3 under the
zero section, the scalar multiplication and the addition of the bundle. -/
theorem sanityV_fibre_rank_three (x : sp1UniversalSpace.V) :
    ∃ e : (Fin 3 → ℝ) ≃ {v : hpAdjointBundle.left // sanityVProj v = sanityHPMk x},
      (e 0).1 = Unitary.adjointBundleZero SU₂ sp1UniversalSpace (sanityHPMk x) ∧
      (∀ (c : ℝ) (u : Fin 3 → ℝ),
        Unitary.adjointBundleSMul SU₂ sp1UniversalSpace c (e u).1 = (e (c • u)).1) ∧
      ∀ u w : Fin 3 → ℝ, Unitary.adjointBundleAdd SU₂ sp1UniversalSpace sp1UniversalSpace_free
        (e u).1 (e w).1 ((e u).2.trans (e w).2.symm) = (e (u + w)).1 := by
  have : Module.Finite ℝ (Unitary.lieAlgebra SU₂) :=
    Module.finite_of_finrank_pos (by rw [finrank_lieAlgebra_sp1]; norm_num)
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (Unitary.lieAlgebra SU₂) := by
    rw [finrank_lieAlgebra_sp1, Module.finrank_fin_fun]
  let b : (Fin 3 → ℝ) ≃ₗ[ℝ] Unitary.lieAlgebra SU₂ := LinearEquiv.ofFinrankEq _ _ hfin
  refine ⟨b.toEquiv.trans (Equiv.ofBijective _ (hpAdjointBundle_fibre x)), ?_, ?_, ?_⟩
  · show Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b 0) = _
    rw [map_zero]
    rfl
  · intro c u
    show Unitary.adjointBundleSMul SU₂ sp1UniversalSpace c
      (Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b u)) =
        Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b (c • u))
    rw [map_smul]
    exact (Unitary.adjointBundle_mk_linear sp1UniversalSpace_free x c (b u) (b u)).2
  · intro u w
    show Unitary.adjointBundleAdd SU₂ sp1UniversalSpace sp1UniversalSpace_free
      (Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b u))
      (Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b w)) rfl =
        Unitary.transferSanityAdMk SU₂ sp1UniversalSpace x (b (u + w))
    rw [map_add]
    exact (Unitary.adjointBundle_mk_linear sp1UniversalSpace_free x 0 (b u) (b w)).1

/-- The unit quaternion `i`, as an element of `SU(2)`. -/
def sanityUnitI : SU₂ :=
  ⟨⟨sanityI, by
    rw [Unitary.mem_iff]
    constructor <;> ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul]⟩, trivial⟩

/-- The quaternion `j`, as an element of `𝔰𝔲(2)`. -/
def sanityLieJ : Unitary.lieAlgebra SU₂ :=
  ⟨sanityJ, (mem_lieAlgebra_sp1_iff _).2 rfl⟩

/-- A value of the twist: `[i x, j] = [x, -j]` in `V`, because `i⁻¹ j i = -j`, while
`[x, j] ≠ [x, -j]`. The fibres of `V` are glued along each orbit through conjugation, not through
the trivial action. -/
theorem sanityVMk_unitI_lieJ (x : sp1UniversalSpace.V) :
    sanityVMk ((sp1UniversalSpace.ρ sanityUnitI).hom x) sanityLieJ = sanityVMk x (-sanityLieJ) ∧
      sanityVMk x sanityLieJ ≠ sanityVMk x (-sanityLieJ) := by
  constructor
  · refine (sanityVMk_eq_iff _ _ _ _).2 ⟨sanityUnitI⁻¹, ?_, ?_⟩
    · rw [← Unitary.transferSanity_ρ_mul_apply, inv_mul_cancel,
        Unitary.transferSanity_ρ_one_apply]
    · show star sanityI * sanityJ * star (star sanityI) = -sanityJ
      ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul]
  · intro h
    have h1 := congrArg (fun X : Unitary.lieAlgebra SU₂ => (X : ℍ[ℝ]).imJ)
      (sanityVMk_injective x h)
    have h2 : (1 : ℝ) = -1 := h1
    norm_num at h2

section Cells

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {H : ℤ → D ⥤ AddCommGrpCat.{w}} {S : TopCat.{0} ⥤ D} {X : D} (C : ThomHPCells H S X)

include C in
/-- Projection: the field `cellHomology` at `n = 0`.
Catalogue: ht-con-cell-structure-on-thom-hp-infinity-v-with-one-cell-per-dimen. -/
theorem ThomHPCells.homology_three : Nonempty ((H 3).obj X ≃+ ZMod 2) := by
  simpa using C.cellHomology 0

include C in
/-- Degenerate: no cell in dimension 0 (nor below 3): `H_k(X) = 0` for `k ≤ 2`.
Catalogue: ht-con-cell-structure-on-thom-hp-infinity-v-with-one-cell-per-dimen. -/
theorem ThomHPCells.homology_subsingleton_of_le_two (k : ℤ) (hk : k ≤ 2) :
    Subsingleton ((H k).obj X) :=
  C.cellHomology_zero k fun n => by omega

/-- Characterisation: `X^{4n+3} → X^{4n+7}` is bijective on `H_k` for `k < 4n + 7`.
Catalogue: ht-con-cell-structure-on-thom-hp-infinity-v-with-one-cell-per-dimen. -/
theorem ThomHPCells.skelMap_bijective (n : ℕ) (k : ℤ) (hk : k < 4 * n + 7) :
    Function.Bijective ((H k).map (C.skelMap n)).hom := by
  have h1 := C.skelι_bijective n k hk
  have h2 := C.skelι_bijective (n + 1) k (by push_cast; omega)
  rw [← C.skelMap_ι n, Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h1
  exact (Function.Bijective.of_comp_iff' h2 _).1 h1

end Cells

section HP

/-- The side condition `compact` of `HPInfinityTransfer` is satisfiable: `SU(2) = Sp(1)`, the unit
quaternions, is compact (closed and bounded in `ℍ`).
Catalogue: ht-con-the-transfer-map-tr-thom-hp-infinity-v-to-x-1. -/
theorem sp1_compactSpace : CompactSpace SU₂ :=
  ComplementaryLemmas.Pin2Collapse.compactSpace_sp1

/-- The side condition `isClosed` of `HPInfinityTransfer` is satisfiable: `Pin(2) = S¹ ∪ jS¹` is
closed in `U(ℍ)`.
Catalogue: ht-con-the-transfer-map-tr-thom-hp-infinity-v-to-x-1. -/
theorem isClosed_pin2 : IsClosed (pin2 : Set (unitary ℍ[ℝ])) := by
  have hc (f : ℍ[ℝ] → ℝ) (hf : Continuous f) :
      Continuous fun q : unitary ℍ[ℝ] => f (q : ℍ[ℝ]) := hf.comp continuous_subtype_val
  exact ((isClosed_eq (hc _ continuous_imJ) continuous_const).inter
    (isClosed_eq (hc _ continuous_imK) continuous_const)).union
    ((isClosed_eq (hc _ continuous_re) continuous_const).inter
    (isClosed_eq (hc _ continuous_imI) continuous_const))

/-- The action of the unit quaternions on the unit sphere of `ℍ^n` is continuous. -/
theorem continuous_sp1UnitSphere (n : ℕ) :
    Continuous fun q : SU₂ × (sp1UnitSphere n).V => ((sp1UnitSphere n).ρ q.1).hom q.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The side condition `continuous` of `HPInfinityTransfer` is satisfiable: the action of the unit
quaternions on the unit sphere of `ℍ^∞` is continuous. -/
theorem continuous_sp1UniversalSpace :
    Continuous fun q : SU₂ × sp1UniversalSpace.V => (sp1UniversalSpace.ρ q.1).hom q.2 :=
  have := sp1_compactSpace
  ComplementaryLemmas.continuous_colimit_action _ continuous_sp1UnitSphere

end HP

open Quaternion.ThomHPCellsF2 ZeroObject

/-- Cells in the dimensions `4n + 3`, as `Thom(HP^∞, V)` has them, in the homotopy category of
complexes over `𝔽₂`: one generator in each of these dimensions and no differential. In this category
the attaching maps vanish for reasons of degree. The complex is not computed from the bundle
`Quaternion.hpAdjointBundle`.
See more: hopkins-lin-shi-xu-10-8, §3.2. -/
def thomHPInfinityCells : ThomHPCells homologyF2 pointChainsF2 thomHPF2 where
  skel n := cellD (skelCells n)
  skelι n := qmap (skelCells n) thomCells
  skelMap n := qmap (skelCells n) (skelCells (n + 1))
  skelMap_ι := thom_skelMap_ι
  bottom := thomBottom
  attach := thom_attach
  skelι_bijective := thom_skelι_bijective
  cellHomology := thom_cellHomology
  cellHomology_zero := thom_cellHomology_zero

/-- Two neighbouring cells: the cofibre of the inclusion of the cells up to dimension `4n + 3` in
those up to dimension `4n + 11` has homology `𝔽₂` in the dimensions `4n + 7` and `4n + 11` and in no
other. In the source these two cells are attached by a multiple of `ν`, which homology does not see.
See more: hopkins-lin-shi-xu-10-8, Lemma 3.6. -/
theorem thomHPInfinityCells_subquotient (n : ℕ) :
    (∃ (Y : ThomHPCellsF2.KF2) (g : thomHPInfinityCells.skel (n + 2) ⟶ Y)
        (δ : Y ⟶ (thomHPInfinityCells.skel n)⟦(1 : ℤ)⟧),
      Triangle.mk (thomHPInfinityCells.skelMap n ≫ thomHPInfinityCells.skelMap (n + 1)) g δ ∈
          distTriang _ ∧
        Nonempty ((homologyF2 (4 * n + 7)).obj Y ≃+ ZMod 2) ∧
        Nonempty ((homologyF2 (4 * n + 11)).obj Y ≃+ ZMod 2) ∧
        ∀ k : ℤ, k ≠ 4 * n + 7 → k ≠ 4 * n + 11 → Subsingleton ((homologyF2 k).obj Y)) := by
  refine ⟨cellD (subCells n), qmap (skelCells (n + 2)) (subCells n), 0, ?_,
    thom_subquotient_homology n _ (Or.inl rfl), thom_subquotient_homology n _ (Or.inr rfl),
    thom_subquotient_homology_zero n⟩
  have e : thomHPInfinityCells.skelMap n ≫ thomHPInfinityCells.skelMap (n + 1) =
      qmap (skelCells n) (skelCells (n + 2)) :=
    qmap_comp fun i h _ => skel_le n i h
  rw [e]
  exact thom_subquotient_distinguished n

/-- A degenerate example: the zero object has such cells for the false homology theory that is `𝔽₂` in
the dimensions `4n + 3` for every object. -/
def thomHPCellsDegenerate : ThomHPCells degH degS (0 : ThomHPCellsF2.KF2) where
  skel _ := 0
  skelι _ := 0
  skelMap _ := 0
  skelMap_ι _ := comp_zero
  bottom := degBottom
  attach := deg_attach
  skelι_bijective _ k _ := deg_bijective k _
  cellHomology := deg_cellHomology
  cellHomology_zero := deg_cellHomology_zero

/-- The two examples differ: in the first the cell of dimension `7` changes the homology, in the
degenerate one no inclusion of a skeleton does. -/
theorem thomHPInfinityCells_separation :
    ¬ Function.Bijective ((homologyF2 7).map (thomHPInfinityCells.skelι 0)).hom ∧
      ∀ (n : ℕ) (k : ℤ), Function.Bijective ((degH k).map (thomHPCellsDegenerate.skelι n)).hom :=
  ⟨thom_skelι_zero_not_bijective, fun _ k => deg_bijective k _⟩

end Quaternion

namespace Unitary

/-- A finite `G ≤ U(A)` has `𝔤 = 0`: a curve in `G` through `1` is constant near `0`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem lieAlgebra_eq_bot_of_finite {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (G : Subgroup (unitary A)) (hG : Finite G) : lieAlgebra G = ⊥ :=
  have := ComplementaryLemmas.subsingleton_lieAlgebra (G := G)
  Submodule.eq_bot_of_subsingleton

section AdjointBundleLaws

open MonoidalCategory

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

/-- For `G` acting freely on `P`, `[x, X] + [y, Y] = [x, X + Ad(g)Y]` for every `g` with
`g y = x`, whatever representatives `adjointBundleAdd` chooses. -/
theorem transferSanity_adjointBundleAdd_mk {G : Subgroup (unitary A)} {P : Action TopCat.{t} G}
    (hP : ∀ (g : G) (x : P.V), (P.ρ g).hom x = x → g = 1) (x y : P.V) (X Y : lieAlgebra G)
    (g : G) (hg : (P.ρ g).hom y = x)
    (h : adjointBundleProj G P (transferSanityAdMk G P x X) =
      adjointBundleProj G P (transferSanityAdMk G P y Y)) :
    adjointBundleAdd G P hP (transferSanityAdMk G P x X) (transferSanityAdMk G P y Y) h =
      transferSanityAdMk G P x (X + adjointRep G g Y) := by
  unfold adjointBundleAdd
  generalize_proofs hE
  obtain ⟨a, ha⟩ := (transferSanityOrbitMk_eq_iff (P ⊗ adjointSpace G) _ (x, X)).1
    (Quot.out_eq (transferSanityAdMk G P x X))
  obtain ⟨b, hb⟩ := (transferSanityOrbitMk_eq_iff (P ⊗ adjointSpace G) _ (y, Y)).1
    (Quot.out_eq (transferSanityAdMk G P y Y))
  have hq := hE.choose_spec
  have ha1 : (P.ρ a).hom (Quot.out (transferSanityAdMk G P x X)).1 = x := congrArg Prod.fst ha
  have ha2 : adjointRep G a (Quot.out (transferSanityAdMk G P x X)).2 = X := congrArg Prod.snd ha
  have hb1 : (P.ρ b).hom (Quot.out (transferSanityAdMk G P y Y)).1 = y := congrArg Prod.fst hb
  have hb2 : adjointRep G b (Quot.out (transferSanityAdMk G P y Y)).2 = Y := congrArg Prod.snd hb
  have e1 : (P.ρ (a * hE.choose)).hom (Quot.out (transferSanityAdMk G P y Y)).1 = x := by
    rw [transferSanity_ρ_mul_apply, hq, ha1]
  have e2 : (P.ρ (g * b)).hom (Quot.out (transferSanityAdMk G P y Y)).1 = x := by
    rw [transferSanity_ρ_mul_apply, hb1, hg]
  have hfree : a * hE.choose = g * b := by
    have h0 : (P.ρ ((g * b)⁻¹ * (a * hE.choose))).hom (Quot.out (transferSanityAdMk G P y Y)).1 =
        (Quot.out (transferSanityAdMk G P y Y)).1 := by
      rw [transferSanity_ρ_mul_apply P ((g * b)⁻¹) (a * hE.choose), e1, ← e2,
        ← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply]
    exact (inv_mul_eq_one.1 (hP _ _ h0)).symm
  refine Quot.sound ⟨a, Prod.ext ha1 ?_⟩
  change adjointRep G a (_ + adjointRep G hE.choose _) = X + adjointRep G g Y
  rw [map_add, ha2]
  refine congrArg (X + ·) ?_
  have hm := LinearMap.congr_fun (map_mul (adjointRep G) a hE.choose)
    (Quot.out (transferSanityAdMk G P y Y)).2
  have hm' := LinearMap.congr_fun (map_mul (adjointRep G) g b)
    (Quot.out (transferSanityAdMk G P y Y)).2
  rw [hfree] at hm
  exact hm.symm.trans (hm'.trans (congrArg (adjointRep G g) hb2))

omit [NormedAlgebra ℝ A] in
/-- `u ↦ u⋆ = u⁻¹` is continuous on `U(A)` with the norm topology (no continuity of `⋆`
on `A` is assumed): `v⋆ - u⋆ = v⋆(u - v)u⋆`. -/
theorem transferSanity_continuous_star_unitary :
    Continuous fun u : unitary A => star (u : A) := by
  refine continuous_iff_continuousAt.2 fun u₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hM0 : 0 ≤ ‖star (u₀ : A)‖ := norm_nonneg _
  refine ⟨min (1 / (2 * (‖star (u₀ : A)‖ + 1))) (ε / (2 * (‖star (u₀ : A)‖ + 1) ^ 2)),
    by positivity, fun {u} hu => ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hu
  rw [dist_eq_norm]
  have hδ0 : 0 ≤ ‖(u₀ : A) - u‖ := norm_nonneg _
  have hδ1 : ‖(u₀ : A) - u‖ * (2 * (‖star (u₀ : A)‖ + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hu (min_le_left _ _))
  have hδ2 : ‖(u₀ : A) - u‖ * (2 * (‖star (u₀ : A)‖ + 1) ^ 2) < ε :=
    (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hu (min_le_right _ _))
  have key : star (u : A) - star (u₀ : A) = star (u : A) * ((u₀ : A) - u) * star (u₀ : A) := by
    rw [mul_sub, sub_mul, mul_assoc (star (u : A)) (u₀ : A),
      Unitary.mul_star_self_of_mem u₀.2, mul_one, Unitary.star_mul_self_of_mem u.2, one_mul]
  have h1 : ‖star (u : A) - star (u₀ : A)‖ ≤
      ‖star (u : A)‖ * ‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖ := by
    rw [key]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hM0)
  have h2 : ‖star (u : A)‖ ≤ ‖star (u₀ : A)‖ + ‖star (u : A) - star (u₀ : A)‖ :=
    (congrArg norm (add_sub_cancel (star (u₀ : A)) (star (u : A)))).symm.le.trans
      (norm_add_le _ _)
  have hδM : ‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖ ≤ 1 / 2 := by nlinarith
  have h3 : ‖star (u : A)‖ * (‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖) ≤ ‖star (u : A)‖ * (1 / 2) :=
    mul_le_mul_of_nonneg_left hδM (norm_nonneg _)
  have hN : ‖star (u : A)‖ ≤ 2 * ‖star (u₀ : A)‖ := by nlinarith
  have h4 : ‖star (u : A)‖ * (‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖) ≤
      2 * ‖star (u₀ : A)‖ * (‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖) :=
    mul_le_mul_of_nonneg_right hN (mul_nonneg hδ0 hM0)
  have h5 : 2 * ‖star (u₀ : A)‖ * (‖(u₀ : A) - u‖ * ‖star (u₀ : A)‖) ≤
      ‖(u₀ : A) - u‖ * (2 * (‖star (u₀ : A)‖ + 1) ^ 2) := by nlinarith
  nlinarith

omit [NormedAlgebra ℝ A] in
/-- `g⁻¹ = g⋆` in `A` for `g ∈ G ≤ U(A)`. -/
theorem transferSanity_coe_inv {G : Subgroup (unitary A)} (g : G) :
    (((g⁻¹ : G) : unitary A) : A) = star (((g : G) : unitary A) : A) := by
  simp only [InvMemClass.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

omit [NormedAlgebra ℝ A] in
/-- Inversion is continuous on `G ≤ U(A)`. -/
theorem transferSanity_continuous_inv (G : Subgroup (unitary A)) :
    Continuous fun g : G => g⁻¹ :=
  Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2
      ((transferSanity_continuous_star_unitary.comp continuous_subtype_val).congr
        fun g => (transferSanity_coe_inv g).symm))

/-- `a ↦ Ad(f a)(X a)` is continuous on `s` when `f` and `X` are. -/
theorem transferSanity_continuousOn_adjointRep {α : Type*} [TopologicalSpace α]
    {G : Subgroup (unitary A)} {s : Set α} {f : α → G} {X : α → lieAlgebra G}
    (hf : ContinuousOn f s) (hX : ContinuousOn X s) :
    ContinuousOn (fun a => adjointRep G (f a) (X a)) s := by
  have hf' : ContinuousOn (fun a => (((f a : G) : unitary A) : A)) s :=
    (continuous_subtype_val.comp continuous_subtype_val).comp_continuousOn hf
  have hs' : ContinuousOn (fun a => star (((f a : G) : unitary A) : A)) s :=
    (transferSanity_continuous_star_unitary.comp continuous_subtype_val).comp_continuousOn hf
  have hX' : ContinuousOn (fun a => ((X a : lieAlgebra G) : A)) s :=
    continuous_subtype_val.comp_continuousOn hX
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hf'.mul (hX'.mul hs'))

/-- The map `X → X/Γ` of a `Γ`-space is open. -/
theorem transferSanityOrbitMk_isOpenMap {Γ : Type t} [Group Γ] (X : Action TopCat.{t} Γ) :
    IsOpenMap (transferSanityOrbitMk X) := by
  intro V hV
  have e : transferSanityOrbitMk X ⁻¹' (transferSanityOrbitMk X '' V) =
      ⋃ g : Γ, (X.ρ g).hom ⁻¹' V := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff X v z).1 he
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, ← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply]
      exact hv
    · rintro ⟨g, hg⟩
      refine ⟨_, hg, (transferSanityOrbitMk_eq_iff X _ z).2 ⟨g⁻¹, ?_⟩⟩
      rw [← transferSanity_ρ_mul_apply, inv_mul_cancel, transferSanity_ρ_one_apply]
  have ho : IsOpen (transferSanityOrbitMk X ⁻¹' (transferSanityOrbitMk X '' V)) := by
    rw [e]
    exact isOpen_iUnion fun g => hV.preimage (X.ρ g).hom.continuous
  exact isQuotientMap_quot_mk.1.isOpen_preimage.1 ho

/-- A map out of the target of an open surjection `q` is continuous on an open `s` when its
composite with `q` is continuous on `q⁻¹ s`. -/
theorem transferSanity_continuousOn_of_isOpenMap {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] {q : X → Y} (hq : IsOpenMap q)
    (hqs : Function.Surjective q) (hqc : Continuous q) {s : Set Y} (hso : IsOpen s) {f : Y → W}
    (hf : ContinuousOn (f ∘ q) (q ⁻¹' s)) : ContinuousOn f s := by
  refine hso.continuousOn_iff.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := hqs y
  have hx : ContinuousAt (f ∘ q) x := hf.continuousAt ((hso.preimage hqc).mem_nhds hy)
  exact (Filter.tendsto_map'_iff.2 hx).mono_left (hq.nhds_le x)

variable (G : Subgroup (unitary A)) (P : Action TopCat.{t} G)

/-- The scalar `1` acts as the identity on `Ad(P)`: `1 · [p, X] = [p, X]`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_one : adjointBundleSMul G P 1 = 𝟙 _ :=
  TopCat.ext (Quot.ind fun a => congrArg (Quot.mk _)
    (Prod.ext rfl (one_smul ℝ (show lieAlgebra G from a.2))))

/-- The scalars act on `Ad(P)` through their product: `(cd) · v = c · (d · v)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_mul (c d : ℝ) :
    adjointBundleSMul G P (c * d) = adjointBundleSMul G P d ≫ adjointBundleSMul G P c :=
  TopCat.ext (Quot.ind fun a => congrArg (Quot.mk _)
    (Prod.ext rfl (mul_smul c d (show lieAlgebra G from a.2))))

variable {G P} (hP : ∀ (g : G) (x : P.V), (P.ρ g).hom x = x → g = 1)

/-- For `G` acting freely on `P`, each scalar is additive on the fibres of `Ad(P)`:
`c · (p + p') = c · p + c · p'` for `p`, `p'` in one fibre.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_add (c : ℝ) (p p' : adjointBundle G P)
    (h : adjointBundleProj G P p = adjointBundleProj G P p')
    (h' : adjointBundleProj G P (adjointBundleSMul G P c p) =
      adjointBundleProj G P (adjointBundleSMul G P c p')) :
    adjointBundleSMul G P c (adjointBundleAdd G P hP p p' h) =
      adjointBundleAdd G P hP (adjointBundleSMul G P c p) (adjointBundleSMul G P c p') h' := by
  obtain ⟨⟨x, X⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨⟨y, Y⟩, rfl⟩ := Quot.exists_rep p'
  obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff P y x).1 h.symm
  have e1 := transferSanity_adjointBundleAdd_mk hP x y X Y g hg h
  have e2 := transferSanity_adjointBundleAdd_mk hP x y (c • (show lieAlgebra G from X))
    (c • (show lieAlgebra G from Y)) g hg h'
  refine (congrArg (adjointBundleSMul G P c) e1).trans (Eq.trans ?_ e2.symm)
  change transferSanityAdMk G P x (c • ((show lieAlgebra G from X) + adjointRep G g Y)) =
    transferSanityAdMk G P x (c • (show lieAlgebra G from X) +
      adjointRep G g (c • (show lieAlgebra G from Y)))
  rw [smul_add, map_smul]

/-- For `G` acting freely on `P`, the scalars add on each vector of `Ad(P)`:
`(c + d) · v = c · v + d · v`, the sum being that of the fibre of `v`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleSMul_add_smul (c d : ℝ) (v : adjointBundle G P)
    (h : adjointBundleProj G P (adjointBundleSMul G P c v) =
      adjointBundleProj G P (adjointBundleSMul G P d v)) :
    adjointBundleSMul G P (c + d) v =
      adjointBundleAdd G P hP (adjointBundleSMul G P c v) (adjointBundleSMul G P d v) h := by
  obtain ⟨⟨x, X⟩, rfl⟩ := Quot.exists_rep v
  have e := transferSanity_adjointBundleAdd_mk hP x x (c • (show lieAlgebra G from X))
    (d • (show lieAlgebra G from X)) 1 (transferSanity_ρ_one_apply P x) h
  refine Eq.trans ?_ e.symm
  change transferSanityAdMk G P x ((c + d) • (show lieAlgebra G from X)) =
    transferSanityAdMk G P x (c • (show lieAlgebra G from X) +
      adjointRep G 1 (d • (show lieAlgebra G from X)))
  rw [add_smul, map_one, Module.End.one_apply]

/-- The zero section is injective, and for `G = ⊥`, whose Lie algebra is zero, it is onto `Ad(P)`:
there `Ad(P) → P/G` has one point in each fibre.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleZero_bot_bijective (Q : Action TopCat.{t} (⊥ : Subgroup (unitary A))) :
    Function.Bijective (adjointBundleZero ⊥ Q) := by
  refine ⟨fun b b' h => ?_, fun v => ?_⟩
  · have e := congrArg (adjointBundleProj ⊥ Q) h
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      adjointBundleZero_comp_proj] at e
  · obtain ⟨⟨x, X⟩, rfl⟩ := Quot.exists_rep v
    have hX : (show lieAlgebra (⊥ : Subgroup (unitary A)) from X) = 0 :=
      Subtype.ext ((Submodule.eq_bot_iff _).1 lieAlgebra_bot _
        (show lieAlgebra (⊥ : Subgroup (unitary A)) from X).2)
    exact ⟨transferSanityOrbitMk Q x, congrArg (transferSanityAdMk ⊥ Q x) hX.symm⟩

/-- Local triviality of `Ad(P) → P/G`: over an open `U ⊆ P/G` with a map `τ : P → G`, continuous
over `U` and equivariant (`τ(gx) = g τ(x)`), the projection has a trivialization with base `U`
and fibre `𝔤`, `[x, X] ↦ ([x], Ad(τ x)⁻¹X)`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointBundleProj_trivialization (U : Set (Unitary.orbitQuotient P)) (hU : IsOpen U)
    (τ : P.V → G) (hc : ContinuousOn τ (transferSanityOrbitMk P ⁻¹' U))
    (hτ : ∀ g x, transferSanityOrbitMk P x ∈ U → τ ((P.ρ g).hom x) = g * τ x) :
    ∃ e : Bundle.Trivialization (lieAlgebra G) (adjointBundleProj G P), e.baseSet = U ∧
      ∀ x X, transferSanityOrbitMk P x ∈ U →
        (e (transferSanityAdMk G P x X)).2 = adjointRep G (τ x)⁻¹ X := by
  classical
  have key : ∀ (g : G) (x : P.V) (X : lieAlgebra G), transferSanityOrbitMk P x ∈ U →
      adjointRep G (τ ((P.ρ g).hom x))⁻¹ (adjointRep G g X) = adjointRep G (τ x)⁻¹ X := by
    intro g x X hx
    rw [hτ g x hx, mul_inv_rev, map_mul, Module.End.mul_apply,
      ← Module.End.mul_apply (adjointRep G g⁻¹), ← map_mul (adjointRep G) g⁻¹ g, inv_mul_cancel,
      map_one, Module.End.one_apply]
  let toF : adjointBundle G P → Unitary.orbitQuotient P × lieAlgebra G :=
    Quot.lift (fun a : (P ⊗ adjointSpace G).V => (transferSanityOrbitMk P a.1,
      if transferSanityOrbitMk P a.1 ∈ U then adjointRep G (τ a.1)⁻¹ a.2 else 0)) (by
      rintro ⟨x, X⟩ _ ⟨g, rfl⟩
      have hπ : transferSanityOrbitMk P ((P.ρ g).hom x) = transferSanityOrbitMk P x :=
        ((transferSanityOrbitMk_eq_iff P x _).2 ⟨g, rfl⟩).symm
      refine Prod.ext hπ.symm ?_
      change (if transferSanityOrbitMk P x ∈ U then adjointRep G (τ x)⁻¹ X else 0) =
        (if transferSanityOrbitMk P ((P.ρ g).hom x) ∈ U then
          adjointRep G (τ ((P.ρ g).hom x))⁻¹ (adjointRep G g X) else 0)
      rw [hπ]
      split_ifs with hx
      · exact (key g x X hx).symm
      · rfl)
  let invF : Unitary.orbitQuotient P × lieAlgebra G → adjointBundle G P := fun b =>
    transferSanityAdMk G P (Quot.out b.1) (adjointRep G (τ (Quot.out b.1)) b.2)
  have hproj : ∀ v, (toF v).1 = adjointBundleProj G P v := fun v =>
    Quot.ind (β := fun v => (toF v).1 = adjointBundleProj G P v) (fun _ => rfl) v
  have hval : ∀ x (X : lieAlgebra G), transferSanityOrbitMk P x ∈ U →
      toF (transferSanityAdMk G P x X) = (transferSanityOrbitMk P x, adjointRep G (τ x)⁻¹ X) := by
    intro x X hx
    change (transferSanityOrbitMk P x,
      if transferSanityOrbitMk P x ∈ U then adjointRep G (τ x)⁻¹ X else 0) = _
    rw [if_pos hx]
  have hmk : ∀ x (Y : lieAlgebra G), transferSanityOrbitMk P x ∈ U →
      invF (transferSanityOrbitMk P x, Y) = transferSanityAdMk G P x (adjointRep G (τ x) Y) := by
    intro x Y hx
    obtain ⟨g, hg⟩ := (transferSanityOrbitMk_eq_iff P x
      (Quot.out (transferSanityOrbitMk P x))).1 (Quot.out_eq (transferSanityOrbitMk P x)).symm
    change transferSanityAdMk G P (Quot.out (transferSanityOrbitMk P x))
      (adjointRep G (τ (Quot.out (transferSanityOrbitMk P x))) Y) = _
    rw [← hg, hτ g x hx, map_mul, Module.End.mul_apply]
    exact (Quot.sound ⟨g, rfl⟩).symm
  have hout : ∀ b : Unitary.orbitQuotient P, transferSanityOrbitMk P (Quot.out b) = b :=
    fun b => Quot.out_eq b
  have hAd : ∀ (h : G) (Y : lieAlgebra G), adjointRep G h (adjointRep G h⁻¹ Y) = Y := by
    intro h Y
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hqZ : IsOpenMap (transferSanityOrbitMk (P ⊗ adjointSpace G)) :=
    transferSanityOrbitMk_isOpenMap _
  have hqP : IsOpenMap (transferSanityOrbitMk P) := transferSanityOrbitMk_isOpenMap _
  have hsrc : IsOpen ((adjointBundleProj G P : adjointBundle G P → _) ⁻¹' U) :=
    hU.preimage (adjointBundleProj G P).hom.continuous
  refine ⟨{ toFun := toF
            invFun := invF
            source := (adjointBundleProj G P : adjointBundle G P → _) ⁻¹' U
            target := U ×ˢ Set.univ
            map_source' := fun v hv => ⟨by rw [hproj]; exact hv, trivial⟩
            map_target' := fun b hb => by
              change transferSanityOrbitMk P (Quot.out b.1) ∈ U
              rw [hout]
              exact hb.1
            left_inv' := fun v hv => by
              obtain ⟨⟨x, X⟩, rfl⟩ := Quot.exists_rep v
              have hx : transferSanityOrbitMk P x ∈ U := hv
              change invF (toF (transferSanityAdMk G P x X)) = transferSanityAdMk G P x X
              rw [hval x X hx, hmk x _ hx]
              exact congrArg (transferSanityAdMk G P x) (hAd (τ x) X)
            right_inv' := fun b hb => by
              obtain ⟨b, Y⟩ := b
              have hx : transferSanityOrbitMk P (Quot.out b) ∈ U := by
                rw [hout]; exact hb.1
              change toF (transferSanityAdMk G P (Quot.out b)
                (adjointRep G (τ (Quot.out b)) Y)) = (b, Y)
              rw [hval _ _ hx, hout, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Module.End.one_apply]
            open_source := hsrc
            open_target := hU.prod isOpen_univ
            continuousOn_toFun := by
              refine transferSanity_continuousOn_of_isOpenMap hqZ
                (fun v => Quot.exists_rep v) continuous_quot_mk hsrc ?_
              refine ContinuousOn.congr (f := fun a : (P ⊗ adjointSpace G).V =>
                (transferSanityOrbitMk P a.1, adjointRep G (τ a.1)⁻¹ a.2)) ?_ ?_
              · refine ((continuous_quot_mk.comp continuous_fst).continuousOn).prodMk
                  (transferSanity_continuousOn_adjointRep ?_ ?_)
                · exact (transferSanity_continuous_inv G).comp_continuousOn
                    (hc.comp continuous_fst.continuousOn fun a ha => ha)
                · exact continuous_snd.continuousOn
              · rintro ⟨x, X⟩ hx
                exact hval x X hx
            continuousOn_invFun := by
              refine transferSanity_continuousOn_of_isOpenMap (hqP.prodMap IsOpenMap.id)
                ((show Function.Surjective (transferSanityOrbitMk P) from
                  fun b => Quot.exists_rep b).prodMap Function.surjective_id)
                ((show Continuous (transferSanityOrbitMk P) from continuous_quot_mk).prodMap
                  continuous_id) (hU.prod isOpen_univ) ?_
              refine ContinuousOn.congr (f := fun a : P.V × lieAlgebra G =>
                transferSanityAdMk G P a.1 (adjointRep G (τ a.1) a.2)) ?_ ?_
              · refine continuous_quot_mk.comp_continuousOn
                  (continuous_fst.continuousOn.prodMk
                    (transferSanity_continuousOn_adjointRep ?_ continuous_snd.continuousOn))
                exact hc.comp continuous_fst.continuousOn fun a ha => ha.1
              · rintro ⟨x, Y⟩ hx
                exact hmk x Y hx.1
            baseSet := U
            open_baseSet := hU
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun v _ => hproj v }, rfl, fun x X hx => ?_⟩
  change (toF (transferSanityAdMk G P x X)).2 = _
  rw [hval x X hx]

end AdjointBundleLaws

end Unitary

namespace ComplementaryLemmas

open Unitary OnePoint
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend_eq_pt)

section Collapse

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G : Subgroup (unitary A)}
  {D : Type u} [Category.{v} D]

/-- For `K = G` the identity is a collapse, with no suspension. -/
def selfCollapse (P : Action TopCat.{t} G) : AdjointCollapse (le_refl G) P 0 where
  emb := .const _ 0
  emb_smul _ _ := rfl
  deriv _ := 0
  hasDerivAt _ _ _ _ _ := hasDerivAt_const _ _
  retract := LinearMap.id
  retract_of_mem _ _ := rfl
  retract_adjointRep _ _ := rfl
  radius := 1
  radius_pos := one_pos
  map := 𝟙 (adjointThom G P)
  map_tube _ _ _ _ := rfl
  map_outside _ _ _ h := (h 1 0 (fun _ => inner_zero_right _) (Subsingleton.elim _ _)).elim

/-- For `K = G` the identity is a transfer, for every free `G`-space. -/
def selfTransfer [CompactSpace G] (hG : IsClosed (G : Set (unitary A))) (E : Action TopCat.{t} G)
    (hE : Continuous fun q : G × E.V => (E.ρ q.1).hom q.2)
    (hE' : ∀ (g : G) (x : E.V), (E.ρ g).hom x = x → g = 1)
    (Φ : Topology.FormalSuspension.{t} ⥤ D) : AdjointThomTransfer (le_refl G) E Φ where
  compact := inferInstance
  isClosed := hG
  continuous := hE
  free := hE'
  tr := 𝟙 (Φ.obj (suspensionSpectrum.obj (adjointThom G E)))
  collapse P f _ _ _ := ⟨0, selfCollapse P, by
    refine (Category.comp_id _).trans (congrArg Φ.map ?_)
    exact (Category.id_comp _).symm⟩

/-- On a compact space the transfer is the stable map of a collapse. -/
theorem exists_tr_eq {K : Subgroup (unitary A)} {hK : K ≤ G} {E : Action TopCat.{t} G}
    [CompactSpace E.V] [T2Space E.V] {Φ : Topology.FormalSuspension.{t} ⥤ D}
    (R : AdjointThomTransfer hK E Φ) :
    ∃ (N : ℕ) (c : AdjointCollapse hK E N), R.tr = Φ.map (desuspend c.map) := by
  obtain ⟨N, c, h⟩ := R.collapse E (𝟙 E) inferInstance inferInstance R.continuous
  refine ⟨N, c, ?_⟩
  rw [adjointThomMap_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp] at h
  refine h.trans (congrArg Φ.map ?_)
  exact (congrArg (fun b => desuspend c.map ≫ suspensionSpectrum.map b) (adjointThomMap_id _)).trans
    ((congrArg _ (suspensionSpectrum.map_id _)).trans (Category.comp_id _))

/-- For `K = G` the point over `[x, X]` at the centre of the tube goes to the point over `[x, X]` with
coordinates zero. -/
theorem self_collapse_center {P : Action TopCat.{t} G} {N : ℕ}
    (c : AdjointCollapse (le_refl G) P N) (x : P.V) (X : lieAlgebra G) :
    c.map.right.hom (suspPoint (adjointThomMk G x X) (c.emb x)) =
      suspPoint (adjointThomMk G (P := (Action.res TopCat.{t} _).obj P) x X) 0 := by
  have h := c.map_tube x X 0 fun _ => inner_zero_right _
  rwa [OpenPartialHomeomorph.univBall_apply_zero, c.deriv_eq_zero, LinearMap.zero_apply, zero_add,
    c.retract_of_mem X X.2] at h

/-- For a finite group the tubes around different sheets are disjoint: a collapse is one-to-one on
the points that do not go to the base point. -/
theorem injOn_collapse [Finite G] {K : Subgroup (unitary A)} {hK : K ≤ G} {P : Action TopCat.{t} G}
    {N : ℕ} (c : AdjointCollapse hK P N) :
    Set.InjOn c.map.right.hom {q | c.map.right.hom q ≠ PointedTopCat.pt _} := by
  have := subsingleton_lieAlgebra (G := G)
  have : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective hK)
  have := subsingleton_lieAlgebra (G := K)
  have key (q : ((iteratedSuspension N).obj (adjointThom G P)).right)
      (hq : c.map.right.hom q ≠ PointedTopCat.pt _) : ∃ (x : P.V) (y : EuclideanSpace ℝ (Fin N)),
        q = suspPoint (adjointThomMk G x 0)
          (OpenPartialHomeomorph.univBall (c.emb x) c.radius y) ∧ c.map.right.hom q =
            suspPoint (adjointThomMk K (P := (Action.res TopCat.{t} _).obj P) x 0) y := by
    obtain rfl | ⟨q, z, hq', rfl⟩ := eq_pt_or_exists_suspPoint q
    · exact (hq (PointedTopCat.hom_pt _)).elim
    obtain ⟨x, X, rfl⟩ := (adjointThom_eq_pt_or q).resolve_left hq'
    by_contra! h
    refine hq (c.map_outside x X z ?_)
    rintro g y hy rfl
    have hx : adjointThomMk G x X = adjointThomMk G ((P.ρ g).hom x) 0 :=
      adjointThomMk_eq_iff.2 ⟨g, rfl, Subsingleton.elim _ _⟩
    refine h _ y (by rw [hx]) ?_
    rw [hx, c.map_tube _ _ _ hy, map_zero, map_zero, zero_add]
  intro q hq q' hq' h
  obtain ⟨x, y, rfl, h1⟩ := key q hq
  obtain ⟨x', y', rfl, h1'⟩ := key q' hq'
  rw [h1, h1'] at h
  obtain ⟨h2, h3⟩ := ThomCollapse.eq_of_cubeSuspend_eq N
    (ThomCollapse.toCube_notMem_boundary y) (adjointThomMk_ne_pt _ _) h
  obtain ⟨k, hk, -⟩ := adjointThomMk_eq_iff.1 h3
  change (P.ρ (Subgroup.inclusion hK k)).hom x = x' at hk
  obtain rfl := ThomCollapse.injective_toCube h2
  rw [← hk, c.emb_smul]
  exact congrArg (suspPoint · _)
    (adjointThomMk_eq_iff.2 ⟨Subgroup.inclusion hK k, rfl, Subsingleton.elim _ _⟩)

/-- For `K = G` and a compact space the identity is the only transfer. -/
theorem tr_eq_id {E : Action TopCat.{t} G} [CompactSpace E.V] [T2Space E.V]
    {Φ : Topology.FormalSuspension.{t} ⥤ D} (R : AdjointThomTransfer (le_refl G) E Φ) :
    R.tr = 𝟙 (Φ.obj (suspensionSpectrum.obj (adjointThom G E))) := by
  obtain ⟨N, c, h⟩ := exists_tr_eq R
  exact h.trans ((congrArg Φ.map c.desuspend_eq_id).trans (Φ.map_id _))

/-- The Thom space of a finite group with the trivial subgroup is the group with a disjoint base
point. It is discrete. -/
theorem discreteTopology_adjointThom (G : Subgroup (unitary A)) [Finite G] :
    DiscreteTopology (adjointThom ⊥ ((Action.res TopCat.{t} (Subgroup.inclusion
      (bot_le : ⊥ ≤ G))).obj (leftTranslation G))).right := by
  let P := (Action.res TopCat.{t} (Subgroup.inclusion (bot_le : ⊥ ≤ G))).obj (leftTranslation G)
  have : Finite P.V := inferInstanceAs (Finite G)
  have : T2Space P.V := inferInstanceAs (T2Space G)
  have := subsingleton_lieAlgebra (G := (⊥ : Subgroup (unitary A)))
  have : Finite (OnePoint (lieAlgebra (⊥ : Subgroup (unitary A)))) :=
    inferInstanceAs (Finite (Option _))
  have : T2Space (adjointThom ⊥ P).right := t2Space_adjointThom
  have : Finite (adjointThom ⊥ P).right := inferInstanceAs (Finite (Quot (AdjointThomRel ⊥ P)))
  infer_instance

open Classical in
/-- The map from the finite group `G` with a disjoint base point to `G/G` with a disjoint base point
which sends all elements except `1` to the base point. -/
def sheet (G : Subgroup (unitary A)) [Finite G] : adjointThom ⊥ ((Action.res TopCat.{t}
    (Subgroup.inclusion (bot_le : ⊥ ≤ G))).obj (leftTranslation G)) ⟶
      adjointThom G (leftTranslation G) :=
  Under.homMk (TopCat.ofHom ⟨fun q => if q = adjointThomMk ⊥ (1 : G) 0 then
      adjointThomMk G (P := leftTranslation G) (1 : G) 0 else (adjointThom G _).pt,
    letI := discreteTopology_adjointThom G
    continuous_of_discreteTopology (α := (adjointThom ⊥ ((Action.res TopCat.{t}
      (Subgroup.inclusion (bot_le : ⊥ ≤ G))).obj (leftTranslation G))).right)⟩) (by
      ext ⟨⟩
      exact if_neg fun h => adjointThomMk_ne_pt _ _ h.symm)

/-- **One sheet.** For a finite group `G` acting on itself and the trivial subgroup, the transfer
from the point `G/G` to the points of `G` is the identity on each of them. So it is not zero. -/
theorem tr_comp_sheet [Finite G] {Φ : Topology.FormalSuspension.{t} ⥤ D}
    (R : AdjointThomTransfer (bot_le : ⊥ ≤ G) (leftTranslation G) Φ) :
    R.tr ≫ Φ.map (suspensionSpectrum.map (sheet G)) = 𝟙 _ := by
  have := subsingleton_lieAlgebra (G := G)
  have := subsingleton_lieAlgebra (G := (⊥ : Subgroup (unitary A)))
  have : Finite (leftTranslation G).V := inferInstanceAs (Finite G)
  have : T2Space (leftTranslation G).V := inferInstanceAs (T2Space G)
  have : T2Space (adjointThom G (leftTranslation G)).right := t2Space_adjointThom
  obtain ⟨N, c, h⟩ := exists_tr_eq R
  have hone : (sheet G).right.hom (adjointThomMk ⊥ (1 : G) 0) =
      adjointThomMk G (P := leftTranslation G) (1 : G) 0 := if_pos rfl
  have hne (g : G) (hg : g ≠ 1) : (sheet G).right.hom (adjointThomMk ⊥ g 0) =
      (adjointThom G (leftTranslation G)).pt := if_neg fun h => by
    obtain ⟨k, hk, -⟩ := adjointThomMk_eq_iff.1 h
    have hk' : Subgroup.inclusion bot_le k * g = 1 := hk
    rw [Subsingleton.elim k 1, map_one, one_mul] at hk'
    exact hg hk'
  rw [h, ← Φ.map_comp, ← desuspend_map _ N, desuspend_comp]
  refine (congrArg Φ.map ((desuspend_congr ?_).trans (desuspend_id _ N))).trans (Φ.map_id _)
  have hpt (q : ((iteratedSuspension N).obj (adjointThom G (leftTranslation G))).right)
      (hq : q = PointedTopCat.pt _) : (c.map ≫ (iteratedSuspension N).map (sheet G)).right.hom q =
        PointedTopCat.pt _ := by
    rw [hq]
    exact PointedTopCat.hom_pt _
  have hmk (x : G) (X : lieAlgebra G) : adjointThomMk G (P := leftTranslation G) (1 : G) 0 =
      adjointThomMk G x X := adjointThomMk_eq_iff.2 ⟨x, mul_one x, Subsingleton.elim _ _⟩
  have htube (g : G) (y : EuclideanSpace ℝ (Fin N)) : c.map.right.hom (suspPoint
      (adjointThomMk G (P := leftTranslation G) g 0)
        (OpenPartialHomeomorph.univBall (c.emb g) c.radius y)) =
          suspPoint (adjointThomMk ⊥ g 0) y := by
    refine (c.map_tube g 0 y fun Y => ?_).trans ?_
    · rw [Subsingleton.elim Y 0, map_zero]
      exact inner_zero_left _
    · rw [map_zero, map_zero, zero_add]
  refine homotopic_id_of_ball_collapse (Q := PUnit.{t + 1} ⊕ PUnit.{t + 1}) (N := N)
    (X := adjointThom G (leftTranslation G)) (π := Sum.elim (fun _ => adjointThomMk G (1 : G) 0)
      fun _ => (adjointThom G _).pt) (.of_compact_t2 ?_ ?_) (c := fun _ => c.emb (1 : G))
        continuous_const c.radius_pos _ ?_ ?_
  · exact continuous_const.sumElim continuous_const
  · intro q
    obtain rfl | ⟨x, X, rfl⟩ := adjointThom_eq_pt_or q
    · exact ⟨.inr ⟨⟩, rfl⟩
    · exact ⟨.inl ⟨⟩, hmk x X⟩
  · rintro (_ | _) y
    · change ((iteratedSuspension N).map (sheet G)).right.hom (c.map.right.hom (suspPoint
        (adjointThomMk G (1 : G) 0) (OpenPartialHomeomorph.univBall (c.emb (1 : G)) c.radius y))) =
          suspPoint _ y
      rw [htube, suspension_map_suspPoint]
      exact congrArg (suspPoint · y) hone
    · exact (hpt _ (cubeSuspend_eq_pt N _ _ (.inr rfl))).trans
        (cubeSuspend_eq_pt N _ _ (.inr rfl)).symm
  · rintro (_ | _) z hz
    · change ((iteratedSuspension N).map (sheet G)).right.hom (c.map.right.hom (suspPoint
        (adjointThomMk G (1 : G) 0) z)) = PointedTopCat.pt _
      by_cases hg : ∃ (g : G) (y : EuclideanSpace ℝ (Fin N)),
          OpenPartialHomeomorph.univBall (c.emb g) c.radius y = z
      · obtain ⟨g, y, rfl⟩ := hg
        rw [hmk g 0, htube, suspension_map_suspPoint]
        refine (congrArg (suspPoint · y) (hne g ?_)).trans
          (cubeSuspend_eq_pt N _ _ (.inr rfl))
        rintro rfl
        refine hz ?_
        rw [← OpenPartialHomeomorph.univBall_target _ c.radius_pos]
        exact OpenPartialHomeomorph.map_source _ (by
          rw [OpenPartialHomeomorph.univBall_source]; trivial)
      · rw [c.map_outside _ _ _ fun g y _ h => hg ⟨g * 1, y, h⟩]
        exact PointedTopCat.hom_pt _
    · exact hpt _ (cubeSuspend_eq_pt N _ _ (.inr rfl))

/-- The unit sphere of `ℝ^(n+1)` with the group `{1, -1}` of unitary elements of `ℝ`. -/
def antipodalSphere (n : ℕ) : Action TopCat.{0} (⊤ : Subgroup (unitary ℝ)) where
  V := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun x => ⟨((g : unitary ℝ) : ℝ) • x.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, CStarRing.norm_coe_unitary, one_mul,
            mem_sphere_zero_iff_norm.1 x.2]⟩,
        by fun_prop⟩
      map_one' := TopCat.ext fun x => Subtype.ext (one_smul ℝ x.1)
      map_mul' g h := TopCat.ext fun x => Subtype.ext (mul_smul _ _ x.1) }

/-- The unitary elements of `ℝ` are `1` and `-1`. -/
theorem coe_unitary_real (g : unitary ℝ) : (g : ℝ) = 1 ∨ (g : ℝ) = -1 :=
  mul_self_eq_one_iff.1 ((Unitary.mem_iff.1 g.2).1)

theorem finite_unitary_real : Finite (⊤ : Subgroup (unitary ℝ)) :=
  Finite.of_injective (β := ({1, -1} : Set ℝ)) (fun g => ⟨g, coe_unitary_real g⟩)
    fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))

/-- **The double cover of projective space.** The collapse for the inclusion of the unit sphere in
`ℝ^(n+1)` and the radius `1` is a transfer from `ℝP^n` to `S^n`. -/
theorem exists_projectiveTransfer (n : ℕ) (Φ : Topology.FormalSuspension.{0} ⥤ D) :
    ∃ (c : AdjointCollapse bot_le (antipodalSphere n) (n + 1))
      (R : AdjointThomTransfer bot_le (antipodalSphere n) Φ),
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, c.emb x = x) ∧
          c.radius = 1 ∧ R.tr = Φ.map (desuspend c.map) := by
  have := finite_unitary_real
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace (antipodalSphere n).V := inferInstanceAs (CompactSpace S)
  have : T2Space (antipodalSphere n).V := inferInstanceAs (T2Space S)
  have h (g : (⊤ : Subgroup (unitary ℝ))) (hg : g ≠ 1) (x : S) :
      (((antipodalSphere n).ρ g).hom x : S).1 = -x.1 := by
    have hg' : ((g : unitary ℝ) : ℝ) = -1 :=
      (coe_unitary_real g).resolve_left fun h => hg (Subtype.ext (Subtype.ext h))
    change ((g : unitary ℝ) : ℝ) • x.1 = -x.1
    rw [hg', neg_one_smul]
  have hx (x : S) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  obtain ⟨c, R, h1, h2, h3⟩ := exists_finiteTransfer (E := antipodalSphere n) (K := ⊥)
    (fun g (x : S) e => by
      by_contra hg
      have e' : -x.1 = x.1 := (h g hg x).symm.trans (congrArg Subtype.val e)
      have e'' : (2 : ℝ) • x.1 = 0 := by
        rw [two_smul]
        exact (congrArg (· + x.1) e'.symm).trans (neg_add_cancel x.1)
      exact one_ne_zero ((hx x).symm.trans
        (norm_eq_zero.2 ((smul_eq_zero_iff_right two_ne_zero).1 e'')))) bot_le
    ⟨fun x : S => x.1, continuous_subtype_val⟩ (fun k x => by
      rw [Subsingleton.elim k 1, map_one, map_one]; rfl) one_pos (fun g (x : S) hg => by
        change 1 + 1 ≤ dist x.1 (((antipodalSphere n).ρ g).hom x : S).1
        rw [h g (fun e => hg (by rw [e]; exact one_mem _)), dist_eq_norm, sub_neg_eq_add,
          ← two_smul ℝ x.1, norm_smul, hx]
        norm_num) Φ
  exact ⟨c, R, fun x => by rw [h1]; rfl, h2, h3⟩

/-- **The circle acting on itself.** It is embedded as the unit circle in the plane. At the centre of
the tube the collapse sends the tangent vector `X` at `1` to the tangent vector `X x` at `x`. -/
theorem exists_circleCollapse_center :
    ∃ c : AdjointCollapse (bot_le : (⊥ : Subgroup (unitary ℂ)) ≤ ⊤) (leftTranslation ⊤) 2,
      (∀ x : (⊤ : Subgroup (unitary ℂ)), c.emb x =
        Complex.orthonormalBasisOneI.repr ((x : unitary ℂ) : ℂ)) ∧
          ∀ (x : (⊤ : Subgroup (unitary ℂ))) (X : lieAlgebra (⊤ : Subgroup (unitary ℂ))),
            c.map.right.hom (suspPoint (adjointThomMk ⊤ x X)
              (Complex.orthonormalBasisOneI.repr (x : unitary ℂ))) =
                suspPoint (adjointThomMk ⊥ x 0)
                  (Complex.orthonormalBasisOneI.repr ((X : ℂ) * (x : unitary ℂ))) := by
  obtain ⟨c, -, he⟩ := exists_circleCollapse
  have := subsingleton_lieAlgebra (G := (⊥ : Subgroup (unitary ℂ)))
  have he' (x : (⊤ : Subgroup (unitary ℂ))) :
      c.emb x = Complex.orthonormalBasisOneI.repr ((x : unitary ℂ) : ℂ) := by
    rw [he]
    ext i
    rw [Complex.orthonormalBasisOneI_repr_apply]
  refine ⟨c, he', fun x X => ?_⟩
  obtain ⟨γ, h0, hγ⟩ := X.2
  have h1 : c.deriv x X = Complex.orthonormalBasisOneI.repr ((X : ℂ) * (x : unitary ℂ)) := by
    refine (c.hasDerivAt x γ X h0 hγ).unique ?_
    refine ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hγ.mul_const ((x : unitary ℂ) : ℂ)))).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact he' (γ t * x)
  have h2 := c.map_tube x X 0 fun _ => inner_zero_right _
  rw [OpenPartialHomeomorph.univBall_apply_zero, h1, add_zero, he',
    Subsingleton.elim (c.retract X) 0] at h2
  exact h2

open Pin2Collapse Quaternion in
/-- **The transfer for `SU(2) ⊇ Pin(2)`** on the unit sphere of `ℍ^n`. It goes from the Thom space
of the adjoint bundle over `ℍP^(n-1)` to the Thom space of a line bundle over the quotient by
`Pin(2)`. -/
theorem exists_pin2Transfer (n : ℕ) (Φ : Topology.FormalSuspension.{0} ⥤ D) :
    ∃ (N : ℕ) (c : AdjointCollapse (le_top : pin2 ≤ ⊤) (sp1UnitSphere n) N)
      (R : AdjointThomTransfer (le_top : pin2 ≤ ⊤) (sp1UnitSphere n) Φ),
        R.tr = Φ.map (desuspend c.map) := by
  have := compactSpace_sp1
  have := compactSpace_sp1UnitSphere n
  have : T2Space (sp1UnitSphere n).V := inferInstanceAs (T2Space (Sphere n))
  obtain ⟨c, R, -, -, h⟩ := exists_adjointThomTransfer (E := sp1UnitSphere n) le_top isClosed_pin2
    (continuous_sp1UnitSphere n) (sp1UnitSphere_free n) emb emb_smul deriv continuous_deriv
    hasDerivAt_emb mem_lieAlgebra_of_deriv_eq_zero retract
    (fun X h => Subtype.ext (mem_lieAlgebra_pin2.1 h).symm) retract_adjointRep
    (r := 1 / 4) (by norm_num) tube Φ
  exact ⟨_, c, R, h⟩

/-- The roots of unity are not closed in the unit circle. -/
theorem not_isClosed_torsion : ¬ IsClosed (CommGroup.torsion (unitary ℂ) : Set (unitary ℂ)) := by
  intro h
  let e (x : ℝ) : unitary ℂ := ⟨Complex.exp (x * (2 * Real.pi * Complex.I)), by
    have h1 : ‖Complex.exp (x * (2 * Real.pi * Complex.I))‖ = 1 := by
      have h2 := Complex.norm_exp_ofReal_mul_I (x * (2 * Real.pi))
      push_cast at h2
      rwa [← mul_assoc]
    have h2 : star (Complex.exp (x * (2 * Real.pi * Complex.I))) *
        Complex.exp (x * (2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1,
        one_pow, Complex.ofReal_one]
    exact Unitary.mem_iff.2 ⟨h2, (mul_comm _ _).trans h2⟩⟩
  have he : Continuous e := Continuous.subtype_mk (by fun_prop) _
  have hpow (x : ℝ) (n : ℕ) (hx : e x ^ n = 1) : ∃ m : ℤ, (n : ℝ) * x = m := by
    have h1 : Complex.exp (x * (2 * Real.pi * Complex.I)) ^ n = 1 := congrArg Subtype.val hx
    rw [← Complex.exp_nat_mul] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    rw [← mul_assoc] at hm
    have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero hm
    exact ⟨m, by exact_mod_cast h2⟩
  have h1 (x : ℝ) : e x ∈ CommGroup.torsion (unitary ℂ) := by
    have h2 : IsClosed (e ⁻¹' (CommGroup.torsion (unitary ℂ))) := h.preimage he
    have h3 : Set.range ((↑) : ℚ → ℝ) ⊆ e ⁻¹' (CommGroup.torsion (unitary ℂ)) := by
      rintro _ ⟨q, rfl⟩
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨q.den, q.den_pos, Subtype.ext ?_⟩
      change Complex.exp ((q : ℝ) * (2 * Real.pi * Complex.I)) ^ q.den = 1
      rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_eq_one_iff]
      refine ⟨q.num, congrArg (· * (2 * (Real.pi : ℂ) * Complex.I)) ?_⟩
      have h4 := Rat.den_mul_eq_num q
      exact_mod_cast h4
    have h4 := h2.closure_subset_iff.2 h3
    rw [Rat.denseRange_cast.closure_range] at h4
    exact h4 (Set.mem_univ x)
  obtain ⟨n, hn, h5⟩ := isOfFinOrder_iff_pow_eq_one.1 (h1 Real.pi)
  obtain ⟨m, hm⟩ := hpow _ n h5
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact irrational_pi ⟨m / n, by
    push_cast
    rw [div_eq_iff hn', mul_comm, hm]⟩

/-- A transfer exists only for closed subgroups, so there is none for the roots of unity in the
circle, even over the empty space. -/
theorem isEmpty_torsionTransfer (E : Action TopCat.{0} (⊤ : Subgroup (unitary ℂ)))
    (Φ : Topology.FormalSuspension.{0} ⥤ D) :
    IsEmpty (AdjointThomTransfer (le_top : CommGroup.torsion (unitary ℂ) ≤ ⊤) E Φ) :=
  ⟨fun R => not_isClosed_torsion R.isClosed⟩

end Collapse

end ComplementaryLemmas
