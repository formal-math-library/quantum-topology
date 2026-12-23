import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LubinTateWitt
import Canon.RingTheory.FormalGroup.FormalAModule.CartierTheory
import Mathlib.FieldTheory.Perfect

/-!
# The curves of the Lubin–Tate formal `A`-module over a perfect field

Let `A` be a discrete valuation ring with residue field `k` of `q` elements and `l` a perfect
extension of `k`. The Lubin–Tate formal `A`-module over `l` has `A`-height `1`, and its `q`-typical
curves are the ramified Witt vectors `W(l)`, so they are an instance of the set-up (30.3.15), in
equal and in mixed characteristic.
-/

noncomputable section

universe u

open MvPowerSeries IsLocalRing CategoryTheory

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule RamifiedWitt MvFormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

section Witt

variable {A : Type u} [CommRing A] {π : A} {q : ℕ} (W : RamifiedWittVectorFunctor.{u, u} A π q)
  (h : IsBase π q) (B : CommAlgCat.{u} A)

include h

/-- The Verschiebung is additive. -/
theorem verschiebung_add (x y : W.toFunctor.obj B) :
    W.verschiebung B (x + y) = W.verschiebung B x + W.verschiebung B y := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  obtain ⟨y, rfl⟩ := exists_map_eq W B y
  rw [← map_add, ← map_verschiebung, ← map_verschiebung, ← map_verschiebung, ← map_add]
  refine congrArg _ (ext_ghost W h fun n ↦ ?_)
  cases n with
  | zero => rw [map_add, ghost_zero_verschiebung, ghost_zero_verschiebung, ghost_zero_verschiebung,
      add_zero]
  | succ n => rw [map_add, ghost_succ_verschiebung W h, ghost_succ_verschiebung W h,
      ghost_succ_verschiebung W h, map_add, mul_add]

/-- `f_π V_q = π`. -/
theorem frobenius_verschiebung (x : W.toFunctor.obj B) :
    (W.frobenius.app B).hom (W.verschiebung B x) = π • x := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  rw [← map_verschiebung, ← map_frobenius, ← map_smul]
  refine congrArg _ (ext_ghost W h fun n ↦ ?_)
  rw [W.ghost_frobenius, ghost_succ_verschiebung W h, map_smul, Algebra.smul_def]

/-- `V_q f_π = π` if `π` is zero in the algebra. -/
theorem verschiebung_frobenius (hB : algebraMap A B π = 0) (x : W.toFunctor.obj B) :
    W.verschiebung B ((W.frobenius.app B).hom x) = π • x := by
  rw [← frobenius_verschiebung W h]
  refine (W.coord B).injective (funext fun k ↦ ?_)
  rw [coord_frobenius W h B hB, RamifiedWittVectorFunctor.verschiebung,
    RamifiedWittVectorFunctor.verschiebung, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    coord_frobenius W h B hB]
  split_ifs
  · rw [zero_pow h.ne_zero]
  · rfl

/-- If `π` is zero in the algebra and its elements have `q`-th roots, then the Witt vectors whose
first coordinate is zero are the multiples of `π`. -/
theorem exists_smul_eq_of_coord_zero (hB : algebraMap A B π = 0) (hroot : ∀ b : B, ∃ c, c ^ q = b)
    {x : W.toFunctor.obj B} (hx : W.coord B x 0 = 0) : ∃ y : W.toFunctor.obj B, π • y = x := by
  choose r hr using hroot
  refine ⟨(W.coord B).symm fun k ↦ r (W.coord B x (k + 1)),
    (W.coord B).injective (funext fun k ↦ ?_)⟩
  rw [← verschiebung_frobenius W h B hB, RamifiedWittVectorFunctor.verschiebung,
    Equiv.apply_symm_apply, coord_frobenius W h B hB, Equiv.apply_symm_apply, hr]
  cases k with
  | zero => rw [if_pos rfl, hx]
  | succ k => rw [if_neg k.succ_ne_zero, Nat.add_sub_cancel]

end Witt

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] {π : A}
  (hπ : Irreducible π) {q : ℕ} (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)
  (W : RamifiedWittVectorFunctor.{u, u} A π q) (l : Type u) [Field l] [Algebra A l]
  [Algebra (ResidueField A) l] [IsScalarTower A (ResidueField A) l]

omit [Finite (ResidueField A)] in
include hπ in
/-- `π` is zero in an extension of the residue field. -/
theorem algebraMap_uniformizer_eq_zero : algebraMap A l π = 0 := by
  have h : algebraMap A (ResidueField A) π = 0 :=
    (residue_eq_zero_iff π).2 ((mem_maximalIdeal π).2 hπ.not_isUnit)
  rw [IsScalarTower.algebraMap_apply A (ResidueField A) l, h, map_zero]

omit [Algebra A l] [IsScalarTower A (ResidueField A) l] in
/-- A perfect extension of the residue field contains the `q`-th roots of its elements. -/
theorem exists_pow_card_eq [PerfectField l] (b : l) : ∃ c, c ^ Nat.card (ResidueField A) = b := by
  have := Fintype.ofFinite (ResidueField A)
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField A) (ringChar (ResidueField A))
  have : Fact (ringChar (ResidueField A)).Prime := ⟨hp⟩
  have : CharP l (ringChar (ResidueField A)) :=
    charP_of_injective_algebraMap (algebraMap (ResidueField A) l).injective _
  have := PerfectField.toPerfectRing (K := l) (ringChar (ResidueField A))
  obtain ⟨c, hc⟩ := (bijective_iterateFrobenius l (ringChar (ResidueField A)) n).surjective b
  exact ⟨c, by rw [Nat.card_eq_fintype_card, hn, ← hc]; rfl⟩

omit [Algebra (ResidueField A) l] [IsScalarTower A (ResidueField A) l] in
/-- The Lubin–Tate formal `A`-module over `l` is the image of one with a logarithm. -/
theorem hasPresentation_lubinTateModule : HasPresentation K (lubinTateModule K hπ hcard hq l) :=
  hasPresentation (isLogPresentation_lubinTateModule K hπ hcard hq (B' := MvPolynomial l A)
    (L := MvPolynomial l K) (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K))
    (MvPolynomial.aeval id))

omit [Algebra (ResidueField A) l] [IsScalarTower A (ResidueField A) l] in
/-- The `q`-typical curves are those of the Witt vectors. -/
theorem mem_qTypicalCurves_iff_exists
    (γ : (lubinTateModule K hπ hcard hq l).toInfiniteDimFormalAModule.Curve l) :
    γ ∈ (lubinTateModule K hπ hcard hq l).toInfiniteDimFormalAModule.qTypicalCurves K l q ↔
      ∃ x, wittPoint K hπ hcard hq W (CommAlgCat.of A l) x = γ := by
  rw [mem_qTypicalCurves_iff hπ hcard hq (hasPresentation_lubinTateModule K hπ hcard hq l)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_wittPoint_eq K hπ hcard hq W (CommAlgCat.of A l) h
    exact ⟨x, InfiniteDimFormalAModule.Curve.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact MvFormalGroup.Curve.ext (qTypification_wittPoint K hπ hcard hq W (CommAlgCat.of A l) x)

omit [Algebra (ResidueField A) l] [IsScalarTower A (ResidueField A) l] in
/-- The product with `(b, 0, 0, …)` is the operator `⟨b⟩` on curves. -/
theorem homothety_wittPointLinear (b : l) (x : W.toFunctor.obj (CommAlgCat.of A l)) :
    (wittPointLinear K hπ hcard hq W (CommAlgCat.of A l) x).homothety b =
      wittPointLinear K hπ hcard hq W (CommAlgCat.of A l)
        ((W.coord (CommAlgCat.of A l)).symm (fun k ↦ if k = 0 then b else 0) * x) := by
  have h : IsBase π q := hcard ▸ isBase_of_irreducible hπ
  refine InfiniteDimFormalAModule.Curve.ext (funext fun i ↦
    (rescale_wittCurve K hπ hcard hq b (W.coord (CommAlgCat.of A l) x)).trans ?_)
  exact congrArg (wittCurve K hπ hcard hq (B := l))
    (funext fun k ↦ (coord_teichmuller_mul W h (CommAlgCat.of A l) b x k).symm)

/-- The Lubin–Tate formal `A`-module has `A`-height `1`. -/
theorem aHeight_lubinTateModule [PerfectField l] :
    (lubinTateModule K hπ hcard hq l).aHeight K hπ = 1 := by
  have h : IsBase π q := hcard ▸ isBase_of_irreducible hπ
  have hB := algebraMap_uniformizer_eq_zero hπ l
  obtain ⟨W⟩ := nonempty_ramifiedWittVectorFunctor.{u, u} hπ hcard
  subst hcard
  let E := wittPointLinear K hπ rfl hq W (CommAlgCat.of A l)
  have hE : Function.Injective E := wittPointLinear_injective K hπ rfl hq W (CommAlgCat.of A l)
  have hC (γ) := mem_qTypicalCurves_iff_exists K hπ rfl hq W l γ
  let t (b : l) : W.toFunctor.obj (CommAlgCat.of A l) :=
    (W.coord (CommAlgCat.of A l)).symm fun k ↦ if k = 0 then b else 0
  have hghost (x : W.toFunctor.obj (CommAlgCat.of A l)) :
      W.ghost 0 (CommAlgCat.of A l) x = W.coord (CommAlgCat.of A l) x 0 := by
    rw [ghost_eq]
    simp [ghost]
  have ht (b : l) : W.ghost 0 (CommAlgCat.of A l) (t b) = b := by
    rw [hghost, Equiv.apply_symm_apply, if_pos rfl]
  have hsmul (x : W.toFunctor.obj (CommAlgCat.of A l)) :
      W.ghost 0 (CommAlgCat.of A l) (π • x) = 0 := by
    rw [map_smul, Algebra.smul_def]
    exact (congrArg (· * _) hB).trans (zero_mul _)
  refine le_antisymm (sInf_le ⟨1, ⟨fun _ ↦ ⟨E 1, (hC _).2 ⟨1, rfl⟩⟩, fun x ↦ ?_, ?_⟩, Nat.cast_one⟩)
    (le_sInf ?_)
  · obtain ⟨w, hw⟩ := (hC _).1 x.2
    obtain ⟨y, hy⟩ := exists_smul_eq_of_coord_zero W h (CommAlgCat.of A l) hB
      (exists_pow_card_eq l) (x := w - t (W.coord (CommAlgCat.of A l) w 0) * 1)
      (by rw [← hghost, map_sub, mul_one, ht, hghost, sub_self])
    refine ⟨fun _ ↦ W.coord (CommAlgCat.of A l) w 0, ⟨E y, (hC _).2 ⟨y, rfl⟩⟩, ?_⟩
    rw [Fin.sum_univ_one, ← hw]
    change E w - (E 1).homothety _ = π • E y
    rw [homothety_wittPointLinear, ← map_sub, ← map_smul, ← hy]
  · rintro b ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (hC _).1 y.2
    rw [Fin.sum_univ_one, ← hz] at hy
    change (E 1).homothety _ = π • E z at hy
    rw [homothety_wittPointLinear, ← map_smul] at hy
    have h1 := congrArg (W.ghost 0 (CommAlgCat.of A l)) (hE hy)
    rw [mul_one, hsmul] at h1
    exact funext fun i ↦ (congrArg b (Subsingleton.elim i 0)).trans ((ht _).symm.trans h1)
  · rintro _ ⟨n, ⟨e, he, -⟩, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨b, y, hy⟩ := he ⟨E 1, (hC _).2 ⟨1, rfl⟩⟩
      obtain ⟨z, hz⟩ := (hC _).1 y.2
      rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ← hz] at hy
      change E 1 = π • E z at hy
      rw [← map_smul] at hy
      have h1 := congrArg (W.ghost 0 (CommAlgCat.of A l)) (hE hy)
      rw [hsmul, map_one] at h1
      exact absurd h1 one_ne_zero
    · exact Nat.one_le_cast.2 hn

/-- The Lubin–Tate formal `A`-module over a perfect extension `l` of the residue field, with `W(l)`
for its `q`-typical curves, is an instance of the set-up (30.3.15). -/
def curveLiftingSetup [PerfectField l] : CurveLiftingSetup K hπ hq W l
    (lubinTateModule K hπ hcard hq l) (W.toFunctor.obj (CommAlgCat.of A l)) :=
  have h : IsBase π q := hcard ▸ isBase_of_irreducible hπ
  let E := wittPointLinear K hπ hcard hq W (CommAlgCat.of A l)
  { card_residueField := hcard
    finiteHeight := by
      rw [aHeight_lubinTateModule K hπ hcard hq l]
      exact ENat.one_ne_top
    toCurve := fun x ↦ ⟨(E x).toFun, (E x).constantCoeff_toFun⟩
    injective := fun x y hxy ↦ wittPointLinear_injective K hπ hcard hq W (CommAlgCat.of A l)
      (InfiniteDimFormalAModule.Curve.ext (congrArg MvFormalGroup.Curve.toFun hxy))
    range_eq := by
      refine Set.ext fun γ ↦ ⟨?_, fun hγ ↦ ?_⟩
      · rintro ⟨x, rfl⟩
        exact MvFormalGroup.Curve.ext
          (qTypification_wittPoint K hπ hcard hq W (CommAlgCat.of A l) x)
      · obtain ⟨x, hx⟩ := exists_wittPoint_eq K hπ hcard hq W (CommAlgCat.of A l) hγ
        exact ⟨x, MvFormalGroup.Curve.ext hx⟩
    map_add := fun x y ↦ MvFormalGroup.Curve.ext
      (congrArg InfiniteDimFormalAModule.Curve.toFun (map_add E x y))
    η := {
      toFun := (W.frobenius.app (CommAlgCat.of A l)).hom
      map_add' := map_add _
      map_smul' := fun a x ↦ map_mul _ a x }
    toCurve_η := fun x ↦ MvFormalGroup.Curve.ext
      (frobenius_wittPoint K hπ hcard hq W (CommAlgCat.of A l) x).symm
    ζ := {
      toFun := W.verschiebung (CommAlgCat.of A l)
      map_zero' := by
        have := verschiebung_add W h (CommAlgCat.of A l) 0 0
        rw [add_zero] at this
        exact left_eq_add.1 this
      map_add' := verschiebung_add W h (CommAlgCat.of A l) }
    toCurve_ζ := fun x ↦ MvFormalGroup.Curve.ext (funext fun i ↦
      (congrArg (wittCurve K hπ hcard hq (B := l))
        (Equiv.apply_symm_apply (W.coord (CommAlgCat.of A l)) _)).trans
          (expand_wittCurve K hπ hcard hq (W.coord (CommAlgCat.of A l) x)).symm)
    toCurve_teichmuller := fun b x ↦ MvFormalGroup.Curve.ext
      (congrArg InfiniteDimFormalAModule.Curve.toFun
        (homothety_wittPointLinear K hπ hcard hq W l b x).symm)
    verschiebung_smul := fun w x ↦ verschiebung_mul W h (CommAlgCat.of A l) w x }

end ComplementaryLemmas.FunctionalEquation
