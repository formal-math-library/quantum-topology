import Canon.AlgebraicGeometry.Variety.FiniteField.Frobenius
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u

open CategoryTheory Limits

namespace FiniteField

/-- In any field `Ω` of characteristic `2`, `𝔽_{2^1} = {0, 1}`: the solutions of `c^2 = c`.

Catalogue: nt-not-finite-field-notation-f-q-f-f-q-m. -/
theorem mem_intermediateFieldOfDegree_zmod_two_one {Ω : Type*} [Field Ω] [Algebra (ZMod 2) Ω]
    (c : Ω) : c ∈ intermediateFieldOfDegree (ZMod 2) Ω 1 ↔ c = 0 ∨ c = 1 := by
  rw [mem_intermediateFieldOfDegree, ZMod.card, pow_one]
  constructor
  · intro h
    have h' : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, h, sub_self]
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

/-- Inside `𝔽_4 = GaloisField 2 2`, `𝔽_{2^2}` is all of `𝔽_4` and `𝔽_{2^1}` is not.

Catalogue: nt-not-finite-field-notation-f-q-f-f-q-m. -/
theorem intermediateFieldOfDegree_galoisField_two_two :
    intermediateFieldOfDegree (ZMod 2) (GaloisField 2 2) 2 = ⊤ ∧
      intermediateFieldOfDegree (ZMod 2) (GaloisField 2 2) 1 ≠ ⊤ := by
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Nat.card (GaloisField 2 2) = 4 := (GaloisField.card 2 2 (by norm_num)).trans rfl
  refine ⟨eq_top_iff.mpr fun c _ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_intermediateFieldOfDegree, ZMod.card]
    have hc := FiniteField.pow_card c
    rwa [Fintype.card_eq_nat_card, hcard] at hc
  · have hall (c : GaloisField 2 2) : c = 0 ∨ c = 1 :=
      (mem_intermediateFieldOfDegree_zmod_two_one c).mp (by rw [h]; exact IntermediateField.mem_top)
    have hle := Nat.card_le_card_of_surjective
      (fun b : Bool ↦ if b then (1 : GaloisField 2 2) else 0)
      (fun c ↦ by rcases hall c with rfl | rfl; exacts [⟨false, by simp⟩, ⟨true, by simp⟩])
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
    omega

/-- The residue-field tower: for `k` algebraic over `𝔽_p`, `k_r = 𝔽_{p^r}` is the fixed field of
`σ^r`, `σ(x) = x^p` the Frobenius automorphism.

Catalogue: nt-not-frobenius-automorphism-and-witt-vector-rings-of-the-residue. -/
theorem mem_intermediateFieldOfDegree_zmod_iff (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] (r : ℕ) (x : k) :
    x ∈ intermediateFieldOfDegree (ZMod p) k r ↔
      (frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ r) x = x := by
  simp only [mem_intermediateFieldOfDegree, AlgEquiv.coe_pow,
    coe_frobeniusAlgEquivOfAlgebraic_iterate]

end FiniteField

namespace AlgebraicGeometry.Scheme

variable (K : Type u) [Field K] [Fintype K]

open Polynomial

/-- The q-power Frobenius `π_{X₀}` of an `𝔽_q`-scheme is an `𝔽_q`-morphism. -/
theorem frobenius_comp_structureMap {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    Scheme.frobenius f ≫ f = f := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop]
  ext s
  obtain ⟨a, rfl⟩ : ∃ a, (Scheme.ΓSpecIso (.of K)).inv.hom a = s :=
    ⟨(Scheme.ΓSpecIso (.of K)).hom.hom s, by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
        RingHom.id_apply]⟩
  change (f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) ^ Fintype.card K = _
  rw [← map_pow, ← map_pow, FiniteField.pow_card]

/-- `F` is `π_{X₀}` on the factor `X₀` and the identity on the factor `Spec Ω`; in particular it
is an `Ω`-morphism.

Catalogue: nt-con-frobenius-morphism-of-a-variety-over-a-finite-field. -/
theorem frobeniusBaseChange_fst_snd {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (Ω : Type u)
    [CommRing Ω] [Algebra K Ω] :
    frobeniusBaseChange f Ω ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Scheme.frobenius f ∧
      frobeniusBaseChange f Ω ≫ pullback.snd _ _ = pullback.snd _ _ := by
  refine ⟨?_, ?_⟩ <;> simp only [frobeniusBaseChange, pullback.map, Category.comp_id]
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

/-- For `X₀ = Spec 𝔽_q` (a point), `X = Spec Ω` and `F` is the identity.

Catalogue: nt-con-frobenius-morphism-of-a-variety-over-a-finite-field. -/
theorem frobeniusBaseChange_id (Ω : Type u) [CommRing Ω] [Algebra K Ω] :
    frobeniusBaseChange (𝟙 (Spec (.of K))) Ω = 𝟙 _ := by
  have h : Scheme.frobenius (𝟙 (Spec (.of K))) = 𝟙 _ := by
    simpa using frobenius_comp_structureMap K (𝟙 (Spec (.of K)))
  apply pullback.hom_ext <;> simp [frobeniusBaseChange, pullback.map, h]

/-- The Frobenius `F` of `X₀ ×_{𝔽_q} Ω` is itself a Frobenius root (`m = 1`, `e = 1`).

Catalogue: nt-con-frobenius-endomorphism. -/
theorem isFrobeniusRoot_frobeniusBaseChange {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (Ω : Type u) [CommRing Ω] [Algebra K Ω] :
    IsFrobeniusRoot (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
      (frobeniusBaseChange f Ω) :=
  ⟨(frobeniusBaseChange_fst_snd K f Ω).2, 1, one_pos, K, inferInstance, inferInstance,
    inferInstance, X, f, Iso.refl _, Category.id_comp _, by
      simp only [pow_one, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]⟩

/-- Over a field of characteristic zero no endomorphism is a Frobenius root: there is no finite
field `𝔽_q ⊆ Ω` to carry a model.

Catalogue: nt-con-frobenius-endomorphism. -/
theorem not_isFrobeniusRoot_of_charZero {Ω : Type u} [CommRing Ω] [CharZero Ω] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of Ω)) (F : Y ⟶ Y) : ¬ IsFrobeniusRoot g F := by
  rintro ⟨-, -, -, k, _, _, _, -⟩
  have h : (Fintype.card k : Ω) = 0 := by
    rw [← map_natCast (algebraMap k Ω), FiniteField.cast_card_eq_zero, map_zero]
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp h)

/-- The q-power Frobenius is natural, `z ≫ π_{X₀} = π_Y ≫ z` for `z : Y ⟶ X₀` and `Y`
an `𝔽_q`-scheme through `z`. -/
theorem comp_frobenius {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (z : Y ⟶ X) :
    z ≫ Scheme.frobenius f = Scheme.frobenius (z ≫ f) ≫ z := by
  refine Scheme.Hom.ext rfl fun U ↦ ?_
  ext s
  change (CommRingCat.Hom.hom (_ ≫ Y.presheaf.map (𝟙 _))) s = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Scheme.Hom.comp_app, Scheme.Hom.comp_app]
  change z.app U (s ^ _) = (z.app U s) ^ _
  exact map_pow _ _ _

/-- Over an algebraically closed field `L`, the identity of the affine line
`Spec L[X]` is not a Frobenius root. If `𝟙 = e ≫ (π_{X₀} × 1) ≫ e⁻¹` then `π_{X₀} × 1 = 𝟙`, so by
naturality the absolute q-power Frobenius of `Spec L[X]` is `e ≫ (1 × Spec φ_L) ≫ e⁻¹`, an
isomorphism; but `X` is not a `q`-th power in `L[X]`. -/
theorem not_isFrobeniusRoot_id_polynomial_of_isAlgClosed (L : Type u) [Field L]
    [IsAlgClosed L] :
    ¬ IsFrobeniusRoot (Spec.map (CommRingCat.ofHom (algebraMap L L[X]))) (𝟙 _) := by
  rintro ⟨-, m, -, k, _, _, _, X₀, f₀, e, he, hF⟩
  have hid : (End.of (𝟙 (Spec (.of L[X]))) ^ m : _ ⟶ _) = 𝟙 _ := by
    change ((1 : End (Spec (.of L[X]))) ^ m : _ ⟶ _) = _
    rw [one_pow]
    rfl
  rw [hid] at hF
  have h1 : frobeniusBaseChange f₀ L = 𝟙 _ := by
    have := congrArg (fun φ ↦ e.inv ≫ φ ≫ e.hom) hF
    simpa using this.symm
  set z := e.hom ≫ pullback.fst _ _ with hz_def
  have hz : frobenius (z ≫ f₀) ≫ z = z := by
    rw [← comp_frobenius, hz_def, Category.assoc,
      ← (frobeniusBaseChange_fst_snd k f₀ L).1, h1, Category.id_comp]
  let ψ : L ≃+* L := RingEquiv.ofBijective (FiniteField.frobeniusAlgHom k L).toRingHom
    ⟨(FiniteField.frobeniusAlgHom k L).toRingHom.injective, fun a ↦
      IsAlgClosed.exists_pow_nat_eq a Fintype.card_pos⟩
  let σ := pullback.map f₀ (Spec.map (CommRingCat.ofHom (algebraMap k L))) f₀
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) (𝟙 _)
    (Spec.map ψ.toCommRingCatIso.hom) (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext a
      exact ((FiniteField.frobeniusAlgHom k L).commutes a).symm)
  set g := Spec.map (CommRingCat.ofHom (algebraMap L L[X]))
  have hg : frobenius (z ≫ f₀) ≫ g = g ≫ Spec.map ψ.toCommRingCatIso.hom := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    ext s
    obtain ⟨a, rfl⟩ : ∃ a, (Scheme.ΓSpecIso (.of L)).inv.hom a = s :=
      ⟨(Scheme.ΓSpecIso (.of L)).hom.hom s, by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          RingHom.id_apply]⟩
    have hnat :
        (Spec.map ψ.toCommRingCatIso.hom).appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom a) =
          (Scheme.ΓSpecIso (.of L)).inv.hom (a ^ Fintype.card k) := by
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    change (g.appTop.hom ((Scheme.ΓSpecIso (.of L)).inv.hom a)) ^ Fintype.card k =
      g.appTop.hom ((Spec.map ψ.toCommRingCatIso.hom).appTop.hom
        ((Scheme.ΓSpecIso (.of L)).inv.hom a))
    rw [hnat, map_pow, map_pow]
  have hcomm : frobenius (z ≫ f₀) ≫ e.hom = e.hom ≫ σ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, σ, pullback.lift_fst, pullback.map, Category.comp_id]
      exact hz
    · simp only [Category.assoc, σ, pullback.lift_snd, pullback.map]
      rw [reassoc_of% he, he, hg]
  have hiso : IsIso (frobenius (z ≫ f₀)) := by
    rw [← Category.comp_id (frobenius (z ≫ f₀)), ← e.hom_inv_id, ← Category.assoc, hcomm]
    infer_instance
  have : IsIso (frobenius (z ≫ f₀)).appTop :=
    inferInstanceAs (IsIso ((frobenius (z ≫ f₀)).app ⊤))
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso
    (frobenius (z ≫ f₀)).appTop).2 ((Scheme.ΓSpecIso (.of L[X])).inv.hom X)
  have hs' : ((Scheme.ΓSpecIso (.of L[X])).hom.hom s) ^ Fintype.card k = X := by
    rw [← map_pow]
    change (Scheme.ΓSpecIso (.of L[X])).hom.hom ((frobenius (z ≫ f₀)).appTop.hom s) = X
    rw [hs, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have hdeg := congrArg natDegree hs'
  rw [natDegree_pow, natDegree_X] at hdeg
  have := Fintype.one_lt_card (α := k)
  have := Nat.eq_one_of_mul_eq_one_right hdeg
  omega

/-- In characteristic `p` the power clause is what excludes the identity of the affine line over
`𝔽̄_p`: it is an `𝔽̄_p`-morphism and `𝔽_p ⊆ 𝔽̄_p` carries the model `𝔸¹_{𝔽_p}`, but no power of it
(the identity) is a model Frobenius `π_{X₀} × 1`, since `X` has no `q`-th root in `𝔽̄_p[X]`.

Catalogue: nt-con-frobenius-endomorphism. -/
theorem not_isFrobeniusRoot_id_polynomial (p : ℕ) [Fact p.Prime] :
    ¬ IsFrobeniusRoot
      (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure (ZMod p))
        (AlgebraicClosure (ZMod p))[X])))
      (𝟙 _) :=
  not_isFrobeniusRoot_id_polynomial_of_isAlgClosed _

end AlgebraicGeometry.Scheme
