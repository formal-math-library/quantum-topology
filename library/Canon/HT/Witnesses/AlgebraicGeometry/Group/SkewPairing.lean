import Canon.AlgebraicGeometry.Group.SkewPairing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

noncomputable section

universe u

open CategoryTheory Opposite Polynomial AlgebraicGeometry.FunctorOfPoints

namespace HT.Witnesses.AlgebraicGeometry.Group.SkewPairing

variable {R : Type u} [CommRing R]

/-- The group scheme `μ_m : B ↦ {ζ ∈ Bˣ | ζ^m = 1}`, written additively. -/
def mu (R : Type u) [CommRing R] (m : ℕ) : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Additive (rootsOfUnity m B))
  map f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (restrictRootsOfUnity (f.hom : _ →+* _) m))
  map_id _ := AddCommGrpCat.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The squaring map `q : μ₄ → μ₂`, `ζ ↦ ζ²`. -/
def sqMap (R : Type u) [CommRing R] : mu R 4 ⟶ mu R 2 where
  app B := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun := fun ζ => ⟨(ζ : Bˣ) ^ 2, by
        rw [mem_rootsOfUnity, ← pow_mul]; exact ζ.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_pow] })
  naturality _ _ f := AddCommGrpCat.ext fun ζ =>
    Subtype.ext (Units.ext (map_pow f.hom _ 2).symm)

/-- The inclusion `j : μ₂ → μ₄`. -/
def incl (R : Type u) [CommRing R] : mu R 2 ⟶ mu R 4 where
  app B := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (Subgroup.inclusion (rootsOfUnity_le_of_dvd (by norm_num : 2 ∣ 4))))
  naturality _ _ _ := AddCommGrpCat.ext fun _ => rfl

/-- `A[t]/(t² − y)` for a unit `y` of `A`. -/
abbrev sqrtExt {A : Type u} [CommRing A] (y : Aˣ) : Type u := AdjoinRoot (X ^ 2 - C (y : A))

theorem monic_sqrtPoly {A : Type u} [CommRing A] (y : Aˣ) : (X ^ 2 - C (y : A)).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

theorem root_sq {A : Type u} [CommRing A] (y : Aˣ) :
    AdjoinRoot.root (X ^ 2 - C (y : A)) ^ 2 = AdjoinRoot.of _ (y : A) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (y : A))
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h

/-- `A[t]/(t² − y)` is faithfully flat over `A`: it is free on `1, t`. -/
theorem faithfullyFlat_sqrtExt {A : Type u} [CommRing A] (y : Aˣ) :
    Module.FaithfullyFlat A (sqrtExt y) := by
  have := (monic_sqrtPoly y).free_adjoinRoot
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Module.FaithfullyFlat.iff_flat_and_lTensor_faithful]
    exact ⟨inferInstance, fun P _ _ hP => absurd (Module.subsingleton A P) (not_subsingleton P)⟩
  · have hd : (X ^ 2 - C (y : A)).natDegree = 2 := natDegree_X_pow_sub_C
    have : Nonempty (Fin (AdjoinRoot.powerBasis' (monic_sqrtPoly y)).dim) := ⟨⟨0, by simp [hd]⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv _ _
      (AdjoinRoot.powerBasis' (monic_sqrtPoly y)).basis.repr

/-- The square root `t` of a unit `y` in `A[t]/(t² − y)`, as a unit. -/
def sqrtUnit {A : Type u} [CommRing A] (y : Aˣ) : (sqrtExt y)ˣ where
  val := AdjoinRoot.root _
  inv := AdjoinRoot.root _ * AdjoinRoot.of _ ((y⁻¹ : Aˣ) : A)
  val_inv := by rw [← mul_assoc, ← sq, root_sq, ← map_mul, Units.mul_inv, map_one]
  inv_val := by rw [mul_comm, ← mul_assoc, ← sq, root_sq, ← map_mul, Units.mul_inv, map_one]

/-- The `2`-torsion factorization `μ₄ →q μ₂ →j μ₄` of multiplication by `2` on `μ₄`. -/
def muFactorization (R : Type u) [CommRing R] : TorsionFactorization (mu R 4) (mu R 2) 2 where
  q := sqMap R
  j := incl R
  j_q _ _ := Subtype.ext rfl
  q_locallySurjective A y := by
    let y' : Aˣ := (Additive.toMul y : rootsOfUnity 2 A)
    have hy : y' ^ 2 = 1 := (Additive.toMul y).2
    let B : CommAlgCat.{u} R := CommAlgCat.of R (sqrtExt y')
    let f : A ⟶ B := CommAlgCat.ofHom ((Algebra.ofId A (sqrtExt y')).restrictScalars R)
    have hx : sqrtUnit y' ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, show 4 = 2 * 2 from rfl, pow_mul]
      simp only [sqrtUnit, root_sq, ← map_pow, ← Units.val_pow_eq_pow_val, hy, Units.val_one,
        map_one])
    refine ⟨B, f, ?_, ?_, Additive.ofMul ⟨sqrtUnit y', hx⟩, ?_⟩
    · show (algebraMap A (sqrtExt y')).FaithfullyFlat
      rw [RingHom.faithfullyFlat_algebraMap_iff]; exact faithfullyFlat_sqrtExt y'
    · show (algebraMap A (sqrtExt y')).FinitePresentation
      rw [RingHom.finitePresentation_algebraMap]; infer_instance
    · exact Subtype.ext (Units.ext (root_sq y'))
  j_injective _ := Subgroup.inclusion_injective (rootsOfUnity_le_of_dvd (by norm_num))
  range_j_isClosed B x := by
    let v : B := ((Additive.toMul (x.app B (𝟙 B)) : rootsOfUnity 4 B) : Bˣ)
    refine ⟨Ideal.span {v ^ 2 - 1}, Subfunctor.ext (funext fun C => Set.ext fun f => ?_)⟩
    have hxf : x.app C f = (mu R 4).map f (x.app B (𝟙 B)) := by
      simpa using NatTrans.naturality_apply x f (𝟙 B)
    show (∃ y, (incl R).app C y = x.app C f) ↔ ∀ i ∈ Ideal.span {v ^ 2 - 1}, f.hom i = 0
    rw [hxf]
    constructor
    · rintro ⟨y, hy⟩ i hi
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
      have h1 : (((Additive.toMul y : rootsOfUnity 2 C) : Cˣ) : C) = f.hom v :=
        congrArg (fun z : Additive (rootsOfUnity 4 C) =>
          (((Additive.toMul z : rootsOfUnity 4 C) : Cˣ) : C)) hy
      have h2 := (mem_rootsOfUnity' 2 _).1 (Additive.toMul y).2
      have h3 : f.hom v ^ 2 = 1 := by rw [← h1]; exact h2
      rw [map_mul, map_sub, map_pow, map_one, h3, sub_self, mul_zero]
    · intro h
      have h2 : f.hom v ^ 2 = 1 := by
        have := h _ (Ideal.subset_span rfl)
        rwa [map_sub, map_pow, map_one, sub_eq_zero] at this
      let w : rootsOfUnity 4 C := Additive.toMul ((mu R 4).map f (x.app B (𝟙 B)))
      exact ⟨Additive.ofMul ⟨(w : Cˣ), (mem_rootsOfUnity' 2 _).2 h2⟩, Subtype.ext rfl⟩

/-- The factorization over `ℤ`: `μ₄ →q μ₂ →j μ₄`, `q(ζ) = ζ²`, `j` the inclusion, `j ∘ q = 2`.
See more: hopkins-lurie-ambidexterity, Construction 3.3.6, p. 78 (the setting; the source names no
specific example). Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization -/
def muFactorizationInt : TorsionFactorization (mu ℤ 4) (mu ℤ 2) 2 := muFactorization ℤ

section SkewMap

variable {G G₀ : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}

/-- Restriction of forms along `ι : G₀ → G`: `b ↦ b ∘ ι^d`, a map `Skew_G^(d) → Skew_{G₀}^(d)`. -/
def precompSkew (ι : G₀ ⟶ G) (d : ℕ) : skew G d ⟶ skew G₀ d where
  app A := CommGrpCat.ofHom
    { toFun := fun b => ⟨fun B s y => b.1 B s (fun k => ι.app B (y k)), ⟨fun B B' s f y => by
          have h := b.2.1 B B' s f (fun k => ι.app B (y k))
          rw [← h]
          exact congrArg (b.1 B' (s ≫ f)) (funext fun k => NatTrans.naturality_apply ι f (y k)),
        fun B s y i z w => by
          have h := b.2.2.1 B s (fun k => ι.app B (y k)) i (ι.app B z) (ι.app B w)
          rw [← map_add] at h
          simpa only [← Function.comp_def (ι.app B), Function.comp_update] using h,
        fun B s y i j hij => b.2.2.2 B s (fun k => ι.app B (y k)) i j hij⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := CommGrpCat.ext fun _ => rfl

omit [CommRing R] in
theorem multilinear_nsmul {R : Type u} [CommRing R] {G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}
    {A : CommAlgCat.{u} R} {d : ℕ} {b : GmFamily (power G d) A} (hb : IsMultilinear G b)
    (B : CommAlgCat.{u} R) (s : A ⟶ B) (x : Fin d → G.obj B) (i : Fin d) (v : G.obj B) (n : ℕ) :
    b B s (Function.update x i (n • v)) = b B s (Function.update x i v) ^ n := by
  induction n with
  | zero =>
    have h := hb B s x i 0 0
    rw [add_zero] at h
    rw [zero_smul, pow_zero]
    exact (mul_eq_left.1 h.symm)
  | succ n ih => rw [succ_nsmul, hb, ih, pow_succ]

/-- For `d = 1`, `ψ_n(b) = b ∘ j`: `b(j(q(x))) = b(n x) = b(x)^n`. -/
def skewMapOne {n : ℕ} (φ : TorsionFactorization G G₀ n) : φ.SkewMap 1 where
  toHom := precompSkew φ.j 1
  toHom_apply A b B s x := by
    show b.1 B s (fun k => φ.j.app B (φ.q.app B (x k))) = _
    have e : ∀ v : G.obj B, Function.update x 0 v = fun _ => v := fun v =>
      funext fun k => by rw [Subsingleton.elim k 0, Function.update_self]
    have h := multilinear_nsmul b.2.2.1 B s x 0 (x 0) n
    have hx : (fun _ => x 0) = x := funext fun k => by rw [Subsingleton.elim k 0]
    rw [e, e, hx] at h
    simp only [φ.j_q]
    exact (congrArg (b.1 B s) (funext fun k => by rw [Subsingleton.elim k 0])).trans h

end SkewMap

/-- `ψ₂ : Skew_{μ₄}^(1) → Skew_{μ₂}^(1)` of the factorization `μ₄ → μ₂ → μ₄` over `ℤ`: on
characters of `μ₄`, `ψ₂(b) = b|_{μ₂}`, with `ψ₂(b)(ζ²) = b(ζ)²`.
See more: hopkins-lurie-ambidexterity, Construction 3.3.6, p. 78 (the case `d = 1`). Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization -/
def muSkewMapInt : muFactorizationInt.SkewMap 1 := skewMapOne _

end HT.Witnesses.AlgebraicGeometry.Group.SkewPairing
