import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

universe u

open CategoryTheory Opposite PeriodSheaf AlgebraicGroup CategoryTheory.PresheafOfGroups

noncomputable section

/-- `𝔾_m` over a ring `O`. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `B⁺ → B` along `(ξ)`. -/
local notation "ι⁺" O:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {ξ})) (BDiv ξ))

/-- `B⁺[1/ξ_{I_j}]`. -/
local notation "B⁺[" ξ "][1/" c "," j "]" => Localization.Away
  (algebraMap _ (BDivPlus (Ideal.span {∏ i, ξ i})) (∏ i ∈ Finset.univ.filter (c · = j), ξ i))

local notation "I₂" => Ideal.span {(2 : ℤ)}
local notation "B₂" => BDivPlus I₂

namespace AlgebraicGroup.HeckeSanity

attribute [local instance] heckeAction convolutionHeckeAction

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A]

/-- Along the unit ideal the completion is zero. -/
theorem subsingleton_bDivPlus_one : Subsingleton (BDivPlus (Ideal.span {(1 : A)})) :=
  ⟨fun _ _ => AdicCompletion.ext_evalₐ fun _ => @Subsingleton.elim _
    (Ideal.Quotient.subsingleton_iff.2 (by rw [Ideal.span_singleton_one, Ideal.top_pow])) _ _⟩

/-- Along the unit ideal `B = 0`. -/
theorem subsingleton_bDiv_one : Subsingleton (BDiv (1 : A)) := by
  have := subsingleton_bDivPlus_one (A := A)
  have h : (0 : BDivPlus (Ideal.span {(1 : A)})) = 1 := Subsingleton.elim _ _
  have h1 := congrArg (algebraMap (BDivPlus (Ideal.span {(1 : A)})) (BDiv (1 : A))) h
  exact subsingleton_of_zero_eq_one (((map_zero _).symm.trans h1).trans (map_one _))

/-- A group functor sends a map of zero rings to a surjection. -/
theorem map_surjective_of_subsingleton {R S : CommAlgCat.{u} O} (f : R ⟶ S) (hR : Subsingleton R)
    (hS : Subsingleton S) : Function.Surjective (G.map f).hom := by
  let g : S ⟶ R := CommAlgCat.ofHom
    { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
      map_mul' := fun _ _ => Subsingleton.elim _ _, map_zero' := rfl,
      map_add' := fun _ _ => Subsingleton.elim _ _, commutes' := fun _ => Subsingleton.elim _ _ }
  have h : g ≫ f = 𝟙 S := by ext x; exact Subsingleton.elim _ _
  intro y
  refine ⟨(G.map g).hom y, ?_⟩
  change (G.map g ≫ G.map f).hom y = y
  rw [← G.map_comp, h, G.map_id]
  rfl

/-- Along the empty divisor `ξ = 1`, `L⁺G → LG` is surjective. -/
theorem surjective_one : Function.Surjective (G.map (ι⁺ O (1 : A))).hom :=
  map_surjective_of_subsingleton G _ subsingleton_bDivPlus_one subsingleton_bDiv_one

/-- The unit `ξ = 2` of `B = ℚ₂`. -/
def ξ₂ : (BDiv (2 : ℤ))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := BDiv (2 : ℤ)) (algebraMap ℤ B₂ 2)).unit

/-- No unit of `B⁺ = ℤ₂` maps to `2` in `B = ℚ₂`. -/
theorem unit_ne_two (u : B₂ˣ) :
    algebraMap B₂ (BDiv (2 : ℤ)) (u : B₂) ≠ algebraMap B₂ (BDiv (2 : ℤ)) (algebraMap ℤ B₂ 2) := by
  intro h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists
    (M := Submonoid.powers (algebraMap ℤ B₂ 2)) (S := BDiv (2 : ℤ))).1 h
  change (algebraMap ℤ B₂ 2) ^ k * (u : B₂) = (algebraMap ℤ B₂ 2) ^ k * algebraMap ℤ B₂ 2 at hk
  have h1 := congrArg (AdicCompletion.evalₐ I₂ (k + 1)) hk
  rw [map_mul, map_mul, map_pow, AlgHom.commutes, ← pow_succ] at h1
  have hz : (algebraMap ℤ (ℤ ⧸ I₂ ^ (k + 1)) 2) ^ (k + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [hz] at h1
  have h3 := ((u.isUnit.map (AdicCompletion.evalₐ I₂ (k + 1))).mul_left_eq_zero).1 h1
  rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  have h4 := Int.le_of_dvd (by positivity) h3
  rw [pow_succ] at h4
  linarith [pow_pos (two_pos : (0 : ℤ) < 2) k]

/-- `ξ = 2` is not in the image of `L⁺𝔾_m = ℤ₂ˣ` in `L𝔾_m = ℚ₂ˣ`. -/
theorem map_ne_ξ₂ (v : (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ B₂)) :
    ((𝔾ₘ[ℤ]).map (ι⁺ ℤ (2 : ℤ))).hom v ≠
      (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (2 : ℤ))) from ξ₂) :=
  fun hv => unit_ne_two (show B₂ˣ from v)
    ((congrArg (fun w => ((show (BDiv (2 : ℤ))ˣ from w) : BDiv (2 : ℤ))) hv).trans
      (IsUnit.unit_spec _))

/-- No unit of `B⁺ = ℤ₂` maps to a positive power of `2` in `B = ℚ₂`. -/
theorem unit_ne_two_pow (u : B₂ˣ) (k : ℕ) : algebraMap B₂ (BDiv (2 : ℤ)) (u : B₂) ≠
    algebraMap B₂ (BDiv (2 : ℤ)) (algebraMap ℤ B₂ 2) ^ (k + 1) := by
  intro h
  rw [← map_pow] at h
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := (IsLocalization.eq_iff_exists
    (M := Submonoid.powers (algebraMap ℤ B₂ 2)) (S := BDiv (2 : ℤ))).1 h
  change (algebraMap ℤ B₂ 2) ^ s * (u : B₂) = (algebraMap ℤ B₂ 2) ^ s *
    (algebraMap ℤ B₂ 2) ^ (k + 1) at hs
  have h1 := congrArg (AdicCompletion.evalₐ I₂ (s + 1)) hs
  rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, ← pow_add] at h1
  have hz : (algebraMap ℤ (ℤ ⧸ I₂ ^ (s + 1)) 2) ^ (s + (k + 1)) = 0 := by
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.2 (pow_dvd_pow 2 (by omega))
  rw [hz] at h1
  have h3 := ((u.isUnit.map (AdicCompletion.evalₐ I₂ (s + 1))).mul_left_eq_zero).1 h1
  rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  have h4 := Int.le_of_dvd (by positivity) h3
  rw [pow_succ] at h4
  linarith [pow_pos (two_pos : (0 : ℤ) < 2) s]

/-- The unit `ξ = x` of `B = BDiv x` over `A = ℤ`. -/
def ξU (x : ℤ) : (BDiv x)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := BDiv x)
    (algebraMap ℤ (BDivPlus (Ideal.span {x})) x)).unit

/-- At `ξ = 2`, no unit of `L⁺𝔾_m = ℤ₂ˣ` maps to `ξᵐ ∈ ℚ₂ˣ` for `m ≠ 0`. -/
theorem map_ne_zpow (x : ℤ) (hx : x = 2) (v : (BDivPlus (Ideal.span {x}))ˣ) (m : ℤ) (hm : m ≠ 0) :
    Units.map (algebraMap (BDivPlus (Ideal.span {x})) (BDiv x)).toMonoidHom v ≠ ξU x ^ m := by
  subst hx
  have key (v : B₂ˣ) (k : ℕ) :
      Units.map (algebraMap B₂ (BDiv (2 : ℤ))).toMonoidHom v ≠ ξU 2 ^ (k + 1) := fun hv => by
    have h := congrArg Units.val hv
    rw [Units.val_pow_eq_pow_val] at h
    exact unit_ne_two_pow v k h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [zpow_natCast]
    exact key v k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    intro hv
    rw [zpow_neg, zpow_natCast] at hv
    exact key v⁻¹ k (by rw [map_inv, hv, inv_inv])

/-- The cocharacter `t ↦ tⁿ` of `𝔾_m` over `ℤ`. -/
def gmZPow (n : ℤ) : 𝔾ₘ[ℤ] ⟶ 𝔾ₘ[ℤ] where
  app R := GrpCat.ofHom (zpowGroupHom (α := (R : Type)ˣ) n)
  naturality R S φ := by
    ext y
    exact (map_zpow (Units.map φ.hom.toMonoidHom) y n).symm

/-- `gmZPow n` is `t ↦ tⁿ`. -/
theorem gmZPow_app (n : ℤ) (R : CommAlgCat.{0} ℤ) (w : (𝔾ₘ[ℤ]).obj R) :
    ((gmZPow n).app R).hom w = (show (R : Type)ˣ from w) ^ n :=
  rfl

/-- Degenerate case `d = 0`: along the empty divisor `ξ = 1`, `Gr_{G,Div⁰}` is a point, for every
group functor `G`.
Catalogue: nt-def-beilinson-drinfeld-grassmannian. -/
theorem grDiv_one_subsingleton : Subsingleton (BeilinsonDrinfeldGrassmannianDiv G (1 : A)) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (MonoidHom.mem_range.2 (surjective_one G _))⟩

/-- Non-instance of the trivial quotient: `Gr_{𝔾_m,Div¹}` at `(2)` over `ℤ` (`ℚ₂ˣ / ℤ₂ˣ ≅ ℤ`) is
not a point: the class of `ξ = 2` is not the base point.
Catalogue: nt-def-beilinson-drinfeld-grassmannian. -/
theorem grDiv_gm_two_ne :
    (QuotientGroup.mk 1 : BeilinsonDrinfeldGrassmannianDiv 𝔾ₘ[ℤ] (2 : ℤ)) ≠
      QuotientGroup.mk (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (2 : ℤ))) from ξ₂) := by
  rw [Ne, QuotientGroup.eq, inv_one, one_mul]
  rintro ⟨v, hv⟩
  exact map_ne_ξ₂ v hv

/-- Characterisation (`Hck = L⁺G \ Gr`): `g` and `g h` are isomorphic in `Hck` for `h ∈ L⁺G`.
Catalogue: nt-def-local-hecke-stack-2. -/
theorem localHeckeStackDiv_mul_right (ξ : A) (g : G.obj (CommAlgCat.of O (BDiv ξ)))
    (h : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) :
    Nonempty ((ActionCategory.objEquiv _ _ g : LocalHeckeStackDiv G ξ) ⟶
      ActionCategory.objEquiv _ _ (g * (G.map (ι⁺ O ξ)).hom h)) :=
  ⟨(⟨(1, h⁻¹), show (G.map (ι⁺ O ξ)).hom 1 * g * ((G.map (ι⁺ O ξ)).hom h⁻¹)⁻¹ =
      g * (G.map (ι⁺ O ξ)).hom h by simp⟩ :
    {m : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))) ×
      G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))) // m • g = g * (G.map (ι⁺ O ξ)).hom h})⟩

/-- Non-instance: in `Hck_{𝔾_m,Div¹}` at `(2)` over `ℤ` the objects `1` and `ξ = 2` are not
isomorphic (they lie in different Schubert cells).
Catalogue: nt-def-local-hecke-stack-2. -/
theorem localHeckeStackDiv_gm_two_isEmpty :
    IsEmpty ((ActionCategory.objEquiv _ _ (1 : (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (2 : ℤ)))) :
      LocalHeckeStackDiv 𝔾ₘ[ℤ] (2 : ℤ)) ⟶
      ActionCategory.objEquiv _ _ (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (2 : ℤ))) from ξ₂)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, hf⟩ := f
  change ((𝔾ₘ[ℤ]).map (ι⁺ ℤ (2 : ℤ))).hom h₁ * 1 * (((𝔾ₘ[ℤ]).map (ι⁺ ℤ (2 : ℤ))).hom h₂)⁻¹ =
    (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (2 : ℤ))) from ξ₂) at hf
  rw [mul_one, ← map_inv, ← map_mul] at hf
  exact map_ne_ξ₂ _ hf

/-- Degenerate case `d = 0`: along the empty divisor `ξ = 1` (`Div⁰`, `B⁺ = B = 0`) any two
objects of `Hck_{G,Div⁰}` are isomorphic, for every group functor `G`.
Catalogue: nt-def-local-hecke-stack-2. -/
theorem localHeckeStackDiv_one_hom (x : A) (hx : x = 1) (g g' : G.obj (CommAlgCat.of O (BDiv x))) :
    Nonempty ((ActionCategory.objEquiv _ _ g : LocalHeckeStackDiv G x) ⟶
      ActionCategory.objEquiv _ _ g') := by
  subst hx
  obtain ⟨h, hh⟩ := surjective_one G (g' * g⁻¹)
  exact ⟨(⟨(h, 1), show (G.map (ι⁺ O (1 : A))).hom h * g * ((G.map (ι⁺ O (1 : A))).hom 1)⁻¹ = g'
    by rw [hh]; simp⟩ : {m : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {(1 : A)}))) ×
      G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {(1 : A)}))) // m • g = g'})⟩

/-- Degenerate case `I = ∅`: `Gr^∅_G` lies over `Div⁰` and is a point, for every `G`.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
theorem grFin_empty_subsingleton (ξ : Empty → A) :
    Subsingleton (BeilinsonDrinfeldGrassmannianFin G ξ) := by
  have h : ∏ i, ξ i = 1 := Finset.prod_of_isEmpty _
  change Subsingleton (BeilinsonDrinfeldGrassmannianDiv G (∏ i, ξ i))
  rw [h]
  exact grDiv_one_subsingleton G

/-- Agreement (`|I| = 1`): `Gr^{pt}_G` at `ξ` is `Gr_{G,Div¹}` at `ξ`.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
theorem grFin_unique (x : A) :
    BeilinsonDrinfeldGrassmannianFin G (fun _ : Unit => x) =
      BeilinsonDrinfeldGrassmannianDiv G x := by
  change BeilinsonDrinfeldGrassmannianDiv G (∏ _ : Unit, x) = _
  rw [Fintype.prod_unique]

/-- Degenerate case `I = ∅`: `Hck^∅_G` is connected (any two objects are isomorphic), for every `G`.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
theorem localHeckeStackFin_empty_hom (ξ : Empty → A)
    (g g' : G.obj (CommAlgCat.of O (BDiv (∏ i, ξ i)))) :
    Nonempty ((ActionCategory.objEquiv _ _ g : LocalHeckeStackFin G ξ) ⟶
      ActionCategory.objEquiv _ _ g') :=
  localHeckeStackDiv_one_hom G _ (Finset.prod_of_isEmpty _) g g'

/-- Agreement (`|I| = 1`): `Hck^{pt}_G` at `ξ` is `Hck_{G,Div¹}` at `ξ`.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
theorem localHeckeStackFin_unique (x : A) :
    LocalHeckeStackFin G (fun _ : Unit => x) = LocalHeckeStackDiv G x := by
  change LocalHeckeStackDiv G (∏ _ : Unit, x) = _
  rw [Fintype.prod_unique]

variable {I : Type} [Fintype I]

/-- Degenerate case `k = 0`: the chain is empty, `Hck^{I;∅}` has exactly one object and `m = 1`.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
theorem convolutionLocalHeckeStack_zero (c : I → Fin 0) (ξ : I → A) :
    (Subsingleton (ConvolutionLocalHeckeStack G c ξ) ∧
      Nonempty (ConvolutionLocalHeckeStack G c ξ)) ∧
    ∀ g : ∀ j : Fin 0, G.obj (CommAlgCat.of O (B⁺[ξ][1/c, j])), convolutionHeckeMul G c ξ g = 1 :=
  ⟨⟨⟨fun a b => by
      rw [← ActionCategory.back_coe a, ← ActionCategory.back_coe b,
        Subsingleton.elim a.back b.back]⟩,
    ⟨ActionCategory.objEquiv _ _ fun j => j.elim0⟩⟩,
    fun _ => by simp only [convolutionHeckeMul, List.ofFn_zero, List.prod_nil]⟩

/-- `∏ⱼ aⱼ xⱼ aⱼ₊₁⁻¹ = a₀ (∏ⱼ xⱼ) a_k⁻¹` in any group. -/
theorem prod_ofFn_conj {H : Type*} [Group H] : ∀ {k : ℕ} (a : Fin (k + 1) → H) (x : Fin k → H),
    (List.ofFn fun j => a j.castSucc * x j * (a j.succ)⁻¹).prod =
      a 0 * (List.ofFn x).prod * (a (Fin.last k))⁻¹
  | 0, a, x => by simp
  | k + 1, a, x => by
    rw [List.ofFn_succ', List.ofFn_succ' x, List.concat_eq_append, List.concat_eq_append,
      List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [prod_ofFn_conj (fun j => a j.castSucc) (fun j => x j.castSucc)]
    simp only [Fin.castSucc_zero]
    group

/-- `B⁺ → B⁺[1/ξ_{I_j}] → B` is `B⁺ → B`. -/
theorem convolutionLocalizationMap_comp {k : ℕ} (c : I → Fin k) (ξ : I → A) (j : Fin k) :
    CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {∏ i, ξ i})) (B⁺[ξ][1/c, j])) ≫
      CommAlgCat.ofHom (convolutionLocalizationMap (O := O) c ξ j) = ι⁺ O (∏ i, ξ i) := by
  ext y
  first
  | exact IsLocalization.Away.lift_eq _ _ y
  | simp [convolutionLocalizationMap]

/-- `G` applied to `convolutionLocalizationMap_comp`. -/
theorem map_convolutionLocalizationMap {k : ℕ} (c : I → Fin k) (ξ : I → A) (j : Fin k)
    (x : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i})))) :
    (G.map (CommAlgCat.ofHom (convolutionLocalizationMap (O := O) c ξ j))).hom
      ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {∏ i, ξ i}))
        (B⁺[ξ][1/c, j])))).hom x) = (G.map (ι⁺ O (∏ i, ξ i))).hom x := by
  rw [← convolutionLocalizationMap_comp c ξ j, Functor.map_comp]
  rfl

/-- Characterisation (`m` is a map of stacks, every `k`): `m(h • g) = h₀ m(g) h_k⁻¹`; the inner
re-trivialisations `h₁, …, h_{k-1}` cancel in the composite `g₁ ⋯ g_k`.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
theorem convolutionHeckeMul_smul {k : ℕ} (c : I → Fin k) (ξ : I → A)
    (h : Fin (k + 1) → G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i}))))
    (g : ∀ j : Fin k, G.obj (CommAlgCat.of O (B⁺[ξ][1/c, j]))) :
    convolutionHeckeMul G c ξ (h • g) = (G.map (ι⁺ O (∏ i, ξ i))).hom (h 0) *
      convolutionHeckeMul G c ξ g * ((G.map (ι⁺ O (∏ i, ξ i))).hom (h (Fin.last k)))⁻¹ := by
  have e (j : Fin k) : (G.map (CommAlgCat.ofHom (convolutionLocalizationMap c ξ j))).hom
      ((h • g) j) = (G.map (ι⁺ O (∏ i, ξ i))).hom (h j.castSucc) *
        (G.map (CommAlgCat.ofHom (convolutionLocalizationMap c ξ j))).hom (g j) *
          ((G.map (ι⁺ O (∏ i, ξ i))).hom (h j.succ))⁻¹ := by
    change (G.map _).hom ((G.map _).hom (h j.castSucc) * g j * ((G.map _).hom (h j.succ))⁻¹) = _
    rw [map_mul, map_mul, map_inv, map_convolutionLocalizationMap, map_convolutionLocalizationMap]
  simp only [convolutionHeckeMul, e]
  exact prod_ofFn_conj (fun j => (G.map (ι⁺ O (∏ i, ξ i))).hom (h j)) _

/-- Agreement (`p_j` when `I_j = I`): the change-of-ideal map `B⁺_I → B⁺_{I_j}` under `p_j` is the
identity when the two ideals agree; derived from the library's `AdicCompletion.mapAlgHom_id`.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
theorem bDivPlusMapOfLE_refl (I' : Ideal A) :
    bDivPlusMapOfLE (le_refl I') = AlgHom.id A (BDivPlus I') :=
  AlgHom.ext fun x => AdicCompletion.mapAlgHom_id _ x

/-- `m` on morphisms (`convolutionHeckeMulFunctor`): a re-trivialisation `(h_j)_{j ≤ k}` of the
chain goes to `(h₀, h_k)`, the re-trivialisations of `E₀` and `E_k`, and `m` on objects is the
composite `g₁ ⋯ g_k`.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
theorem convolutionHeckeMulFunctor_map {k : ℕ} (c : I → Fin k) (ξ : I → A)
    {x y : ConvolutionLocalHeckeStack G c ξ} (f : x ⟶ y) :
    ((convolutionHeckeMulFunctor G c ξ).map f).1 = (f.1 0, f.1 (Fin.last k)) ∧
      ((convolutionHeckeMulFunctor G c ξ).obj x).back = convolutionHeckeMul G c ξ x.back :=
  ⟨rfl, rfl⟩

/-- The chain `(ξ_{I_j})_j`, `g_j = ξ_{I_j} ∈ B⁺_I[1/ξ_{I_j}]ˣ`, over `A = ℤ`. -/
def chainξ {k : ℕ} (c : I → Fin k) (ξ : I → ℤ) :
    ∀ j : Fin k, (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (B⁺[ξ][1/c, j])) := fun j =>
  (IsLocalization.Away.algebraMap_isUnit (S := B⁺[ξ][1/c, j]) (algebraMap ℤ
    (BDivPlus (Ideal.span {∏ i, ξ i})) (∏ i ∈ Finset.univ.filter (c · = j), ξ i))).unit

/-- Non-instance (`G = 𝔾_m` over `ℤ`, `I = {∗}`, `ξ = 2`, `k = 1`, `c = 0`): `p_0` of the chain
`(1)` and `p_0` of the chain `(ξ)` are not isomorphic in `Hck` at `∏_{c i = 0} ξᵢ = 2` (`ξ` is not
a unit of `ℤ₂`), so `p_0` remembers the step `g_0` of the chain.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
theorem convolutionHeckeProj_gm_isEmpty :
    IsEmpty ((convolutionHeckeProj 𝔾ₘ[ℤ] (fun _ : Unit => (0 : Fin 1)) (fun _ => (2 : ℤ)) 0).obj
        (ActionCategory.objEquiv _ _ 1) ⟶
      (convolutionHeckeProj 𝔾ₘ[ℤ] (fun _ : Unit => (0 : Fin 1)) (fun _ => (2 : ℤ)) 0).obj
        (ActionCategory.objEquiv _ _ (chainξ _ _))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, hf⟩ := f
  change ((𝔾ₘ[ℤ]).map (ι⁺ ℤ _)).hom h₁ *
      ((𝔾ₘ[ℤ]).map (CommAlgCat.ofHom (convolutionProjectionMap _ _ 0))).hom 1 *
      (((𝔾ₘ[ℤ]).map (ι⁺ ℤ _)).hom h₂)⁻¹ =
    ((𝔾ₘ[ℤ]).map (CommAlgCat.ofHom (convolutionProjectionMap _ _ 0))).hom (chainξ _ _ 0) at hf
  rw [map_one, mul_one, ← map_inv, ← map_mul] at hf
  have hξ : ((𝔾ₘ[ℤ]).map (CommAlgCat.ofHom (convolutionProjectionMap
      (fun _ : Unit => (0 : Fin 1)) (fun _ => (2 : ℤ)) 0))).hom (chainξ _ _ 0) = ξU _ := by
    refine Units.ext ?_
    change convolutionProjectionMap _ _ 0 (algebraMap _ _ (algebraMap ℤ _ _)) = _
    rw [convolutionProjectionMap, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq]
    exact (AlgHom.commutes _ _).trans (IsScalarTower.algebraMap_apply ℤ _ _ _)
  rw [hξ] at hf
  exact map_ne_zpow _ (by simp) (h₁ * h₂⁻¹) 1 one_ne_zero (hf.trans (zpow_one _).symm)

variable {Λ : Type} [AddCommGroup Λ] (ι : Λ → (𝔾ₘ[O] ⟶ G)) (twoRho : Λ →+ ℤ)
  {X : Type} {Ax : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, Algebra O (Ax x)]

/-- `B⁺ → B → B_x` is `B⁺ → B⁺_x → B_x`. -/
theorem bDivMap_algebraMap {A' : Type u} [CommRing A'] [Algebra O A'] {x : A} {x' : A'}
    (f : BDivPlus (Ideal.span {x}) →ₐ[O] BDivPlus (Ideal.span {x'}))
    (hf : f (algebraMap A _ x) = algebraMap A' _ x') (y : BDivPlus (Ideal.span {x})) :
    bDivMap f hf (algebraMap _ (BDiv x) y) = algebraMap _ (BDiv x') (f y) := by
  have : IsLocalization.Away (f (algebraMap A _ x)) (BDiv x') := by
    rw [hf]; infer_instance
  rw [bDivMap, IsLocalization.Away.mapₐ_apply]
  exact IsLocalization.map_eq _ _

/-- `G` applied to `bDivMap_algebraMap`. -/
theorem map_bDivMap {A' : Type u} [CommRing A'] [Algebra O A'] {x : A} {x' : A'}
    (f : BDivPlus (Ideal.span {x}) →ₐ[O] BDivPlus (Ideal.span {x'}))
    (hf : f (algebraMap A _ x) = algebraMap A' _ x')
    (z : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {x})))) :
    (G.map (CommAlgCat.ofHom (bDivMap f hf))).hom ((G.map (ι⁺ O x)).hom z) =
      (G.map (ι⁺ O x')).hom ((G.map (CommAlgCat.ofHom f)).hom z) := by
  have hsq : ι⁺ O x ≫ CommAlgCat.ofHom (bDivMap f hf) = CommAlgCat.ofHom f ≫ ι⁺ O x' := by
    ext y
    exact bDivMap_algebraMap f hf y
  rw [← GrpCat.comp_apply, ← G.map_comp, hsq, G.map_comp, GrpCat.comp_apply]

/-- Degenerate case `I = ∅`: the unit of `LG` lies in the even part.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem one_mem_heckeParityLocus_zero (ξ : Fin 0 → A) {ξx : ∀ x, Fin 0 → Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {∏ i, ξ i}) →ₐ[O] BDivPlus (Ideal.span {∏ i, ξx x i}))
    (hf : ∀ x i, f x (algebraMap A _ (ξ i)) = algebraMap (Ax x) _ (ξx x i)) :
    1 ∈ heckeParityLocus G ι twoRho ξ f hf 0 :=
  fun _ => ⟨Fin.elim0, by simp, 1, 1, by simp⟩

/-- Degenerate case `I = ∅` (`S` nonempty): the odd part is empty.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem heckeParityLocus_zero_one [Nonempty X] (ξ : Fin 0 → A) {ξx : ∀ x, Fin 0 → Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {∏ i, ξ i}) →ₐ[O] BDivPlus (Ideal.span {∏ i, ξx x i}))
    (hf : ∀ x i, f x (algebraMap A _ (ξ i)) = algebraMap (Ax x) _ (ξx x i)) :
    heckeParityLocus G ι twoRho ξ f hf 1 = ∅ :=
  Set.subset_empty_iff.1 fun _ hg => by
    obtain ⟨_, hμ, _⟩ := hg (Classical.arbitrary X)
    simp at hμ

/-- Characterisation (`|I| = 1`): the cell `L⁺G µ(ξ)⁻¹ L⁺G` lies in the part of parity
`⟨2ρ, µ⟩ mod 2` (so `⟨2ρ, µ⟩ = 2` is even, though `⟨ρ, µ⟩ = 1` is odd): at every point `x` its
image is the cell `L⁺G µ(ξ_x)⁻¹ L⁺G`.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem cell_mem_heckeParityLocus (ξ : Fin 1 → A) {ξx : ∀ x, Fin 1 → Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {∏ i, ξ i}) →ₐ[O] BDivPlus (Ideal.span {∏ i, ξx x i}))
    (hf : ∀ x i, f x (algebraMap A _ (ξ i)) = algebraMap (Ax x) _ (ξx x i)) (μ : Λ)
    (h₁ h₂ : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i})))) :
    (G.map (ι⁺ O (∏ i, ξ i))).hom h₁ * (((ι μ).app (CommAlgCat.of O (BDiv (∏ i, ξ i)))).hom
      (isUnit_of_dvd_unit (map_dvd (algebraMap _ (BDiv (∏ i, ξ i)))
        (map_dvd (algebraMap A (BDivPlus (Ideal.span {∏ i, ξ i})))
          (Finset.dvd_prod_of_mem ξ (Finset.mem_univ 0))))
        (IsLocalization.Away.algebraMap_isUnit _)).unit)⁻¹ * (G.map (ι⁺ O (∏ i, ξ i))).hom h₂ ∈
      heckeParityLocus G ι twoRho ξ f hf (twoRho μ) := fun x => by
  refine ⟨![μ], by simp, (G.map (CommAlgCat.ofHom (f x))).hom h₁,
    (G.map (CommAlgCat.ofHom (f x))).hom h₂, ?_⟩
  rw [map_mul, map_mul, map_inv, map_bDivMap, map_bDivMap]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero]
  have hn {R S : CommAlgCat.{u} O} (φ : R ⟶ S) (w : (𝔾ₘ[O]).obj R) :
      (G.map φ).hom (((ι μ).app R).hom w) = ((ι μ).app S).hom (((𝔾ₘ[O]).map φ).hom w) := by
    rw [← GrpCat.comp_apply, ← (ι μ).naturality, GrpCat.comp_apply]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg (·⁻¹) ?_)) rfl
  exact (hn _ _).trans (congrArg _ (Units.ext ((bDivMap_algebraMap (f x)
    (by simp only [map_prod, hf]) _).trans (congrArg _ (hf x 0)))))

/-- Non-membership (`G = 𝔾_m` over `ℤ`, `ι n = (t ↦ tⁿ)`, `⟨2ρ, ·⟩ = id`, `I = {0}`, `ξ = 2`, one
point): the class of `ξ⁻¹ = 2⁻¹ ∈ ℚ₂ˣ`, the cell of `µ = 1`, is not in the even part.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem inv_two_not_mem_heckeParityLocus_zero :
    (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (∏ i, ![(2 : ℤ)] i))) from (ξU _)⁻¹) ∉
      heckeParityLocus 𝔾ₘ[ℤ] gmZPow (AddMonoidHom.id ℤ) ![(2 : ℤ)] (Ax := fun _ : Unit => ℤ)
        (ξx := fun _ => ![(2 : ℤ)]) (fun _ => AlgHom.id ℤ _) (fun _ _ => AlgHom.id_apply _) 0 := by
  intro hg
  obtain ⟨μ, hμ, h₁, h₂, he⟩ := hg ()
  have hm : μ 0 - 1 ≠ 0 := fun h => by
    have h1 : μ 0 = 1 := by omega
    simp [h1] at hμ
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at he
  have hL : ((𝔾ₘ[ℤ]).map (CommAlgCat.ofHom (bDivMap (AlgHom.id ℤ
      (BDivPlus (Ideal.span {∏ i, ![(2 : ℤ)] i}))) (AlgHom.id_apply _)))).hom
      (show (𝔾ₘ[ℤ]).obj (CommAlgCat.of ℤ (BDiv (∏ i, ![(2 : ℤ)] i))) from ξU _) = ξU _ :=
    Units.ext (bDivMap_algebraMap _ (AlgHom.id_apply _) _)
  have he' : (ξU (∏ i, ![(2 : ℤ)] i))⁻¹ =
      Units.map (algebraMap _ (BDiv (∏ i, ![(2 : ℤ)] i))).toMonoidHom
        (show (BDivPlus (Ideal.span {∏ i, ![(2 : ℤ)] i}))ˣ from h₁) * (ξU _ ^ μ 0)⁻¹ *
      Units.map (algebraMap _ (BDiv (∏ i, ![(2 : ℤ)] i))).toMonoidHom
        (show (BDivPlus (Ideal.span {∏ i, ![(2 : ℤ)] i}))ˣ from h₂) := by
    refine (((congrArg (fun u => u⁻¹) hL).symm.trans (map_inv _ _).symm).trans he).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg (fun u => u⁻¹)
        ((gmZPow_app _ _ _).trans (congrArg (fun u => u ^ μ 0) (Units.ext ?_))))) rfl)
    simp [ξU]
  have hprod : Units.map (algebraMap _ (BDiv (∏ i, ![(2 : ℤ)] i))).toMonoidHom
      ((show (BDivPlus (Ideal.span {∏ i, ![(2 : ℤ)] i}))ˣ from h₁) *
        (show (BDivPlus (Ideal.span {∏ i, ![(2 : ℤ)] i}))ˣ from h₂)) =
      ξU _ ^ (μ 0 - 1) := by
    rw [map_mul, zpow_sub_one, he', mul_right_comm _ (ξU _ ^ μ 0)⁻¹, mul_comm (ξU _ ^ μ 0),
      inv_mul_cancel_right]
  exact map_ne_zpow _ (by simp) _ _ hm hprod

/-- Commuting two sheaves on the odd part costs a sign.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem koszulSign_one_one : koszulSign 1 1 = -1 := by decide

/-- No sign when one factor is even.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
theorem koszulSign_zero_one : koszulSign 0 1 = 1 ∧ koszulSign 1 0 = 1 := by decide

/-- Degenerate case (trivial cocharacter): for `λ = 1` the action on `Gr_{G,Div^d}` is trivial.
Catalogue: nt-con-gm-action-on-the-affine-grassmannian-via-the-teichm-ller-lif. -/
theorem teichmullerAction_trivial {M : Type} [CommGroup M] (lam : 𝔾ₘ[O] ⟶ G)
    (hlam : ∀ R, lam.app R = GrpCat.ofHom 1) (τ : M →* A) (ξ : A) (x : M)
    (y : BeilinsonDrinfeldGrassmannianDiv G ξ) :
    letI := teichmullerAction G lam τ ξ
    x • y = y := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    change QuotientGroup.mk ((G.map (ι⁺ O ξ)).hom (teichmullerCocharacter G lam τ ξ x) * g) =
      (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannianDiv G ξ)
    have h1 : teichmullerCocharacter G lam τ ξ x = 1 := by
      change (lam.app _).hom _ = 1
      rw [hlam]
      rfl
    rw [h1, map_one, one_mul]

/-- Test (`G = 𝔾_m`, `λ = id`): `λ([x])` is the Teichmüller lift `[x] = τ x` itself in `B⁺ˣ`.
Catalogue: nt-con-gm-action-on-the-affine-grassmannian-via-the-teichm-ller-lif. -/
theorem teichmullerCocharacter_gm {M : Type} [CommGroup M] (τ : M →* ℤ) (ξ : ℤ) (x : M) :
    ((show (BDivPlus (Ideal.span {ξ}))ˣ from teichmullerCocharacter (𝔾ₘ[ℤ]) (𝟙 (𝔾ₘ[ℤ])) τ ξ x) :
      BDivPlus (Ideal.span {ξ})) = algebraMap ℤ _ (τ x) :=
  rfl

/-- Characterisation: `x • [g] = [λ([x]) g]` (left multiplication, not the trivial action).
Catalogue: nt-con-gm-action-on-the-affine-grassmannian-via-the-teichm-ller-lif. -/
theorem teichmullerAction_mk {M : Type} [CommGroup M] (lam : 𝔾ₘ[O] ⟶ G) (τ : M →* A) (ξ : A)
    (x : M) (g : G.obj (CommAlgCat.of O (BDiv ξ))) :
    letI := teichmullerAction G lam τ ξ
    x • (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannianDiv G ξ) =
      QuotientGroup.mk ((G.map (ι⁺ O ξ)).hom (teichmullerCocharacter G lam τ ξ x) * g) :=
  rfl

end AlgebraicGroup.HeckeSanity

namespace CategoryTheory.PresheafOfGroups.HeckeSanity

/-- `ℤ/2` on the one-point site. -/
abbrev toyGroup : (Discrete PUnit.{1})ᵒᵖ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- `ℤ/2` acting on the sections of the constant presheaf `ℤ/2` by multiplication. -/
instance toyAction (U : (Discrete PUnit.{1})ᵒᵖ) : MulAction (toyGroup.obj U)
    (((Functor.const _).obj (Multiplicative (ZMod 2)) : (Discrete PUnit.{1})ᵒᵖ ⥤ Type).obj U) :=
  Monoid.toMulAction (Multiplicative (ZMod 2))

/-- `ℤ/2` acting on itself, a torsor on the one-point site with the trivial topology. -/
def toyTorsor : SheafTorsor (⊥ : GrothendieckTopology (Discrete PUnit.{1})) toyGroup where
  obj := (Functor.const _).obj (Multiplicative (ZMod 2))
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).2 Presieve.isSheaf_bot
  mulAction := toyAction
  map_smul _ _ _ := rfl
  isPretransitive _ := ⟨fun (x y : Multiplicative (ZMod 2)) =>
    ⟨(y * x⁻¹ : Multiplicative (ZMod 2)), inv_mul_cancel_right y x⟩⟩
  eq_one_of_smul_eq g q h := by simpa using h
  locallyNonempty X := by
    rw [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top]
    exact ⟨X, 𝟙 X, 𝟙 X, ⟨(1 : Multiplicative (ZMod 2))⟩, Category.id_comp _⟩

/-- Inhabitant: the torsor `ℤ/2` with the trivialisation `1` over `U` is a point of `Gr`; its
trivialisation is not a `ℤ/2`-fixed section.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
theorem trivializedTorsor_nonempty : Nonempty (TrivializedTorsor ⊥ toyGroup ⟨PUnit.unit⟩) :=
  ⟨⟨toyTorsor, (1 : Multiplicative (ZMod 2))⟩⟩

/-- Characterisation: a point `(E, t)` of `Gr` trivialises `E` over `U`: `g ↦ g • t` is a
bijection `𝒢(U) ≃ E(U)`.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
theorem TrivializedTorsor.bijective_smul {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒢 : Cᵒᵖ ⥤ GrpCat.{u}} {U : C} (P : TrivializedTorsor J 𝒢 U) :
    Function.Bijective fun g : 𝒢.obj (op U) => g • P.trivialization := by
  have := P.torsor.isPretransitive (op U)
  refine ⟨fun g g' h => ?_, fun q => MulAction.exists_smul_eq (𝒢.obj (op U)) _ q⟩
  change g • P.trivialization = g' • P.trivialization at h
  have h' : (g'⁻¹ * g) • P.trivialization = P.trivialization := by
    rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  exact (inv_mul_eq_one.1 (P.torsor.eq_one_of_smul_eq _ _ h')).symm

/-- Inhabitant: the identity of the torsor `ℤ/2` is a point of `Hck`.
Catalogue: nt-def-local-hecke-stack-3. -/
theorem torsorModification_nonempty : Nonempty (TorsorModification ⊥ toyGroup ⟨PUnit.unit⟩) :=
  ⟨{ source := toyTorsor, target := toyTorsor, iso := Iso.refl _, iso_smul := fun _ _ _ => rfl }⟩

/-- Characterisation: the isomorphism over `U` of a point of `Hck` is `𝒢`-equivariant, hence
determined on `V → U` by the image of one section.
Catalogue: nt-def-local-hecke-stack-3. -/
theorem TorsorModification.exists_smul {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒢 : Cᵒᵖ ⥤ GrpCat.{u}} {U : C} (P : TorsorModification J 𝒢 U) (V : Over U)
    (q q' : P.source.obj.obj (op V.left)) :
    ∃ g : 𝒢.obj (op V.left), q' = g • q ∧ P.iso.hom.app (op V) q' =
      g • show P.target.obj.obj (op V.left) from P.iso.hom.app (op V) q := by
  have := P.source.isPretransitive (op V.left)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (𝒢.obj (op V.left)) q q'
  exact ⟨g, rfl, P.iso_smul V g q⟩

/-- Characterisation (discreteness of Definition VI.1.8): if the sections of `E` are detected
over `U` (as a `G`-bundle on `Spec B⁺` is detected on `Spec B`, `B⁺ → B` being injective), every
automorphism of a point `(E, t)` of `Gr` is the identity.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
theorem TrivializedTorsor.eq_id_of_separated {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{u}} {U : C} (P : TrivializedTorsor J 𝒢 U)
    (hP : ∀ (V : C) (q q' : P.torsor.obj.obj (op V)), (∀ (W : Over U) (f : W.left ⟶ V),
      P.torsor.obj.map f.op q = P.torsor.obj.map f.op q') → q = q') (α : P ⟶ P) : α = 𝟙 P := by
  refine Subtype.ext (SheafTorsor.Iso.ext (Iso.ext ?_))
  ext V q
  obtain ⟨V⟩ := V
  change α.1.iso.hom.app (op V) q = q
  refine hP V _ _ fun W f => ?_
  rw [← NatTrans.naturality_apply]
  have := P.torsor.isPretransitive (op W.left)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (𝒢.obj (op W.left))
    (P.torsor.obj.map W.hom.op P.trivialization) (P.torsor.obj.map f.op q)
  rw [← hg, α.1.hom_smul]
  congr 1
  exact (NatTrans.naturality_apply α.1.iso.hom W.hom.op P.trivialization).trans
    (congrArg _ α.2)

/-- Right multiplication by `a` on the torsor `ℤ/2`. -/
def toyMul (a : Multiplicative (ZMod 2)) : SheafTorsor.Iso toyTorsor toyTorsor where
  iso := NatIso.ofComponents (fun _ => (Equiv.mulRight a).toIso) fun _ => rfl
  hom_smul _ g q := mul_assoc g q a

/-- The identity modification `(ℤ/2, ℤ/2, id)` on the one-point site. -/
def toyModification : TorsorModification ⊥ toyGroup ⟨PUnit.unit⟩ :=
  { source := toyTorsor, target := toyTorsor, iso := Iso.refl _, iso_smul := fun _ _ _ => rfl }

/-- Every automorphism of the torsor `ℤ/2` is right multiplication by the image of `1`. -/
theorem toyIso_app (e : SheafTorsor.Iso toyTorsor toyTorsor) (V : (Discrete PUnit.{1})ᵒᵖ)
    (q : Multiplicative (ZMod 2)) : (show Multiplicative (ZMod 2) from e.iso.hom.app V q) =
      q * show Multiplicative (ZMod 2) from
        e.iso.hom.app V (show toyTorsor.obj.obj V from (1 : Multiplicative (ZMod 2))) :=
  (congrArg (e.iso.hom.app V) (mul_one q).symm).trans
    (e.hom_smul V q (show toyTorsor.obj.obj V from (1 : Multiplicative (ZMod 2))))

/-- The automorphisms of `toyModification` are the diagonal copy of `ℤ/2`. -/
def toyModificationAutEquiv : (toyModification ⟶ toyModification) ≃ Multiplicative (ZMod 2) where
  toFun α := α.1.1.iso.hom.app (op ⟨PUnit.unit⟩)
    (show toyTorsor.obj.obj (op ⟨PUnit.unit⟩) from (1 : Multiplicative (ZMod 2)))
  invFun a := ⟨(toyMul a, toyMul a), fun _ _ => rfl⟩
  left_inv α := by
    have hd (V : (Discrete PUnit.{1})ᵒᵖ) (q : Multiplicative (ZMod 2)) :
        (show Multiplicative (ZMod 2) from α.1.2.iso.hom.app V q) = α.1.1.iso.hom.app V q :=
      (α.2 (Over.mk (𝟙 _)) q).symm
    refine Subtype.ext (Prod.ext ?_ ?_) <;> refine SheafTorsor.Iso.ext (Iso.ext ?_) <;> ext V q
    · exact (toyIso_app _ V q).symm
    · exact ((toyIso_app _ V q).trans
        (congrArg (fun t : Multiplicative (ZMod 2) => (show Multiplicative (ZMod 2) from q) * t)
          (hd V 1))).symm
  right_inv a := one_mul a

/-- Test (Definition VI.1.6 as a groupoid): the identity modification `(𝒢, 𝒢, id)` of the torsor
`ℤ/2` on the one-point site has exactly two automorphisms (the diagonal copy of `𝒢 = ℤ/2`), so
`Hck` is not its set of objects.
Catalogue: nt-def-local-hecke-stack-3. -/
theorem card_toyModification_aut : Nat.card (toyModification ⟶ toyModification) = 2 := by
  rw [Nat.card_congr toyModificationAutEquiv, Nat.card_eq_fintype_card]
  rfl

section WitnessSite

open AlgebraicGeometry TopologicalSpace Limits

/-- `𝔾_m` on commutative rings: `R ↦ Rˣ`. -/
abbrev unitsFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- The ring `B⁺ = ℤ₂`, the completion of `ℤ` along the divisor `(2)`. -/
abbrev Bplus : Type := BDivPlus (Ideal.span {(2 : ℤ)})

/-- The Zariski site of `Spec B⁺`. -/
abbrev SpecSite : Type := Opens (PrimeSpectrum.Top Bplus)

/-- The Zariski topology on the opens of `Spec B⁺`. -/
abbrev zariski : GrothendieckTopology SpecSite :=
  Opens.grothendieckTopology (PrimeSpectrum.Top Bplus)

/-- The sheaf of groups `𝒢 = 𝔾_m(𝒪) = 𝒪^×` on `Spec B⁺`. -/
abbrev unitsSheaf : SpecSiteᵒᵖ ⥤ GrpCat.{0} :=
  (Spec.structureSheaf Bplus).obj ⋙ unitsFunctor

/-- `𝒪^×` is a sheaf of sets on `Spec B⁺`. -/
theorem unitsSheaf_isSheaf : Presheaf.IsSheaf zariski (unitsSheaf ⋙ forget GrpCat) :=
  Presheaf.isSheaf_comp_of_isSheaf zariski (Spec.structureSheaf Bplus).obj
    (unitsFunctor ⋙ forget GrpCat) (Spec.structureSheaf Bplus).property

/-- `𝒪^×(V)` acting on itself by multiplication. -/
instance unitsAction (V : SpecSiteᵒᵖ) :
    MulAction (unitsSheaf.obj V) ((unitsSheaf ⋙ forget GrpCat).obj V) :=
  Monoid.toMulAction (unitsSheaf.obj V)

/-- The trivial `𝔾_m`-bundle on `Spec B⁺`: the `𝒪^×`-torsor `𝒪^×`. -/
def trivialTorsor : SheafTorsor zariski unitsSheaf where
  obj := unitsSheaf ⋙ forget GrpCat
  isSheaf := unitsSheaf_isSheaf
  mulAction := unitsAction
  map_smul f g q := map_mul (unitsSheaf.map f).hom g q
  isPretransitive V := ⟨fun (x y : unitsSheaf.obj V) => ⟨y * x⁻¹, inv_mul_cancel_right y x⟩⟩
  eq_one_of_smul_eq g q h := mul_eq_right.1 h
  locallyNonempty X := by
    rw [(Sieve.id_mem_iff_eq_top (S := Sieve.generate fun Y _ =>
      Nonempty ((unitsSheaf ⋙ forget GrpCat).obj (op Y)))).1
      ⟨X, 𝟙 X, 𝟙 X, ⟨(1 : unitsSheaf.obj (op X))⟩, Category.id_comp _⟩]
    exact zariski.top_mem X

/-- The divisor `ξ = 2` as an element of `B⁺ = ℤ₂`. -/
abbrev ξ : Bplus := algebraMap ℤ Bplus 2

/-- `U = Spec B = D(2) ⊆ Spec B⁺`, the complement of the divisor. -/
abbrev U : SpecSite := PrimeSpectrum.basicOpen ξ

/-- The `B⁺`-algebra structure on the sections of `𝒪` over `V`. -/
instance sectionsAlgebra (V : SpecSiteᵒᵖ) :
    Algebra Bplus ((Spec.structureSheaf Bplus).obj.obj V) :=
  StructureSheaf.openAlgebra Bplus V

/-- `𝒪(D(2)) = B⁺[1/2]`. -/
instance sections_isLocalization :
    IsLocalization.Away ξ ((Spec.structureSheaf Bplus).obj.obj (op U)) :=
  StructureSheaf.IsLocalization.to_basicOpen Bplus ξ

/-- `ξ = 2` as a section of `𝒪^×` over `D(2)`. -/
def ξUnit : unitsSheaf.obj (op U) :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := (Spec.structureSheaf Bplus).obj.obj (op U)) ξ).unit

/-- `ξ = 2` is not the restriction to `D(2)` of a unit of `B⁺ = ℤ₂ = 𝒪(Spec B⁺)`. -/
theorem ξUnit_ne_res (g : unitsSheaf.obj (op ⊤)) :
    (unitsSheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom g ≠ ξUnit := by
  intro h
  let S := (Spec.structureSheaf Bplus).obj.obj (op U)
  let e := StructureSheaf.globalSectionsIso Bplus
  let g' : ((Spec.structureSheaf Bplus).obj.obj (op ⊤))ˣ := g
  let v : Bplus := e.inv.hom (g' : _)
  have hv : e.hom.hom v = g' := by
    change (e.inv ≫ e.hom).hom (g' : _) = _
    rw [e.inv_hom_id]
    rfl
  have hvu : IsUnit v := g'.isUnit.map e.inv.hom
  have h1 := congrArg (fun w : unitsSheaf.obj (op U) => ((show S ˣ from w) : S)) h
  change ((Spec.structureSheaf Bplus).obj.map (homOfLE le_top : U ⟶ ⊤).op).hom (g' : _) =
    algebraMap Bplus S ξ at h1
  rw [← hv] at h1
  change algebraMap Bplus S v = algebraMap Bplus S ξ at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists
    (M := Submonoid.powers ξ) (S := S)).1 h1
  change ξ ^ k * v = ξ ^ k * ξ at hk
  have h2 := congrArg (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) (k + 1)) hk
  rw [map_mul, map_mul, map_pow, AlgHom.commutes, ← pow_succ] at h2
  have hz : (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ (k + 1)) 2) ^ (k + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [hz] at h2
  have h3 := ((hvu.map (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) (k + 1))).mul_left_eq_zero).1 h2
  rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
  have h4 := Int.le_of_dvd (by positivity) h3
  rw [pow_succ] at h4
  linarith [pow_pos (two_pos : (0 : ℤ) < 2) k]

/-- The restriction of `ξUnit` to `V → U`. -/
def ξOn (V : Over U) : unitsSheaf.obj (op V.left) := (unitsSheaf.map V.hom.op).hom ξUnit

/-- `ξOn` is compatible with restriction. -/
theorem ξOn_map {V W : Over U} (f : W ⟶ V) :
    (unitsSheaf.map f.left.op).hom (ξOn V) = ξOn W := by
  simp only [ξOn, ← GrpCat.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]

/-- The trivial `𝔾_m`-bundle on `Spec ℤ₂` with the trivialisation `2` over `D(2)` (helper; the
same term as the witness module's `gmTrivializedTorsor`). -/
def gmTrivializedTorsor : TrivializedTorsor zariski unitsSheaf U where
  torsor := trivialTorsor
  trivialization := ξUnit

/-- Multiplication by `2` on `𝒪^×` over `D(2)`. -/
def mulξ : (Over.forget U).op ⋙ trivialTorsor.obj ≅ (Over.forget U).op ⋙ trivialTorsor.obj :=
  NatIso.ofComponents (fun V => (Equiv.mulRight (ξOn V.unop)).toIso) fun {V W} f => by
    ext q
    change (unitsSheaf.map f.unop.left.op).hom
        ((show unitsSheaf.obj (op V.unop.left) from q) * ξOn V.unop) =
      (unitsSheaf.map f.unop.left.op).hom q * ξOn W.unop
    rw [map_mul, ξOn_map]

/-- The modification `𝒪^× ≅ 𝒪^×` over `D(2)` by multiplication by `2` (helper; the same term as
the witness module's `gmTorsorModification`). -/
def gmTorsorModification : TorsorModification zariski unitsSheaf U where
  source := trivialTorsor
  target := trivialTorsor
  iso := mulξ
  iso_smul V g q := mul_assoc g q (ξOn V)

/-- The identity modification `(𝒪^×, 𝒪^×, id)` of the trivial `𝔾_m`-bundle on `Spec ℤ₂` over
`D(2)`. -/
def gmIdModification : TorsorModification zariski unitsSheaf U :=
  { source := trivialTorsor, target := trivialTorsor, iso := Iso.refl _,
    iso_smul := fun _ _ _ => rfl }

/-- A torsor automorphism of the trivial `𝔾_m`-bundle on `Spec ℤ₂` sends the section `1` over
`D(2)` to the restriction of a unit of `ℤ₂`. -/
theorem trivialTorsorIso_app_one (e : SheafTorsor.Iso trivialTorsor trivialTorsor) :
    ∃ u : unitsSheaf.obj (op ⊤),
      e.iso.hom.app (op U) (show trivialTorsor.obj.obj (op U) from (1 : unitsSheaf.obj (op U))) =
        (unitsSheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom u := by
  refine ⟨e.iso.hom.app (op ⊤) (show trivialTorsor.obj.obj (op ⊤) from
    (1 : unitsSheaf.obj (op ⊤))), ?_⟩
  have h1 : (show trivialTorsor.obj.obj (op U) from (1 : unitsSheaf.obj (op U))) =
      trivialTorsor.obj.map (homOfLE le_top : U ⟶ ⊤).op
        (show trivialTorsor.obj.obj (op ⊤) from (1 : unitsSheaf.obj (op ⊤))) :=
    (map_one (unitsSheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom).symm
  rw [h1, NatTrans.naturality_apply]
  rfl

/-- Non-instance (morphisms carry `t` to `t'`): on the Zariski site of `Spec ℤ₂` with `𝒢 = 𝒪^×`
and `U = D(2)`, the trivial `𝔾_m`-bundle with the trivialisation `2` and the same bundle with the
trivialisation `1` are not isomorphic points of `Gr` (`2` is not the restriction of a unit of `ℤ₂`).
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
theorem isEmpty_gmTrivializedTorsor_hom :
    IsEmpty (gmTrivializedTorsor ⟶
      (⟨trivialTorsor, (1 : unitsSheaf.obj (op U))⟩ : TrivializedTorsor zariski unitsSheaf U)) :=
  ⟨fun α => by
    obtain ⟨u, hu⟩ := trivialTorsorIso_app_one (inv α).1
    exact ξUnit_ne_res u (hu.symm.trans (inv α).2)⟩

/-- Non-instance (morphisms satisfy `φ' ∘ α₁ = α₂ ∘ φ`): on the Zariski site of `Spec ℤ₂` with
`𝒢 = 𝒪^×` and `U = D(2)`, the modification of the trivial `𝔾_m`-bundle by `2` is not isomorphic
to its identity modification (the automorphisms of `𝒪^×` are units of `ℤ₂`, and `2` is not one).
Catalogue: nt-def-local-hecke-stack-3. -/
theorem isEmpty_gmIdModification_hom : IsEmpty (gmIdModification ⟶ gmTorsorModification) :=
  ⟨fun α => by
    obtain ⟨u₁, hu₁⟩ := trivialTorsorIso_app_one α.1.1
    obtain ⟨u₂, hu₂⟩ := trivialTorsorIso_app_one α.1.2
    have e1 := α.2 (Over.mk (𝟙 U)) (show trivialTorsor.obj.obj (op U) from
      (1 : unitsSheaf.obj (op U)))
    have hξ : ξOn (Over.mk (𝟙 U)) = ξUnit := by
      change (unitsSheaf.map (𝟙 (op U))).hom ξUnit = ξUnit
      rw [unitsSheaf.map_id]
      rfl
    refine ξUnit_ne_res (u₁⁻¹ * u₂) ?_
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← hu₁, ← hu₂, ← hξ]
    exact e1.symm⟩

end WitnessSite

end CategoryTheory.PresheafOfGroups.HeckeSanity

