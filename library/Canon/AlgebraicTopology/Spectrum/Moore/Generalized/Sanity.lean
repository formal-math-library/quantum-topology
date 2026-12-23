import Canon.AlgebraicTopology.Spectrum.Moore.Generalized
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Fin.VecNotation
import Canon.AlgebraicTopology.AdamsSpectralSequence.Delayed
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

universe v u

open CategoryTheory
open Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated
namespace Sanity

/-- If all the steps of a sequence `X₀ → X₁ → ⋯` are invertible, then so is the
composite `X₀ → X_N` for each `N`. -/
theorem ofSequence_map_zero_isIso {B : Type*} [Category B] {A : ℕ → B}
    (s : ∀ j, A j ⟶ A (j + 1)) (hs : ∀ j, IsIso (s j)) (M : ℕ) :
    IsIso ((Functor.ofSequence s).map (homOfLE (Nat.zero_le M))) := by
  induction M with
  | zero =>
    change IsIso ((Functor.ofSequence s).map (𝟙 (0 : ℕ)))
    infer_instance
  | succ j ih =>
    have split : (homOfLE (Nat.zero_le (j + 1)) : (0 : ℕ) ⟶ j + 1) =
        homOfLE (Nat.zero_le j) ≫ homOfLE (Nat.le_add_right j 1) := rfl
    rw [split, Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
    exact IsIso.comp_isIso' ih (hs j)

/-- At the prime `2` the degrees of `v₁⁴` and `v₂³²` are `8` and `192`, matching the
suspensions in `v₁⁴ : Σ⁸ S/2 → S/2` and `v₂³² : Σ¹⁹² M(1,4) → M(1,4)`; at the prime `3` one has
`|v₁| = 2p - 2 = 4`.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem vSelfMapDegree_values :
    vSelfMapDegree 2 1 4 = 8 ∧ vSelfMapDegree 2 2 32 = 192 ∧ vSelfMapDegree 3 1 1 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Degenerate case: since `v_0 = p` sits in degree `0`, all its powers `v_0ʲ` do too.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem vSelfMapDegree_zero (q : ℕ) (e : ℕ+) :
    vSelfMapDegree q 0 e = 0 := by
  unfold vSelfMapDegree
  simp

section SelfMaps

variable {E : Type u} [Category.{v} E] [HasShift E ℤ] [Preadditive E] [MonoidalCategory E]

/-- Non-instance: as soon as `K(k)_*(Σ^d X)` has a nonzero class, `0 : Σ^d X → X` fails to be a
`v_k`-self-map.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem isVSelfMap_zero_not [MonoidalPreadditive E] (L : ℕ → E) (h : ℕ) {Y : E} {e r : ℤ}
    (c : (𝟙_ E)⟦r⟧ ⟶ L h ⊗ Y⟦e⟧) (hc : c ≠ 0) :
    ¬ IsVSelfMap L h (0 : Y⟦e⟧ ⟶ Y) := by
  intro h0
  apply hc
  apply (h0.1 r).1
  simp

/-- Characterisation (easiest instance): if `K(m) ∧ X` vanishes for all `m ≠ k`, then any
isomorphism `Σ^d X ≅ X` is a `v_k`-self-map.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem isVSelfMap_of_isIso (L : ℕ → E) (h : ℕ) {Y : E} {e : ℤ} (w : Y⟦e⟧ ⟶ Y) [IsIso w]
    (hL : ∀ j, j ≠ h → IsZero (L j ⊗ Y)) :
    IsVSelfMap L h w := by
  refine ⟨fun r => ?_, fun j hj => ⟨0, fun r x => ?_⟩⟩
  · exact ⟨fun x₁ x₂ hx => (cancel_mono (L h ◁ w)).1 hx,
      fun z => ⟨z ≫ inv (L h ◁ w), by simp⟩⟩
  · have hx : x = 0 := (hL j hj).eq_of_tgt x 0
    rw [hx, zero_comp]

/-- Non-instance: suppose `K(m)_*(X) ≠ 0` for some `m ≠ k`. Then no isomorphism `Σ^d X ≅ X` is a
`v_k`-self-map, because its iterates stay invertible and so cannot be nilpotent on `K(m)_*`.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem isVSelfMap_isIso_not (L : ℕ → E) {h j : ℕ} (hj : j ≠ h) {Y : E} {e r : ℤ}
    (w : Y⟦e⟧ ⟶ Y) [IsIso w] (c : (𝟙_ E)⟦r⟧ ⟶ L j ⊗ Y) (hc : c ≠ 0) :
    ¬ IsVSelfMap L h w := by
  intro hw
  obtain ⟨M, hM⟩ := hw.2 j hj
  have steps (l : ℕ) : IsIso (selfMapTelescopeMap w l) := by
    unfold selfMapTelescopeMap
    infer_instance
  have start : IsIso ((shiftFunctorZero' E (-(((0 : ℕ) : ℤ) * e)) (by simp)).inv.app Y) :=
    inferInstance
  have total := IsIso.comp_isIso' start
    (ofSequence_map_zero_isIso (selfMapTelescopeMap w) steps M)
  have whiskered := @MonoidalCategory.whiskerLeft_isIso _ _ _ (L j) _ _ _ total
  exact hc <| (cancel_mono _).1 <| (hM r c).trans zero_comp.symm

end SelfMaps

variable {E : Type u} [Category.{v} E] [HasZeroObject E] [HasShift E ℤ]
  [Preadditive E] [∀ r : ℤ, (shiftFunctor E r).Additive]
  [Pretriangulated E] [MonoidalCategory E]

section Generalized

variable {L : ℕ → E} {q : ℕ} [Fact q.Prime]
  {t : ℕ} {e : Fin t → ℕ+}

/-- Characterisation: stage one of a generalized Moore spectrum, `M_1 = S/p^{i₀}`, is a Moore
spectrum mod `p^{i₀}` (`ht-def-mod-p-moore-spectrum`), that is, it fits in a distinguished
triangle `𝕊 --p^{i₀}--> 𝕊 → M_1 → 𝕊⟦1⟧`.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem generalizedMooreSpectrum_exists_moore (T : GeneralizedMooreSpectrum L q e)
    (ht : 0 < t) :
    ∃ S : MooreSpectrum E q (e ⟨0, ht⟩), S.obj = T.obj (Fin.succ ⟨0, ht⟩) := by
  let z : Fin t := ⟨0, ht⟩
  have hdeg : vSelfMapDegree q z (e z) = 0 := by simp [z, vSelfMapDegree]
  -- the source of `v_0` is an unshifted copy of `M_0`, and `M_0` is the sphere
  let σ : (T.obj z.castSucc)⟦vSelfMapDegree q z (e z)⟧ ≅ T.obj z.castSucc :=
    (shiftFunctorZero' E _ hdeg).app _
  let β : T.obj z.castSucc ≅ 𝟙_ E := eqToIso (congrArg T.obj (Fin.ext (by simp [z]))) ≪≫ T.base
  have hmul : σ.inv ≫ T.v z = ((q : ℤ) ^ (e z : ℕ)) • 𝟙 _ := T.v_zero ht
  refine ⟨⟨T.obj z.succ, β.inv ≫ T.incl z, T.bdry z ≫ (σ.hom ≫ β.hom)⟦(1 : ℤ)⟧', ?_⟩, rfl⟩
  refine isomorphic_distinguished _ (T.distinguished z) _ <|
    Triangle.isoMk _ _ (β.symm ≪≫ σ.symm) β.symm (Iso.refl _) ?_ ?_ ?_
  · show (((q : ℤ) ^ (e z : ℕ)) • 𝟙 (𝟙_ E)) ≫ β.inv = (β.inv ≫ σ.inv) ≫ T.v z
    rw [Category.assoc, hmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Category.comp_id]
  · exact Category.comp_id _
  · show (T.bdry z ≫ (σ.hom ≫ β.hom)⟦(1 : ℤ)⟧') ≫ (β.inv ≫ σ.inv)⟦(1 : ℤ)⟧' =
      𝟙 (T.obj z.succ) ≫ T.bdry z
    rw [Category.id_comp]
    rw [Category.assoc, ← Functor.map_comp]
    simp

/-- Characterisation: the inclusion `M_0 = 𝕊 → M_1` of the bottom cell is annihilated by
`p^{i₀}`, which is the relation the notation `S/p^{i₀}` records.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem generalizedMooreSpectrum_pow_smul_incl (T : GeneralizedMooreSpectrum L q e)
    (ht : 0 < t) :
    ((q : ℤ) ^ (e ⟨0, ht⟩ : ℕ)) • T.incl ⟨0, ht⟩ = 0 := by
  have hT := T.distinguished ⟨0, ht⟩
  have hcomp : T.v ⟨0, ht⟩ ≫ T.incl ⟨0, ht⟩ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hmul := congrArg (· ≫ T.incl ⟨0, ht⟩) (T.v_zero ht)
  dsimp only at hmul
  rw [Category.assoc, hcomp, comp_zero, Preadditive.zsmul_comp] at hmul
  erw [Category.id_comp] at hmul
  exact hmul.symm

/-- Degenerate case: in type `0` nothing is coned off, and the generalized Moore spectrum is just
`𝕊`.
Catalogue: ht-def-generalized-moore-spectrum. -/
theorem generalizedMooreSpectrum_typeZero
    (T : GeneralizedMooreSpectrum L q (Fin.elim0 : Fin 0 → ℕ+)) :
    Nonempty (T.obj (Fin.last 0) ≅ 𝟙_ E) :=
  ⟨T.base⟩

end Generalized

section M14

variable {L : ℕ → E}

/-- Agreement: taking `p = 2` and exponents `(1, 4)`, a generalized Moore spectrum of type `2`
is an `M(1,4)`. Indeed `M_1` is `S/2`, the next self-map is a `v₁`-self-map `Σ⁸ S/2 → S/2`, and
its cofibre is `M_2`.
Catalogue: ht-con-the-type-2-complex-m-1-4. -/
theorem mooreSpectrumM14_of_generalized (T : GeneralizedMooreSpectrum L 2 ![(1 : ℕ+), 4]) :
    ∃ N : MooreSpectrumM14 L, N.obj = T.obj (Fin.last 2) := by
  obtain ⟨⟨S, ι, δ, hι⟩, hS⟩ := generalizedMooreSpectrum_exists_moore T (by norm_num)
  dsimp only at hS
  subst hS
  -- generalise the degree so that it can be replaced by the literal `8`
  have assemble : ∀ (r : ℤ), r = 8 → ∀ (w : (T.obj 1)⟦r⟧ ⟶ T.obj 1)
      (c : T.obj 2 ⟶ (T.obj 1)⟦r⟧⟦(1 : ℤ)⟧),
      IsVSelfMap L 1 w → Triangle.mk w (T.incl 1) c ∈ distTriang E →
      ∃ N : MooreSpectrumM14 L, N.obj = T.obj (Fin.last 2) := by
    intro r hr w c hw hc
    subst hr
    exact ⟨⟨⟨T.obj 1, ι, δ, hι⟩, w, hw, T.obj 2, T.incl 1, c, hc⟩, rfl⟩
  exact assemble _ (by decide) (T.v 1) (T.bdry 1) (T.isVSelfMap 1 (by decide))
    (T.distinguished 1)

/-- Characterisation: the composite `𝕊 → S/2 → M(1,4)` including the bottom cell is `2`-torsion,
as the `2` in `S/(2, v₁⁴)` says.
Catalogue: ht-con-the-type-2-complex-m-1-4. -/
theorem mooreSpectrumM14_two_smul_bottomCell (N : MooreSpectrumM14 L) :
    (2 : ℤ) • (N.moore.incl ≫ N.incl) = 0 := by
  have hcomp : ((((2 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ E)) ≫ N.moore.incl = 0 :=
    comp_distTriang_mor_zero₁₂ _ N.moore.distinguished
  rw [Preadditive.zsmul_comp, Category.id_comp] at hcomp
  have htwo : (2 : ℤ) • N.moore.incl = 0 := by simpa using hcomp
  rw [← Preadditive.zsmul_comp, htwo, zero_comp]

/-- Degenerate case: were `v₁⁴ : Σ⁸ S/2 → S/2` an equivalence, its cofibre `M(1,4)` would be
zero.
Catalogue: ht-con-the-type-2-complex-m-1-4. -/
theorem mooreSpectrumM14_isZero_of_isIso (N : MooreSpectrumM14 L) (hv : IsIso N.v) :
    IsZero N.obj := by
  exact Triangle.isZero₃_of_isIso₁ _ N.distinguished hv

/-- Non-instance: a nonzero class in `K(2)_*(Σ¹⁹² M(1,4))` forces `v₂³²` to be a nonzero map.
Catalogue: ht-con-the-self-map-v2-32-on-m-1-4. -/
theorem v2SelfMap_ne_zero [MonoidalPreadditive E] {N : MooreSpectrumM14 L} (ψ : N.V2SelfMap)
    {r : ℤ} (c : (𝟙_ E)⟦r⟧ ⟶ L 2 ⊗ N.obj⟦(192 : ℤ)⟧) (hc : c ≠ 0) : ψ.v ≠ 0 := by
  intro h0
  have hψ := ψ.isVSelfMap
  rw [h0] at hψ
  exact isVSelfMap_zero_not L 2 c hc hψ

/-- Non-instance: if `K(m)_* M(1,4) ≠ 0` for some `m ≠ 2`, then `v₂³²`, being nilpotent on that
homology, cannot be an equivalence `Σ¹⁹² M(1,4) ≅ M(1,4)`.
Catalogue: ht-con-the-self-map-v2-32-on-m-1-4. -/
theorem v2SelfMap_not_isIso {N : MooreSpectrumM14 L} (ψ : N.V2SelfMap) {j : ℕ} (hj : j ≠ 2)
    {r : ℤ} (c : (𝟙_ E)⟦r⟧ ⟶ L j ⊗ N.obj) (hc : c ≠ 0) : ¬ IsIso ψ.v := by
  intro hψ
  exact isVSelfMap_isIso_not L hj ψ.v c hc ψ.isVSelfMap

/-- Agreement: the degree of `v₂³²` is the one the general definition prescribes at `p = 2`,
namely `32 · |v₂| = vSelfMapDegree 2 2 32`, and in that degree it is a `v₂`-self-map.
Catalogue: ht-con-the-self-map-v2-32-on-m-1-4. -/
theorem v2SelfMap_degree {N : MooreSpectrumM14 L} (ψ : N.V2SelfMap) :
    ∃ f : N.obj⟦vSelfMapDegree 2 2 32⟧ ⟶ N.obj, IsVSelfMap L 2 f := by
  have hdeg : vSelfMapDegree 2 2 32 = 192 := by decide
  rw [hdeg]
  exact ⟨ψ.v, ψ.isVSelfMap⟩

/-- Characterisation: being the cofibre of `v₂³²`, the spectrum `M(1,4,32)` is zero whenever
`v₂³²` is an equivalence.
Catalogue: ht-con-the-type-3-complex-m-1-4-32. -/
theorem mooreSpectrumM1432_isZero_of_isIso (N : MooreSpectrumM1432 L) (hv : IsIso N.v₂.v) :
    IsZero N.obj := by
  exact Triangle.isZero₃_of_isIso₁ _ N.distinguished hv

/-- Characterisation: the weak universal property of the cofibre of `v₂³²`. Any map from
`M(1,4)` whose composite with `v₂³²` is zero factors through `M(1,4) → M(1,4,32)`.
Catalogue: ht-con-the-type-3-complex-m-1-4-32. -/
theorem mooreSpectrumM1432_extend (N : MooreSpectrumM1432 L) {Z : E} (f : N.toM14.obj ⟶ Z)
    (hf : N.v₂.v ≫ f = 0) : ∃ f' : N.obj ⟶ Z, f = N.incl ≫ f' := by
  exact Triangle.yoneda_exact₂ _ N.distinguished f hf

end M14

end Sanity
end CategoryTheory.Pretriangulated

namespace CategoryTheory.GMoore

open Pretriangulated

noncomputable section

/-- The ring `R = 𝔽₂ × 𝔽₂ × 𝔽₂`, whose three factors stand for the heights `1`, `2` and `3`. -/
abbrev R : Type := Fin 3 → ZMod 2

/-- The category of modules over `R`. -/
abbrev VectR : Type 1 :=
  ModuleCat.{0} R

/-- `R`-modules graded by `ℤ/2`, with the shift given by `X⟦n⟧ₜ = X_{t+n}`. -/
abbrev Chrom : Type 1 :=
  GradedObjectWithShift (1 : ZMod 2) VectR

instance : Preadditive Chrom where
  homGroup M N := inferInstanceAs (AddCommGroup (∀ s, M s ⟶ N s))
  add_comp _ _ _ a b c := GradedObject.hom_ext _ _ fun s =>
    Preadditive.add_comp _ _ _ (a s) (b s) (c s)
  comp_add _ _ _ a b c := GradedObject.hom_ext _ _ fun s =>
    Preadditive.comp_add _ _ _ (a s) (b s) (c s)

instance : HasZeroObject Chrom :=
  inferInstanceAs <| HasZeroObject (GradedObject (ZMod 2) VectR)

instance (k : ℤ) : (shiftFunctor Chrom k).Additive where
  map_add := fun {_ _ _ _} => GradedObject.hom_ext _ _ fun s => by
    rw [GradedObject.shiftFunctor_map_apply]
    rfl

instance : MonoidalCategory Chrom := GradedObject.monoidalCategory (C := VectR) (I := ZMod 2)

/-- The sequence `A → B → C` of `R`-modules is exact at `B`. -/
def Ex {M N P : VectR} (a : M ⟶ N) (b : N ⟶ P) : Prop :=
  Function.Exact a.hom b.hom

/-- Exactness transfers along a commutative ladder whose vertical maps are isomorphisms. -/
theorem ex_of_iso {M N P M' N' P' : VectR}
    {a : M ⟶ N} {b : N ⟶ P} {a' : M' ⟶ N'} {b' : N' ⟶ P'}
    (u₁ : M ⟶ M') (u₂ : N ⟶ N') (u₃ : P ⟶ P') [IsIso u₁] [IsIso u₂] [IsIso u₃]
    (hl : a ≫ u₂ = u₁ ≫ a') (hr : b ≫ u₃ = u₂ ≫ b') (hex : Ex a' b') : Ex a b := by
  -- the two squares and the three inverses, on elements
  have left (x : M) : u₂.hom (a.hom x) = a'.hom (u₁.hom x) :=
    congrArg (fun t => t.hom x) hl
  have right (y : N) : u₃.hom (b.hom y) = b'.hom (u₂.hom y) :=
    congrArg (fun t => t.hom y) hr
  have sec₁ (x' : M') : u₁.hom ((inv u₁).hom x') = x' :=
    congrArg (fun t => t.hom x') (IsIso.inv_hom_id u₁)
  have ret₂ (y : N) : (inv u₂).hom (u₂.hom y) = y :=
    congrArg (fun t => t.hom y) (IsIso.hom_inv_id u₂)
  have ret₃ (z : P) : (inv u₃).hom (u₃.hom z) = z :=
    congrArg (fun t => t.hom z) (IsIso.hom_inv_id u₃)
  have inj₂ (y₁ y₂ : N) (hy : u₂.hom y₁ = u₂.hom y₂) : y₁ = y₂ := by
    rw [← ret₂ y₁, hy, ret₂]
  intro y
  constructor
  · intro hy
    have hy' : b'.hom (u₂.hom y) = 0 := by rw [← right, hy, map_zero]
    obtain ⟨x', hx'⟩ := (hex (u₂.hom y)).1 hy'
    have key : u₂.hom (a.hom ((inv u₁).hom x')) = u₂.hom y := by rw [left, sec₁, hx']
    exact ⟨(inv u₁).hom x', inj₂ _ _ key⟩
  · rintro ⟨x, rfl⟩
    have key : u₃.hom (b.hom (a.hom x)) = 0 := by
      rw [right, left]
      exact (hex _).2 ⟨_, rfl⟩
    rw [← ret₃ (b.hom (a.hom x)), key, map_zero]

/-- Replacing the first map by its negative does not affect exactness. -/
theorem ex_neg_left {M N P : VectR} {a : M ⟶ N} {b : N ⟶ P} :
    Ex (-a) b ↔ Ex a b := by
  have hmem : ∀ y, y ∈ Set.range (-a).hom ↔ y ∈ Set.range a.hom := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨-x, by rw [map_neg, ← hx]; rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨-x, ?_⟩
      rw [← hx]
      show -(a.hom (-x)) = _
      rw [map_neg, neg_neg]
  exact forall_congr' fun y => by rw [hmem]

/-- Replacing the second map by its negative does not affect exactness. -/
theorem ex_neg_right {M N P : VectR} {a : M ⟶ N} {b : N ⟶ P} :
    Ex a (-b) ↔ Ex a b :=
  forall_congr' fun y => by
    have hval : (-b).hom y = -(b.hom y) := rfl
    rw [hval, neg_eq_zero]

/-- A triangle `X → Y → Z → X⟦1⟧` is exact when, in every degree, it is exact at each of `Y`, `Z`
and `X⟦1⟧`. -/
def IsExactTriangle (D : Triangle Chrom) : Prop :=
  ∀ t, Ex (D.mor₁ t) (D.mor₂ t) ∧ Ex (D.mor₂ t) (D.mor₃ t) ∧
    Ex (D.mor₃ t) ((D.mor₁⟦(1 : ℤ)⟧') t)

/-- The cone of `f : X → Y`: in degree `t` it is the cokernel of `f_t` plus the kernel of
`f_{t+1}`. -/
def coneObj {X Y : Chrom} (f : X ⟶ Y) : Chrom := fun s =>
  ModuleCat.of R
    ((Y s ⧸ LinearMap.range (f s).hom) × LinearMap.ker ((f⟦(1 : ℤ)⟧') s).hom)

/-- The second map `Y → cone f` of the cone triangle: project to the cokernel. -/
def coneMor₂ {X Y : Chrom} (f : X ⟶ Y) : Y ⟶ coneObj f := fun s =>
  ModuleCat.ofHom (LinearMap.prod (LinearMap.range (f s).hom).mkQ 0)

/-- The third map `cone f → X⟦1⟧` of the cone triangle: include the kernel. -/
def coneMor₃ {X Y : Chrom} (f : X ⟶ Y) : coneObj f ⟶ X⟦(1 : ℤ)⟧ := fun s =>
  ModuleCat.ofHom ((LinearMap.ker ((f⟦(1 : ℤ)⟧') s).hom).subtype ∘ₗ LinearMap.snd _ _ _)

/-- Every `a : M → N` sits in an exact triangle with third object `coker a ⊕ ker a⟦1⟧`. -/
theorem cone_isExact {M N : Chrom} (a : M ⟶ N) :
    IsExactTriangle (Triangle.mk a (coneMor₂ a) (coneMor₃ a)) := fun s => by
  have atN : Ex (a s) (coneMor₂ a s) := by
    intro y
    change ((Submodule.Quotient.mk y : N s ⧸ LinearMap.range (a s).hom),
      (0 : LinearMap.ker ((a⟦(1 : ℤ)⟧') s).hom)) = 0 ↔ y ∈ Set.range (a s).hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    simp
  have atCone : Ex (coneMor₂ a s) (coneMor₃ a s) := by
    intro w
    change ((w.2 : (M⟦(1 : ℤ)⟧) s) = 0 ↔ _)
    refine ⟨fun hw => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ w.1
      exact ⟨y, Prod.ext hy (Subtype.ext hw.symm)⟩
    · rintro ⟨y, rfl⟩
      rfl
  have atShift : Ex (coneMor₃ a s) ((a⟦(1 : ℤ)⟧') s) := by
    intro x
    constructor
    · intro hx
      exact ⟨(0, ⟨x, hx⟩), rfl⟩
    · rintro ⟨w, rfl⟩
      exact w.2.2
  exact ⟨atN, atCone, atShift⟩

/-- One degree of (TR3): a commutative square between exact rows has a filler on the third
terms. It is built separately on `range j` and on a complement, which exists because `R` is
semisimple. -/
theorem fill {A B C A₁ B₁ P Q S P₁ Q₁ : VectR} {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A₁}
    {i₁ : A₁ ⟶ B₁} {l : P ⟶ Q} {m : Q ⟶ S} {n : S ⟶ P₁} {l₁ : P₁ ⟶ Q₁}
    (p : A ⟶ P) (q : B ⟶ Q) (p₁ : A₁ ⟶ P₁) (q₁ : B₁ ⟶ Q₁)
    (exB : Ex i j) (exC : Ex j k) (exA₁ : Ex k i₁) (exQ : Ex l m) (exS : Ex m n)
    (exP₁ : Ex n l₁) (sq : i ≫ q = p ≫ l) (sq₁ : i₁ ≫ q₁ = p₁ ≫ l₁) :
    ∃ r : C ⟶ S, j ≫ r = q ≫ m ∧ k ≫ p₁ = r ≫ n := by
  -- the two given squares and the vanishing composites, on elements
  have onA (x : A) : q.hom (i.hom x) = l.hom (p.hom x) :=
    congrArg (fun φ => φ.hom x) sq
  have onA₁ (x : A₁) : q₁.hom (i₁.hom x) = l₁.hom (p₁.hom x) :=
    congrArg (fun φ => φ.hom x) sq₁
  have zjk (y : B) : k.hom (j.hom y) = 0 := (exC _).2 ⟨y, rfl⟩
  have zmn (y : Q) : n.hom (m.hom y) = 0 := (exS _).2 ⟨y, rfl⟩
  have zki (z : C) : i₁.hom (k.hom z) = 0 := (exA₁ _).2 ⟨z, rfl⟩
  -- the filler on `range j`
  have kills : LinearMap.ker j.hom ≤ LinearMap.ker (m.hom ∘ₗ q.hom) := by
    intro y hy
    obtain ⟨x, rfl⟩ := (exB y).1 hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, onA]
    exact (exQ _).2 ⟨_, rfl⟩
  let onRange : LinearMap.range j.hom →ₗ[R] S :=
    (LinearMap.ker j.hom).liftQ (m.hom ∘ₗ q.hom) kills ∘ₗ
      j.hom.quotKerEquivRange.symm.toLinearMap
  have hRange (y : B) : onRange ⟨j.hom y, ⟨y, rfl⟩⟩ = m.hom (q.hom y) := by
    have hy := LinearMap.quotKerEquivRange_symm_apply_image j.hom y ⟨y, rfl⟩
    simp only [onRange, LinearMap.comp_apply, LinearEquiv.coe_coe, hy]
    rfl
  -- the filler on a complement, through a section of `n` over its range
  obtain ⟨K, hK⟩ := exists_isCompl (LinearMap.range j.hom)
  have lands (w : K) : p₁.hom (k.hom w) ∈ LinearMap.range n.hom := by
    refine (exP₁ _).1 ?_
    rw [← onA₁, zki, map_zero]
  have projective := Module.projective_of_isSemisimpleRing R (LinearMap.range n.hom)
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective n.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let onCompl : K →ₗ[R] S := sec ∘ₗ (p₁.hom ∘ₗ k.hom ∘ₗ K.subtype).codRestrict _ lands
  have hCompl (w : K) : n.hom (onCompl w) = p₁.hom (k.hom w) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hsec ⟨p₁.hom (k.hom w), lands w⟩)
  -- glue, and check both squares
  let glued := LinearMap.ofIsCompl hK onRange onCompl
  have left : LinearMap.ofIsCompl hK (n.hom ∘ₗ onRange) (n.hom ∘ₗ onCompl) =
      p₁.hom ∘ₗ k.hom := by
    refine LinearMap.ofIsCompl_eq hK (fun w => ?_) (fun w => ?_)
    · obtain ⟨_, ⟨y, rfl⟩⟩ := w
      rw [LinearMap.comp_apply, hRange, LinearMap.comp_apply, zmn, zjk, map_zero]
    · rw [LinearMap.comp_apply, hCompl, LinearMap.comp_apply]
  have right : LinearMap.ofIsCompl hK (n.hom ∘ₗ onRange) (n.hom ∘ₗ onCompl) =
      n.hom ∘ₗ glued :=
    LinearMap.ofIsCompl_eq hK (fun w => by simp [glued, LinearMap.ofIsCompl_apply_left])
      (fun w => by simp [glued, LinearMap.ofIsCompl_apply_right])
  refine ⟨ModuleCat.ofHom glued, ModuleCat.hom_ext (LinearMap.ext fun y => ?_),
    ModuleCat.hom_ext (left.symm.trans right)⟩
  show glued (j.hom y) = m.hom (q.hom y)
  rw [← hRange y]
  exact LinearMap.ofIsCompl_apply_left hK ⟨j.hom y, ⟨y, rfl⟩⟩

/-- Each component of a zero object of `Chrom` has only the element `0`. -/
theorem eq_zero_of_isZero {A : Chrom} (hA : IsZero A) (t : ZMod 2) (z : A t) : z = 0 := by
  have h := hA.eq_of_src (𝟙 A) 0
  exact congrArg (fun φ => (φ t).hom z) h

/-- Exactness of triangles is invariant under isomorphism. -/
theorem isExact_of_iso {D F : Triangle Chrom} (w : F ≅ D) (hD : IsExactTriangle D) :
    IsExactTriangle F := fun s => by
  have shifted : F.mor₁⟦(1 : ℤ)⟧' ≫ w.hom.hom₂⟦(1 : ℤ)⟧' =
      w.hom.hom₁⟦(1 : ℤ)⟧' ≫ D.mor₁⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, w.hom.comm₁]
  have i₁ : IsIso (w.hom.hom₁ s) := inferInstanceAs (IsIso ((Triangle.π₁.mapIso w).hom s))
  have i₂ : IsIso (w.hom.hom₂ s) := inferInstanceAs (IsIso ((Triangle.π₂.mapIso w).hom s))
  have i₃ : IsIso (w.hom.hom₃ s) := inferInstanceAs (IsIso ((Triangle.π₃.mapIso w).hom s))
  have i₄ : IsIso ((w.hom.hom₁⟦(1 : ℤ)⟧') s) := inferInstanceAs
    (IsIso (((shiftFunctor Chrom (1 : ℤ)).mapIso (Triangle.π₁.mapIso w)).hom s))
  have i₅ : IsIso ((w.hom.hom₂⟦(1 : ℤ)⟧') s) := inferInstanceAs
    (IsIso (((shiftFunctor Chrom (1 : ℤ)).mapIso (Triangle.π₂.mapIso w)).hom s))
  refine ⟨?_, ?_, ?_⟩
  · exact ex_of_iso (w.hom.hom₁ s) (w.hom.hom₂ s) (w.hom.hom₃ s)
      (congrArg (fun φ => φ s) w.hom.comm₁) (congrArg (fun φ => φ s) w.hom.comm₂) (hD s).1
  · exact ex_of_iso (w.hom.hom₂ s) (w.hom.hom₃ s) ((w.hom.hom₁⟦(1 : ℤ)⟧') s)
      (congrArg (fun φ => φ s) w.hom.comm₂) (congrArg (fun φ => φ s) w.hom.comm₃) (hD s).2.1
  · exact ex_of_iso (w.hom.hom₃ s) ((w.hom.hom₁⟦(1 : ℤ)⟧') s) ((w.hom.hom₂⟦(1 : ℤ)⟧') s)
      (congrArg (fun φ => φ s) w.hom.comm₃) (congrArg (fun φ => φ s) shifted) (hD s).2.2

/-- The contractible triangle `M → M → 0 → M⟦1⟧` is exact. -/
theorem contractible_isExact (M : Chrom) :
    IsExactTriangle (contractibleTriangle M) := fun s => by
  have trivial₀ := eq_zero_of_isZero (isZero_zero Chrom) s
  have hid (w : (M⟦(1 : ℤ)⟧) s) :
      (((shiftFunctor Chrom (1 : ℤ)).map (𝟙 M)) s).hom w = w := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => trivial₀ _⟩, fun b => ?_, fun x => ?_⟩
  · exact ⟨fun _ => ⟨0, (trivial₀ _).trans (trivial₀ _).symm⟩, fun _ => rfl⟩
  · refine ⟨fun hx => ⟨0, ?_⟩, fun ⟨y, hy⟩ => ?_⟩
    · rw [map_zero]
      exact ((hid x).symm.trans hx).symm
    · have hx : x = 0 := by
        rw [← hy, trivial₀ y]
        exact map_zero _
      exact (hid x).trans hx

/-- Rotating a triangle neither creates nor destroys exactness. -/
theorem isExact_rotate_iff (D : Triangle Chrom) :
    IsExactTriangle D ↔ IsExactTriangle D.rotate := by
  constructor
  · intro hD s
    have second : Ex (D.mor₃ s) (-((D.mor₁⟦(1 : ℤ)⟧') s)) := ex_neg_right.2 (hD s).2.2
    have third : Ex (-((D.mor₁⟦(1 : ℤ)⟧') s)) ((D.mor₂⟦(1 : ℤ)⟧') s) :=
      ex_neg_left.2 (hD (s + (1 : ℤ) • (1 : ZMod 2))).1
    exact ⟨(hD s).2.1, second, third⟩
  · intro hD s
    have transport : ∀ p q : ZMod 2, p = q →
        Ex (D.mor₁ p) (D.mor₂ p) → Ex (D.mor₁ q) (D.mor₂ q) := by
      rintro p _ rfl hp
      exact hp
    have before : Ex (-((D.mor₁⟦(1 : ℤ)⟧') (s - (1 : ℤ) • (1 : ZMod 2))))
        ((D.mor₂⟦(1 : ℤ)⟧') (s - (1 : ℤ) • (1 : ZMod 2))) :=
      (hD (s - (1 : ℤ) • (1 : ZMod 2))).2.2
    have after : Ex (D.mor₃ s) (-((D.mor₁⟦(1 : ℤ)⟧') s)) := (hD s).2.1
    refine ⟨?_, (hD s).1, ?_⟩
    · exact transport (s - (1 : ℤ) • (1 : ZMod 2) + (1 : ℤ) • 1) s (sub_add_cancel _ _)
        (ex_neg_left.1 before)
    · exact ex_neg_right.1 after

instance :
    Pretriangulated Chrom where
  distinguishedTriangles := {D | IsExactTriangle D}
  isomorphic_distinguished _ hD _ w := isExact_of_iso w hD
  contractible_distinguished M := contractible_isExact M
  distinguished_cocone_triangle a := ⟨coneObj a, coneMor₂ a, coneMor₃ a, cone_isExact a⟩
  rotate_distinguished_triangle D := isExact_rotate_iff D
  complete_distinguished_triangle_morphism D F hD hF p q square := by
    have exD : IsExactTriangle D := hD
    have exF : IsExactTriangle F := hF
    have shifted : D.mor₁⟦(1 : ℤ)⟧' ≫ q⟦(1 : ℤ)⟧' = p⟦(1 : ℤ)⟧' ≫ F.mor₁⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp, square]
    have degreewise (s : ZMod 2) : ∃ r : D.obj₃ s ⟶ F.obj₃ s,
        D.mor₂ s ≫ r = q s ≫ F.mor₂ s ∧ D.mor₃ s ≫ (p⟦(1 : ℤ)⟧') s = r ≫ F.mor₃ s :=
      fill (p s) (q s) ((p⟦(1 : ℤ)⟧') s) ((q⟦(1 : ℤ)⟧') s)
        (exD s).1 (exD s).2.1 (exD s).2.2 (exF s).1 (exF s).2.1 (exF s).2.2
        (congrArg (fun φ => φ s) square) (congrArg (fun φ => φ s) shifted)
    choose r hr using degreewise
    exact ⟨r, GradedObject.hom_ext _ _ fun s => (hr s).1,
      GradedObject.hom_ext _ _ fun s => (hr s).2⟩

/-- The idempotent `e_i` of `R` cutting out the coordinate of height `i + 1`. -/
def e (i : Fin 3) : R := Pi.single i 1

/-- The coordinate of `R` that `K(n)` detects for `n ≥ 1`: it is `n - 1`, capped at the last
coordinate when `n ≥ 3`. -/
def heightIdx (n : ℕ) : Fin 3 := ⟨min n 3 - 1, by omega⟩

/-- `π₀ K(n)` as a submodule of `R`: the line `R e_i` of height `n`, or `0` when `n = 0`, where
`K(0) = Hℚ`. -/
def heightSub (n : ℕ) : Submodule R R :=
  if n = 0 then ⊥ else Submodule.span R {e (heightIdx n)}

/-- The model's Morava K-theory `K(m)`, concentrated in degree `0` with value `R e_{m-1}`; it is
`0` for `m = 0`. -/
def morava (m : ℕ) : Chrom := fun s =>
  ModuleCat.of R ↥(if s = 0 then heightSub m else ⊥)

/-- Orthogonality and idempotence of the `e_a`. -/
theorem e_mul_e (a b : Fin 3) : e a * e b = if a = b then e b else 0 := by
  funext l
  simp only [Pi.mul_apply, e, Pi.single_apply]
  split_ifs <;> simp_all

/-- In every degree, the elements of `K(n)` belong to the line of height `n`. -/
theorem morava_mem (n : ℕ) (s : ZMod 2) (y : ↥(if s = 0 then heightSub n else ⊥)) :
    (y : R) ∈ heightSub n := by
  have hle : (if s = 0 then heightSub n else ⊥) ≤ heightSub n := by
    split_ifs <;> first | exact le_rfl | exact bot_le
  exact hle y.2

/-- The action of `e_a` on `K(n)`: the identity when `a` is the coordinate of `K(n)`, and zero
in all other cases. -/
theorem e_smul_morava (n : ℕ) (s : ZMod 2) (a : Fin 3) (y : morava n s) :
    e a • y = if n ≠ 0 ∧ a = heightIdx n then y else 0 := by
  have hy := morava_mem n s y
  by_cases hn : n = 0
  · simp only [heightSub, if_pos hn, Submodule.mem_bot] at hy
    have hy0 : y = 0 := Subtype.ext hy
    simp [hy0]
  · simp only [heightSub, if_neg hn] at hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hy
    by_cases ha : a = heightIdx n
    · rw [if_pos ⟨hn, ha⟩]
      apply Subtype.ext
      show e a * y.1 = y.1
      rw [← hr, ha, smul_eq_mul, mul_left_comm, e_mul_e, if_pos rfl]
    · rw [if_neg (fun hboth => ha hboth.2)]
      apply Subtype.ext
      show e a * y.1 = 0
      rw [← hr, smul_eq_mul, mul_left_comm, e_mul_e, if_neg ha, mul_zero]

/-- On elements, `c • 𝟙` is multiplication by `c`. -/
theorem smul_id_apply (M : VectR) (c : R) (y : M) : (c • 𝟙 M).hom y = c • y := rfl

/-- A scalar moves across the tensor product of `VectR`: `𝟙 ⊗ (c • a) = (c • 𝟙) ⊗ a`. -/
theorem id_tensor_smul {M N P : VectR} (c : R) (a : N ⟶ P) :
    (𝟙 M ⊗ₘ (c • a)) = ((c • 𝟙 M) ⊗ₘ a) := by
  rw [tensorHom_def, tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Category.id_comp, Linear.smul_comp, Category.id_comp]

/-- If `c` is zero on `K` and `a` is divisible by `c` in each degree, then `K ◁ a = 0`. -/
theorem whiskerLeft_eq_zero (K : Chrom) {M N : Chrom} (a : M ⟶ N) (c : R)
    (hK : ∀ s, c • 𝟙 (K s) = 0) (ha : ∀ s, ∃ b : M s ⟶ N s, a s = c • b) :
    K ◁ a = 0 := by
  funext s
  change GradedObject.Monoidal.tensorHom (𝟙 K) a s = 0
  apply GradedObject.Monoidal.tensorObj_ext; intro i j hij
  rw [GradedObject.Monoidal.ι_tensorHom]
  rw [comp_zero]
  change (𝟙 (K i) ⊗ₘ a j) ≫ _ = 0
  obtain ⟨b, hb⟩ := ha j
  rw [hb, id_tensor_smul, hK, tensorHom_def,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_comp]

/-- If `c` is the identity on `K`, then `K ◁ -` takes `b` and its multiple `c • b` to the same
map. -/
theorem whiskerLeft_smul_eq (K : Chrom) {M N : Chrom} (a b : M ⟶ N) (c : R)
    (hK : ∀ s, c • 𝟙 (K s) = 𝟙 (K s)) (hab : ∀ s, a s = c • b s) :
    K ◁ a = K ◁ b := by
  funext s
  change GradedObject.Monoidal.tensorHom (𝟙 K) a s = GradedObject.Monoidal.tensorHom (𝟙 K) b s
  apply GradedObject.Monoidal.tensorObj_ext; intro i j hij
  iterate 2 rw [GradedObject.Monoidal.ι_tensorHom]
  change (𝟙 (K i) ⊗ₘ a j) ≫ _ = (𝟙 (K i) ⊗ₘ b j) ≫ _
  rw [hab, id_tensor_smul, hK]

/-- For `n ≠ 0`, the idempotent of the coordinate of `K(n)` is the identity on `K(n)`. -/
theorem e_smul_id_morava_self (n : ℕ) (hn : n ≠ 0) (s : ZMod 2) :
    e (heightIdx n) • 𝟙 (morava n s) = 𝟙 (morava n s) := by
  ext y
  have hy := e_smul_morava n s (heightIdx n) y
  rw [if_pos ⟨hn, rfl⟩] at hy
  exact hy

/-- The idempotents of the remaining coordinates are zero on `K(n)`. -/
theorem e_smul_id_morava_other (n : ℕ) (a : Fin 3) (hna : ¬ (n ≠ 0 ∧ a = heightIdx n))
    (s : ZMod 2) : e a • 𝟙 (morava n s) = 0 := by
  ext y
  have hy := e_smul_morava n s a y
  rw [if_neg hna] at hy
  exact hy

/-- If `b` is divisible by `c` in each degree, so is `a ≫ b`. -/
theorem isMul_comp_left {M N P : Chrom} (a : M ⟶ N) (b : N ⟶ P) (c : R)
    (hb : ∀ s, ∃ g : N s ⟶ P s, b s = c • g) : ∀ s, ∃ g : M s ⟶ P s, (a ≫ b) s = c • g := by
  intro s
  obtain ⟨g, hg⟩ := hb s
  have hcomp : (a ≫ b) s = a s ≫ b s := rfl
  exact ⟨a s ≫ g, by rw [hcomp, hg, Linear.comp_smul]⟩

/-- For even `k`, a `ℤ/2`-graded object is isomorphic to its shift by `k`. -/
def per (M : Chrom) (k : ℤ) (hk : k • (1 : ZMod 2) = 0) : M⟦k⟧ ≅ M :=
  GradedObject.isoMk _ _ fun s => eqToIso (by
    change M (s + k • (1 : ZMod 2)) = M s
    rw [hk, add_zero])

/-- The map `e_i • per`: periodicity on the coordinate of height `i + 1` and zero on the other
two. -/
def perAt (M : Chrom) (k : ℤ) (hk : k • (1 : ZMod 2) = 0) (i : Fin 3) : M⟦k⟧ ⟶ M :=
  fun s => e i • (per M k hk).hom s

/-- In each degree `perAt M k i` is divisible by `e_i`. -/
theorem perAt_isMul (M : Chrom) (k : ℤ) (hk : k • (1 : ZMod 2) = 0) (i : Fin 3) (s : ZMod 2) :
    ∃ g : (M⟦k⟧) s ⟶ M s, perAt M k hk i s = e i • g := by
  exact ⟨(per M k hk).hom s, rfl⟩

/-- For `k = 1, 2` the map `perAt X d (k - 1)` is a `v_k`-self-map with respect to `morava`: after
smashing with `K(k)` it becomes the periodicity, and for `m ≠ k` its first iterate already
vanishes on `K(m)`. -/
theorem isVSelfMap_perAt (M : Chrom) (r : ℤ)
    (hr : r • (1 : ZMod 2) = 0) (h : ℕ) (hpos : 1 ≤ h) (htwo : h ≤ 2) :
    IsVSelfMap morava h (perAt M r hr (heightIdx h)) := by
  have off (j : ℕ) (hj : j ≠ h) : ¬ (j ≠ 0 ∧ heightIdx h = heightIdx j) := by
    rintro ⟨hj0, same⟩
    simp only [heightIdx, Fin.mk.injEq] at same
    omega
  refine ⟨fun s => ?_, fun j hj => ⟨1, fun s x => ?_⟩⟩
  · have nonzero : h ≠ 0 := by omega
    have periodic : morava h ◁ perAt M r hr (heightIdx h) = morava h ◁ (per M r hr).hom :=
      whiskerLeft_smul_eq _ _ _ (e (heightIdx h))
        (e_smul_id_morava_self h nonzero) (fun _ => rfl)
    rw [periodic]
    refine ⟨fun x y hxy => (cancel_mono _).1 hxy, fun y => ?_⟩
    exact ⟨y ≫ inv (morava h ◁ (per M r hr).hom), by simp⟩
  · have divisible : ∀ t, ∃ w, ((perAt M r hr (heightIdx h))⟦-(((0 + 1 : ℕ) : ℤ) * r)⟧') t =
        e (heightIdx h) • w := by
      intro t
      refine ⟨(per M r hr).hom (t + (-(((0 + 1 : ℕ) : ℤ) * r)) • (1 : ZMod 2)), ?_⟩
      rw [GradedObject.shiftFunctor_map_apply]
      rfl
    have advance := Functor.ofSequence_map_homOfLE_succ
      (selfMapTelescopeMap (perAt M r hr (heightIdx h))) 0
    have reindex : (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1) =
        homOfLE (Nat.le_add_right 0 1) := rfl
    rw [reindex, advance]
    rw [whiskerLeft_eq_zero (morava j) _ (e (heightIdx h))
      (e_smul_id_morava_other j _ (off j hj)) ?_, comp_zero]
    exact isMul_comp_left _ _ _ (isMul_comp_left _ _ _ divisible)

/-- Since `R` has characteristic `2`, multiplication by `2` on the unit is, degree by degree, a
multiple of `0 ∈ R`. -/
theorem two_isMul (s : ZMod 2) :
    ∃ w : (𝟙_ Chrom) s ⟶ (𝟙_ Chrom) s,
      ((((2 : ℕ) : ℤ) ^ (1 : ℕ)) • 𝟙 (𝟙_ Chrom)) s =
        (0 : R) • w := by
  have two_zero : ((((2 : ℕ) : ℤ) ^ (1 : ℕ) : ℤ) : R) = 0 := by decide
  refine ⟨𝟙 _, ?_⟩
  rw [zero_smul]
  ext y
  change (((2 : ℕ) : ℤ) ^ (1 : ℕ)) • y = 0
  rw [← Int.cast_smul_eq_zsmul R, two_zero, zero_smul]

/-- The model's mod `2` Moore object `S/2 = 𝟙 ⊕ 𝟙⟦1⟧`. It is the cone of `2 = 0` on the unit and
sits in the triangle `𝟙 --2--> 𝟙 → S/2 → 𝟙⟦1⟧`. -/
def moore2 :
    MooreSpectrum Chrom 2 1 where
  obj := coneObj
    ((((2 : ℕ) : ℤ) ^ 1) •
      𝟙 (𝟙_ Chrom))
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

/-- The degree `8` is zero modulo `2`. -/
theorem eight_even : (8 : ℤ) • (1 : ZMod 2) = 0 := by
  rw [zsmul_one]
  rfl

/-- The degree `192` is zero modulo `2`. -/
theorem oneNinetyTwo_even : (192 : ℤ) • (1 : ZMod 2) = 0 := by
  rw [zsmul_one]
  rfl

/-- The map `v₁⁴ : Σ⁸ S/2 → S/2`, equal to the periodicity at height `1` and to zero at heights
`2` and `3`. -/
def v14 :
    moore2.obj⟦(8 : ℤ)⟧ ⟶ moore2.obj :=
  perAt moore2.obj 8
    eight_even (heightIdx 1)

/-- The model's type 2 complex `M(1,4) = S/(2, v₁⁴)`, obtained as the cone of the `v₁`-self-map
`v₁⁴ : Σ⁸ S/2 → S/2` for the Morava family `morava`. Its height `1` part is zero, while its
height `3` part is not (`m14_obj_not_isZero`).
Catalogue: ht-con-the-type-2-complex-m-1-4. -/
def m14_prepWitness :
    MooreSpectrumM14 morava where
  moore := moore2
  v := v14
  isVSelfMap := isVSelfMap_perAt _ _ _
    1 le_rfl (by norm_num)
  obj := coneObj v14
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

/-- The map `v₂³² : Σ¹⁹² M(1,4) → M(1,4)`, equal to the periodicity at height `2` and to zero at
heights `1` and `3`. -/
def v2 :
    m14_prepWitness.obj⟦(192 : ℤ)⟧ ⟶
      m14_prepWitness.obj :=
  perAt m14_prepWitness.obj 192
    oneNinetyTwo_even (heightIdx 2)

/-- The model's `M(1,4)` carries the `v₂`-self-map `v₂³² : Σ¹⁹² M(1,4) → M(1,4)` for the Morava
family `morava`: it induces the periodicity on `K(2)_*` and zero on `K(m)_*` for `m ≠ 2`.
Catalogue: ht-con-the-self-map-v2-32-on-m-1-4. -/
def m14V2_prepWitness :
    MooreSpectrumM14.V2SelfMap m14_prepWitness where
  v := v2
  isVSelfMap := isVSelfMap_perAt _ _ _
    2 (by norm_num) le_rfl

/-- The model's type 3 complex `M(1,4,32) = S/(2, v₁⁴, v₂³²)`, obtained as the cone of `v₂³²`.
Its parts at heights `1` and `2` are zero, its part at height `3` is not
(`m1432_obj_not_isZero`).
Catalogue: ht-con-the-type-3-complex-m-1-4-32. -/
def m1432_prepWitness :
    MooreSpectrumM1432 morava where
  toM14 := m14_prepWitness
  v₂ := m14V2_prepWitness
  obj := coneObj v2
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

/-- The self-map `v₀ = 2` of the unit, with source written as `Σ⁰ 𝟙`. -/
def gv0 :
    (𝟙_ Chrom)⟦vSelfMapDegree 2 0 1⟧ ⟶
      𝟙_ Chrom :=
  (shiftFunctorZero' Chrom
      (vSelfMapDegree 2 0 1)
      (by simp [vSelfMapDegree])).hom.app _ ≫
    ((((2 : ℕ) : ℤ) ^ (1 : ℕ)) •
      𝟙 (𝟙_ Chrom))

/-- The first stage `M₁ = S/2`, the cone of `v₀`. -/
def gX1 : Chrom := coneObj gv0

/-- The self-map `v₁⁴ : Σ^{|v₁⁴|} M₁ → M₁` of the first stage. -/
def gv1 :
    gX1⟦vSelfMapDegree 2 1 4⟧ ⟶
      gX1 :=
  perAt gX1 (vSelfMapDegree 2 1 4)
    (by
      rw [show vSelfMapDegree 2 1 4 = 8 by
        norm_num [vSelfMapDegree]]
      exact eight_even)
    (heightIdx 1)

/-- The second stage `M₂ = M(1,4)`, the cone of `v₁⁴`. -/
def gX2 : Chrom := coneObj gv1

/-- The self-map `v₂³² : Σ^{|v₂³²|} M₂ → M₂` of the second stage. -/
def gv2 :
    gX2⟦vSelfMapDegree 2 2 32⟧ ⟶
      gX2 :=
  perAt gX2 (vSelfMapDegree 2 2 32)
    (by
      rw [show vSelfMapDegree 2 2 32 = 192 by
        norm_num [vSelfMapDegree]]
      exact oneNinetyTwo_even)
    (heightIdx 2)

/-- The third stage `M₃ = M(1,4,32)`, the cone of `v₂³²`. -/
def gX3 : Chrom := coneObj gv2

/-- The four stages `𝟙`, `S/2`, `M(1,4)`, `M(1,4,32)` as one family. -/
def gObj : Fin 4 → Chrom
  | ⟨0, _⟩ => 𝟙_ Chrom
  | ⟨1, _⟩ => gX1
  | ⟨2, _⟩ => gX2
  | ⟨3, _⟩ => gX3

/-- The model's generalized Moore spectrum `M(1,4,32) = S/(2, v₁⁴, v₂³²)`, of type `3` at
`p = 2`. In the tower `𝟙 → S/2 → M(1,4) → M(1,4,32)` the successive stages are the cones of `2`,
of the `v₁`-self-map `v₁⁴` and of the `v₂`-self-map `v₂³²`, all for the Morava family `morava`.
The tower does not end in zero (`generalizedMoore_last_not_isZero`).
Catalogue: ht-def-generalized-moore-spectrum. -/
def genMoore_prepWitness :
    GeneralizedMooreSpectrum morava 2
      ![(1 : ℕ+), 4, 32] where
  obj := gObj
  base := Iso.refl _
  v l := match l with
    | ⟨0, _⟩ => gv0
    | ⟨1, _⟩ => gv1
    | ⟨2, _⟩ => gv2
  incl l := match l with
    | ⟨0, _⟩ => coneMor₂ gv0
    | ⟨1, _⟩ => coneMor₂ gv1
    | ⟨2, _⟩ => coneMor₂ gv2
  bdry l := match l with
    | ⟨0, _⟩ => coneMor₃ gv0
    | ⟨1, _⟩ => coneMor₃ gv1
    | ⟨2, _⟩ => coneMor₃ gv2
  distinguished l := match l with
    | ⟨0, _⟩ => cone_isExact gv0
    | ⟨1, _⟩ => cone_isExact gv1
    | ⟨2, _⟩ => cone_isExact gv2
  v_zero _ := by
    change (shiftFunctorZero' Chrom _ _).inv.app _ ≫
      gv0 = _
    simp only [gv0,
      Iso.inv_hom_id_app_assoc]
    rfl
  isVSelfMap l hl := match l, hl with
    | ⟨0, _⟩, hl => absurd rfl hl
    | ⟨1, _⟩, _ =>
      isVSelfMap_perAt _ _ _
        1 le_rfl (by norm_num)
    | ⟨2, _⟩, _ =>
      isVSelfMap_perAt _ _ _
        2 (by norm_num) le_rfl

/-- A graded object containing a nonzero element is not a zero object. -/
theorem not_isZero_of_ne_zero {A : Chrom} (s : ZMod 2) (y : A s) (hy : y ≠ 0) : ¬ IsZero A :=
  fun hA => hy (eq_zero_of_isZero hA s y)

/-- An element `y ∈ Z_t` gives a class in `cone(φ)_t = coker φ_t ⊕ ker φ_{t+1}`, with second
component zero. -/
def coneClass {M N : Chrom} (a : M ⟶ N)
    (s : ZMod 2) (z : N s) : coneObj a s :=
  ((Submodule.mkQ (LinearMap.range (a s).hom) z, 0) :
    (N s ⧸ LinearMap.range (a s).hom) ×
      LinearMap.ker ((a⟦(1 : ℤ)⟧') s).hom)

/-- If `s` fixes `y`, it also fixes the class of `y` in the cone. -/
theorem smul_coneClass {M N : Chrom} (a : M ⟶ N) (s : ZMod 2) (z : N s)
    (c : R) (hz : c • z = z) :
    c • coneClass a s z = coneClass a s z := by
  refine Prod.ext ?_ (smul_zero c)
  change c • Submodule.mkQ _ z = Submodule.mkQ _ z
  rw [← map_smul, hz]

/-- Suppose `s r = 0` and `φ` is an `r`-multiple in degree `t`. Then a nonzero element fixed by
`s` has nonzero class in the cone of `φ`. -/
theorem coneClass_ne_zero {M N : Chrom} (a : M ⟶ N) (s : ZMod 2)
    (c d : R) (hdc : d * c = 0) (ha : ∃ w : M s ⟶ N s, a s = c • w)
    (z : N s) (hz : d • z = z) (hz0 : z ≠ 0) :
    coneClass a s z ≠ 0 := by
  intro vanishes
  obtain ⟨w, hw⟩ := ha
  have inRange : Submodule.mkQ (LinearMap.range (a s).hom) z = 0 := by
    have first := congrArg (fun u : (N s ⧸ LinearMap.range (a s).hom) ×
      LinearMap.ker ((a⟦(1 : ℤ)⟧') s).hom => u.1) vanishes
    exact first
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at inRange
  obtain ⟨m, hm⟩ := inRange
  apply hz0
  rw [← hz, ← hm, hw]
  change d • (c • w.hom m) = 0
  rw [smul_smul, hdc, zero_smul]

/-- The idempotent `e₂ ∈ R = 𝟙₀`, generating the height-`3` part of the unit. -/
def unitTop : (𝟙_ Chrom) 0 :=
  (GradedObject.Monoidal.tensorUnit₀
    (I := ZMod 2) (C := VectR)).inv.hom (e 2)

/-- The idempotent `e₂` fixes `unitTop`. -/
theorem e_two_smul_unitTop :
    e 2 • unitTop = unitTop := by
  have idem : e 2 * e 2 = e 2 := by
    rw [e_mul_e, if_pos rfl]
  unfold unitTop
  rw [← map_smul, smul_eq_mul, idem]

/-- The element `unitTop` is nonzero. -/
theorem unitTop_ne_zero : unitTop ≠ 0 := by
  intro vanishes
  have recover :
      (GradedObject.Monoidal.tensorUnit₀ (I := ZMod 2) (C := VectR)).hom.hom unitTop = e 2 :=
    congrArg (fun a => a.hom (e 2))
      (GradedObject.Monoidal.tensorUnit₀
        (I := ZMod 2) (C := VectR)).inv_hom_id
  have image :=
    congrArg (GradedObject.Monoidal.tensorUnit₀ (I := ZMod 2) (C := VectR)).hom.hom vanishes
  rw [map_zero] at image
  have coord := congrFun (recover.symm.trans image) 2
  simp [e] at coord
  exact absurd coord (by decide)

/-- The idempotents of heights `3` and `1` multiply to zero. -/
theorem e_two_mul_e_heightIdx_one :
    e 2 * e (heightIdx 1) = 0 := by
  have distinct : ¬ ((2 : Fin 3) = heightIdx 1) := by decide
  rw [e_mul_e, if_neg distinct]

/-- The idempotents of heights `3` and `2` multiply to zero. -/
theorem e_two_mul_e_heightIdx_two :
    e 2 * e (heightIdx 2) = 0 := by
  have distinct : ¬ ((2 : Fin 3) = heightIdx 2) := by decide
  rw [e_mul_e, if_neg distinct]

/-- `S/2` is not zero: as `2 = 0`, the height-`3` class of the unit persists in the cone. -/
theorem moore2_not_isZero :
    ¬ IsZero moore2.obj :=
  not_isZero_of_ne_zero 0
    (coneClass _ 0 unitTop) <|
    coneClass_ne_zero _ 0 0 (e 2)
      (mul_zero _) (two_isMul 0) _
      e_two_smul_unitTop unitTop_ne_zero

/-- The image of `unitTop` in `M(1,4)`, a class at height `3`. -/
def m14Top :
    m14_prepWitness.obj 0 :=
  coneClass v14 0
    (coneClass _ 0 unitTop)

/-- The idempotent `e₂` fixes `m14Top`. -/
theorem e_two_smul_m14Top :
    e 2 • m14Top = m14Top :=
  smul_coneClass v14 0 _ _ <|
    smul_coneClass _ 0 _ (e 2)
      e_two_smul_unitTop

/-- The class `m14Top` is nonzero. -/
theorem m14Top_ne_zero :
    m14Top ≠ 0 :=
  coneClass_ne_zero v14 0 _ (e 2)
    e_two_mul_e_heightIdx_one
    (perAt_isMul _ _ _ _ 0) _
    (smul_coneClass _ 0 _ (e 2)
      e_two_smul_unitTop) <|
    coneClass_ne_zero _ 0 0 (e 2)
      (mul_zero _) (two_isMul 0) _
      e_two_smul_unitTop unitTop_ne_zero

/-- `M(1,4)` is not zero: `v₁⁴` vanishes at height `3`, so the height-`3` class persists. -/
theorem m14_obj_not_isZero :
    ¬ IsZero m14_prepWitness.obj :=
  not_isZero_of_ne_zero (A := m14_prepWitness.obj) 0 m14Top m14Top_ne_zero

/-- `M(1,4,32)` is not zero: `v₂³²` vanishes at height `3`, so `m14Top` persists in its cone. -/
theorem m1432_obj_not_isZero : ¬ IsZero m1432_prepWitness.obj := by
  have persists : coneClass v2 0 m14Top ≠ 0 :=
    coneClass_ne_zero v2 0 _ (e 2) e_two_mul_e_heightIdx_two (perAt_isMul _ _ _ _ 0) _
      e_two_smul_m14Top m14Top_ne_zero
  exact not_isZero_of_ne_zero (A := coneObj v2) 0 (coneClass v2 0 m14Top) persists

/-- In characteristic `2` the map `v₀ = 2` is a multiple of `0` in each degree. -/
theorem gv0_isMul (s : ZMod 2) :
    ∃ w, gv0 s = (0 : R) • w := by
  obtain ⟨w, hw⟩ := two_isMul s
  exact ⟨_ ≫ w, by rw [show gv0 s = _ ≫ _ from rfl, hw, Linear.comp_smul]⟩

/-- The image of `unitTop` in `gX1 = S/2`. -/
def gTop1 :
    gX1 0 :=
  coneClass gv0 0 unitTop

/-- The idempotent `e₂` fixes `gTop1`. -/
theorem e_two_smul_gTop1 : e 2 • gTop1 = gTop1 :=
  smul_coneClass _ 0 _ _ e_two_smul_unitTop

/-- The class `gTop1` is nonzero. -/
theorem gTop1_ne_zero :
    gTop1 ≠ 0 :=
  coneClass_ne_zero _ 0 0 (e 2)
    (mul_zero _) (gv0_isMul 0) _
    e_two_smul_unitTop unitTop_ne_zero

/-- The image of `gTop1` in `gX2 = M(1,4)`. -/
def gTop2 :
    gX2 0 :=
  coneClass gv1 0 gTop1

/-- The idempotent `e₂` fixes `gTop2`. -/
theorem e_two_smul_gTop2 : e 2 • gTop2 = gTop2 :=
  smul_coneClass gv1 0 _ _ e_two_smul_gTop1

/-- The class `gTop2` is nonzero. -/
theorem gTop2_ne_zero :
    gTop2 ≠ 0 :=
  coneClass_ne_zero gv1 0 _ (e 2)
    e_two_mul_e_heightIdx_one
    (perAt_isMul _ _ _ _ 0) _
    e_two_smul_gTop1 gTop1_ne_zero

/-- The third stage `gX3 = M(1,4,32)` is nonzero, as `gTop2` persists in it. -/
theorem gX3_not_isZero : ¬ IsZero gX3 := by
  have persists : coneClass gv2 0 gTop2 ≠ 0 :=
    coneClass_ne_zero gv2 0 _ (e 2) e_two_mul_e_heightIdx_two (perAt_isMul _ _ _ _ 0) _
      e_two_smul_gTop2 gTop2_ne_zero
  exact not_isZero_of_ne_zero (A := coneObj gv2) 0 (coneClass gv2 0 gTop2) persists

/-- The tower `genMoore_prepWitness` ends in a nonzero object, namely `M(1,4,32)`. -/
theorem generalizedMoore_last_not_isZero : ¬ IsZero
    (genMoore_prepWitness.obj
      (Fin.last 3)) := by
  change ¬ IsZero gX3
  exact gX3_not_isZero

end

end CategoryTheory.GMoore

namespace CategoryTheory.Pretriangulated
namespace Sanity

section Hastened

variable {E : Type u} [Category.{v} E] [HasZeroObject E] [HasShift E ℤ]
  [Preadditive E] [∀ r : ℤ, (shiftFunctor E r).Additive]
  [Pretriangulated E] [MonoidalCategory E]
  {q : ℕ} [Fact q.Prime] {K : E}

/-- Agreement: the hastened sequence modifies the classical Adams spectral sequence of `Cf`, and
for `σ(f) = e = 0` the modification is trivial. In that case each stage `W_s` of the hastened
Adams tower is isomorphic to `S_s ∧ Cf`, the stage of the classical Adams tower of `Cf` coming
from the Adams resolution `S_•` of `𝕊`.
Catalogue: ht-def-the-hastened-adams-spectral-sequence. -/
theorem hastenedAdamsTower_iso_adams_of_e_eq_zero
    {X Y Z : E} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ X⟦(1 : ℤ)⟧}
    {T : AdamsResolution q K (𝟙_ E)} (V : HastenedAdamsTower a b c T)
    (hV : V.e = 0) (l : ℕ) :
    Nonempty (V.Y l ≅ T.Y l ⊗ Z) := by
  have cast_e : ((V.e : ℕ) : ℤ) = 0 := by simp [hV]
  have cast_sub : ((l - V.e : ℕ) : ℤ) = l := by simp [hV]
  exact ⟨V.lower l (by omega) ≪≫ eqToIso (by rw [cast_sub, cast_e]) ≪≫
    whiskerLeftIso (T.Y l) V.base⟩

end Hastened

end Sanity
end CategoryTheory.Pretriangulated
