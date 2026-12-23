import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Schubert
import Canon.Lemmas.ComplementaryLemmas.GaloisOrbit.InducedTorus
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory PeriodSheaf AlgebraicGroup

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `B⁺_{Div^d}(S) → B_{Div^d}(S)` along `(ξ)`, as a morphism of `O`-algebras. -/
local notation "ι⁺" O:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {ξ})) (BDiv ξ))

namespace BeilinsonDrinfeldSchubertSanity

/-- The roots `±α` of `SL₂` in `X*(T) = ℤ`: `α = 2`. -/
def rootSL2 : Fin 2 ↪ ℤ := ⟨![2, -2], fun i j h => by
  fin_cases i <;> fin_cases j <;>
    simp_all only [Int.reduceNeg, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, reduceCtorEq]⟩

/-- The coroots `±α∨` of `SL₂` in `X_*(T) = Hom(ℤ, ℤ)`: `α∨ = 1`. -/
def corootSL2 : Fin 2 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => ![1, -1] i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

@[simp] theorem rootSL2_apply (i : Fin 2) : rootSL2 i = ![2, -2] i := rfl

@[simp] theorem corootSL2_apply (i : Fin 2) : corootSL2 i = ![1, -1] i • LinearMap.id := rfl

/-- The root datum of `SL₂`: `X* = ℤ`, roots `±2`, coroots `±1`. -/
def rootDatumSL2 : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := rootSL2
  coroot := corootSL2
  root_coroot_two i := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg, corootSL2_apply, neg_smul, one_smul, LinearMap.neg_apply,
        Module.Dual.eval_apply, LinearMap.id_coe, id_eq, neg_neg]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg, corootSL2_apply, neg_smul, one_smul, LinearMap.neg_apply,
        Module.Dual.eval_apply, LinearMap.id_coe, id_eq, neg_neg, Int.zsmul_eq_mul, mul_neg,
        Int.reduceMul, Int.reduceSub, sub_neg_eq_add, Int.reduceAdd, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, corootSL2_apply, rootSL2_apply,
        Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, neg_smul, smul_neg, one_smul,
        Module.Dual.eval_apply, LinearMap.neg_apply, LinearMap.id_coe, id_eq, zsmul_eq_mul,
        Int.cast_ofNat, neg_neg,
        LinearMap.sub_apply, LinearMap.add_apply, sub_neg_eq_add, Module.End.mul_apply,
        Module.End.ofNat_apply, Int.nsmul_eq_mul, Nat.cast_ofNat, mul_one, Int.reduceSub,
        Int.reduceAdd, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The base `Δ = {α}` of `SL₂`. -/
def baseSL2 : rootDatumSL2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp only [rootDatumSL2, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Int.reduceNeg, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h 1
    simp only [rootDatumSL2, Fin.isValue, corootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Int.reduceNeg, Matrix.cons_val_zero, one_smul, LinearMap.id_coe, id_eq, LinearMap.zero_apply,
      one_ne_zero] at this
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, Fin.zero_eta,
          and_self]⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, rootDatumSL2,
          rootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, and_self]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, Fin.zero_eta,
          and_self]⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, rootDatumSL2,
          corootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
          one_smul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul, neg_neg,
          and_self]⟩)

/-- The root datum of `PGL₂`: `X_*(T) = ℤ` with coroots `±2`, roots `±1 ∈ Hom(ℤ, ℤ)`. -/
abbrev pgl2Datum : RootPairing (Fin 2) ℤ (Module.Dual ℤ ℤ) ℤ := rootDatumSL2.flip

/-- The base `{α}` of `PGL₂`. -/
abbrev pgl2Base : pgl2Datum.Base := baseSL2.flip

theorem pgl2Base_isPos_zero : pgl2Base.IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support
    (show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) from Finset.mem_singleton_self 0)

theorem pgl2Base_isPos_iff : ∀ i : Fin 2, pgl2Base.IsPos i ↔ i = 0
  | 0 => ⟨fun _ => rfl, fun _ => pgl2Base_isPos_zero⟩
  | 1 => ⟨fun h1 => ((RootPairing.Base.IsPos.neg_iff_not pgl2Base 0).mp h1
      pgl2Base_isPos_zero).elim, fun h => absurd h (by decide)⟩

theorem closure_nonneg_even (x : ℤ)
    (hx : x ∈ AddSubmonoid.closure (pgl2Datum.coroot '' {i | pgl2Base.IsPos i})) :
    0 ≤ x ∧ Even x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Set.mem_ofPred_eq, pgl2Base_isPos_iff] at hi
    subst hi
    exact ⟨show (0 : ℤ) ≤ 2 by norm_num, show Even (2 : ℤ) from even_two⟩
  | zero => exact ⟨le_rfl, Even.zero⟩
  | add y z _ _ hy hz => exact ⟨add_nonneg hy.1 hz.1, hy.2.add hz.2⟩

/-- The positive coroot `α^∨ = 2` dominates `0`. -/
theorem zero_le_coroot : pgl2Base.CoweightDominanceLE 0 2 := by
  unfold RootPairing.Base.CoweightDominanceLE BruhatLE
  rw [sub_zero]
  exact AddSubmonoid.subset_closure ⟨0, (pgl2Base_isPos_iff 0).mpr rfl, rfl⟩

/-- `ω^∨ = 1 = α^∨/2` is not `≥ 0`: the coefficients are integers, not rationals. -/
theorem not_zero_le_one : ¬ pgl2Base.CoweightDominanceLE 0 1 := fun h => by
  unfold RootPairing.Base.CoweightDominanceLE BruhatLE at h
  have := (closure_nonneg_even _ h).2
  rw [sub_zero] at this
  exact Int.not_even_one this

/-- `-α^∨` is not `≥ 0`: only positive coroots are added. -/
theorem not_zero_le_neg_coroot : ¬ pgl2Base.CoweightDominanceLE 0 (-2) := fun h => by
  unfold RootPairing.Base.CoweightDominanceLE BruhatLE at h
  have := (closure_nonneg_even _ h).1
  rw [sub_zero] at this
  exact absurd this (by decide)

/-- `d_µ = ⟨2ρ, µ⟩ = µ` on the coweights of `PGL₂`; in particular `d_{α^∨} = ⟨α, α^∨⟩ = 2`. -/
theorem twoRhoPairing_pgl2 (μ : ℤ) : pgl2Base.twoRhoPairing μ = μ := by
  classical
  rw [RootPairing.Base.twoRhoPairing]
  refine (finsum_eq_single _ 0 ?_).trans ?_
  · intro i hi
    simp only [pgl2Base_isPos_iff, Fin.isValue, hi, RootPairing.flip_toLinearMap,
      RootPairing.flip_root, LinearMap.flip_apply, finsum_eq_if, ↓reduceIte]
  · simp only [Fin.isValue, pgl2Base_isPos_iff, RootPairing.flip_toLinearMap, rootDatumSL2,
      RootPairing.flip_root, corootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
      Matrix.cons_val_zero, one_smul, LinearMap.flip_apply, Module.Dual.eval_apply,
      LinearMap.id_coe, id_eq, finsum_eq_if, ↓reduceIte]

section Lattice

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A lattice `L ⊆ B⁺` has relative position `ℓ(B⁺/L) ≥ 0` (Fargues–Scholze, proof of VI.3.2). -/
theorem relativePosition_of_le {L : Submodule R B} (h : L ≤ 1) :
    L.relativePosition = (Module.length R (↥(1 ⊔ L) ⧸ L.comap (1 ⊔ L).subtype)).toNat := by
  have htop : (1 : Submodule R B).comap (1 ⊔ L).subtype = ⊤ :=
    Submodule.comap_subtype_eq_top.mpr (sup_le le_rfl h)
  rw [Submodule.relativePosition, htop,
    Module.length_eq_zero (R := R) (M := ↥(1 ⊔ L) ⧸ (⊤ : Submodule R ↥(1 ⊔ L)))]
  simp only [ENat.toNat_zero, CharP.cast_eq_zero, sub_zero]

/-- The standard lattice has relative position `0` to itself. -/
theorem relativePosition_one : (1 : Submodule R B).relativePosition = 0 := by
  rw [relativePosition_of_le le_rfl]
  have htop : (1 : Submodule R B).comap ((1 : Submodule R B) ⊔ 1).subtype = ⊤ :=
    Submodule.comap_subtype_eq_top.mpr (sup_le le_rfl le_rfl)
  rw [htop, Module.length_eq_zero (R := R)
    (M := ↥((1 : Submodule R B) ⊔ 1) ⧸ (⊤ : Submodule R ↥((1 : Submodule R B) ⊔ 1)))]
  simp only [ENat.toNat_zero, CharP.cast_eq_zero]

end Lattice

/-- `2ℤ ⊆ ℚ` has relative position `1` to `ℤ` (`B⁺ = ℤ`, `ξ = 2`, `L = ξB⁺`). -/
theorem relativePosition_span_two : (Submodule.span ℤ {(2 : ℚ)}).relativePosition = 1 := by
  have hle : Submodule.span ℤ {(2 : ℚ)} ≤ 1 := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_one]
    exact ⟨2, by norm_num⟩
  have hcov : Submodule.span ℤ {(2 : ℚ)} ⋖ 1 ⊔ Submodule.span ℤ {(2 : ℚ)} := by
    have hinj : Function.Injective (Algebra.linearMap ℤ ℚ) := fun a b h => by simpa using h
    have hmax : Ideal.span {((2 : ℕ) : ℤ)} ⋖ ⊤ :=
      covBy_top_iff.mpr (Ideal.isMaximal_def.mp (Int.ideal_span_isMaximal_of_prime 2))
    have key := Submodule.map_covBy_of_injective hinj hmax
    rw [Submodule.map_top, ← Submodule.one_eq_range, Ideal.span, Submodule.map_span,
      Set.image_singleton] at key
    rw [sup_eq_left.mpr hle]
    simpa using key
  rw [relativePosition_of_le hle,
    Module.length_eq_one_iff.mpr ((covBy_iff_quot_is_simple le_sup_right).mp hcov)]
  simp only [ENat.toNat_one, Nat.cast_one]

section Hecke

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A] {Λ : Type*} [AddCommGroup Λ] (ι : Λ → (𝔾ₘ[O] ⟶ G)) (Φ dom : Set Λ) (ξ : A)

omit [AddCommGroup Λ] in
/-- Every representative of `[µ]` lies in the stratum `L⁺G µ(ξ)⁻¹ L⁺G` of `µ`. -/
theorem mem_heckeCell_of_mk_eq_schubertSection (μ : Λ) (g : G.obj (CommAlgCat.of O (BDiv ξ)))
    (hg : (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannianDiv G ξ) = schubertSection G ι μ ξ) :
    g ∈ heckeCell G ι μ ξ := by
  have hg' : (QuotientGroup.mk (cocharacterAt G ι μ ξ)⁻¹ : BeilinsonDrinfeldGrassmannianDiv G ξ) =
      QuotientGroup.mk g := hg.symm
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg')
  exact ⟨1, h, by simp only [map_one, one_mul, hh, inv_inv, inv_mul_cancel_left]⟩

omit [AddCommGroup Λ] in
/-- The stratum of `µ` is right `L⁺G`-stable: `[g] ∈ Gr` lies over it iff `g` does. -/
theorem mk_mem_grassmannianPreimage_heckeCell (μ : Λ) (g : G.obj (CommAlgCat.of O (BDiv ξ))) :
    (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannianDiv G ξ) ∈
      grassmannianPreimage G (heckeCell G ι μ ξ) ↔ g ∈ heckeCell G ι μ ξ := by
  refine ⟨fun h => h g rfl, fun ⟨h₁, h₂, hg⟩ g' hg' => ?_⟩
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg')
  refine ⟨h₁, h₂ * h⁻¹, ?_⟩
  rw [map_mul, map_inv, hh, ← mul_assoc, ← hg]
  simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]

variable {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, Algebra O (Ax x)]
  {ξx : ∀ x, Ax x} (f : ∀ x, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x}))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- `Hck_{≤µ₁} ⊆ Hck_{≤µ₂}` when `µ₁ ≤ µ₂`. -/
theorem closedSchubertVarietyDiv_mono {μ₁ μ₂ : Λ} (h : BruhatLE Φ μ₁ μ₂) :
    closedSchubertVarietyDiv G ι Φ dom μ₁ ξ f hf ⊆
      closedSchubertVarietyDiv G ι Φ dom μ₂ ξ f hf := by
  intro g hg x
  obtain ⟨μ', ⟨hdom, hle⟩, hmem⟩ := Set.mem_iUnion₂.mp (hg x)
  refine Set.mem_iUnion₂.mpr ⟨μ', ⟨hdom, ?_⟩, hmem⟩
  unfold BruhatLE at h hle ⊢
  simpa only [sub_add_sub_cancel] using add_mem h hle

/-- Over an `S` with no geometric points the closed Schubert variety is everything. -/
theorem closedSchubertVarietyDiv_of_isEmpty [IsEmpty X] (μ : Λ) :
    closedSchubertVarietyDiv G ι Φ dom μ ξ f hf = Set.univ :=
  Set.eq_univ_of_forall fun _ x => isEmptyElim x

/-- Over a nonempty `S`, the open cell of `µ` misses `Hck_{≤µ'}` for every dominant `µ' < µ`. -/
theorem disjoint_openSchubertCellDiv [Nonempty X] {μ μ' : Λ} (hμ' : μ' ∈ dom)
    (hle : BruhatLE Φ μ' μ) (hne : μ' ≠ μ) :
    Disjoint (openSchubertCellDiv G ι Φ dom μ ξ f hf)
      (closedSchubertVarietyDiv G ι Φ dom μ' ξ f hf) :=
  Set.disjoint_left.mpr fun _ hg hg' => (hg (Classical.arbitrary X)).2
    (Set.mem_iUnion₂.mpr ⟨μ', ⟨hμ', hle, hne⟩, hg' _⟩)

/-- With no coroots (`G` a torus) nothing is `< µ`: the open cell is the closed variety. -/
theorem openSchubertCellDiv_of_no_coroots (μ : Λ) :
    openSchubertCellDiv G ι ∅ dom μ ξ f hf = closedSchubertVarietyDiv G ι ∅ dom μ ξ f hf := by
  ext g
  refine forall_congr' fun x => ⟨fun hg => hg.1, fun hg => ⟨hg, fun hg' => ?_⟩⟩
  obtain ⟨μ', ⟨_, hle, hne⟩, _⟩ := Set.mem_iUnion₂.mp hg'
  unfold BruhatLE at hle
  rw [AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero] at hle
  exact hne hle.symm

/-- The open cell is stable under restricting the points along any `e : X' → X`: a `g` in the
stratum of `µ` at every point of `X` is so at every point of `X'` (a subfunctor). -/
theorem openSchubertCellDiv_restrict {X' : Type*} (e : X' → X) (μ : Λ) :
    openSchubertCellDiv G ι Φ dom μ ξ f hf ⊆
      openSchubertCellDiv (Ax := fun x' => Ax (e x')) G ι Φ dom μ ξ
        (fun x' => f (e x')) (fun x' => hf (e x')) :=
  fun _ hg x' => hg (e x')

/-- At a single geometric point (`X = Unit`, `f₀ : B⁺(S) → B⁺(C)`, `f₀ (ξ) = ξ₀`) the open cell is
the `g` whose image at that point lies in `Hck_{≤µ} ∖ ⋃_{µ' < µ} Hck_{≤µ'}` at `ξ₀`. -/
theorem openSchubertCellDiv_unit {A₀ : Type u} [CommRing A₀] [Algebra O A₀] {ξ₀ : A₀}
    (f₀ : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ₀}))
    (hf₀ : f₀ (algebraMap A _ ξ) = algebraMap A₀ _ ξ₀) (μ : Λ) :
    openSchubertCellDiv (X := Unit) (Ax := fun _ => A₀) G ι Φ dom μ ξ (fun _ => f₀)
        (fun _ => hf₀) =
      (G.map (CommAlgCat.ofHom (bDivMap f₀ hf₀))).hom ⁻¹'
        (boundedHeckeCell G ι Φ dom μ ξ₀ \
          ⋃ μ' ∈ {μ' ∈ dom | BruhatLE Φ μ' μ ∧ μ' ≠ μ}, boundedHeckeCell G ι Φ dom μ' ξ₀) :=
  Set.ext fun _ => ⟨fun h => h (), fun h _ => h⟩

/-- `B⁺ → B → B_x` is `B⁺ → B⁺_x → B_x`. -/
theorem bDivMap_algebraMap {A' : Type u} [CommRing A'] [Algebra O A'] {ξ' : A'}
    (f₀ : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ'}))
    (hf₀ : f₀ (algebraMap A _ ξ) = algebraMap A' _ ξ') (y : BDivPlus (Ideal.span {ξ})) :
    bDivMap f₀ hf₀ (algebraMap _ (BDiv ξ) y) = algebraMap _ (BDiv ξ') (f₀ y) := by
  have : IsLocalization.Away (f₀ (algebraMap A _ ξ)) (BDiv ξ') := by
    rw [hf₀]; infer_instance
  rw [bDivMap, IsLocalization.Away.mapₐ_apply]
  exact IsLocalization.map_eq _ _

/-- `L⁺G(S) → LG(S) → LG(C_x)` is `L⁺G(S) → L⁺G(C_x) → LG(C_x)`. -/
theorem map_bDivMap {A' : Type u} [CommRing A'] [Algebra O A'] {ξ' : A'}
    (f₀ : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ'}))
    (hf₀ : f₀ (algebraMap A _ ξ) = algebraMap A' _ ξ')
    (z : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) :
    (G.map (CommAlgCat.ofHom (bDivMap f₀ hf₀))).hom ((G.map (ι⁺ O ξ)).hom z) =
      (G.map (ι⁺ O ξ')).hom ((G.map (CommAlgCat.ofHom f₀)).hom z) := by
  have hsq : ι⁺ O ξ ≫ CommAlgCat.ofHom (bDivMap f₀ hf₀) = CommAlgCat.ofHom f₀ ≫ ι⁺ O ξ' := by
    ext y
    exact bDivMap_algebraMap ξ f₀ hf₀ y
  rw [← GrpCat.comp_apply, ← G.map_comp, hsq, G.map_comp, GrpCat.comp_apply]

omit [AddCommGroup Λ] in
/-- `µ(ξ) ↦ µ(ξ_x)` under `LG(S) → LG(C_x)`: the cocharacter is natural. -/
theorem map_cocharacterAt {A' : Type u} [CommRing A'] [Algebra O A'] {ξ' : A'}
    (f₀ : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ'}))
    (hf₀ : f₀ (algebraMap A _ ξ) = algebraMap A' _ ξ') (μ : Λ) :
    (G.map (CommAlgCat.ofHom (bDivMap f₀ hf₀))).hom (cocharacterAt G ι μ ξ) =
      cocharacterAt G ι μ ξ' := by
  have hn {R S : CommAlgCat.{u} O} (φ : R ⟶ S) (w : (𝔾ₘ[O]).obj R) :
      (G.map φ).hom (((ι μ).app R).hom w) = ((ι μ).app S).hom (((𝔾ₘ[O]).map φ).hom w) := by
    rw [← GrpCat.comp_apply, ← (ι μ).naturality, GrpCat.comp_apply]
  exact (hn _ _).trans
    (congrArg _ (Units.ext ((bDivMap_algebraMap ξ f₀ hf₀ _).trans (congrArg _ hf₀))))

/-- `[µ] ∈ Gr_{G,Div¹,≤µ}` for dominant `µ`: at every point `x`, every representative of `[µ]`
maps into the stratum `L⁺G µ(ξ_x)⁻¹ L⁺G` of `µ`. -/
theorem schubertSection_mem_closedSchubertVarietyDiv {μ : Λ} (hμ : μ ∈ dom) :
    schubertSection G ι μ ξ ∈
      grassmannianPreimage G (closedSchubertVarietyDiv G ι Φ dom μ ξ f hf) := by
  intro g hg x
  have hg' : (QuotientGroup.mk (cocharacterAt G ι μ ξ)⁻¹ : BeilinsonDrinfeldGrassmannianDiv G ξ) =
      QuotientGroup.mk g := hg.symm
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg')
  have hgh : g = (cocharacterAt G ι μ ξ)⁻¹ * (G.map (ι⁺ O ξ)).hom h := by
    rw [hh, inv_inv, inv_mul_cancel_left]
  refine Set.mem_iUnion₂.mpr ⟨μ, ⟨hμ, ?_⟩, 1, (G.map (CommAlgCat.ofHom (f x))).hom h, ?_⟩
  · unfold BruhatLE
    rw [sub_self]
    exact zero_mem _
  · rw [hgh, map_mul, map_inv, map_cocharacterAt, map_bDivMap, map_one, one_mul]

end Hecke

section Degree

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A] {Λ : Type*} [AddCommGroup Λ] (ι : Λ → (𝔾ₘ[O] ⟶ G)) (Φ dom : Set Λ) (ξ : A)
  {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, Algebra O (Ax x)]

open Classical in
/-- When the `d` untilts are pairwise distinct at every point, `Hck_{≤µ•}` is the product
of the `Hck_{≤µ_{ψ(i)}}` over the untilts, for some matching `ψ`. -/
theorem schubertVarietyDivFin_of_distinct {J I : Type*} [Fintype J] [Fintype I] (μ : J → Λ)
    {ξx : ∀ x, I → Ax x} (f : ∀ x i, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x i}))
    (hf : ∀ x i, f x i (algebraMap A _ ξ) = algebraMap (Ax x) _ (∏ i', ξx x i'))
    (hu : ∀ x i, IsUnit (algebraMap (BDivPlus (Ideal.span {ξx x i})) (BDiv (ξx x i))
      (algebraMap (Ax x) _ (∏ i', ξx x i'))))
    (hd : ∀ x i i', Ideal.span {ξx x i} = Ideal.span {ξx x i'} → i = i') :
    schubertVarietyDivFin G ι Φ dom μ ξ f hf hu = {g | ∀ x, ∃ ψ : I ≃ J, ∀ i,
      (G.map (CommAlgCat.ofHom (bDivLift (f x i) (hf x i ▸ hu x i)))).hom g ∈
        boundedHeckeCell G ι Φ dom (μ (ψ i)) (ξx x i)} := by
  have hF : ∀ x (ψ : I ≃ J) i, Finset.univ.filter
      (fun j => Ideal.span {ξx x (ψ.symm j)} = Ideal.span {ξx x i}) = {ψ i} := by
    intro x ψ i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← hd x _ _ h, Equiv.apply_symm_apply],
      fun h => by rw [h, Equiv.symm_apply_apply]⟩
  ext g
  simp only [schubertVarietyDivFin, Set.mem_ofPred_eq, hF, Finset.sum_singleton]

/-- `d = 0`: over the empty divisor the bound is vacuous. -/
theorem schubertVarietyDivFin_empty (μ : Empty → Λ) {ξx : ∀ x, Empty → Ax x}
    (f : ∀ x i, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x i}))
    (hf : ∀ x i, f x i (algebraMap A _ ξ) = algebraMap (Ax x) _ (∏ i', ξx x i'))
    (hu : ∀ x i, IsUnit (algebraMap (BDivPlus (Ideal.span {ξx x i})) (BDiv (ξx x i))
      (algebraMap (Ax x) _ (∏ i', ξx x i')))) :
    schubertVarietyDivFin G ι Φ dom μ ξ f hf hu = Set.univ :=
  Set.eq_univ_of_forall fun _ _ => ⟨Equiv.refl Empty, fun i => i.elim⟩

end Degree

section GaloisOrbit

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A C : Type u} [CommRing A]
  [CommRing C] [Algebra k A] {θ : A →+* C} {ξ : A} (Γ : Type*) [Group Γ] {Λ : Type*}
  [MulAction Γ Λ]
  (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
  (μ : Λ) {X : Type u} {Ax Cx : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, CommRing (Cx x)]
  [∀ x, Algebra k (Ax x)] {θx : ∀ x, Ax x →+* Cx x} {ξx : ∀ x, Ax x}
  (f : ∀ x, BdRPlus θ →ₐ[k] BdRPlus (θx x))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- Every Galois conjugate `σ • µ` contributes its cell `Gr_{G,σµ}` to `Gr_{G,µ̄}`. -/
theorem schubertLocus_smul_subset (σ : Γ) :
    schubertLocus G (ι (σ • μ)) f hf ⊆ schubertLocusGaloisOrbit G Γ ι μ f hf :=
  fun _ hy x => ⟨σ • μ, MulAction.mem_orbit μ σ, fun _ => hy x⟩

/-- `Gr_{G,µ̄}` depends only on the orbit `µ̄`. -/
theorem schubertLocusGaloisOrbit_smul (σ : Γ) :
    schubertLocusGaloisOrbit G Γ ι (σ • μ) f hf = schubertLocusGaloisOrbit G Γ ι μ f hf := by
  rw [schubertLocusGaloisOrbit, schubertLocusGaloisOrbit, MulAction.orbit_smul]

/-- `E' = E` (trivial `Γ`, `G` split): `Gr_{G,µ̄} = Gr_{G,µ}`. -/
theorem schubertLocusGaloisOrbit_of_subsingleton [Subsingleton Γ] :
    schubertLocusGaloisOrbit G Γ ι μ f hf = schubertLocus G (ι μ) f hf := by
  refine Set.Subset.antisymm (fun y hy x => ?_) ?_
  · obtain ⟨μ', ⟨σ, hσ⟩, h⟩ := hy x
    obtain rfl : μ' = μ := by rw [← hσ, Subsingleton.elim σ 1]; exact one_smul Γ μ
    exact h PUnit.unit
  · have h := schubertLocus_smul_subset G Γ ι μ f hf 1
    rwa [one_smul] at h

end GaloisOrbit

end BeilinsonDrinfeldSchubertSanity

namespace ComplementaryLemmas.BeilinsonDrinfeldSchubertSanity

section GaloisOrbit

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A C : Type u} [CommRing A]
  [CommRing C] [Algebra k A] {θ : A →+* C} {ξ : A} (Γ : Type*) [Group Γ] {Λ : Type*}
  [MulAction Γ Λ]
  (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
  (μ : Λ) {X : Type u} {Ax Cx : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, CommRing (Cx x)]
  [∀ x, Algebra k (Ax x)] {θx : ∀ x, Ax x →+* Cx x} {ξx : ∀ x, Ax x}
  (f : ∀ x, BdRPlus θ →ₐ[k] BdRPlus (θx x))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- `Gr_{G,µ̄}` is the coproduct of the `Gr_{G,µ'}`: a point of `Gr_G` lies in it iff the base falls
into pieces, one for each conjugate `µ'`, over which the point lies in `Gr_{G,µ'}`. -/
theorem mem_schubertLocusGaloisOrbit_iff_exists_pieces (y : BdRAffineGrassmannian G θ ξ) :
    y ∈ schubertLocusGaloisOrbit G Γ ι μ f hf ↔
      ∃ c : X → Λ, (∀ x, c x ∈ MulAction.orbit Γ μ) ∧ ∀ μ', y ∈ schubertLocus G (ι μ')
        (fun x : {x // c x = μ'} => f x) (fun x => hf x) := by
  refine ⟨fun hy => ?_, fun ⟨c, hc, h⟩ x => ⟨c x, hc x, fun _ => h (c x) ⟨x, rfl⟩⟩⟩
  choose c hc h using hy
  exact ⟨c, hc, fun μ' x => by obtain ⟨x, rfl⟩ := x; exact h x PUnit.unit⟩

/-- `Gr_{G,µ̄}` is a sheaf for covers: if the points of the `U_i` cover those of `U`, a point of
`Gr_G(U)` lies in `Gr_{G,µ̄}` iff its restriction to each `U_i` does. -/
theorem mem_schubertLocusGaloisOrbit_iff_of_cover {I : Type*} {Y : I → Type u} (e : ∀ i, Y i → X)
    (he : ∀ x, ∃ i y, e i y = x) (z : BdRAffineGrassmannian G θ ξ) :
    z ∈ schubertLocusGaloisOrbit G Γ ι μ f hf ↔ ∀ i, z ∈ schubertLocusGaloisOrbit G Γ ι μ
      (fun y => f (e i y)) (fun y => hf (e i y)) := by
  refine ⟨fun hz i y => hz (e i y), fun hz x => ?_⟩
  obtain ⟨i, y, rfl⟩ := he x
  exact hz i y

end GaloisOrbit

section InducedTorus

open ComplementaryLemmas.GaloisOrbit

variable (k : Type) [Field k] (Γ : Type) [Group Γ]

/-- `G = Res_{E'/E} 𝔾_m` over `E'`, with one point of the base for each `σ ∈ Γ`: the point of `Gr_G`
that at `σ` has the relative position `σ` lies in `Gr_{G,µ̄}`, `µ̄` the coordinate cocharacters. -/
theorem diagonalLoop_mem_schubertLocusGaloisOrbit :
    (QuotientGroup.mk (diagonalLoop k Γ)⁻¹ :
      BdRAffineGrassmannian (torus k Γ) (baseMap k Γ) (equation k Γ)) ∈
      schubertLocusGaloisOrbit (torus k Γ) Γ (coordinate k Γ) 1 (restrict k Γ)
        (restrict_equation k Γ) :=
  fun σ => ⟨σ, ⟨σ, mul_one σ⟩, diagonalLoop_mem_schubertLocus k Γ σ⟩

omit [Group Γ] in
/-- For nontrivial `Γ` that point lies in no `Gr_{G,µ'}`: its relative position is not constant. -/
theorem diagonalLoop_notMem_iUnion_schubertLocus [Nontrivial Γ] :
    (QuotientGroup.mk (diagonalLoop k Γ)⁻¹ :
      BdRAffineGrassmannian (torus k Γ) (baseMap k Γ) (equation k Γ)) ∉
      ⋃ τ : Γ, schubertLocus (torus k Γ) (coordinate k Γ τ) (restrict k Γ)
        (restrict_equation k Γ) := fun h =>
  let ⟨τ, hτ⟩ := Set.mem_iUnion.1 h
  diagonalLoop_notMem_schubertLocus k Γ τ hτ

end InducedTorus

end ComplementaryLemmas.BeilinsonDrinfeldSchubertSanity
