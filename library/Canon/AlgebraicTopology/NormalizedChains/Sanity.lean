import Canon.AlgebraicTopology.NormalizedChains
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Single

universe v u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace AlgebraicTopology.NormalizedChains.Sanity

open HomologicalComplex₂

/-- The normalized Moore complex of a constant simplicial object vanishes in degrees `n + 1`
(every face is the identity, so the kernel of `d₁` is zero). Pure Mathlib. -/
theorem isZero_normalizedMooreComplex_const_X_succ {D : Type u} [Category.{v} D] [Abelian D]
    (K : D) (n : ℕ) :
    IsZero (((normalizedMooreComplex D).obj ((SimplicialObject.const D).obj K)).X (n + 1)) := by
  let X := (SimplicialObject.const D).obj K
  have hle : NormalizedMooreComplex.objX X (n + 1) ≤
      kernelSubobject (X.δ (0 : Fin (n + 1)).succ) := by
    rw [NormalizedMooreComplex.objX_add_one]
    exact Finset.inf_le (Finset.mem_univ _)
  have hZ : IsZero (NormalizedMooreComplex.objX X (n + 1) : D) := by
    refine IsZero.of_mono_eq_zero (NormalizedMooreComplex.objX X (n + 1)).arrow ?_
    calc (NormalizedMooreComplex.objX X (n + 1)).arrow
        = Subobject.ofLE _ _ hle ≫ (kernelSubobject (X.δ (0 : Fin (n + 1)).succ)).arrow ≫
            X.δ (0 : Fin (n + 1)).succ := by
          rw [Subobject.ofLE_arrow_assoc]
          exact (Category.comp_id _).symm
      _ = 0 := by rw [kernelSubobject_arrow_comp, comp_zero]
  exact hZ

/-- `N₀(X) ≅ X₀`: the normalized Moore complex in degree `0` is the whole of `X₀`. Pure Mathlib. -/
noncomputable def normalizedMooreComplexXZeroIso {D : Type u} [Category.{v} D] [Abelian D]
    (X : SimplicialObject D) :
    ((normalizedMooreComplex D).obj X).X 0 ≅ X.obj (Opposite.op (SimplexCategory.mk 0)) :=
  @asIso _ _ _ _ (NormalizedMooreComplex.objX X 0).arrow
    ((Subobject.isIso_arrow_iff_eq_top _).2 (NormalizedMooreComplex.objX_zero X))

/-- The bifunctor `(curriedTensor C).map₂HomologicalComplex c c c` on a pair of morphisms is
`HomologicalComplex.tensorHom`. Pure Mathlib. -/
theorem map₂_comp_eq_tensorHom {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [HasZeroObject C] [(curriedTensor C).Additive]
    [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive] {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    {c : ComplexShape ι} [c.TensorSigns]
    [∀ K₁ K₂ : HomologicalComplex C c, HomologicalComplex.HasTensor K₁ K₂]
    {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    (((curriedTensor C).map₂HomologicalComplex c c c).map f).app K₂ ≫
        (((curriedTensor C).map₂HomologicalComplex c c c).obj L₁).map g =
      HomologicalComplex.tensorHom f g := by
  change HomologicalComplex.mapBifunctorMap f (𝟙 K₂) _ _ ≫
    HomologicalComplex.mapBifunctorMap (𝟙 L₁) g _ _ = HomologicalComplex.mapBifunctorMap f g _ _
  ext j : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  simp

section General

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  [TotalComplexShape (ComplexShape.down ℕ) c c] [DecidableEq ι]
  [∀ K : HomologicalComplex₂ C (ComplexShape.down ℕ) c, K.HasTotal c]

/-- `|const K|` is reached from the `(0, q)` cells alone: two maps out of `|const K|_n` agreeing
on every cell `(0, q)` are equal. Catches the unnormalized realisation (the total complex of the
alternating face map complex, whose columns `p + 1` of `const K` are `K`, not `0`).
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem normalizedChains_const_hom_ext (K : HomologicalComplex C c) {n : ι}
    {Y : C} {g h : ((normalizedChains C c).obj ((SimplicialObject.const _).obj K)).X n ⟶ Y}
    (hgh : ∀ (q : ι) (hq : ComplexShape.π (.down ℕ) c c (0, q) = n),
      ιTotal ((normalizedMooreComplex _).obj ((SimplicialObject.const _).obj K)) c 0 q n hq ≫ g =
        ιTotal ((normalizedMooreComplex _).obj ((SimplicialObject.const _).obj K)) c 0 q n hq ≫
          h) :
    g = h := by
  refine total.hom_ext _ fun p q hpq => ?_
  cases p with
  | zero => exact hgh q hpq
  | succ p =>
    exact ((HomologicalComplex.eval C c q).map_isZero
      (isZero_normalizedMooreComplex_const_X_succ K p)).eq_of_src _ _

end General

/-- `ℚ` concentrated in degree `0`, a `ℤ`-graded chain complex of `ℚ`-vector spaces. -/
noncomputable abbrev rationalPoint : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) :=
  (HomologicalComplex.single _ _ 0).obj (ModuleCat.of ℚ ℚ)

/-- Test (characterisation `|const K| ≅ K` at `K = ℚ[0]`, degree `0`): `|const ℚ[0]|₀ ≠ 0`, since
the cell `(0, 0)` is `ℚ` and the total complex retracts onto it. Catches a zero / junk realisation
and any realisation that drops the column-`0` cells (a shift by one simplicial degree).
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem not_isZero_normalizedChains_const_rationalPoint_X_zero :
    ¬ IsZero (((normalizedChains (ModuleCat.{0} ℚ) (.down ℤ)).obj
      ((SimplicialObject.const _).obj rationalPoint)).X 0) := by
  intro hZ
  let X := (SimplicialObject.const _).obj rationalPoint
  let N := (normalizedMooreComplex _).obj X
  have hid : 𝟙 ((N.X 0).X 0) = 0 := by
    have h := HomologicalComplex₂.ι_totalDesc N (c₁₂ := .down ℤ) (i₁₂ := 0) (fun p q hpq =>
      match p with
      | 0 => (N.X 0).XIsoOfEq (show q = 0 by change ((0 : ℕ) : ℤ) + q = 0 at hpq; omega) |>.hom
      | _ + 1 => 0) 0 0 rfl
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom] at h
    rw [← h, hZ.eq_of_tgt (HomologicalComplex₂.ιTotal N (.down ℤ) 0 0 0 rfl) 0]
    exact zero_comp
  have e : (HomologicalComplex.eval _ (ComplexShape.down ℤ) 0).obj
      (X.obj (Opposite.op (SimplexCategory.mk 0))) ≅ ModuleCat.of ℚ ℚ :=
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of ℚ ℚ)
  have h0 : IsZero (ModuleCat.of ℚ ℚ) :=
    IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 hid)
      (((HomologicalComplex.eval _ _ 0).mapIso (normalizedMooreComplexXZeroIso X)).trans e).symm
  rw [ModuleCat.isZero_of_iff_subsingleton] at h0
  exact absurd (h0.elim 0 1) zero_ne_one

/-- Test (characterisation `|const K| ≅ K` at `K = ℚ[0]`, degree `1`): `|const ℚ[0]|₁ = 0`.
Catches the unnormalized realisation, where the degenerate cell `(1, 0)` contributes a copy of `ℚ`
in total degree `1`. Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem isZero_normalizedChains_const_rationalPoint_X_one :
    IsZero (((normalizedChains (ModuleCat.{0} ℚ) (.down ℤ)).obj
      ((SimplicialObject.const _).obj rationalPoint)).X 1) := by
  rw [IsZero.iff_id_eq_zero]
  refine normalizedChains_const_hom_ext _ fun q hq => ?_
  have hq' : q = 1 := by change ((0 : ℕ) : ℤ) + q = 1 at hq; omega
  subst hq'
  refine IsZero.eq_of_src ?_ _ _
  exact IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℚ ℚ) 1
      (by decide))
    ((HomologicalComplex.eval _ _ 1).mapIso
      (normalizedMooreComplexXZeroIso ((SimplicialObject.const _).obj rationalPoint)))

/-- `|const ℚ[0]|₁ = 0` with the test complex `ℚ[0]` written out in the statement. Catches
the unnormalized realisation, where the degenerate cell `(1, 0)` is a copy of `ℚ` in total
degree `1`. Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem isZero_normalizedChains_const_single_X_one :
    IsZero (((normalizedChains (ModuleCat.{0} ℚ) (.down ℤ)).obj
      ((SimplicialObject.const _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) 0).obj
          (ModuleCat.of ℚ ℚ)))).X 1) :=
  isZero_normalizedChains_const_rationalPoint_X_one

/-- `|const ℚ[0]|₀ ≠ 0` with the test complex `ℚ[0]` written out in the statement. Catches
the reading `|X| = ⊕_{n>0} Nₙ(X)[n]` of the source's sum (the simplicial degree `0` summand
dropped, so `|const K| = 0`), as well as a zero realisation.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem not_isZero_normalizedChains_const_single_X_zero :
    ¬ IsZero (((normalizedChains (ModuleCat.{0} ℚ) (.down ℤ)).obj
      ((SimplicialObject.const _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) 0).obj
          (ModuleCat.of ℚ ℚ)))).X 0) :=
  not_isZero_normalizedChains_const_rationalPoint_X_zero

/-- The vertical sign is `ε₂ (p, q) = (-1)^p`: at `(1, 0)` it is `-1`. Catches the opposite Koszul
convention (`ε₁ (p, q) = (-1)^q`, `ε₂ = 1`) and a sign-free total complex.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem ε₂_one_zero :
    ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (1, 0) = -1 := by
  change (-1 : ℤˣ) ^ 1 = -1; simp

/-- The horizontal (simplicial) sign is `ε₁ = 1`: at `(0, 1)` it is `1`, not `(-1)^1`. Catches the
opposite Koszul convention. Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem ε₁_zero_one :
    ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (0, 1) = 1 := rfl

/-- The total degree is `π (p, q) = p + q`: `π (2, -5) = -3`. Catches a total degree other than
`p + q` (a cohomological reading `q - p` of the simplicial index).
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem π_two_neg_five :
    ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (2, -5) = -3 := by
  change ((2 : ℕ) : ℤ) + -5 = -3; norm_num

/-- Test for `shuffleDegeneracy`: the path of the `(1, 1)`-shuffle `{0}` (first step in the
`x`-direction) sends the vertices `0, 1, 2` to `0, 1, 1`. Catches counting the steps `t ≤ k`
instead of `t < k` (values `1, 1, 1`). Catalogue:
qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem shuffleDegeneracy_singleton_zero :
    shuffleDegeneracy ({0} : Finset (Fin 2)) (m := 1) (by decide) =
      SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩ := by
  ext k; fin_cases k <;> rfl

/-- The degenerate case of `shuffleDegeneracy`, for every `n`: the path of the `(n, 0)`-shuffle
`T = univ` (every step in the first direction) is the identity of `⦋n⦌`, since
`#{t < n | t < k} = k` for `k ≤ n`. Catches counting the steps `t ≤ k` instead of `t < k` at every
`n ≥ 1` (vertex `0` would go to `1`). Catalogue:
qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem shuffleDegeneracy_univ (n : ℕ) :
    shuffleDegeneracy (Finset.univ : Finset (Fin n)) (m := n) (by simp) = 𝟙 ⦋n⦌ := by
  ext k : 3
  have hk : (Finset.univ.filter fun t : Fin n => t.castSucc < k).card = k := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.card_filter_val_lt]
    exact min_eq_right (Nat.le_of_lt_succ k.2)
  exact Fin.ext hk

section Shuffle

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  {ι : Type*} [AddMonoid ι] [DecidableEq ι] {c : ComplexShape ι} [c.TensorSigns]
  [∀ K₁ K₂ : HomologicalComplex C c, HomologicalComplex.HasTensor K₁ K₂]

omit [HasZeroObject C] in
/-- In bidegree `(0, 0)` the shuffle map is the identity of `X₀ ⊗ Y₀ = (X ⊗ Y)₀`: there is one
`(0, 0)`-shuffle, with sign `1` and identity degeneracies. Catches a shuffle map with a sign or a
degeneracy in the empty shuffle. Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object.
-/
theorem shuffleMap_app_zero_zero (X Y : SimplicialObject (HomologicalComplex C c)) :
    (shuffleMap C c 0 0).app (X, Y) = 𝟙 _ := by
  have h : ∀ (T : Finset (Fin 0)) (hT : T.card ≤ 0), shuffleDegeneracy T hT = 𝟙 _ :=
    fun _ _ => SimplexCategory.hom_zero_zero _
  have hu : (Finset.univ : Finset {S : Finset (Fin (0 + 0)) // S.card = 0}) = {⟨∅, rfl⟩} := by
    decide
  simp only [shuffleMap, Functor.comp_obj, Functor.prod_obj, evaluation_obj_obj,
    Functor.uncurry_obj_obj, h, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  rw [hu, Finset.sum_singleton]
  simp

/-- Test for `shuffleMap`: in bidegree `(1, 1)` the shuffle map is
`x ⊗ y ↦ s₁ x ⊗ s₀ y - s₀ x ⊗ s₁ y` (two shuffles, of opposite signs). Catches a shuffle map
without signs, one with the two degeneracies exchanged, and one counting steps `t ≤ k`.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem shuffleMap_app_one_one (X Y : SimplicialObject (HomologicalComplex C c)) :
    (shuffleMap C c 1 1).app (X, Y) =
      HomologicalComplex.tensorHom (X.map (SimplexCategory.σ 1).op)
          (Y.map (SimplexCategory.σ 0).op) -
        HomologicalComplex.tensorHom (X.map (SimplexCategory.σ 0).op)
          (Y.map (SimplexCategory.σ 1).op) := by
  have hu : (Finset.univ : Finset {S : Finset (Fin (1 + 1)) // S.card = 1}) =
      {⟨{0}, rfl⟩, ⟨{1}, rfl⟩} := by decide
  have h0 : shuffleDegeneracy ({0} : Finset (Fin 2)) (m := 1) (by decide) =
      SimplexCategory.σ 1 := by
    ext k; fin_cases k <;> rfl
  have h0c : shuffleDegeneracy ({0}ᶜ : Finset (Fin 2)) (m := 1) (by decide) =
      SimplexCategory.σ 0 := by
    ext k; fin_cases k <;> rfl
  have h1 : shuffleDegeneracy ({1} : Finset (Fin 2)) (m := 1) (by decide) =
      SimplexCategory.σ 0 := by
    ext k; fin_cases k <;> rfl
  have h1c : shuffleDegeneracy ({1}ᶜ : Finset (Fin 2)) (m := 1) (by decide) =
      SimplexCategory.σ 1 := by
    ext k; fin_cases k <;> rfl
  have s0 : ((∑ s ∈ ({0} : Finset (Fin 2)),
      (({0} : Finset (Fin 2))ᶜ.filter (· < s)).card : ℕ) : ℤ).negOnePow = 1 := by decide
  have s1 : ((∑ s ∈ ({1} : Finset (Fin 2)),
      (({1} : Finset (Fin 2))ᶜ.filter (· < s)).card : ℕ) : ℤ).negOnePow = -1 := by decide
  simp only [shuffleMap, hu]
  rw [Finset.sum_pair (by decide)]
  simp only [h0, h0c, h1, h1c]
  simp only [s0, s1, Units.smul_def, Units.val_one, Units.val_neg, one_smul, neg_smul,
    ← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (map₂_comp_eq_tensorHom _ _) (map₂_comp_eq_tensorHom _ _)

end Shuffle

/-- For `c = down ℕ` the shuffle map is written in Mathlib's monoidal structure on
`ChainComplex (ModuleCat ℚ) ℕ`: in bidegree `(1, 1)` it is `s₁ ⊗ₘ s₀ - s₀ ⊗ₘ s₁`.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem shuffleMap_chainComplex_one_one
    (X Y : SimplicialObject (ChainComplex (ModuleCat.{0} ℚ) ℕ)) :
    (shuffleMap (ModuleCat.{0} ℚ) (.down ℕ) 1 1).app (X, Y) =
      (X.map (SimplexCategory.σ 1).op ⊗ₘ Y.map (SimplexCategory.σ 0).op) -
        (X.map (SimplexCategory.σ 0).op ⊗ₘ Y.map (SimplexCategory.σ 1).op) :=
  shuffleMap_app_one_one X Y

/-- Costello's setting (`ℤ`-graded complexes of `ℚ`-vector spaces, signs
`ComplexShape.tensorSignsDownInt`): on the constant simplicial objects at `ℚ[0]` the `(0, 0)`
cell of the shuffle map is the identity of `ℚ[0] ⊗ ℚ[0]`.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem shuffleMap_const_rationalPoint_zero_zero :
    (shuffleMap (ModuleCat.{0} ℚ) (.down ℤ) 0 0).app
        ((SimplicialObject.const _).obj rationalPoint,
          (SimplicialObject.const _).obj rationalPoint) =
      𝟙 (HomologicalComplex.tensorObj rationalPoint rationalPoint) :=
  shuffleMap_app_zero_zero _ _

end AlgebraicTopology.NormalizedChains.Sanity

namespace AlgebraicTopology.NormalizedChains.Sanity

/-- The sign bookkeeping of the assembled shuffle map, for `x ∈ N_p X_a`, `y ∈ N_q Y_b`: with the
extra sign `(-1)^{a q}` on the component of `x ⊗ y`, the four terms `∂x ⊗ y`, `dx ⊗ y`,
`x ⊗ ∂y`, `x ⊗ dy` carry the same coefficient in `D ∘ Φ` and in `Φ ∘ D`, for the total shape
`(down ℕ, down ℤ, down ℤ)` of the normalized chains, the Koszul tensor signs of `ℤ`-graded
complexes and the Eilenberg–Zilber sign `(-1)^p` of `∂ ∇ = ∇ ∂`. Pins the sign conventions
under which the shuffle components assemble: catches a total shape with `ε₂ = 1` or with the
opposite Koszul convention, and a sign-free tensor product.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
theorem koszulSign_assembly_signs (p q : ℕ) (a b : ℤ) :
    (a * q).negOnePow * ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (p + q, a + b) =
        ComplexShape.ε₁ (.down ℤ) (.down ℤ) (.down ℤ)
            (ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, a), (q : ℤ) + b) *
          ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (p, a) * (a * q).negOnePow ∧
      (a * q).negOnePow * ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (p + q, a + b) =
        ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (p, a) * ((a - 1) * q).negOnePow ∧
      (a * q).negOnePow * ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (p + q, a + b) *
          (p : ℤ).negOnePow =
        ComplexShape.ε₂ (.down ℤ) (.down ℤ) (.down ℤ)
            (ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, a), (q : ℤ) + b) *
          ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (q, b) * (a * (q - 1)).negOnePow ∧
      (a * q).negOnePow * ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (p + q, a + b) *
          ComplexShape.ε₂ (.down ℤ) (.down ℤ) (.down ℤ) (a, b) =
        ComplexShape.ε₂ (.down ℤ) (.down ℤ) (.down ℤ)
            (ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, a), (q : ℤ) + b) *
          ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (q, b) * (a * q).negOnePow := by
  have hN1 : ∀ (n : ℕ) (z : ℤ), ComplexShape.ε₁ (.down ℕ) (.down ℤ) (.down ℤ) (n, z) = 1 :=
    fun _ _ => rfl
  have hN2 : ∀ (n : ℕ) (z : ℤ),
      ComplexShape.ε₂ (.down ℕ) (.down ℤ) (.down ℤ) (n, z) = (n : ℤ).negOnePow := by
    intro n z
    change (-1 : ℤˣ) ^ n = _
    rw [Int.negOnePow_def, zpow_natCast]
  have hT1 : ∀ x y : ℤ, ComplexShape.ε₁ (.down ℤ) (.down ℤ) (.down ℤ) (x, y) = 1 :=
    fun _ _ => rfl
  have hT2 : ∀ x y : ℤ,
      ComplexShape.ε₂ (.down ℤ) (.down ℤ) (.down ℤ) (x, y) = x.negOnePow :=
    fun _ _ => rfl
  have hπ : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, a) = (p : ℤ) + a := rfl
  simp only [hN1, hN2, hT1, hT2, hπ, mul_one, one_mul, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  push_cast
  refine ⟨trivial, ⟨q, by ring⟩, ⟨0, by ring⟩, ⟨0, by ring⟩⟩

end AlgebraicTopology.NormalizedChains.Sanity
