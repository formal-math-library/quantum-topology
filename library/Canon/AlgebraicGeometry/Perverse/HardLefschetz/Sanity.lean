import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Global
import Canon.AlgebraicGeometry.Perverse.Decomposition
import Canon.AlgebraicGeometry.Perverse.HardLefschetz
import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.RepresentationTheory.Soergel.HodgeTheory.LinearAlgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory Limits MonoidalCategory Module
open scoped LinearAlgebra.Projectivization TensorProduct

namespace HardLefschetzSanity

/-- `ℚ`-vector spaces. -/
abbrev Q : Type 1 := ModuleCat.{0} ℚ

/-- The trivial shift `X⟦n⟧ = X`. -/
def trivialShiftCore (C : Type*) [Category C] : ShiftMkCore C ℤ where
  F _ := 𝟭 C
  zero := Iso.refl _
  add _ _ := Iso.refl _

/-- The trivial shift as a `HasShift`. -/
abbrev trivShift (C : Type*) [Category C] : HasShift C ℤ := hasShiftMk C ℤ (trivialShiftCore C)

instance : HasShift Q ℤ := trivShift Q

/-- Every functor commutes with trivial shifts. -/
abbrev trivCommShift {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    @Functor.CommShift C D _ _ F ℤ _ (trivShift C) (trivShift D) :=
  letI := trivShift C
  letI := trivShift D
  { commShiftIso _ := Iso.refl _
    commShiftIso_zero := by
      ext X
      simp [Functor.CommShift.isoZero_hom_app, ShiftMkCore.shiftFunctorZero_eq, trivialShiftCore]
      erw [F.map_id, Category.comp_id]
    commShiftIso_add _ _ := by
      ext X
      simp [Functor.CommShift.isoAdd, Functor.CommShift.isoAdd', ShiftMkCore.shiftFunctorAdd_eq,
        shiftFunctorAdd'_eq_shiftFunctorAdd, trivialShiftCore]
      all_goals
        (show 𝟙 _ = F.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; rw [CategoryTheory.Functor.map_id]; simp) }

/-- The sign setup with trivial signs `z = 1`, `ε = 1` (the sign rule of
`CommShift₂Setup.int` fails for the trivial shift: `K⟦1⟧ ⊗ X⟦1⟧` would need the sign `-1`). -/
def trivialSetup : CommShift₂Setup Q ℤ where
  z _ _ := 1
  commShift _ _ := ⟨by cat_disch⟩
  ε _ _ := 1

/-- The commutation `X⟦m⟧⟦n⟧ ≅ X⟦n⟧⟦m⟧` of the trivial shift is the identity. -/
theorem shiftComm_inv_triv (X : Q) (m n : ℤ) : (shiftComm X m n).inv = 𝟙 _ := by
  simp [shiftComm, shiftFunctorComm, ShiftMkCore.shiftFunctorAdd_eq, trivialShiftCore]
  rfl

instance (K : Q) : ((curriedTensor Q).obj K).CommShift ℤ := trivCommShift _

instance (X : Q) : ((curriedTensor Q).flip.obj X).CommShift ℤ := trivCommShift _

/-- `⊗` commutes with the trivial shift in both variables, with trivial signs. -/
instance : (curriedTensor Q).CommShift₂ trivialSetup where
  commShift_map _ := ⟨fun _ => by ext; rfl⟩
  commShift_flip_map _ := ⟨fun _ => by ext; rfl⟩
  comm _ _ _ _ := by
    rw [shiftComm_inv_triv]
    rfl

/-- The class `3 ∈ Hom(ℚ, ℚ⟦2⟧) = ℚ` of the trivial model (`T = 𝟙`). -/
noncomputable def zeta3 : ShiftedHom (𝟙_ Q) (𝟙_ Q) (2 : ℤ) :=
  ModuleCat.ofHom ((3 : ℚ) • LinearMap.id)

/-- In the trivial model, cup product with the class `3` sends `x` to `x ⊗ 3`. -/
theorem lefschetzOperator_zeta3 (K : Q) (x : K) :
    (Triangulated.lefschetzOperator trivialSetup zeta3 K).hom x = (x ⊗ₜ[ℚ] (3 : ℚ) : K ⊗[ℚ] ℚ) := by
  change ((ρ_ K).inv ≫ K ◁ zeta3).hom x = _
  simp only [zeta3, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  exact congrArg (x ⊗ₜ[ℚ] ·) (show ((3 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 = 3 by simp)

/-- The zero class gives the zero Lefschetz operator. -/
theorem lefschetzOperator_zero (K : Q) :
    Triangulated.lefschetzOperator trivialSetup (0 : ShiftedHom (𝟙_ Q) (𝟙_ Q) (2 : ℤ)) K = 0 := by
  change (ρ_ K).inv ≫ K ◁ (0 : 𝟙_ Q ⟶ 𝟙_ Q) ≫ 𝟙 _ = 0
  simp

/-- `ℓ` is natural in `K`: for `g : K ⟶ K'`, `g ≫ ℓ_{K'} = ℓ_K ≫ (g ▷ T)⟦2⟧'`. -/
theorem lefschetzOperator_naturality {C : Type*} [Category C] [MonoidalCategory C]
    [HasShift C ℤ] (h : CommShift₂Setup C ℤ) [(curriedTensor C).CommShift₂ h] {T : C}
    (ζ : ShiftedHom (𝟙_ C) T (2 : ℤ)) {K K' : C} (g : K ⟶ K') :
    g ≫ Triangulated.lefschetzOperator h ζ K' =
      Triangulated.lefschetzOperator h ζ K ≫ (shiftFunctor C (2 : ℤ)).map (g ▷ T) := by
  have hg := NatTrans.shift_app_comm ((curriedTensor C).map g) (2 : ℤ) T
  simp only [Triangulated.lefschetzOperator, ShiftedHom.map, curriedTensor_obj_map,
    curriedTensor_map_app] at hg ⊢
  rw [Category.assoc, Category.assoc, hg, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

/-- The basis vector `e i` of `ℚ³`. -/
noncomputable def e (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1

/-- `H^*(ℙ²; ℚ) = ℚ³`, with `e 0, e 1, e 2` spanning `H^0, H^2, H^4`. -/
noncomputable def Hp2 : ℤ → Submodule ℚ (Fin 3 → ℚ) := fun k =>
  if k = 0 then ℚ ∙ e 0 else if k = 2 then ℚ ∙ e 1 else if k = 4 then ℚ ∙ e 2 else ⊥

/-- Cup product with the hyperplane class, `1 ↦ η ↦ η² ↦ 0`. -/
def Lp2 : Module.End ℚ (Fin 3 → ℚ) where
  toFun v := ![0, v 0, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- Primitive cohomology `P^{n-r} = Ker(η^{r+1}) ⊆ H^{n-r}` is
`shiftedPrimitiveSubspace H L (-n) (n - r)` (agreement with the source's formula). -/
theorem shiftedPrimitiveSubspace_eq_ker_pow {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (L : Module.End R V) (H : ℤ → Submodule R V) (n r : ℕ) :
    Module.End.shiftedPrimitiveSubspace H L (-(n : ℤ)) ((n : ℤ) - r) =
      LinearMap.ker ((L ^ (r + 1)) ∘ₗ (H ((n : ℤ) - r)).subtype) := by
  have h1 : (n : ℤ) - r ≤ -(-(n : ℤ)) := by omega
  have h2 : (-(-(n : ℤ)) - ((n : ℤ) - r)).toNat = r := by omega
  rw [Module.End.shiftedPrimitiveSubspace, if_pos h1, h2]
  rfl

/-- For `ℙ²` (`n = 2`), `P^0 = H^0`: `η³ = 0`. -/
theorem shiftedPrimitiveSubspace_p2_zero :
    Module.End.shiftedPrimitiveSubspace Hp2 Lp2 (-((2 : ℕ) : ℤ)) ((2 : ℕ) - (2 : ℕ)) = ⊤ := by
  have h3 : ∀ v, (Lp2 ^ (2 + 1)) v = 0 := by
    intro v; ext i; fin_cases i <;> simp [pow_succ, Module.End.mul_apply, Lp2]
  rw [shiftedPrimitiveSubspace_eq_ker_pow]
  exact eq_top_iff.2 fun x _ => by simp [h3]

/-- For `ℙ²`, `P^2 = 0`: `η : H^2 → H^4` is injective. -/
theorem shiftedPrimitiveSubspace_p2_two :
    Module.End.shiftedPrimitiveSubspace Hp2 Lp2 (-((2 : ℕ) : ℤ)) ((2 : ℕ) - (0 : ℕ)) = ⊥ := by
  rw [shiftedPrimitiveSubspace_eq_ker_pow, eq_bot_iff]
  rintro ⟨x, hx⟩ h
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, zero_add,
    pow_one] at h
  have hx' : x ∈ ℚ ∙ e 1 := by simpa [Hp2] using hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have hc : c = 0 := by simpa [Lp2, e] using congrFun h 2
  subst hc
  simp

/-- Simpson's indexing (Lemma 2.6, `dim X = d`): for `0 ≤ i ≤ d`, `P^i = Ker(L^{d-i+1}) ⊆ H^i` is
`shiftedPrimitiveSubspace H L (-d) i`. -/
theorem shiftedPrimitiveSubspace_eq_ker_pow_simpson {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (L : Module.End R V) (H : ℤ → Submodule R V) (d i : ℕ) (hi : i ≤ d) :
    Module.End.shiftedPrimitiveSubspace H L (-(d : ℤ)) i =
      LinearMap.ker ((L ^ (d - i + 1)) ∘ₗ (H i).subtype) := by
  have h := shiftedPrimitiveSubspace_eq_ker_pow L H d (d - i)
  rw [show (d : ℤ) - ((d - i : ℕ) : ℤ) = i by omega] at h
  exact h

/-- Transport of primitive cohomology: a graded isomorphism `φ : V ≅ W` intertwining the Lefschetz
operators (e.g. `H^*(X, E_triv) ≅ H^*(X)`) carries `P^i` onto `P^i` (the linear-algebra content of
"trivial coefficients recover classical primitive cohomology"). -/
theorem shiftedPrimitiveSubspace_map_linearEquiv {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (HE : ℤ → Submodule R V) (H : ℤ → Submodule R W)
    (LE : Module.End R V) (L : Module.End R W) (φ : V ≃ₗ[R] W)
    (hφ : ∀ i, (HE i).map (φ : V →ₗ[R] W) = H i) (hL : ∀ v, φ (LE v) = L (φ v)) (d i : ℤ) :
    ((Module.End.shiftedPrimitiveSubspace HE LE (-d) i).map (HE i).subtype).map
        (φ : V →ₗ[R] W) =
      (Module.End.shiftedPrimitiveSubspace H L (-d) i).map (H i).subtype := by
  have hpow : ∀ (k : ℕ) (v : V), φ ((LE ^ k) v) = (L ^ k) (φ v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, hL, ih, pow_succ', Module.End.mul_apply]
  unfold Module.End.shiftedPrimitiveSubspace
  split_ifs with hi
  · ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨⟨v, hv⟩, hk, rfl⟩, rfl⟩
      have hw : φ v ∈ H i := hφ i ▸ Submodule.mem_map_of_mem hv
      exact ⟨⟨φ v, hw⟩, by rw [← hpow, hk, map_zero], rfl⟩
    · rintro ⟨⟨w, hw⟩, hk, rfl⟩
      rw [← hφ i] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      refine ⟨v, ⟨⟨v, hv⟩, ?_, rfl⟩, rfl⟩
      apply φ.injective
      rw [hpow, map_zero]
      exact hk
  · simp

/-- `N = J₂`, `e₁ ↦ e₀ ↦ 0`. -/
def N2 : Module.End ℚ (Fin 2 → ℚ) where
  toFun v := ![v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The monodromy filtration of `J₂`: `0 ⊆ ⟨e₀⟩ = M_{-1} = M_0 ⊆ M_1 = ℚ²`. -/
noncomputable def M2 : ℤ → Submodule ℚ (Fin 2 → ℚ) := fun j =>
  if j ≤ -2 then ⊥ else if j ≤ 0 then ℚ ∙ Pi.single 0 1 else ⊤

/-- `N M_j ⊆ M_{j-2}`. -/
theorem hN2 : ∀ j, M2 j ≤ (M2 (j - 2)).comap N2 := by
  intro j x hx
  show N2 x ∈ M2 (j - 2)
  have key : N2 x = x 1 • Pi.single 0 1 := by ext i; fin_cases i <;> simp [N2]
  by_cases hj : 0 < j
  · rw [key]
    unfold M2
    split_ifs
    · omega
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · trivial
  · have h1 : x 1 = 0 := by
      unfold M2 at hx
      split_ifs at hx
      · rw [(Submodule.mem_bot ℚ).1 hx]; rfl
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx; simp
      · omega
    rw [key, h1, zero_smul]
    exact Submodule.zero_mem _

/-- For `J₂`, `P_1 = Gr_1^M` (here `N^2 = 0` and `Gr_{-3} = 0`). -/
theorem highestPrimitivePart_J2_one : Module.End.highestPrimitivePart N2 hN2 1 = ⊤ := by
  have hb : M2 (-((1 : ℕ) : ℤ) - 2) = ⊥ := by norm_num [M2]
  have hs : Subsingleton (Module.End.GradedPiece M2 (-((1 : ℕ) : ℤ) - 2)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hz : ∀ v, v ∈ M2 (-((1 : ℕ) : ℤ) - 2) → v = 0 := by
      intro v hv; rw [hb] at hv; exact (Submodule.mem_bot ℚ).1 hv
    rw [show a = b from Subtype.ext ((hz _ a.2).trans (hz _ b.2).symm)]
  exact eq_top_iff.2 fun x _ => Subsingleton.elim _ _

/-- For `J₂`, `P_1 ≠ 0`: the primitive part in positive weight need not vanish. -/
theorem highestPrimitivePart_J2_one_ne_bot : Module.End.highestPrimitivePart N2 hN2 1 ≠ ⊥ := by
  rw [highestPrimitivePart_J2_one]
  intro h
  have h1 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ M2 ((1 : ℕ) : ℤ) := by simp [M2]
  have h0 := (Submodule.eq_bot_iff _).1 h (Submodule.Quotient.mk ⟨_, h1⟩) Submodule.mem_top
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply] at h0
  have h0' : (Pi.single 1 1 : Fin 2 → ℚ) ∈ ℚ ∙ (Pi.single 0 1 : Fin 2 → ℚ) := by
    simpa [M2] using h0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h0'
  simpa using congrFun hc 1

/-- `N = J₃`, `e₂ ↦ e₁ ↦ e₀ ↦ 0`. -/
def N3 : Module.End ℚ (Fin 3 → ℚ) where
  toFun v := ![v 1, v 2, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The monodromy filtration of `J₃` (weights `-2, 0, 2`): `M_j = 0` for `j ≤ -3`,
`⟨e₀⟩` for `-2 ≤ j ≤ -1`, `⟨e₀, e₁⟩` for `0 ≤ j ≤ 1`, `ℚ³` for `j ≥ 2`. -/
def M3 (j : ℤ) : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | (j < 2 → v 2 = 0) ∧ (j < 0 → v 1 = 0) ∧ (j < -2 → v 0 = 0)}
  add_mem' {a b} ha hb := ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2.1 h, hb.2.1 h],
    fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' c {a} ha := ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h],
    fun h => by simp [ha.2.2 h]⟩

/-- `N M_j ⊆ M_{j-2}`. -/
theorem hN3 : ∀ j, M3 j ≤ (M3 (j - 2)).comap N3 := by
  rintro j x ⟨h2, h1, -⟩
  refine ⟨fun _ => rfl, fun h => h2 (by omega), fun h => h1 (by omega)⟩

/-- For `J₃`, `P_0 = 0`: `N : Gr_0 → Gr_{-2}` is injective (`Gr_0 = N P_2`). -/
theorem highestPrimitivePart_J3_zero : Module.End.highestPrimitivePart N3 hN3 0 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Module.End.highestPrimitivePart, LinearMap.mem_ker] at hy
  have hy' := (Submodule.Quotient.mk_eq_zero ((M3 (-((0 : ℕ) : ℤ) - 2 - 1)).comap
    (M3 (-((0 : ℕ) : ℤ) - 2)).subtype)).1 hy
  have hx1 : x 1 = 0 := hy'.2.2 (by norm_num)
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun _ => hx.1 (by norm_num), fun _ => hx1, fun h => absurd h (by norm_num)⟩

/-- For `J₃`, `P_0` is strictly smaller than `Gr_0 ≠ 0` (the class of `e₁` is not primitive). -/
theorem highestPrimitivePart_J3_zero_ne_top : Module.End.highestPrimitivePart N3 hN3 0 ≠ ⊤ := by
  rw [highestPrimitivePart_J3_zero]
  intro h
  have he : (Pi.single 1 1 : Fin 3 → ℚ) ∈ M3 ((0 : ℕ) : ℤ) :=
    ⟨fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  have h0 := (Submodule.eq_bot_iff _).1 h.symm (Submodule.Quotient.mk ⟨_, he⟩) Submodule.mem_top
  rw [Submodule.Quotient.mk_eq_zero] at h0
  simpa using h0.2.1 (by norm_num)

/-- Degenerate: on the zero module every primitive part is `0`. -/
theorem highestPrimitivePart_eq_bot_of_subsingleton {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Subsingleton V] {M : ℤ → Submodule R V} (N : Module.End R V)
    (hN : ∀ i, M i ≤ (M (i - 2)).comap N) (i : ℕ) : Module.End.highestPrimitivePart N hN i = ⊥ :=
  Subsingleton.elim _ _

/-- A family of projective manifolds is surjective (its fibres are connected, hence nonempty). -/
theorem IsFamilyOfProjectiveManifolds.exists_preimage {k : Type u} [Field k]
    {X Y : AlgebraicGeometry.Scheme.{u}} {f : X ⟶ Y} {sY : Y ⟶ AlgebraicGeometry.Spec (.of k)}
    (h : AlgebraicGeometry.IsFamilyOfProjectiveManifolds f sY) (y : Y) : ∃ x : X, f x = y := by
  have hc := h.geometricallyConnected.geometrically_connectedSpace (Y.fromSpecResidueField y)
    (pullback.fst f (Y.fromSpecResidueField y)) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  obtain ⟨p⟩ := hc.toNonempty
  refine ⟨pullback.fst f _ p, ?_⟩
  rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, pullback.condition,
    AlgebraicGeometry.Scheme.Hom.comp_apply, AlgebraicGeometry.Scheme.fromSpecResidueField_apply]

/-- The empty scheme over a nonempty base is not a family of projective manifolds. -/
theorem not_isFamilyOfProjectiveManifolds_empty {k : Type u} [Field k]
    {Y : AlgebraicGeometry.Scheme.{u}} [Nonempty Y] (f : (∅ : AlgebraicGeometry.Scheme.{u}) ⟶ Y)
    (sY : Y ⟶ AlgebraicGeometry.Spec (.of k)) :
    ¬ AlgebraicGeometry.IsFamilyOfProjectiveManifolds f sY := fun h => by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := IsFamilyOfProjectiveManifolds.exists_preimage h y
  exact isEmptyElim x

section PointFamily

open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projectivity field of `IsFamilyOfProjectiveManifolds` is Canon's `IsProjectiveHom`:
`Y × ℙ^N` is `ℙ^N_Y = Y ×_ℤ ℙ^N` (`prodIsoPullback`), with `ℤ` lifted to the universe. -/
theorem exists_closedImmersion_iff_isProjectiveHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (∃ (N : ℕ)
      (ι : X ⟶ Y ⨯ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ))),
      IsClosedImmersion ι ∧ ι ≫ prod.fst = f) ↔ IsProjectiveHom f := by
  constructor
  · rintro ⟨N, ι, hι, hf⟩
    exact ⟨N, ι ≫ (prodIsoPullback _ _).hom, inferInstance, by simpa using hf⟩
  · rintro ⟨N, i, hi, hf⟩
    exact ⟨N, i ≫ (prodIsoPullback _ _).inv, inferInstance, by simpa using hf⟩

/-- `IsFamilyOfProjectiveManifolds` is smooth over a smooth base, proper, geometrically connected
and projective in the sense of `IsProjectiveHom`. -/
theorem isFamilyOfProjectiveManifolds_iff {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (sY : Y ⟶ Spec (.of k)) :
    IsFamilyOfProjectiveManifolds f sY ↔ Smooth sY ∧ Smooth f ∧ IsProper f ∧
      GeometricallyConnected f ∧ IsProjectiveHom f := by
  rw [← exists_closedImmersion_iff_isProjectiveHom]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- `ℤ[x₀]` graded by degree, `ℙ⁰_ℤ = Proj ℤ[x₀]` (`ℤ` as `ULift ℤ`). -/
abbrev A0 : ℕ → Submodule (ULift.{0} ℤ) (MvPolynomial (Fin 1) (ULift.{0} ℤ)) :=
  MvPolynomial.homogeneousSubmodule (Fin 1) (ULift.{0} ℤ)

/-- The coordinate `x₀ ∈ ℤ[x₀]`. -/
noncomputable abbrev x0 : MvPolynomial (Fin 1) (ULift.{0} ℤ) := MvPolynomial.X 0

/-- `x₀ ↦ 1`, `ℤ[x₀][1/x₀]₀ → ℚ`, the point `[1] ∈ ℙ⁰`. -/
noncomputable def awayEval : HomogeneousLocalization.Away A0 x0 →+* ℚ :=
  (IsLocalization.Away.lift x0
    (g := MvPolynomial.eval₂Hom ((Int.castRingHom ℚ).comp ULift.ringEquiv.toRingHom)
      fun _ => 1) (by simp)).comp
    (algebraMap _ (Localization.Away x0))

/-- The `ℚ`-point `[1]` of `ℙ⁰_ℤ`. -/
noncomputable def pointP0 : Spec (.of ℚ) ⟶ Proj A0 :=
  Spec.map (CommRingCat.ofHom awayEval) ≫
    Proj.awayι A0 x0 (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) 0) zero_lt_one

/-- The identity of `Spec ℚ` is geometrically connected. -/
theorem geometricallyConnected_id_specQ : GeometricallyConnected (𝟙 (Spec (.of ℚ))) := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : IsIso snd := h.flip.isIso_fst_of_isIso
  exact (asIso snd).hom.homeomorph.symm.connectedSpace_iff.1 inferInstance

/-- The one-point family `Spec ℚ → Spec ℚ` (fibre `ℙ⁰_ℚ`), embedded in `Spec ℚ × ℙ⁰` by the point
`[1]`: families of projective manifolds of relative dimension `0` exist. -/
theorem isFamilyOfProjectiveManifolds_point :
    IsFamilyOfProjectiveManifolds (k := ℚ) (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ))) where
  smooth_base := inferInstance
  smooth := inferInstance
  isProper := inferInstance
  geometricallyConnected := geometricallyConnected_id_specQ
  exists_closedImmersion := ⟨0, prod.lift (𝟙 _) pointP0,
    isClosedImmersion_of_comp_eq_id prod.fst _ (prod.lift_fst _ _), prod.lift_fst _ _⟩

end PointFamily

open Projectivization

/-- Incidence does not depend on representatives: `[v] ∈ [φ]` iff `φ v = 0`. -/
theorem mk_mem_hyperplane_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : V)
    (hv : v ≠ 0) (φ : Dual K V) (hφ : φ ≠ 0) :
    mk K v hv ∈ hyperplane (mk K φ hφ) ↔ φ v = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K φ hφ
  change (mk K φ hφ).rep (mk K v hv).rep = 0 ↔ _
  rw [← ha, ← hb]
  simp [Units.smul_def]

/-- `v₀ = (1, 0)`. -/
noncomputable def v0 : Fin 2 → ℚ := Pi.single 0 1

theorem v0_ne : v0 ≠ 0 := fun h => by simpa [v0] using congrFun h 0

/-- The coordinate forms `x₀`, `x₁`. -/
def x (i : Fin 2) : Dual ℚ (Fin 2 → ℚ) := LinearMap.proj i

theorem x_ne (i : Fin 2) : x i ≠ 0 := fun h => by
  simpa [x] using LinearMap.congr_fun h (Pi.single i 1)

/-- `[1 : 0]` lies on the hyperplane `x₁ = 0` of `ℙ¹`. -/
theorem mem_hyperplane_x1 : mk ℚ v0 v0_ne ∈ hyperplane (mk ℚ (x 1) (x_ne 1)) := by
  rw [mk_mem_hyperplane_iff]; simp [x, v0]

/-- `[1 : 0]` does not lie on the hyperplane `x₀ = 0` of `ℙ¹`. -/
theorem not_mem_hyperplane_x0 : mk ℚ v0 v0_ne ∉ hyperplane (mk ℚ (x 0) (x_ne 0)) := by
  rw [mk_mem_hyperplane_iff]; simp [x, v0]

/-- `([1 : 0], {x₁ = 0})` lies on the universal hyperplane section. -/
theorem mem_universalHyperplaneSection :
    ((), mk ℚ (x 1) (x_ne 1)) ∈ universalHyperplaneSection (fun _ : Unit => mk ℚ v0 v0_ne) :=
  mem_hyperplane_x1

/-- `([1 : 0], {x₀ = 0})` does not lie on the universal hyperplane section. -/
theorem not_mem_universalHyperplaneSection :
    ((), mk ℚ (x 0) (x_ne 0)) ∉ universalHyperplaneSection (fun _ : Unit => mk ℚ v0 v0_ne) :=
  not_mem_hyperplane_x0

/-- The fibre of `v' : H → P^∨ × Y` over `(a, y)` is `X_y ∩ H_a`. -/
theorem universalHyperplaneFamily_fibre {K V X Y : Type*} [Field K] [AddCommGroup V]
    [Module K V] (f : X → Y) (ι : X → ℙ K V) (a : ℙ K (Dual K V)) (y : Y) :
    (fun p => p.1.2) '' (universalHyperplaneFamily f ι ⁻¹' {(a, y)}) =
      {x | f x = y ∧ ι x ∈ hyperplane a} := by
  ext x
  constructor
  · rintro ⟨⟨⟨a', x'⟩, hp⟩, h, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, universalHyperplaneFamily,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨⟨(a, x), hx⟩, rfl, rfl⟩

/-- The fibre of the universal family of `[1 : 0] ∈ ℙ¹` over `{x₀ = 0}` is empty. -/
theorem universalHyperplaneFamily_x0 :
    universalHyperplaneFamily (fun _ : Unit => ()) (fun _ : Unit => mk ℚ v0 v0_ne) ⁻¹'
      {(mk ℚ (x 0) (x_ne 0), ())} = ∅ := by
  ext ⟨⟨a, u⟩, hp⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, universalHyperplaneFamily, Prod.mk.injEq,
    and_true, Set.mem_empty_iff_false, iff_false]
  rintro rfl
  exact not_mem_hyperplane_x0 hp

section Transverse

open MvPolynomial

/-- A polynomial vanishing on the line `k v` has `Σ ∂f/∂Tᵢ(v) vᵢ = 0` (`k` infinite);
for the ideal of a cone through `v`, the line `k v` lies in its cone tangent space at `v`. -/
theorem sum_pderiv_mul_eq_zero {k σ : Type*} [Field k] [Infinite k] [Fintype σ]
    (f : MvPolynomial σ k) (v : σ → k) (hf : ∀ c : k, eval (c • v) f = 0) :
    ∑ i, eval v (pderiv i f) * v i = 0 := by
  classical
  let φ : MvPolynomial σ k →ₐ[k] Polynomial k :=
    aeval fun i => Polynomial.C (v i) * Polynomial.X
  have hev : ∀ (c : k) (g : MvPolynomial σ k), (φ g).eval c = eval (c • v) g := by
    intro c g
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp, eval_X, φ, aeval_X, Polynomial.eval_C,
        Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  have h0 : φ f = 0 := Polynomial.funext fun c => by rw [hev, hf, Polynomial.eval_zero]
  have hd : ∀ g : MvPolynomial σ k,
      Polynomial.derivative (φ g) = ∑ i, φ (pderiv i g) * Polynomial.C (v i) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
    | mul_X p j hp =>
      simp only [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul,
        map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X, Pi.single_eq_of_ne' hi,
          map_zero, mul_zero, zero_mul]) (by simp)]
        rw [pderiv_X, Pi.single_eq_same, map_one, mul_one]
        simp only [φ, aeval_X, Polynomial.derivative_C_mul_X]
      · exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := congrArg (Polynomial.eval 1) (hd f)
  rw [h0, map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at h1
  simpa [hev, Polynomial.eval_mul] using h1.symm

/-- The line of a point `H` of `X^∨` lies in the affine tangent space `T̂_H X^∨`: the coordinates
`(H(e₀), …, H(e_N))` lie in the cone tangent space of `dualVarietyIdeal 𝔞` there (Euler). -/
theorem mem_coneTangentSpace_dualVarietyIdeal {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    {𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)} {H : ℙ k (Dual k (Fin (N + 1) → k))}
    (hH : H ∈ dualVariety 𝔞) :
    (Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep ∈
      coneTangentSpace (dualVarietyIdeal 𝔞)
        ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep) := by
  simp only [coneTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  refine sum_pderiv_mul_eq_zero f _ fun c => ?_
  rw [← coe_aeval_eq_eval]
  exact hf _ ⟨H, hH, c, rfl⟩

/-- If `X^∨` is not a hypersurface (its cone has dimension `< N`), a pencil transverse to `X^∨`
misses `X^∨`: `D ∩ X^∨ = ∅`. -/
theorem IsTransverse.rep_not_mem_forms {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    {𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)} {D : Pencil k (Fin (N + 1) → k)}
    (h : D.IsTransverse 𝔞)
    (hdim : ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ dualVarietyIdeal 𝔞) < N) :
    ∀ H ∈ dualVariety 𝔞, H.rep ∉ D.forms := by
  intro H hH hD
  obtain ⟨hs, hsup⟩ := h H hH hD
  set e := (Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun
  set T := coneTangentSpace (dualVarietyIdeal 𝔞) (e H.rep)
  set W := D.forms.map (e : Dual k (Fin (N + 1) → k) →ₗ[k] (Fin (N + 1) → k))
  have hW : finrank k W = 2 := by rw [LinearEquiv.finrank_map_eq]; exact D.finrank_forms
  have hT : finrank k T < N := by rw [← hs] at hdim; exact_mod_cast hdim
  have hv : e H.rep ≠ 0 := (LinearEquiv.map_ne_zero_iff e).2 H.rep_nonzero
  have hinf : 1 ≤ finrank k ↥(W ⊓ T) := by
    refine (finrank_span_singleton hv).symm.le.trans (Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩))
    · exact Submodule.mem_map_of_mem hD
    · exact mem_coneTangentSpace_dualVarietyIdeal hH
  have := Submodule.finrank_sup_add_finrank_inf_eq W T
  rw [hsup, finrank_top, hW, Module.finrank_fin_fun] at this
  omega

/-- A pencil through a point `H` of `X^∨` that lies in the tangent space `T̂_H X^∨ ≠ V^∨` is not
transverse to `X^∨`. -/
theorem not_isTransverse_of_le_coneTangentSpace {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    {𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)} {D : Pencil k (Fin (N + 1) → k)}
    {H : ℙ k (Dual k (Fin (N + 1) → k))} (hH : H ∈ dualVariety 𝔞) (hD : H.rep ∈ D.forms)
    (hle : D.forms.map ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun :
        Dual k (Fin (N + 1) → k) →ₗ[k] (Fin (N + 1) → k)) ≤
      coneTangentSpace (dualVarietyIdeal 𝔞)
        ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep))
    (hT : coneTangentSpace (dualVarietyIdeal 𝔞)
        ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep) ≠ ⊤) :
    ¬ D.IsTransverse 𝔞 := fun h =>
  hT ((sup_eq_right.2 hle).symm.trans (h H hH hD).2)

/-- A transverse Lefschetz pencil meets `X^∨` in finitely many points (the Lefschetz condition);
if `X^∨` is not a hypersurface it misses `X^∨` (transversality). -/
theorem IsTransverseLefschetz.finite_inter {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    {𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)} {D : Pencil k (Fin (N + 1) → k)}
    (h : D.IsTransverseLefschetz 𝔞) : {H | H.rep ∈ D.forms ∧ H ∈ dualVariety 𝔞}.Finite :=
  h.1.2.2.1

/-- `w` in the cone tangent space of `𝔞` at `v` is killed by the differential at `v` of
every `f ∈ 𝔞`. -/
theorem sum_pderiv_mul_eq_zero_of_mem_coneTangentSpace {k σ : Type*} [Field k] [Fintype σ]
    {𝔞 : Ideal (MvPolynomial σ k)} {v w : σ → k} (hw : w ∈ coneTangentSpace 𝔞 v)
    {f : MvPolynomial σ k} (hf : f ∈ 𝔞) : ∑ i, eval v (pderiv i f) * w i = 0 := by
  simp only [coneTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  simpa [LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul] using hw f hf

/-- Degenerate: `X = V₊(k[T]) = ∅` has no tangent hyperplanes, so every pencil is transverse. -/
theorem isTransverse_top {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (D : Pencil k (Fin (N + 1) → k)) :
    D.IsTransverse (⊤ : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  rintro H ⟨⟨x, H'⟩, ⟨hx, -⟩, rfl⟩
  exact absurd (hx 1 Submodule.mem_top) (by simp)

/-- The cone tangent space of the zero ideal is everything. -/
theorem coneTangentSpace_bot {k σ : Type*} [Field k] [Fintype σ] (v : σ → k) :
    coneTangentSpace (⊥ : Ideal (MvPolynomial σ k)) v = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  simp only [coneTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  rw [Ideal.mem_bot.1 hf]
  simp

/-- Degenerate: `X = V₊(0) = ℙᴺ` has no tangent hyperplanes (`T̂_x X = V`), so `X^∨ = ∅` and every
pencil is transverse. -/
theorem isTransverse_bot {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (D : Pencil k (Fin (N + 1) → k)) :
    D.IsTransverse (⊥ : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  rintro H ⟨⟨x, H'⟩, ⟨-, hle⟩, rfl⟩
  dsimp only at hle
  rw [coneTangentSpace_bot, top_le_iff, LinearMap.ker_eq_top] at hle
  exact absurd hle H'.rep_nonzero

/-- For the line `X = V₊(T₀) ⊆ ℙ²`, at a point `v` of the cone the vectors with `w₀ = 0`
are tangent. -/
theorem mem_coneTangentSpace_span_X0 {k : Type*} [Field k] {v w : Fin 3 → k} (hv : v 0 = 0)
    (hw : w 0 = 0) : w ∈ coneTangentSpace (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) v := by
  simp only [coneTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  simp [Fin.sum_univ_three, Derivation.leibniz, pderiv_X, hv, hw, Pi.single_apply]

/-- Every hyperplane tangent to the line `V₊(T₀) ⊆ ℙ²` vanishes on `e₁`, `e₂`. -/
theorem rep_single_eq_zero_of_mem_dualVariety {k : Type*} [Field k] [IsAlgClosed k]
    {H : ℙ k (Dual k (Fin 3 → k))}
    (hH : H ∈ dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)})) (j : Fin 3)
    (hj : j ≠ 0) : H.rep (Pi.single j 1) = 0 := by
  obtain ⟨⟨x, H'⟩, ⟨hx, hle⟩, rfl⟩ := hH
  have hx0 : x.rep 0 = 0 := by simpa using hx _ (Ideal.mem_span_singleton_self _)
  exact hle (mem_coneTangentSpace_span_X0 hx0 (by simp [hj.symm]))

/-- Excludes: for the line `X = V₊(T₀) ⊆ ℙ²` (`X^∨ = {[T₀]}`), no pencil through `[T₀]` is
transverse to `X^∨`: `T̂_{[T₀]} X^∨ ⊆ k·e₀ ⊆ D`, so `D + T̂ = D ≠ k³`. -/
theorem not_isTransverse_span_X0 {k : Type*} [Field k] [IsAlgClosed k]
    (D : Pencil k (Fin 3 → k)) (hD : (LinearMap.proj 0 : Dual k (Fin 3 → k)) ∈ D.forms) :
    ¬ D.IsTransverse (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) := by
  intro h
  set 𝔞 := Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}
  set e := (Pi.basisFun k (Fin 3)).dualBasis.equivFun
  have hp : (LinearMap.proj 0 : Dual k (Fin 3 → k)) ≠ 0 := fun h0 => by
    simpa using LinearMap.congr_fun h0 (Pi.single 0 1)
  set H := mk k (LinearMap.proj 0 : Dual k (Fin 3 → k)) hp
  have hH : H ∈ dualVariety 𝔞 := by
    refine ⟨(mk k (Pi.single 1 1 : Fin 3 → k) (by simp), H), ⟨fun f hf => ?_, fun w hw => ?_⟩, rfl⟩
    · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (Pi.single 1 1 : Fin 3 → k) (by simp)
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      simp [← ha, Units.smul_def]
    · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 3 → k)) hp
      obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k (Pi.single 1 1 : Fin 3 → k) (by simp)
      rw [← hb] at hw
      have h0 := sum_pderiv_mul_eq_zero_of_mem_coneTangentSpace hw
        (Ideal.mem_span_singleton_self (X 0 : MvPolynomial (Fin 3) k))
      simp [pderiv_X, Pi.single_apply] at h0
      show (mk k (LinearMap.proj 0 : Dual k (Fin 3 → k)) hp).rep w = 0
      rw [← ha]
      simp [Units.smul_def, h0]
  have hHD : H.rep ∈ D.forms := by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 3 → k)) hp
    show (mk k (LinearMap.proj 0 : Dual k (Fin 3 → k)) hp).rep ∈ D.forms
    rw [← ha]
    exact D.forms.smul_of_tower_mem a hD
  have hX : ∀ j : Fin 3, j ≠ 0 → X j ∈ dualVarietyIdeal 𝔞 := by
    rintro j hj _ ⟨H', hH', c, rfl⟩
    simp [rep_single_eq_zero_of_mem_dualVariety hH' j hj]
  have hle : coneTangentSpace (dualVarietyIdeal 𝔞) (e H.rep) ≤
      D.forms.map (e : Dual k (Fin 3 → k) →ₗ[k] (Fin 3 → k)) := by
    intro t ht
    have ht' : ∀ j : Fin 3, j ≠ 0 → t j = 0 := fun j hj => by
      simpa [Fin.sum_univ_three, pderiv_X, Pi.single_apply] using
        sum_pderiv_mul_eq_zero_of_mem_coneTangentSpace ht (hX j hj)
    refine ⟨t 0 • LinearMap.proj 0, D.forms.smul_mem _ hD, funext fun i => ?_⟩
    fin_cases i <;> simp [e, ht' 1 (by decide), ht' 2 (by decide)]
  have htop := (h H hH hHD).2
  rw [sup_eq_left.2 hle] at htop
  have h2 := D.finrank_forms
  rw [← LinearEquiv.finrank_map_eq e, htop, finrank_top, Module.finrank_fin_fun] at h2
  omega

/-- For the point `V₊(T₀) = {[0:1]} ⊆ ℙ¹`, at a point `v` of the cone the vectors with
`w₀ = 0` are tangent. -/
theorem mem_coneTangentSpace_span_X0_two {k : Type*} [Field k] {v w : Fin 2 → k} (hv : v 0 = 0)
    (hw : w 0 = 0) : w ∈ coneTangentSpace (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) v := by
  simp only [coneTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  simp [Fin.sum_univ_two, Derivation.leibniz, pderiv_X, hv, hw, Pi.single_apply]

/-- Every hyperplane tangent to `V₊(T₀) ⊆ ℙ¹` vanishes on `e₁`, so `X^∨ ⊆ {[T₀]}`. -/
theorem rep_single_one_eq_zero_of_mem_dualVariety {k : Type*} [Field k] [IsAlgClosed k]
    {H : ℙ k (Dual k (Fin 2 → k))}
    (hH : H ∈ dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})) :
    H.rep (Pi.single 1 1) = 0 := by
  obtain ⟨⟨x, H'⟩, ⟨hx, hle⟩, rfl⟩ := hH
  have hx0 : x.rep 0 = 0 := by simpa using hx _ (Ideal.mem_span_singleton_self _)
  exact hle (mem_coneTangentSpace_span_X0_two hx0 (by simp))

/-- `[T₀]` is tangent to `V₊(T₀) ⊆ ℙ¹` (at `[0:1]`), so `X^∨ = {[T₀]}`. -/
theorem mk_proj_zero_mem_dualVariety {k : Type*} [Field k] [IsAlgClosed k]
    (hp : (LinearMap.proj 0 : Dual k (Fin 2 → k)) ≠ 0) :
    mk k (LinearMap.proj 0 : Dual k (Fin 2 → k)) hp ∈
      dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) := by
  refine ⟨(mk k (Pi.single 1 1 : Fin 2 → k) (by simp), _), ⟨fun f hf => ?_, fun w hw => ?_⟩, rfl⟩
  · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (Pi.single 1 1 : Fin 2 → k) (by simp)
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    simp [← ha, Units.smul_def]
  · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 2 → k)) hp
    obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k (Pi.single 1 1 : Fin 2 → k) (by simp)
    rw [← hb] at hw
    have h0 := sum_pderiv_mul_eq_zero_of_mem_coneTangentSpace hw
      (Ideal.mem_span_singleton_self (X 0 : MvPolynomial (Fin 2) k))
    simp [pderiv_X, Pi.single_apply] at h0
    show (mk k (LinearMap.proj 0 : Dual k (Fin 2 → k)) hp).rep w = 0
    rw [← ha]
    simp [Units.smul_def, h0]

/-- Restriction to the line `k·e₀`, `f ↦ f(T, 0)`. -/
noncomputable def restrictE0 (k : Type*) [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  aeval fun i => Polynomial.C ((Pi.single (0 : Fin 2) (1 : k) : Fin 2 → k) i) * Polynomial.X

/-- `restrictE0 k g` evaluated at `c` is `g(c, 0)`. -/
theorem restrictE0_eval {k : Type*} [Field k] (c : k) (g : MvPolynomial (Fin 2) k) :
    (restrictE0 k g).eval c = eval (c • (Pi.single 0 1 : Fin 2 → k)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [restrictE0]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    simp only [restrictE0, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- For `X = V₊(T₀) ⊆ ℙ¹`, `I(X^∨)` is the ideal of the line `k·e₀`, i.e. `(T₁)`. -/
theorem dualVarietyIdeal_span_X0 {k : Type*} [Field k] [IsAlgClosed k] :
    dualVarietyIdeal (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) =
      RingHom.ker (restrictE0 k) := by
  have hp : (LinearMap.proj 0 : Dual k (Fin 2 → k)) ≠ 0 := fun h0 => by
    simpa using LinearMap.congr_fun h0 (Pi.single 0 1)
  ext f
  rw [RingHom.mem_ker, dualVarietyIdeal, mem_vanishingIdeal_iff]
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 2 → k)) hp
    refine Polynomial.funext fun c => ?_
    rw [restrictE0_eval, Polynomial.eval_zero]
    have hv : (c * (a⁻¹ : kˣ)) • (Pi.basisFun k (Fin 2)).dualBasis.equivFun
        (a • (LinearMap.proj 0 : Dual k (Fin 2 → k))) = c • (Pi.single 0 1 : Fin 2 → k) := by
      funext i
      fin_cases i <;> simp [Units.smul_def]
    have := hf _ ⟨_, mk_proj_zero_mem_dualVariety hp, c * (a⁻¹ : kˣ), rfl⟩
    rwa [← ha, hv] at this
  · rintro hf _ ⟨H, hH, c, rfl⟩
    have h1 := rep_single_one_eq_zero_of_mem_dualVariety hH
    have := congrArg (Polynomial.eval (c * H.rep (Pi.single 0 1))) hf
    rw [restrictE0_eval, Polynomial.eval_zero] at this
    have hv : c • (Pi.basisFun k (Fin 2)).dualBasis.equivFun H.rep =
        (c * H.rep (Pi.single 0 1)) • (Pi.single 0 1 : Fin 2 → k) := by
      funext i
      fin_cases i <;> simp [h1]
    change eval _ f = 0
    rw [hv, this]

/-- `k[T₀, T₁]/I(X^∨) ≅ k[T]` for `X = V₊(T₀) ⊆ ℙ¹`: the cone over `X^∨` is a line. -/
theorem ringKrullDim_dualVarietyIdeal_span_X0 {k : Type*} [Field k] [IsAlgClosed k] :
    ringKrullDim (MvPolynomial (Fin 2) k ⧸
      dualVarietyIdeal (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})) = 1 := by
  have hsurj : Function.Surjective (restrictE0 k) := fun p => by
    refine ⟨Polynomial.aeval (X 0) p, ?_⟩
    change ((restrictE0 k).comp (Polynomial.aeval (X 0))) p = AlgHom.id k _ p
    congr 1
    refine Polynomial.algHom_ext ?_
    simp [restrictE0]
  rw [dualVarietyIdeal_span_X0,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Non-vacuous: for the point `X = V₊(T₀) = {[0:1]} ⊆ ℙ¹`, `X^∨ = {[T₀]}` (a hypersurface of
`ℙ^1∨`, smooth: its cone `k·e₀` has Krull dimension 1 and tangent space `k·e₀` at `e₀`), and
every pencil `D` (the whole `ℙ^1∨`) passes through `[T₀]` and is transverse to `X^∨`. -/
theorem exists_mem_forms_and_isTransverse_span_X0 {k : Type*} [Field k] [IsAlgClosed k]
    (D : Pencil k (Fin 2 → k)) :
    (∃ H ∈ dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}), H.rep ∈ D.forms) ∧
      D.IsTransverse (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) := by
  set 𝔞 := Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}
  set e := (Pi.basisFun k (Fin 2)).dualBasis.equivFun
  have hforms : D.forms = ⊤ := Submodule.eq_top_of_finrank_eq
    (D.finrank_forms.trans (by rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]))
  have hp : (LinearMap.proj 0 : Dual k (Fin 2 → k)) ≠ 0 := fun h0 => by
    simpa using LinearMap.congr_fun h0 (Pi.single 0 1)
  refine ⟨⟨_, mk_proj_zero_mem_dualVariety hp, hforms ▸ Submodule.mem_top⟩, ?_⟩
  intro H hH _
  have hX1 : (X 1 : MvPolynomial (Fin 2) k) ∈ dualVarietyIdeal 𝔞 := by
    rw [dualVarietyIdeal_span_X0, RingHom.mem_ker]
    simp [restrictE0]
  set T := coneTangentSpace (dualVarietyIdeal 𝔞) (e H.rep)
  have hT : T ≠ ⊤ := fun hT => by
    have h := sum_pderiv_mul_eq_zero_of_mem_coneTangentSpace
      (hT ▸ Submodule.mem_top : (Pi.single 1 1 : Fin 2 → k) ∈ T) hX1
    simp [pderiv_X, Pi.single_apply] at h
  have hv : e H.rep ≠ 0 := (LinearEquiv.map_ne_zero_iff e).2 H.rep_nonzero
  have h1 : 1 ≤ finrank k T :=
    (finrank_span_singleton hv).symm.le.trans (Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_coneTangentSpace_dualVarietyIdeal hH)))
  have h2 := Submodule.finrank_lt hT
  rw [Module.finrank_fin_fun] at h2
  refine ⟨?_, ?_⟩
  · rw [ringKrullDim_dualVarietyIdeal_span_X0, show finrank k T = 1 by omega]
    rfl
  · rw [hforms, Submodule.map_top, LinearEquiv.range, top_sup_eq]

end Transverse

/-- `pr₁ ∘ r = p₁' ∘ q'`. -/
theorem correspondenceComp_fst {C : Type*} [Category C] {X Z Z' : C} (p₁' p₂' : Z' ⟶ X)
    (p₁ p₂ : Z ⟶ X) [HasPullback p₂' p₁] [HasBinaryProduct X X] :
    correspondenceComp p₁' p₂' p₁ p₂ ≫ prod.fst = pullback.fst p₂' p₁ ≫ p₁' :=
  prod.lift_fst _ _

/-- `pr₂ ∘ r = p₂ ∘ q`. -/
theorem correspondenceComp_snd {C : Type*} [Category C] {X Z Z' : C} (p₁' p₂' : Z' ⟶ X)
    (p₁ p₂ : Z ⟶ X) [HasPullback p₂' p₁] [HasBinaryProduct X X] :
    correspondenceComp p₁' p₂' p₁ p₂ ≫ prod.snd = pullback.snd p₂' p₁ ≫ p₂ :=
  prod.lift_snd _ _

/-- Translation by `1` on `ZMod 3`. -/
def succ1 : ZMod 3 ⟶ ZMod 3 := TypeCat.ofHom (· + 1)

/-- Composing the graph of `+1` with itself lands in the graph of `+2`. -/
theorem correspondenceComp_translation (a : pullback succ1 (𝟙 (ZMod 3))) :
    (prod.snd : ZMod 3 ⨯ ZMod 3 ⟶ _) (correspondenceComp (𝟙 _) succ1 (𝟙 _) succ1 a) =
      (prod.fst : ZMod 3 ⨯ ZMod 3 ⟶ _) (correspondenceComp (𝟙 _) succ1 (𝟙 _) succ1 a) + 2 := by
  have h₁ := ConcreteCategory.congr_hom (correspondenceComp_fst (𝟙 _) succ1 (𝟙 _) succ1) a
  have h₂ := ConcreteCategory.congr_hom (correspondenceComp_snd (𝟙 _) succ1 (𝟙 _) succ1) a
  have hc := ConcreteCategory.congr_hom (pullback.condition (f := succ1) (g := 𝟙 (ZMod 3))) a
  simp only [types_comp_apply] at h₁ h₂ hc
  rw [h₁, h₂]
  simp only [succ1, TypeCat.ofHom_apply, types_id_apply] at hc ⊢
  rw [← hc]
  ring

/-- `λ : pH^{-i}(f_*K) ⟶ pH^i(f_*K)` built from `ℓ = lefschetzOperator h ζ K` itself (twist
trivialised: `T = 𝟙`, composed with `(ρ_K).hom⟦2⟧'`), in a perverse four-functor formalism whose
categories are also monoidal. -/
noncomputable example {C : Type*} [Category C] {D : C → Type*} [∀ X, Category (D X)]
    [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
    [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
    [∀ X, IsTriangulated (D X)] [∀ X, MonoidalCategory (D X)]
    (P : Triangulated.PerverseFourFunctorFormalism C D) {X Y : C} (f : X ⟶ Y) (K : D X)
    (h : CommShift₂Setup (D X) ℤ) [(curriedTensor (D X)).CommShift₂ h]
    (ζ : ShiftedHom (𝟙_ (D X)) (𝟙_ (D X)) (2 : ℤ)) (i : ℕ) :
    ((P.perverse Y).homology (-(i : ℤ))).obj ((P.pushforward f).obj K) ⟶
      ((P.perverse Y).homology i).obj ((P.pushforward f).obj K) :=
  Triangulated.TStructure.lefschetzHomology
    (ShiftedHom.map (show ShiftedHom K K (2 : ℤ) from
      Triangulated.lefschetzOperator h ζ K ≫ (shiftFunctor (D X) (2 : ℤ)).map (ρ_ K).hom)
      (P.pushforward f)) i (-(i : ℤ)) i (by omega)

end HardLefschetzSanity
