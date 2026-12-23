import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for the universal construction

Besides the linear algebra, the construction is instantiated at a category with a distinguished
empty object and an invariant of its closed morphisms, and computed for one-dimensional
cobordisms between no points and two points.
-/

noncomputable section

namespace UniversalConstructionSanity

namespace UniversalConstruction

variable {A B : Type*}

lemma pairing_single (z : B → A → ℂ) (b : B) (a : A) (c d : ℂ) :
    _root_.UniversalConstruction.pairing z (Finsupp.single b c) (Finsupp.single a d) =
      c * (d * z b a) := by
  simp only [_root_.UniversalConstruction.pairing, Finsupp.linearCombination_single,
    LinearMap.smul_apply, smul_eq_mul]

theorem mk_single_eq_zero_iff (z : B → A → ℂ) (a : A) :
    (Submodule.Quotient.mk (Finsupp.single a 1) : _root_.UniversalConstruction.space z) = 0 ↔
      ∀ b, z b a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  constructor
  · intro h b
    have := LinearMap.congr_fun h (Finsupp.single b 1)
    rwa [LinearMap.flip_apply, LinearMap.zero_apply, pairing_single, one_mul, one_mul] at this
  · intro h
    refine Finsupp.lhom_ext fun b c => ?_
    rw [LinearMap.flip_apply, LinearMap.zero_apply, pairing_single, h, mul_zero, mul_zero]

theorem coSpace_mk_single_eq_zero_iff (z : B → A → ℂ) (b : B) :
    (Submodule.Quotient.mk (Finsupp.single b 1) : _root_.UniversalConstruction.coSpace z) = 0 ↔
      ∀ a, z b a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  constructor
  · intro h a
    have := LinearMap.congr_fun h (Finsupp.single a 1)
    rwa [LinearMap.zero_apply, pairing_single, one_mul, one_mul] at this
  · intro h
    refine Finsupp.lhom_ext fun a d => ?_
    rw [LinearMap.zero_apply, pairing_single, h, mul_zero, mul_zero]

theorem map_mk_single {A' B' : Type*} {z : B → A → ℂ} {z' : B' → A' → ℂ} (f : A → A' →₀ ℂ)
    (g : B' → B →₀ ℂ) (h : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1)
      (f a) = _root_.UniversalConstruction.pairing z (g b') (Finsupp.single a 1)) (a : A) :
    _root_.UniversalConstruction.map f g h (Submodule.Quotient.mk (Finsupp.single a 1)) =
      Submodule.Quotient.mk (f a) := by
  rw [_root_.UniversalConstruction.map, Submodule.mapQ_apply, Finsupp.linearCombination_single,
    one_smul]

theorem inducedPairing_mk (z : B → A → ℂ) (a : A) (b : B) :
    _root_.UniversalConstruction.inducedPairing z (Submodule.Quotient.mk (Finsupp.single b 1))
      (Submodule.Quotient.mk (Finsupp.single a 1)) = z b a := by
  rw [_root_.UniversalConstruction.inducedPairing, LinearMap.liftQ₂_mk, pairing_single, one_mul,
    one_mul]

theorem subsingleton_space_zero :
    Subsingleton (_root_.UniversalConstruction.space (fun (_ : B) (_ : A) => (0 : ℂ))) :=
  Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => LinearMap.mem_ker.2
    (Finsupp.lhom_ext fun b c => by
      simp only [_root_.UniversalConstruction.pairing, LinearMap.flip_apply,
        Finsupp.linearCombination_apply, zero_smul, Finsupp.sum_single_index, LinearMap.smul_apply,
        smul_eq_mul, mul_zero, Finsupp.sum_fun_zero, LinearMap.zero_apply]))

/-- For the zero matrix the left-hand quotient is zero as well: every vector lies in the left
kernel. -/
theorem subsingleton_coSpace_zero :
    Subsingleton (_root_.UniversalConstruction.coSpace (fun (_ : B) (_ : A) => (0 : ℂ))) :=
  Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun w _ => LinearMap.mem_ker.2 (by
    have hz : Finsupp.linearCombination ℂ (fun _ : A => (0 : ℂ)) = 0 :=
      Finsupp.linearCombination_zero A ℂ ℂ
    rw [_root_.UniversalConstruction.pairing, Finsupp.linearCombination_apply]
    simp only [hz, smul_zero]
    exact Finset.sum_const_zero))

/-- The induced pairing of two classes is computed on representatives: it is the bilinear
extension of the matrix `z`. -/
theorem inducedPairing_mk_mk (z : B → A → ℂ) (w : B →₀ ℂ) (v : A →₀ ℂ) :
    _root_.UniversalConstruction.inducedPairing z (Submodule.Quotient.mk w)
      (Submodule.Quotient.mk v) = w.sum fun b c => v.sum fun a d => c * (d * z b a) := by
  rw [_root_.UniversalConstruction.inducedPairing, LinearMap.liftQ₂_mk,
    _root_.UniversalConstruction.pairing, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Finsupp.linearCombination_apply, smul_eq_mul, Finsupp.sum,
    Finset.mul_sum]

/-- A class of the quotient `space z` vanishes exactly when its representative pairs to zero with
every basis vector of the other side. -/
theorem space_mk_eq_zero_iff (z : B → A → ℂ) (v : A →₀ ℂ) :
    (Submodule.Quotient.mk v : _root_.UniversalConstruction.space z) = 0 ↔
      ∀ b, (v.sum fun a d => d * z b a) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  constructor
  · intro h b
    have := LinearMap.congr_fun h (Finsupp.single b 1)
    simpa [_root_.UniversalConstruction.pairing, Finsupp.linearCombination_apply] using this
  · intro h
    refine Finsupp.lhom_ext fun b c => ?_
    have hb := h b
    rw [LinearMap.flip_apply, LinearMap.zero_apply, _root_.UniversalConstruction.pairing,
      Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_apply]
    simp only [smul_eq_mul] at hb ⊢
    rw [hb, mul_zero]

/-- The induced pairing has no left kernel. -/
theorem inducedPairing_injective (z : B → A → ℂ) :
    Function.Injective (_root_.UniversalConstruction.inducedPairing z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ w =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun hx (Submodule.Quotient.mk v)
    rwa [_root_.UniversalConstruction.inducedPairing, LinearMap.liftQ₂_mk] at this

/-- The induced pairing has no right kernel. -/
theorem inducedPairing_flip_injective (z : B → A → ℂ) :
    Function.Injective (_root_.UniversalConstruction.inducedPairing z).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine LinearMap.ext fun w => ?_
    have := LinearMap.congr_fun hx (Submodule.Quotient.mk w)
    rwa [LinearMap.flip_apply, _root_.UniversalConstruction.inducedPairing,
      LinearMap.liftQ₂_mk] at this

/-- Hence the induced pairing is non-degenerate. -/
theorem inducedPairing_nondegenerate (z : B → A → ℂ) :
    (_root_.UniversalConstruction.inducedPairing z).Nondegenerate :=
  ⟨LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 (inducedPairing_injective z)),
    LinearMap.separatingRight_iff_flip_ker_eq_bot.2
      (LinearMap.ker_eq_bot.2 (inducedPairing_flip_injective z))⟩


/-- For finite index sets the dimension of `space z` is the rank of the matrix `z`. -/
theorem finrank_space_eq_rank [Fintype A] [Fintype B] (z : B → A → ℂ) :
    Module.finrank ℂ (_root_.UniversalConstruction.space z) = (Matrix.of z).rank := by
  classical
  set L : (A →₀ ℂ) →ₗ[ℂ] (B → ℂ) :=
    (Matrix.of z).mulVecLin ∘ₗ (Finsupp.linearEquivFunOnFinite ℂ ℂ A).toLinearMap with hL
  have hker : LinearMap.ker (_root_.UniversalConstruction.pairing z).flip = LinearMap.ker L := by
    ext v
    rw [← Submodule.Quotient.mk_eq_zero, space_mk_eq_zero_iff, LinearMap.mem_ker]
    simp [hL, funext_iff, Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
  have hrange : LinearMap.range L = LinearMap.range (Matrix.of z).mulVecLin := by
    rw [hL, LinearMap.range_comp_of_range_eq_top]
    exact LinearEquiv.range _
  rw [Matrix.rank, ← hrange]
  exact ((Submodule.quotEquivOfEq _ _ hker).trans L.quotKerEquivRange).finrank_eq

/-- The identity matrix of size three gives a space of dimension three: nothing is identified. -/
theorem finrank_space_one :
    Module.finrank ℂ (_root_.UniversalConstruction.space
      (fun i j : Fin 3 => if i = j then (1 : ℂ) else 0)) = 3 := by
  rw [finrank_space_eq_rank]
  have h : Matrix.of (fun i j : Fin 3 => if i = j then (1 : ℂ) else 0) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [h, Matrix.rank_one, Fintype.card_fin]

/-- For the matrix with all entries `1` the two basis vectors have the same class, and that class
is not zero: the quotient identifies vectors that pair alike, and no more. -/
theorem mk_single_eq_of_const_one :
    (Submodule.Quotient.mk (Finsupp.single 0 1) :
        _root_.UniversalConstruction.space (fun _ _ : Fin 2 => (1 : ℂ))) =
      Submodule.Quotient.mk (Finsupp.single 1 1) ∧
    (Submodule.Quotient.mk (Finsupp.single 0 1) :
        _root_.UniversalConstruction.space (fun _ _ : Fin 2 => (1 : ℂ))) ≠ 0 := by
  constructor
  · rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, space_mk_eq_zero_iff]
    intro b
    rw [Finsupp.sum_sub_index (fun a b₁ b₂ => by ring)]
    simp
  · rw [Ne, space_mk_eq_zero_iff]
    intro h
    simpa using h 0

section Map

variable {A' B' A'' B'' : Type*} {z : B → A → ℂ} {z' : B' → A' → ℂ} {z'' : B'' → A'' → ℂ}

/-- The induced map on a general class: extend `f` linearly on a representative. -/
theorem map_mk (f : A → A' →₀ ℂ) (g : B' → B →₀ ℂ)
    (h : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1) (f a) =
      _root_.UniversalConstruction.pairing z (g b') (Finsupp.single a 1)) (v : A →₀ ℂ) :
    _root_.UniversalConstruction.map f g h (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (v.sum fun a c => c • f a) := by
  rw [_root_.UniversalConstruction.map, Submodule.mapQ_apply, Finsupp.linearCombination_apply]

/-- The induced map does not depend on the map `g` of the other side that witnesses that the right
kernel is preserved. -/
theorem map_congr_right (f : A → A' →₀ ℂ) (g g' : B' → B →₀ ℂ)
    (h : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1) (f a) =
      _root_.UniversalConstruction.pairing z (g b') (Finsupp.single a 1))
    (h' : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1) (f a) =
      _root_.UniversalConstruction.pairing z (g' b') (Finsupp.single a 1)) :
    _root_.UniversalConstruction.map f g h = _root_.UniversalConstruction.map f g' h' :=
  rfl

/-- The induced map and `g` are adjoint for the induced pairings:
`⟨b', 𝕍(f) x⟩ = ⟨g b', x⟩`. -/
theorem inducedPairing_map (f : A → A' →₀ ℂ) (g : B' → B →₀ ℂ)
    (h : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1) (f a) =
      _root_.UniversalConstruction.pairing z (g b') (Finsupp.single a 1)) (b' : B')
    (x : _root_.UniversalConstruction.space z) :
    _root_.UniversalConstruction.inducedPairing z' (Submodule.Quotient.mk (Finsupp.single b' 1))
        (_root_.UniversalConstruction.map f g h x) =
      _root_.UniversalConstruction.inducedPairing z (Submodule.Quotient.mk (g b')) x := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    rw [_root_.UniversalConstruction.map, Submodule.mapQ_apply,
      _root_.UniversalConstruction.inducedPairing, LinearMap.liftQ₂_mk,
      _root_.UniversalConstruction.inducedPairing, LinearMap.liftQ₂_mk]
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
    | single a c =>
      rw [← Finsupp.smul_single_one a c]
      simp only [map_smul, Finsupp.linearCombination_single, one_smul, h]

/-- The identity maps of the two index sets induce the identity. -/
theorem map_id (z : B → A → ℂ) :
    _root_.UniversalConstruction.map (z := z) (z' := z) (fun a => Finsupp.single a 1)
      (fun b => Finsupp.single b 1) (fun _ _ => rfl) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply, map_mk_single,
    LinearMap.id_apply]

/-- Induced maps compose: the linear extension of `f'` after `f` again preserves the right kernel,
witnessed by the linear extension of `g` after `g'`, and it induces the composite. -/
theorem map_comp (f : A → A' →₀ ℂ) (g : B' → B →₀ ℂ)
    (h : ∀ a b', _root_.UniversalConstruction.pairing z' (Finsupp.single b' 1) (f a) =
      _root_.UniversalConstruction.pairing z (g b') (Finsupp.single a 1))
    (f' : A' → A'' →₀ ℂ) (g' : B'' → B' →₀ ℂ)
    (h' : ∀ a b', _root_.UniversalConstruction.pairing z'' (Finsupp.single b' 1) (f' a) =
      _root_.UniversalConstruction.pairing z' (g' b') (Finsupp.single a 1)) :
    ∃ k, _root_.UniversalConstruction.map (z := z) (z' := z'')
        (fun a => (f a).sum fun a' c => c • f' a') (fun b' => (g' b').sum fun b c => c • g b) k =
      _root_.UniversalConstruction.map f' g' h' ∘ₗ _root_.UniversalConstruction.map f g h := by
  have k : ∀ a b', _root_.UniversalConstruction.pairing z'' (Finsupp.single b' 1)
        ((f a).sum fun a' c => c • f' a') =
      _root_.UniversalConstruction.pairing z ((g' b').sum fun b c => c • g b)
        (Finsupp.single a 1) := by
    intro a b'
    have e₁ : ∀ v : A' →₀ ℂ, _root_.UniversalConstruction.pairing z'' (Finsupp.single b' 1)
        (Finsupp.linearCombination ℂ f' v) = _root_.UniversalConstruction.pairing z' (g' b') v := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
      | single a' c =>
        rw [Finsupp.linearCombination_single, map_smul, h', ← Finsupp.smul_single_one a' c,
          map_smul]
    have e₂ : ∀ w : B' →₀ ℂ, _root_.UniversalConstruction.pairing z
        (Finsupp.linearCombination ℂ g w) (Finsupp.single a 1) =
          _root_.UniversalConstruction.pairing z' w (f a) := by
      intro w
      induction w using Finsupp.induction_linear with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add v w hv hw =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hv, hw]
      | single b c =>
        rw [Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply, ← h,
          ← Finsupp.smul_single_one b c, map_smul, LinearMap.smul_apply]
    rw [← Finsupp.linearCombination_apply, ← Finsupp.linearCombination_apply, e₁, e₂]
  refine ⟨k, Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply, map_mk]
  rw [Finsupp.sum_single_index (by rw [zero_smul]), Finsupp.sum_single_index (by rw [zero_smul]),
    one_smul, one_smul]

/-- For the identity matrix of size two, exchanging the two indices on both sides induces the map
that exchanges the two basis classes; it is not the identity. -/
theorem map_swap :
    ∃ h, _root_.UniversalConstruction.map (z := fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        (z' := fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        (fun a => Finsupp.single (Equiv.swap 0 1 a) 1) (fun b => Finsupp.single (Equiv.swap 0 1 b) 1)
        h (Submodule.Quotient.mk (Finsupp.single 0 1)) = Submodule.Quotient.mk (Finsupp.single 1 1) ∧
      _root_.UniversalConstruction.map (z := fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        (z' := fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        (fun a => Finsupp.single (Equiv.swap 0 1 a) 1) (fun b => Finsupp.single (Equiv.swap 0 1 b) 1)
        h (Submodule.Quotient.mk (Finsupp.single 0 1)) ≠ Submodule.Quotient.mk (Finsupp.single 0 1) := by
  have h : ∀ a b' : Fin 2, _root_.UniversalConstruction.pairing
      (fun i j : Fin 2 => if i = j then (1 : ℂ) else 0) (Finsupp.single b' 1)
        (Finsupp.single (Equiv.swap 0 1 a) 1) =
      _root_.UniversalConstruction.pairing (fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        (Finsupp.single (Equiv.swap 0 1 b') 1) (Finsupp.single a 1) := by
    intro a b'
    rw [pairing_single, pairing_single]
    fin_cases a <;> fin_cases b' <;> simp
  refine ⟨h, ?_, ?_⟩
  · rw [map_mk_single]
    simp
  · rw [map_mk_single, Ne, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, space_mk_eq_zero_iff]
    intro hz
    have := hz 0
    rw [Finsupp.sum_sub_index (fun a b₁ b₂ => by ring)] at this
    simp at this

/-- A map of generators with a coefficient: for the one-by-one matrices `(i)` and `(1)`, sending
the generator to `i` times the generator is adjoint to the identity of the other side, since
`1 * i = i * 1`, and it induces multiplication by `i` on the class of the generator. -/
theorem map_smul_I :
    ∃ h, _root_.UniversalConstruction.map (z := fun _ _ : Unit => Complex.I)
        (z' := fun _ _ : Unit => (1 : ℂ)) (fun _ => Finsupp.single () Complex.I)
        (fun _ => Finsupp.single () 1) h (Submodule.Quotient.mk (Finsupp.single () 1)) =
      Complex.I • Submodule.Quotient.mk (Finsupp.single () 1) := by
  refine ⟨fun a b' => ?_, ?_⟩
  · rw [pairing_single, pairing_single]
    ring
  · rw [map_mk_single, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end Map

section Cobordisms

open CategoryTheory

variable {C : Type*} [Category C] {O : C} (Z : (O ⟶ O) → ℂ)

/-- The matrix of an invariant of closed morphisms at an object: `(N, M) ↦ Z (N ∘ M)`. -/
def closedMatrix (X : C) : (X ⟶ O) → (O ⟶ X) → ℂ := fun N M => Z (M ≫ N)

/-- The map of a morphism `W`: post-composition with `W`, adjoint by associativity to
pre-composition with `W`. -/
def cobordismMap {X Y : C} (W : X ⟶ Y) :
    _root_.UniversalConstruction.space (closedMatrix Z X) →ₗ[ℂ]
      _root_.UniversalConstruction.space (closedMatrix Z Y) :=
  _root_.UniversalConstruction.map (fun M => Finsupp.single (M ≫ W) 1)
    (fun N => Finsupp.single (W ≫ N) 1) fun M N => by
      rw [pairing_single, pairing_single, closedMatrix, closedMatrix, Category.assoc]

/-- The map of `W` sends the class of `M` to the class of `W ∘ M`. -/
theorem cobordismMap_mk {X Y : C} (W : X ⟶ Y) (M : O ⟶ X) :
    cobordismMap Z W (Submodule.Quotient.mk (Finsupp.single M 1)) =
      Submodule.Quotient.mk (Finsupp.single (M ≫ W) 1) :=
  map_mk_single _ _ _ _

/-- The pairing of `N'` with the image of `M` is the invariant of the closed composite
`N' ∘ W ∘ M`, which is also the pairing of `N' ∘ W` with `M`. -/
theorem inducedPairing_cobordismMap {X Y : C} (W : X ⟶ Y) (M : O ⟶ X) (N : Y ⟶ O) :
    _root_.UniversalConstruction.inducedPairing (closedMatrix Z Y)
        (Submodule.Quotient.mk (Finsupp.single N 1))
        (cobordismMap Z W (Submodule.Quotient.mk (Finsupp.single M 1))) = Z (M ≫ W ≫ N) ∧
      _root_.UniversalConstruction.inducedPairing (closedMatrix Z X)
        (Submodule.Quotient.mk (Finsupp.single (W ≫ N) 1))
        (Submodule.Quotient.mk (Finsupp.single M 1)) = Z (M ≫ W ≫ N) := by
  rw [cobordismMap_mk, inducedPairing_mk, inducedPairing_mk]
  exact ⟨by rw [closedMatrix, Category.assoc], rfl⟩

/-- The identity cobordism induces the identity. -/
theorem cobordismMap_id (X : C) : cobordismMap Z (𝟙 X) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply, cobordismMap_mk,
    Category.comp_id, LinearMap.id_apply]

/-- A composite cobordism induces the composite map. -/
theorem cobordismMap_comp {X Y Y' : C} (W : X ⟶ Y) (W' : Y ⟶ Y') :
    cobordismMap Z (W ≫ W') = cobordismMap Z W' ∘ₗ cobordismMap Z W := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply, cobordismMap_mk,
    Category.assoc]

end Cobordisms

namespace CircleCob

open CategoryTheory

/-- The two objects of a category of one-dimensional cobordisms: no points, or two points. -/
inductive Pts
  | empty
  | pair

/-- A one-dimensional cobordism between these objects: its number of circles and whether its
arcs turn back; they must when one of the two ends is empty. -/
@[ext]
structure Hom (X Y : Pts) where
  circles : ℕ
  turnsBack : Bool
  turnsBack_of_empty : X = .empty ∨ Y = .empty → turnsBack = true

/-- The number of circles closed up by gluing two arcs at `Y`. -/
def newCircles (Y : Pts) (b c : Bool) : ℕ :=
  match Y, b, c with
  | .pair, true, true => 1
  | _, _, _ => 0

instance : Category Pts where
  Hom := Hom
  id X := ⟨0, match X with | .empty => true | .pair => false, by rintro (rfl | rfl) <;> rfl⟩
  comp {X Y Y'} f g := ⟨f.circles + g.circles + newCircles Y f.turnsBack g.turnsBack,
    f.turnsBack || g.turnsBack, by
      rintro (h | h)
      · rw [f.turnsBack_of_empty (.inl h), Bool.true_or]
      · rw [g.turnsBack_of_empty (.inr h), Bool.or_true]⟩
  id_comp {X Y} := fun f => by
    obtain ⟨n, b, hb⟩ := f
    refine Hom.ext ?_ ?_ <;> cases X <;> cases b <;> simp_all [newCircles]
  comp_id {X Y} := fun f => by
    obtain ⟨n, b, hb⟩ := f
    refine Hom.ext ?_ ?_ <;> cases Y <;> cases b <;> simp_all [newCircles]
  assoc {X Y Y' Y''} := fun f g h => by
    obtain ⟨l, a, ha⟩ := f
    obtain ⟨m, b, hb⟩ := g
    obtain ⟨n, c, hc⟩ := h
    refine Hom.ext ?_ (Bool.or_assoc a b c)
    change l + m + newCircles Y a b + n + newCircles Y' (a || b) c =
      l + (m + n + newCircles Y' b c) + newCircles Y a (b || c)
    cases Y <;> cases Y' <;> cases a <;> cases b <;> cases c <;>
      simp [newCircles] at ha hb hc ⊢ <;> omega

/-- `k` circles, as a closed cobordism. -/
def circlesHom (k : ℕ) : Pts.empty ⟶ Pts.empty := ⟨k, true, fun _ => rfl⟩

/-- An arc bounding the two points together with `k` circles. -/
def cup (k : ℕ) : Pts.empty ⟶ Pts.pair := ⟨k, true, fun _ => rfl⟩

/-- An arc with the two points as incoming boundary, together with `k` circles. -/
def cap (k : ℕ) : Pts.pair ⟶ Pts.empty := ⟨k, true, fun _ => rfl⟩

/-- The invariant giving every circle the value `D`. -/
def value (D : ℂ) (M : Pts.empty ⟶ Pts.empty) : ℂ := D ^ M.circles

/-- The invariant is multiplicative for the union of circles. -/
theorem value_comp (D : ℂ) (j k : ℕ) :
    value D (circlesHom j ≫ circlesHom k) = value D (circlesHom j) * value D (circlesHom k) := by
  change D ^ (j + k + 0) = D ^ j * D ^ k
  rw [add_zero, pow_add]

/-- An arc glued to an arc is a circle, so the pairing of two arcs with circles is a power of
`D` one higher than their circles together. -/
theorem inducedPairing_cap_cup (D : ℂ) (i k : ℕ) :
    _root_.UniversalConstruction.inducedPairing (closedMatrix (value D) Pts.pair)
      (Submodule.Quotient.mk (Finsupp.single (cap i) 1))
      (Submodule.Quotient.mk (Finsupp.single (cup k) 1)) = D ^ (k + i + 1) := by
  rw [inducedPairing_mk]
  rfl

/-- In the space of two points every circle can be replaced by the factor `D`. -/
theorem mk_cup (D : ℂ) (k : ℕ) :
    (Submodule.Quotient.mk (Finsupp.single (cup k) 1) :
        _root_.UniversalConstruction.space (closedMatrix (value D) Pts.pair)) =
      D ^ k • Submodule.Quotient.mk (Finsupp.single (cup 0) 1) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    space_mk_eq_zero_iff]
  rintro ⟨i, b, hb⟩
  obtain rfl : b = true := hb (Or.inr rfl)
  rw [Finsupp.sum_sub_index (fun a b₁ b₂ => by ring), Finsupp.smul_single,
    Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring), smul_eq_mul]
  simp only [closedMatrix, value, cup, CategoryStruct.comp, newCircles, pow_add, pow_zero]
  ring

/-- The arc is not killed unless a circle has the value `0`, and then every class of the two
points is killed although there are cobordisms to them. -/
theorem mk_cup_eq_zero_iff (D : ℂ) :
    (Submodule.Quotient.mk (Finsupp.single (cup 0) 1) :
        _root_.UniversalConstruction.space (closedMatrix (value D) Pts.pair)) = 0 ↔ D = 0 := by
  rw [mk_single_eq_zero_iff]
  constructor
  · intro h
    simpa [closedMatrix, value, cup, cap, CategoryStruct.comp, newCircles] using h (cap 0)
  · rintro rfl ⟨i, b, hb⟩
    obtain rfl : b = true := hb (Or.inr rfl)
    simp [closedMatrix, value, cup, CategoryStruct.comp, newCircles]

/-- The cobordism turning the two points back, a cap followed by a cup, multiplies the class of
the arc by the value of a circle. -/
theorem cobordismMap_turnBack (D : ℂ) :
    cobordismMap (value D) (cap 0 ≫ cup 0) (Submodule.Quotient.mk (Finsupp.single (cup 0) 1)) =
      D • Submodule.Quotient.mk (Finsupp.single (cup 0) 1) := by
  rw [cobordismMap_mk]
  have h : cup 0 ≫ cap 0 ≫ cup 0 = cup 1 := Hom.ext rfl rfl
  rw [h, mk_cup, pow_one]

/-- Hence, for a circle of value `2`, that cobordism does not induce the identity. -/
theorem cobordismMap_turnBack_ne_id :
    cobordismMap (value 2) (cap 0 ≫ cup 0) ≠ LinearMap.id := by
  intro h
  have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk (Finsupp.single (cup 0) 1))
  rw [cobordismMap_turnBack, LinearMap.id_apply, two_smul, add_eq_left] at h1
  exact two_ne_zero ((mk_cup_eq_zero_iff 2).1 h1)

end CircleCob

end UniversalConstruction

end UniversalConstructionSanity

end
