import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

universe u

namespace Aliases.AlgebraE

/-- An alternating bilinear map satisfying the Jacobi identity is antisymmetric and satisfies
the Leibniz form of the Jacobi identity used by `LieRing`. -/
lemma leibniz_of_alternating {k g : Type*} [CommRing k] [AddCommGroup g] [Module k g]
    (B : g →ₗ[k] g →ₗ[k] g) (halt : ∀ x, B x x = 0)
    (hjac : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) (x y z : g) :
    B x (B y z) = B (B x y) z + B y (B x z) := by
  have anti : ∀ a b, B a b = -B b a := fun a b => by
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have e1 : B x (B y z) = -B (B y z) x := anti _ _
  have e2 : B y (B x z) = B (B z x) y := by
    rw [anti y (B x z), anti x z, map_neg, LinearMap.neg_apply, neg_neg]
  rw [e1, e2, ← sub_eq_zero, ← neg_eq_zero]
  convert hjac x y z using 1
  abel

/-- Mathlib's `LieRing` and `LieAlgebra` carry exactly the source's data: a `k`-bilinear
bracket with `[x,x] = 0` and the cyclic Jacobi identity; such a bracket on a `k`-module is a
Mathlib Lie algebra on the same additive group, scalars and bracket, and conversely.
The source's definition is restated below: a bilinear map `B`
with `B x x = 0` and `B (B x y) z + B (B y z) x + B (B z x) y = 0` is the same thing as a
`LieRing` and `LieAlgebra` structure on `g` with the given addition and scalar multiplication.
Catalogue: nt-def-lie-algebra. -/
theorem lieAlgebra_iff_source {k g : Type*} [CommRing k] [AddCommGroup g] [Module k g]
    (B : g →ₗ[k] g →ₗ[k] g) :
    ((∀ x, B x x = 0) ∧ ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) ↔
      ∃ (L : LieRing g) (A : @LieAlgebra k g _ L), L.toAddCommGroup = ‹AddCommGroup g› ∧
        (∀ (c : k) (x : g), A.toSMul.smul c x = c • x) ∧
        ∀ x y, L.toBracket.bracket x y = B x y := by
  constructor
  · rintro ⟨halt, hjac⟩
    let L : LieRing g :=
      { (‹AddCommGroup g›) with
        bracket := fun x y => B x y
        add_lie := fun x y z => by simp
        lie_add := fun x y z => by simp
        lie_self := halt
        leibniz_lie := leibniz_of_alternating B halt hjac }
    let A : @LieAlgebra k g _ L :=
      { (‹Module k g›) with lie_smul := fun c x y => (B x).map_smul c y }
    exact ⟨L, A, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨L, A, hL, -, hB⟩
    subst hL
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [← hB]; exact lie_self x
    · simp only [← hB]
      change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
      have h := lie_jacobi z x y
      rw [← lie_skew z ⁅x, y⁆, ← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆] at h
      rw [← neg_eq_zero, ← h]
      abel

/-- The morphisms of the source (module maps preserving the bracket) are exactly Mathlib's
`LieHom`s: a linear map underlies a `LieHom` iff it preserves brackets.
The theorem below is a restatement of the source's definition.
Catalogue: nt-def-lie-algebra. -/
theorem lieHom_iff_map_lie {k g h : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    [LieRing h] [LieAlgebra k h] (f : g →ₗ[k] h) :
    (∃ φ : g →ₗ⁅k⁆ h, (φ : g →ₗ[k] h) = f) ↔ ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  constructor
  · rintro ⟨φ, rfl⟩ x y
    exact φ.map_lie x y
  · intro hf
    exact ⟨{ f with map_lie' := fun {x y} => hf x y }, rfl⟩

/-- Over a ring where `2` is a unit, Mathlib's `LieRing`/`LieAlgebra` on a module agree with the
source's form: a bilinear, antisymmetric bracket satisfying
`[x,[y,z]] + [y,[z,x]] + [z,[x,y]] = 0`.
The source's definition is restated below: for a bilinear
map `B`, antisymmetry together with this Jacobi identity is the same thing as a `LieRing` and
`LieAlgebra` structure on `g` with the given addition and scalar multiplication.
Catalogue: rt-def-lie-algebra. -/
theorem lieAlgebra_iff_antisymm_jacobi {k g : Type*} [CommRing k] [AddCommGroup g] [Module k g]
    (h2 : IsUnit (2 : k)) (B : g →ₗ[k] g →ₗ[k] g) :
    ((∀ x y, B x y = -B y x) ∧ ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0) ↔
      ∃ (L : LieRing g) (A : @LieAlgebra k g _ L), L.toAddCommGroup = ‹AddCommGroup g› ∧
        (∀ (c : k) (x : g), A.toSMul.smul c x = c • x) ∧
        ∀ x y, L.toBracket.bracket x y = B x y := by
  rw [← lieAlgebra_iff_source]
  constructor
  · rintro ⟨anti, hjac⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · have h : (2 : k) • B x x = 0 := by
        rw [two_smul]; nth_rewrite 1 [anti x x]; exact neg_add_cancel _
      exact (h2.smul_eq_zero).mp h
    · rw [anti (B x y) z, anti (B y z) x, anti (B z x) y, ← neg_eq_zero, ← hjac x y z]
      abel
  · rintro ⟨halt, hjac⟩
    have anti : ∀ a b, B a b = -B b a := fun a b => by
      have h := halt (a + b)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨anti, fun x y z => ?_⟩
    rw [anti x (B y z), anti y (B z x), anti z (B x y), ← neg_eq_zero, ← hjac y z x]
    abel

/-- Mathlib's `LieAlgebra.ad k g x` is the linear map `y ↦ [x, y]`: an endomorphism equals it
iff it sends every `y` to `[x, y]`.
The adjoint map `ad x` is bracketing with `x` on the left.
Catalogue: qt-def-adjoint-map-ad-x. -/
theorem ad_eq_iff {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] (x : g)
    (f : Module.End k g) : LieAlgebra.ad k g x = f ↔ ∀ y, f y = ⁅x, y⁆ := by
  constructor
  · rintro rfl y
    rw [LieAlgebra.ad_apply]
  · intro hf
    ext y
    rw [hf, LieAlgebra.ad_apply]

/-- Commutator value in `2 × 2` integer matrices: `[E₁₂, E₂₁] = E₁₁ - E₂₂`. -/
lemma matrix_commutator_value :
    letI : LieRing (Matrix (Fin 2) (Fin 2) ℤ) := LieRing.ofAssociativeRing
    ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ), !![0, 0; 1, 0]⁆ =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Textbook value: in `gl₂(ℤ)`, `ad_{E₁₂}(E₂₁) = E₁₁ - E₂₂` (the sign fixes `ad_x = [x, ·]`).
Catalogue: qt-def-adjoint-map-ad-x. -/
theorem ad_eq_iff_value :
    letI : LieRing (Matrix (Fin 2) (Fin 2) ℤ) := LieRing.ofAssociativeRing
    LieAlgebra.ad ℤ (Matrix (Fin 2) (Fin 2) ℤ) !![0, 1; 0, 0] !![0, 0; 1, 0] =
      !![1, 0; 0, -1] := by
  rw [LieAlgebra.ad_apply]
  exact matrix_commutator_value

/-- Mathlib's `LieAlgebra.IsSimple` is, clause by clause, the source's definition: not abelian,
and every ideal is `0` or the whole algebra.
The source defines a simple Lie algebra as a non-abelian Lie algebra whose only ideals are `0`
and the whole algebra.
Catalogue: qt-def-simple-lie-algebra. -/
theorem isSimple_iff_source {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] :
    LieAlgebra.IsSimple k g ↔ ¬IsLieAbelian g ∧ ∀ I : LieIdeal k g, I = ⊥ ∨ I = ⊤ :=
  ⟨fun h => ⟨h.non_abelian, h.eq_bot_or_eq_top⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Textbook value: a field, as a one-dimensional (abelian) Lie algebra over itself, is not
simple, although its only ideals are `0` and itself.
Catalogue: qt-def-simple-lie-algebra. -/
theorem isSimple_iff_source_value (k : Type*) [Field k] :
    letI : LieRing k := LieRing.ofAssociativeRing
    ¬LieAlgebra.IsSimple k k := fun h =>
  h.non_abelian (isMulCommutative_iff_isLieAbelian.mp inferInstance)

open DirectSum in
/-- A direct sum of simple Lie algebras over a field of characteristic zero, in finite
dimension, is semisimple in Mathlib's sense. -/
lemma isSemisimple_of_equiv_directSum {K g ι : Type*} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] {L : ι → Type*} [∀ i, LieRing (L i)]
    [∀ i, LieAlgebra K (L i)] [∀ i, LieAlgebra.IsSimple K (L i)] (e : g ≃ₗ⁅K⁆ ⨁ i, L i) :
    LieAlgebra.IsSemisimple K g := by
  classical
  have : LieAlgebra.HasTrivialRadical K g := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro J hJ
    rw [eq_bot_iff]
    intro x hx
    have hi : ∀ i, e x i = 0 := by
      intro i
      let f : g →ₗ⁅K⁆ L i := (DirectSum.lieAlgebraComponent K ι L i).comp (e : g →ₗ⁅K⁆ _)
      have hs : Function.Surjective f := fun y => ⟨e.symm (DirectSum.of L i y), by
        show (e (e.symm (DirectSum.of L i y))) i = y
        simp⟩
      have hab : IsLieAbelian (J.map f) := by
        constructor
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨a', rfl⟩ := LieIdeal.mem_map_of_surjective hs ha
        obtain ⟨b', rfl⟩ := LieIdeal.mem_map_of_surjective hs hb
        ext
        show ⁅f a', f b'⁆ = 0
        have h0 : ⁅(a' : g), (b' : g)⁆ = 0 := by
          simpa using congrArg Subtype.val (trivial_lie_zero J J a' b')
        rw [← LieHom.map_lie, h0, map_zero]
      have hb := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable (J.map f)
      have hmem : f x ∈ J.map f := LieIdeal.mem_map hx
      rw [hb] at hmem
      rw [DirectSum.apply_eq_component K]
      simpa [f] using hmem
    have : e x = 0 := by ext i; simpa using hi i
    simpa using e.injective (this.trans (map_zero e).symm)
  infer_instance

open DirectSum in
/-- Over a field of characteristic zero, for finite-dimensional `g`, Mathlib's
`LieAlgebra.IsSemisimple` holds iff `g` is isomorphic to a finite direct sum of simple Lie
algebras (the summands are the atoms of the ideal lattice).
This characterises semisimple Lie algebras as direct sums of simple Lie
algebras.
Catalogue: qt-def-semisimple-lie-algebra. -/
theorem isSemisimple_iff_directSum {K : Type*} {g : Type u} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] :
    LieAlgebra.IsSemisimple K g ↔
      ∃ (ι : Type u) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, LieRing (L i))
        (_ : ∀ i, LieAlgebra K (L i)), (∀ i, LieAlgebra.IsSimple K (L i)) ∧
          Nonempty (g ≃ₗ⁅K⁆ ⨁ i, L i) := by
  constructor
  · intro h
    classical
    let ι := {I : LieIdeal K g // IsAtom I}
    have hind : iSupIndep (fun i : ι => (i.1 : LieIdeal K g)) :=
      fun i => (h.sSupIndep_isAtom i.2).mono_right
        (iSup₂_le fun j hj => le_sSup (show j.1 ∈ {I : LieIdeal K g | IsAtom I} \ {i.1} from
          ⟨j.2, fun hji => hj (Subtype.ext hji)⟩))
    have htop : ⨆ i : ι, (i.1 : LieIdeal K g) = ⊤ := by
      exact (sSup_eq_iSup' _).symm.trans h.sSup_atoms_eq_top
    have hf : Pairwise fun (i j : ι) => ∀ (x : i.1) (y : j.1),
        ⁅(i.1 : LieIdeal K g).incl x, (j.1 : LieIdeal K g).incl y⁆ = 0 := by
      intro i j hij x y
      have hd := hind.pairwiseDisjoint hij
      have h1 : ⁅(x : g), (y : g)⁆ ∈ i.1 := lie_mem_left K g i.1 _ _ x.2
      have h2 : ⁅(x : g), (y : g)⁆ ∈ j.1 := LieSubmodule.lie_mem _ y.2
      have h3 := hd.le_bot ⟨h1, h2⟩
      exact (LieSubmodule.mem_bot _).mp h3
    let φ := DirectSum.toLieAlgebra (L := fun i : ι => (i.1 : LieIdeal K g)) g
      (fun i => (i.1 : LieIdeal K g).incl) hf
    have hint : DirectSum.IsInternal (fun i : ι => ((i.1 : LieIdeal K g) : Submodule K g)) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (LieSubmodule.iSupIndep_toSubmodule.mpr hind)
        (LieSubmodule.iSup_toSubmodule_eq_top.mpr htop)
    have hbij : Function.Bijective φ := by
      exact hint
    exact ⟨ι, WellFoundedGT.finite_of_iSupIndep hind (fun i => i.2.1), fun i => i.1,
      fun i => inferInstance, fun i => inferInstance,
      fun i => h.isSimple_of_isAtom i.1 i.2, ⟨(LieEquiv.ofBijective φ hbij).symm⟩⟩
  · rintro ⟨ι, _, L, _, _, hL, ⟨e⟩⟩
    exact isSemisimple_of_equiv_directSum e

open DirectSum in
/-- Textbook value: for a simple Lie algebra `L` (e.g. `sl₂`), `L ⊕ L` is semisimple but not
simple, which separates semisimplicity from simplicity.
Catalogue: qt-def-semisimple-lie-algebra. -/
theorem isSemisimple_iff_directSum_value {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L] :
    LieAlgebra.IsSemisimple K (⨁ _ : Fin 2, L) ∧ ¬LieAlgebra.IsSimple K (⨁ _ : Fin 2, L) := by
  classical
  have : FiniteDimensional K (⨁ _ : Fin 2, L) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype K (Fin 2) fun _ => L).symm
  refine ⟨isSemisimple_of_equiv_directSum (LieEquiv.refl), fun hs => ?_⟩
  have := LieAlgebra.IsSimple.nontrivial K (L := L)
  obtain ⟨y, hy⟩ := exists_ne (0 : L)
  let I := (DirectSum.lieAlgebraComponent K (Fin 2) (fun _ => L) 0).ker
  rcases IsSimpleOrder.eq_bot_or_eq_top I with h | h
  · have hm : DirectSum.of (fun _ : Fin 2 => L) 1 y ∈ I := by
      rw [LieHom.mem_ker, DirectSum.lieAlgebraComponent_apply, ← DirectSum.apply_eq_component K]
      exact DirectSum.of_eq_of_ne _ _ _ (by decide)
    rw [h, LieSubmodule.mem_bot] at hm
    exact hy (by simpa using congrArg (fun z => z 1) hm)
  · have hm : DirectSum.of (fun _ : Fin 2 => L) 0 y ∈ I := h ▸ LieSubmodule.mem_top _
    rw [LieHom.mem_ker, DirectSum.lieAlgebraComponent_apply, ← DirectSum.apply_eq_component K]
      at hm
    exact hy (by simpa using hm)

/-- A Lie homomorphism into an associative algebra in the source's sense (a module map with
`φ[x,y] = φ(x)φ(y) - φ(y)φ(x)`) is exactly a Mathlib `LieHom` into the commutator Lie algebra.
Such a homomorphism is a linear map turning the bracket into
the commutator.
Catalogue: ht-def-lie-algebra-homomorphism. -/
theorem lieHom_iff_commutator {A n B : Type*} [CommRing A] [LieRing n] [LieAlgebra A n] [Ring B]
    [Algebra A B] :
    letI : LieRing B := LieRing.ofAssociativeRing
    ∀ f : n →ₗ[A] B,
      (∃ φ : n →ₗ⁅A⁆ B, (φ : n →ₗ[A] B) = f) ↔ ∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x := by
  let _i : LieRing B := LieRing.ofAssociativeRing
  intro f
  rw [lieHom_iff_map_lie]
  simp only [LieRing.of_associative_ring_bracket]

/-- Mathlib's `LieRing.ofAssociativeRing` has bracket `h₁h₂ - h₂h₁` and, with
`LieAlgebra.ofAssociativeAlgebra`, this bracket is `A`-bilinear on the underlying module of `B`.
This makes an associative algebra into a Lie algebra via the commutator
bracket.
Catalogue: ht-def-commutator-lie-algebra. -/
theorem commutator_lieAlgebra {A B : Type*} [CommRing A] [Ring B] [Algebra A B] :
    letI : LieRing B := LieRing.ofAssociativeRing
    letI : LieAlgebra A B := LieAlgebra.ofAssociativeAlgebra
    (∀ x y : B, ⁅x, y⁆ = x * y - y * x) ∧
      ∀ (c : A) (x y : B), ⁅c • x, y⁆ = c • ⁅x, y⁆ ∧ ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  let _i : LieRing B := LieRing.ofAssociativeRing
  exact ⟨LieRing.of_associative_ring_bracket, fun c x y => ⟨smul_lie c x y, lie_smul c x y⟩⟩

/-- Textbook value: in `gl₂(ℤ)` the commutator bracket gives `[E₁₂, E₂₁] = E₁₁ - E₂₂`, not the
product `E₁₁`.
Catalogue: ht-def-commutator-lie-algebra. -/
theorem commutator_lieAlgebra_value :
    letI : LieRing (Matrix (Fin 2) (Fin 2) ℤ) := LieRing.ofAssociativeRing
    ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ), !![0, 0; 1, 0]⁆ =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) :=
  matrix_commutator_value

/-- A submodule underlies a Mathlib `LieIdeal` iff it is stable under bracketing with arbitrary
elements of the algebra.
Here an ideal is a subspace `I` with `[x, y] ∈ I` for all `x` in
the algebra and `y ∈ I`.
Catalogue: qt-def-lie-ideal. -/
theorem lieIdeal_iff_source {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (p : Submodule k g) :
    (∃ I : LieIdeal k g, (I : Submodule k g) = p) ↔ ∀ x y : g, y ∈ p → ⁅x, y⁆ ∈ p := by
  constructor
  · rintro ⟨I, rfl⟩ x y hy
    exact I.lie_mem hy
  · intro h
    exact ⟨{ p with lie_mem := fun {x m} hm => h x m hm }, rfl⟩

/-- A submodule underlies a Mathlib `LieSubalgebra` iff it is closed under the bracket.
A Lie subalgebra is a subspace closed under the bracket.
Catalogue: qt-def-lie-subalgebra. -/
theorem lieSubalgebra_iff_source {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (p : Submodule k g) :
    (∃ K : LieSubalgebra k g, K.toSubmodule = p) ↔ ∀ x y, x ∈ p → y ∈ p → ⁅x, y⁆ ∈ p := by
  constructor
  · rintro ⟨K, rfl⟩ x y hx hy
    exact K.lie_mem' hx hy
  · intro h
    exact ⟨{ p with lie_mem' := fun {x y} hx hy => h x y hx hy }, rfl⟩

/-- A linear map `π : g → End V` is the action map `LieModule.toEnd` of a Mathlib
`LieRingModule`/`LieModule` structure on `V` iff `π[x,y] = π(x)π(y) - π(y)π(x)`.
A representation of a Lie algebra is defined as a linear map into
`End V` sending the bracket to the commutator.
Catalogue: rt-def-representation-lie-algebra. -/
theorem lieModule_iff_source {k g V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] (π : g →ₗ[k] Module.End k V) :
    (∃ (_ : LieRingModule g V) (_ : LieModule k g V),
        (LieModule.toEnd k g V : g →ₗ[k] Module.End k V) = π) ↔
      ∀ x y, π ⁅x, y⁆ = π x * π y - π y * π x := by
  constructor
  · rintro ⟨M, hM, hπ⟩ x y
    subst hπ
    ext v
    simp
  · intro h
    let M : LieRingModule g V :=
      { bracket := fun x v => π x v
        add_lie := fun x y v => by simp
        lie_add := fun x v w => by simp
        leibniz_lie := fun x y v => by
          show π x (π y v) = π ⁅x, y⁆ v + π y (π x v)
          rw [h]; simp }
    have hM : LieModule k g V :=
      ⟨fun t x v => by show π (t • x) v = t • π x v; simp,
        fun t x v => by show π x (t • v) = t • π x v; simp⟩
    exact ⟨M, hM, LinearMap.ext fun x => LinearMap.ext fun v => rfl⟩

/-- Textbook value: on `TrivialLieModule` every `x` acts by `LieModule.toEnd` as `0`, the trivial
representation `π = 0`.
Catalogue: rt-def-representation-lie-algebra. -/
theorem lieModule_iff_source_value {k g V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] (x : g) :
    LieModule.toEnd k g (TrivialLieModule k g V) x = 0 := by
  ext v
  rfl

end Aliases.AlgebraE
