/-
The prefactorization algebra of a growing family of commutative dg algebras of elements.
-/
import Canon.FieldTheory.P0Algebra
import Canon.FieldTheory.WeissDescent

/-!
# Prefactorization algebras of elements

Commutative dg algebras `S U`, cut out of one module and growing with the open `U`, form a
prefactorization algebra with inclusions as extension maps: the products of disjoint opens are
the products of the extensions.

## Main results

* `IsCommDGAlgebraOn.mul_add`, `IsCommDGAlgebraOn.mul_smul`: linearity in the second factor.
* `IsCommDGAlgebraOn.exists_isAlgebraOfElements`: the prefactorization algebra.
-/

open CategoryTheory TopologicalSpace

universe u v w

namespace IsCommDGAlgebraOn

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] {S : ℤ → Set V}
  {one : V} {mul : V → V → V} {d : V → V}

/-- The product is additive in the second factor. -/
theorem mul_add (h : IsCommDGAlgebraOn R S one mul d) {p q : ℤ} {a b b' : V} (ha : a ∈ S p)
    (hb : b ∈ S q) (hb' : b' ∈ S q) : mul a (b + b') = mul a b + mul a b' := by
  rw [h.mul_comm p q a ha _ (h.add_mem q b hb b' hb'), h.add_mul q p b hb b' hb' a ha, smul_add,
    ← h.mul_comm p q a ha b hb, ← h.mul_comm p q a ha b' hb']

/-- The product commutes with scalars in the second factor. -/
theorem mul_smul (h : IsCommDGAlgebraOn R S one mul d) {p q : ℤ} (c : R) {a b : V} (ha : a ∈ S p)
    (hb : b ∈ S q) : mul a (c • b) = c • mul a b := by
  rw [h.mul_comm p q a ha _ (h.smul_mem q c b hb), h.smul_mul q p c b hb a ha, smul_comm,
    ← h.mul_comm p q a ha b hb]

/-- The piece of degree `p` as a submodule. -/
def piece (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) : Submodule R V where
  carrier := S p
  add_mem' ha hb := h.add_mem p _ ha _ hb
  zero_mem' := h.zero_mem p
  smul_mem' c _ ha := h.smul_mem p c _ ha

/-- The complex of the pieces. -/
def complex (h : IsCommDGAlgebraOn R S one mul d) : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of R (h.piece p))
    (fun p => ModuleCat.ofHom
      { toFun := fun a => (⟨d a.1, h.d_mem p a.1 a.2⟩ : h.piece (p + 1))
        map_add' := fun a b => Subtype.ext (h.d_add p a.1 a.2 b.1 b.2)
        map_smul' := fun c a => Subtype.ext (h.d_smul p c a.1 a.2) })
    fun p => by ext a; exact h.d_d p a.1 a.2

/-- The differential of the complex is `d`. -/
theorem complex_d (h : IsCommDGAlgebraOn R S one mul d) (p : ℤ) (a : h.piece p) :
    Subtype.val (show h.piece (p + 1) from h.complex.d p (p + 1) a) = d a.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

variable {X : Type w} [TopologicalSpace X] {S : Opens X → ℤ → Set V}

/-- **The prefactorization algebra of the elements**: the products of disjoint opens are the
products of the extensions, and those of finite families their iterates from the right. -/
theorem exists_isAlgebraOfElements (h : ∀ U, IsCommDGAlgebraOn R (S U) one mul d)
    (hmono : ∀ {U W : Opens X}, U ≤ W → ∀ p, S U p ⊆ S W p) :
    ∃ (F : PrefactorizationAlgebra.{v} R X) (e : ∀ U p, (F.obj U).X p →ₗ[R] V),
      F.IsAlgebraOfElements e S one mul d ∧
        ∀ (k : ℕ) (U : Fin k → Opens X) (W : Opens X) (hU : ∀ i, U i ≤ W)
          (hd : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
          (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
          e W r (F.prod U hU hd hr a) =
            (List.ofFn fun i => e (U i) (p i) (a i)).foldr mul one := by
  have hm : ∀ {U W : Opens X} (hU : U ≤ W) {p : ℤ} (a : (h U).piece p), a.1 ∈ S W p :=
    fun hU p a => hmono hU p a.2
  let F : PrefactorizationAlgebra.{v} R X :=
    { obj := fun U => (h U).complex
      extend := fun {U W} hU =>
        { f := fun p => ModuleCat.ofHom
            (Submodule.inclusion (p := (h U).piece p) (p' := (h W).piece p) (hmono hU p))
          comm' := fun i j hij => by
            obtain rfl : i + 1 = j := hij
            ext a
            exact Subtype.ext (((h W).complex_d i _).trans ((h U).complex_d i a).symm) }
      extend_refl := fun U => by ext p a; rfl
      extend_trans := fun h h' => by ext p a; rfl
      mul := fun {U U' W} hU hU' _ {p q r} hr => LinearMap.mk₂ R
        (fun (a : (h U).piece p) (b : (h U').piece q) =>
          (⟨mul a.1 b.1, hr ▸ (h W).mul_mem p q a.1 (hm hU a) b.1 (hm hU' b)⟩ : (h W).piece r))
        (fun a a' b => Subtype.ext
          ((h W).add_mul p q a.1 (hm hU a) a'.1 (hm hU a') b.1 (hm hU' b)))
        (fun c a b => Subtype.ext ((h W).smul_mul p q c a.1 (hm hU a) b.1 (hm hU' b)))
        (fun a b b' => Subtype.ext ((h W).mul_add (hm hU a) (hm hU' b) (hm hU' b')))
        (fun c a b => Subtype.ext ((h W).mul_smul c (hm hU a) (hm hU' b)))
      one := ⟨one, (h ⊥).one_mem⟩
      d_mul := fun {U U' W} hU hU' _ {p q r} hr a b => by
        refine Subtype.ext (((h W).complex_d r _).trans ?_)
        refine ((h W).d_mul p q a.1 (hm hU a) b.1 (hm hU' b)).trans ?_
        rw [← (h U).complex_d p a, ← (h U').complex_d q b]
        rfl
      extend_mul := by intros; rfl
      mul_extend := by intros; rfl
      mul_comm := fun {U U' W} hU hU' _ {p q r} hr a b =>
        Subtype.ext ((h W).mul_comm p q a.1 (hm hU a) b.1 (hm hU' b))
      mul_assoc := by
        intro U U' W S₁ S₂ T hU hU' _ hV' hW _ hS hWT _ hUT hS' _ p q r pq qr t hpq hqr ht a b c
        exact Subtype.ext ((h T).mul_assoc p q r a.1 (hm hUT a) b.1 (hm (hV'.trans hS') b)
          c.1 (hm hWT c))
      one_mul := fun {U W} hU {p} a =>
        Subtype.ext ((h W).one_mul p a.1 (hm hU a)) }
  refine ⟨F, fun U p => ((h U).piece p).subtype,
    ⟨fun U p => Subtype.val_injective, fun U p => Subtype.range_coe, fun {U W} hU p a => rfl,
      fun U p a => (h U).complex_d p a, fun {U U' W} hU hU' _ {p q r} hr a b => rfl, rfl⟩,
    fun k => ?_⟩
  induction k with
  | zero =>
    intro U W hU hd p r hr a
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    simp only [PrefactorizationAlgebra.prod, List.ofFn_zero, List.foldr_nil]
    rfl
  | succ k ih =>
    intro U W hU hd p r hr a
    simp only [PrefactorizationAlgebra.prod, List.ofFn_succ, List.foldr_cons]
    exact congrArg (mul (a 0).1) (ih _ _ _ _ _ _ _ fun i => a i.succ)

end IsCommDGAlgebraOn
