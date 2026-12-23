/-
Invariant natural families of functions are determined by their values at closed points.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Natural families of functions which only see the reduced points

Let `F` be a functor on commutative algebras over a perfect field `k` and let `f` attach to each
point of `F` on an algebra `A` of finite type an element of `A`, naturally in `A`, so that two
points with the same restriction to the reduced quotient get the same element. Modulo a power
of a maximal ideal `m` the element at `x` is the separable lift of the value at the closed point
`x mod m`, so it satisfies every polynomial of that value, and it is the constant `c` as soon as
all values at the points in finite extensions of `k` are `c`.

## Main results

* `DerivedGeometry.HorizontalFamily.exists_notMem_mul_aeval_eq_zero`: near a maximal ideal the
  element satisfies every polynomial that kills its value at the closed point.
* `DerivedGeometry.HorizontalFamily.eq_algebraMap_of_forall_field`: a family which is constant on
  the points in finite extensions is constant.
-/

universe u v

open CategoryTheory Polynomial

namespace DerivedGeometry.HorizontalFamily

variable {k : Type u} [Field k] [PerfectField k] {F : CommAlgCat.{u} k ⥤ Type v}
  {f : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A], F.obj A → A}

/-- An element of a Noetherian ring which lies in all powers of a maximal ideal is killed by an
element outside of that ideal. -/
theorem exists_notMem_mul_eq_zero {A : Type u} [CommRing A] [IsNoetherianRing A] {m : Ideal A}
    (hm : m ≠ ⊤) {a : A} (ha : ∀ n, a ∈ m ^ n) : ∃ s, s ∉ m ∧ s * a = 0 := by
  have h : a ∈ (⨅ n : ℕ, m ^ n • ⊤ : Submodule A A) := by
    simpa [Submodule.mem_iInf] using ha
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m a).mp h
  refine ⟨1 - r, fun h1 => hm ((Ideal.eq_top_iff_one m).mpr ?_), ?_⟩
  · simpa using add_mem h1 r.2
  · simp only [smul_eq_mul] at hr
    rw [sub_mul, one_mul, hr, sub_self]

/-- The point `x` pushed to the residue field of a maximal ideal. -/
abbrev residue (A : CommAlgCat.{u} k) (m : Ideal A) : A ⟶ CommAlgCat.of k (A ⧸ m) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)

variable (hnat : ∀ (A B : CommAlgCat.{u} k) [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (φ : A ⟶ B) (x : F.obj A), f B (F.map φ x) = φ.hom (f A x))
  (hcongr : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A] (x y : F.obj A),
    F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical A))) x =
      F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical A))) y → f A x = f A y)

include hnat hcongr in
/-- A polynomial over `k` which kills the value of the family at the closed point of `x` at a
maximal ideal `m` kills the element at `x` after multiplying by some element outside of `m`. -/
theorem exists_notMem_mul_aeval_eq_zero (A : CommAlgCat.{u} k) [Algebra.FiniteType k A]
    (x : F.obj A) (m : Ideal A) [m.IsMaximal] (P : k[X])
    (hP : aeval (f (CommAlgCat.of k (A ⧸ m)) (F.map (residue A m) x)) P = 0) :
    ∃ s : A, s ∉ m ∧ s * aeval (f A x) P = 0 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsSeparable k (A ⧸ m) := inferInstance
  have : Algebra.FormallyEtale k (A ⧸ m) := Algebra.FormallyEtale.of_isSeparable k (A ⧸ m)
  refine exists_notMem_mul_eq_zero (Ideal.IsMaximal.ne_top ‹_›) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- the truncation `B` and its map `ρ` onto the residue field
  let B : CommAlgCat.{u} k := CommAlgCat.of k (A ⧸ m ^ n)
  let π : A →ₐ[k] A ⧸ m ^ n := Ideal.Quotient.mkₐ k (m ^ n)
  let ρ : (A ⧸ m ^ n) →ₐ[k] A ⧸ m := Ideal.Quotient.factorₐ k (Ideal.pow_le_self hn.ne')
  have hρπ : ρ.comp π = Ideal.Quotient.mkₐ k m := by ext a; rfl
  have hsurj : Function.Surjective ρ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨π a, DFunLike.congr_fun hρπ a⟩
  have hker : IsNilpotent (RingHom.ker ρ.toRingHom) := by
    refine ⟨n, ?_⟩
    have hle : RingHom.ker ρ.toRingHom ≤ m.map (Ideal.Quotient.mk (m ^ n)) := by
      intro b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    have := Ideal.pow_right_mono hle n
    rw [← Ideal.map_pow, Ideal.map_quotient_self] at this
    exact le_bot_iff.mp this
  let s : (A ⧸ m) →ₐ[k] A ⧸ m ^ n :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (A ⧸ m)) ρ hsurj hker
  have hρs : ρ.comp s = AlgHom.id k (A ⧸ m) :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  have hred : Ideal.Quotient.mkₐ k (nilradical (A ⧸ m ^ n)) =
      (Ideal.Quotient.mkₐ k (nilradical (A ⧸ m ^ n))).comp (s.comp ρ) := by
    ext b
    refine Ideal.Quotient.eq.mpr ?_
    have hb : b - s (ρ b) ∈ RingHom.ker ρ.toRingHom := by
      have := DFunLike.congr_fun hρs (ρ b)
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
      simp [RingHom.mem_ker, this]
    obtain ⟨j, hj⟩ := hker
    have hbj := Ideal.pow_mem_pow hb j
    rw [hj] at hbj
    exact mem_nilradical.mpr ⟨j, by simpa using hbj⟩
  -- the two points of `B` have the same reduction
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  let y : F.obj B := F.map (CommAlgCat.ofHom π) x
  have hy : f B y = f B (F.map (CommAlgCat.ofHom (s.comp ρ)) y) := by
    refine hcongr B _ _ ?_
    conv_rhs => rw [← comp_apply, ← F.map_comp, ← CommAlgCat.ofHom_comp, ← hred]
  have hB : π (f A x) = s (f (CommAlgCat.of k (A ⧸ m)) (F.map (residue A m) x)) := by
    have h1 : f B y = π (f A x) := hnat A B (CommAlgCat.ofHom π) x
    have h2 : f B (F.map (CommAlgCat.ofHom (s.comp ρ)) y) =
        s (f (CommAlgCat.of k (A ⧸ m)) (F.map (CommAlgCat.ofHom (X := A ⧸ m ^ n) ρ) y)) := by
      rw [CommAlgCat.ofHom_comp, F.map_comp, comp_apply]
      exact hnat (CommAlgCat.of k (A ⧸ m)) B (CommAlgCat.ofHom s) _
    have h3 : F.map (CommAlgCat.ofHom (X := A ⧸ m ^ n) ρ) y = F.map (residue A m) x := by
      rw [← comp_apply, ← F.map_comp, ← CommAlgCat.ofHom_comp, hρπ]
    rw [← h1, hy, h2, h3]
  have : π (aeval (f A x) P) = 0 := by
    rw [← aeval_algHom_apply, hB, aeval_algHom_apply, hP, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

include hnat hcongr in
/-- A family whose values at all points in finite field extensions of `k` are the constant `c` is
the constant `c`. -/
theorem eq_algebraMap_of_forall_field {c : k}
    (hc : ∀ (L : CommAlgCat.{u} k) [Algebra.FiniteType k L], IsField L → ∀ x : F.obj L,
      f L x = algebraMap k L c)
    (A : CommAlgCat.{u} k) [Algebra.FiniteType k A] (x : F.obj A) : f A x = algebraMap k A c := by
  refine sub_eq_zero.mp (eq_zero_of_localization (R := A) _ fun m hm => ?_)
  obtain ⟨s, hs, hsa⟩ := exists_notMem_mul_aeval_eq_zero hnat hcongr A x m (Polynomial.X - C c)
    (by
      rw [hc (CommAlgCat.of k (A ⧸ m))
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient m |>.mp hm)]
      simp)
  rw [IsLocalization.map_eq_zero_iff m.primeCompl]
  exact ⟨⟨s, hs⟩, by simpa using hsa⟩

end DerivedGeometry.HorizontalFamily
