import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearPieces

/-!
# The classes of the coefficients of differentials

Taking classes in `H₀` of the coefficients carries the semifree module of differentials to the
linear complex, onto in each degree. An element of degree zero with vanishing classes bounds, and
one of degree one with vanishing classes is homologous to one on the generators of degree zero.

* `DerivedGeometry.FreeGenerators.chainClass`, `chainClass_chainD`;
* `DerivedGeometry.FreeGenerators.exists_chainD_eq_of_chainClass_eq_zero`,
  `DerivedGeometry.FreeGenerators.exists_sub_chainD_supported`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

/-- Over an algebra without negative degrees a homogeneous element has no coefficient at a
generator of higher degree. -/
theorem SemifreeModule.apply_eq_zero_of_generators_of_lt {k : Type u} [CommRing k]
    {A : CommDGAlgCat.{u} k} (G : FreeGenerators A) (F : SemifreeModule A.obj) {n : ℤ}
    {x : F.basis →₀ A.obj.carrier} (hx : x ∈ F.degSubgroup n) {i : F.basis} (hi : n < F.degree i) :
    x i = 0 :=
  G.eq_zero_of_neg (by omega) (hx i)

namespace FreeGenerators

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The classes of the coefficients. -/
noncomputable def chainClass : (G.Index →₀ A.obj.carrier) →+ G.LinearModule :=
  Finsupp.mapRange.addMonoidHom G.classZero.toRingHom.toAddMonoidHom

theorem chainClass_apply (x : G.Index →₀ A.obj.carrier) (i : G.Index) :
    G.chainClass x i = G.classZero (x i) := rfl

theorem chainClass_single (i : G.Index) (a : A.obj.carrier) :
    G.chainClass (Finsupp.single i a) = Finsupp.single i (G.classZero a) :=
  Finsupp.mapRange_single (hf := map_zero G.classZero) ..

theorem chainClass_smul (a : A.obj.carrier) (x : G.Index →₀ A.obj.carrier) :
    G.chainClass (a • x) = G.classZero a • G.chainClass x :=
  Finsupp.ext fun i => map_mul G.classZero a (x i)

variable [Algebra ℚ k]

/-- The differential of the semifree module of differentials on combinations. -/
noncomputable abbrev chainD : (G.Index →₀ A.obj.carrier) →+ (G.Index →₀ A.obj.carrier) :=
  SemifreeModule.extendD A.obj fun i => G.partialD (A.obj.d (G.gen i))

theorem chainD_chainD (x : G.Index →₀ A.obj.carrier) : G.chainD (G.chainD x) = 0 :=
  G.differentialsModule.extendD_extendD x

/-- Taking classes commutes with the differentials. -/
theorem chainClass_chainD (x : G.Index →₀ A.obj.carrier) :
    G.chainClass (G.chainD x) = G.linearD (G.chainClass x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    rw [SemifreeModule.extendD_single, map_add, chainClass_single, classZero_d,
      Finsupp.single_zero, zero_add, chainClass_smul, chainClass_single, linearD_single,
      Twist.twist_eq_twistPow, classZero_twistPow]
    exact congrArg (G.classZero a • ·) (Finsupp.ext fun j => G.classZero_partialD _ j)

/-- The classes of a homogeneous element are in the piece of its degree. -/
theorem chainClass_mem {d : ℕ} {x : G.Index →₀ A.obj.carrier}
    (hx : x ∈ G.differentialsModule.degSubgroup d) : G.chainClass x ∈ G.linearPiece d :=
  (G.mem_linearPiece).2 fun i hi => G.classZero_of_ne (n := d - G.degree i) (by omega) (hx i)

theorem apply_mem_deg {n m : ℤ} {x : G.Index →₀ A.obj.carrier}
    (hx : x ∈ G.differentialsModule.degSubgroup n) (i : G.Index) (h : n - G.degree i = m) :
    x i ∈ A.obj.deg m :=
  h ▸ hx i

/-- Every chain lifts. -/
theorem exists_chainClass_eq {d : ℕ} {z : G.LinearModule} (hz : z ∈ G.linearPiece d) :
    ∃ x : G.Index →₀ A.obj.carrier,
      x ∈ G.differentialsModule.degSubgroup d ∧ G.chainClass x = z := by
  choose b hb hbc using fun i => G.exists_classZero_eq (z i)
  let y : G.Index →₀ A.obj.carrier := ∑ i ∈ z.support, Finsupp.single i (b i)
  refine ⟨y, sum_mem fun i hi => ?_, ?_⟩
  · have hd : G.degree i = d := by_contra fun h =>
      Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 hz i h)
    exact G.differentialsModule.single_mem (hb i) (by simp [← hd, differentialsModule])
  · show G.chainClass (∑ i ∈ z.support, Finsupp.single i (b i)) = z
    rw [map_sum]
    simp only [chainClass_single, hbc]
    exact z.sum_single

/-- An element of degree zero with vanishing classes is a boundary. -/
theorem exists_chainD_eq_of_chainClass_eq_zero {x : G.Index →₀ A.obj.carrier}
    (hx : x ∈ G.differentialsModule.degSubgroup 0) (h : G.chainClass x = 0) :
    ∃ y : G.Index →₀ A.obj.carrier, y ∈ G.differentialsModule.degSubgroup 1 ∧
      G.chainD y = x ∧ G.chainClass y = 0 := by
  have h0 : ∀ i, 0 < G.degree i → x i = 0 := fun i hi =>
    SemifreeModule.apply_eq_zero_of_generators_of_lt G _ hx (Int.ofNat_lt.2 hi)
  have hex : ∀ i, G.degree i = 0 → ∃ c ∈ A.obj.deg 1, A.obj.d c = x i := fun i hi => by
    have hxi : x i ∈ A.obj.deg 0 := G.apply_mem_deg hx i (by simp [hi])
    exact (G.classZero_eq_zero_iff hxi).1 (DFunLike.congr_fun h i)
  choose c hc hdc using hex
  have hdeg : ∀ i ∈ x.support, G.degree i = 0 := fun i hi =>
    Nat.eq_zero_of_not_pos fun hp => Finsupp.mem_support_iff.1 hi (h0 i hp)
  let y : G.Index →₀ A.obj.carrier :=
    ∑ i ∈ x.support.attach, Finsupp.single i.1 (c i.1 (hdeg i.1 i.2))
  refine ⟨y, sum_mem fun i _ =>
    G.differentialsModule.single_mem (hc _ _) (by simp [differentialsModule, hdeg i.1 i.2]), ?_, ?_⟩
  swap
  · show G.chainClass (∑ i ∈ x.support.attach, Finsupp.single i.1 (c i.1 (hdeg i.1 i.2))) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [chainClass_single, G.classZero_of_ne one_ne_zero (hc _ _), Finsupp.single_zero]
  show G.chainD (∑ i ∈ x.support.attach, Finsupp.single i.1 (c i.1 (hdeg i.1 i.2))) = x
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((Finset.sum_attach x.support fun i => Finsupp.single i (x i)).trans x.sum_single)
  rw [SemifreeModule.extendD_single, hdc,
    show G.partialD (A.obj.d (G.gen i.1)) = 0 from Finsupp.ext fun j =>
      G.eq_zero_of_neg (by have := hdeg i.1 i.2; omega)
        (G.partialD_mem (A.obj.d_mem (G.gen_mem i.1)) j), smul_zero, add_zero]

/-- An element of degree one with vanishing classes is homologous to one on the generators of
degree zero. -/
theorem exists_sub_chainD_supported {x : G.Index →₀ A.obj.carrier}
    (hx : x ∈ G.differentialsModule.degSubgroup 1) (h : G.chainClass x = 0) :
    ∃ y : G.Index →₀ A.obj.carrier, y ∈ G.differentialsModule.degSubgroup 2 ∧
      ∀ i, G.degree i ≠ 0 → (x - G.chainD y) i = 0 := by
  classical
  have hex : ∀ i, G.degree i = 1 → ∃ c ∈ A.obj.deg 1, A.obj.d c = x i := fun i hi => by
    have hxi : x i ∈ A.obj.deg 0 := G.apply_mem_deg hx i (by simp [hi])
    exact (G.classZero_eq_zero_iff hxi).1 (DFunLike.congr_fun h i)
  choose c hc hdc using hex
  let S := x.support.filter fun i => G.degree i = 1
  have hS : ∀ i ∈ S, G.degree i = 1 := fun i hi => (Finset.mem_filter.1 hi).2
  let y : G.Index →₀ A.obj.carrier := ∑ i ∈ S.attach, Finsupp.single i.1 (c i.1 (hS i.1 i.2))
  refine ⟨y, sum_mem fun i _ =>
    G.differentialsModule.single_mem (hc _ _) (by simp [differentialsModule, hS i.1 i.2]),
    fun j hj => ?_⟩
  have hpart : ∀ i : S, G.partialD (A.obj.d (G.gen i.1)) j = 0 := fun i =>
    G.eq_zero_of_neg (by have := hS i.1 i.2; omega)
      (G.partialD_mem (A.obj.d_mem (G.gen_mem i.1)) j)
  show (x - G.chainD (∑ i ∈ S.attach, Finsupp.single i.1 (c i.1 (hS i.1 i.2)))) j = 0
  rw [Finsupp.sub_apply, map_sum, Finsupp.finsetSum_apply, sub_eq_zero]
  simp only [SemifreeModule.extendD_single, Finsupp.add_apply, Finsupp.smul_apply, hpart,
    smul_zero, add_zero, hdc, Finsupp.single_apply]
  rw [Finset.sum_attach S fun i => if i = j then x i else 0, Finset.sum_ite_eq']
  split_ifs with hjS
  · rfl
  · by_contra hxj
    refine hjS (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hxj, ?_⟩)
    by_contra h1
    exact hxj (SemifreeModule.apply_eq_zero_of_generators_of_lt G _ hx
      (show (1 : ℤ) < G.degree j by omega))

end FreeGenerators

end DerivedGeometry
