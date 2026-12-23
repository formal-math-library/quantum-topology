/-
Degrees of the classes of cycles among two-chains of vectors modulo cycles of degree zero.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.DegreeClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linearise

/-!
# Degrees of classes of cycles

Among the classes of two-chains of vectors those of cycles are told apart by the degree.  The
classes on cylinders of two families with the same ends differ by one of them, and the negation
and linear maps change the degree by the sign of the determinant.

## Main definitions

* `Canon.FieldDegree.HasDegree`: the class of a cycle of a degree.

## Main results

* `Canon.FieldDegree.exists_hasDegree_cylinderClass_sub`
* `Canon.FieldDegree.HasDegree.linearClass`: the image under a linear map.
-/

noncomputable section

open Set

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The class is that of a cycle of nonzero vectors of degree `n`. -/
def HasDegree (x : DegreeClass) (n : ℤ) : Prop :=
  ∃ c ∈ chainsWithin ({0}ᶜ : Set E3) 2, singularBoundary E3 1 c = 0 ∧ sphereDegree c = n ∧
    degreeClass c = x

namespace HasDegree

variable {x y : DegreeClass} {m n : ℤ}

theorem zero : HasDegree 0 0 := ⟨0, zero_mem _, map_zero _, sphereDegree_zero, rfl⟩

theorem add (hx : HasDegree x m) (hy : HasDegree y n) : HasDegree (x + y) (m + n) := by
  obtain ⟨c, hc, hc0, rfl, rfl⟩ := hx
  obtain ⟨d, hd, hd0, rfl, rfl⟩ := hy
  exact ⟨c + d, add_mem hc hd, by rw [map_add, hc0, hd0, add_zero],
    sphereDegree_add hc hc0 hd hd0, rfl⟩

theorem neg (hx : HasDegree x m) : HasDegree (-x) (-m) := by
  obtain ⟨c, hc, hc0, rfl, rfl⟩ := hx
  exact ⟨-c, neg_mem hc, by rw [map_neg, hc0, neg_zero], sphereDegree_neg hc hc0, rfl⟩

theorem sub (hx : HasDegree x m) (hy : HasDegree y n) : HasDegree (x - y) (m - n) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → DegreeClass} {d : ι → ℤ}
    (h : ∀ i ∈ s, HasDegree (f i) (d i)) : HasDegree (∑ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem zsmul (hx : HasDegree x m) (a : ℤ) : HasDegree (a • x) (a * m) := by
  induction a using Int.induction_on with
  | zero => simpa using zero
  | succ i ih => simpa [add_smul, add_mul] using ih.add hx
  | pred i ih => simpa [sub_smul, sub_mul] using ih.sub hx

/-- The degree of a class is unique. -/
theorem unique (hx : HasDegree x m) (hx' : HasDegree x n) : m = n := by
  obtain ⟨c, hc, hc0, rfl, rfl⟩ := hx
  obtain ⟨d, -, -, rfl, hd⟩ := hx'
  exact sphereDegree_eq_of_degreeClass_eq hc hc0 hd.symm

/-- Classes of cycles of one degree are equal. -/
theorem eq (hx : HasDegree x m) (hy : HasDegree y m) : x = y := by
  obtain ⟨c, hc, hc0, rfl, rfl⟩ := hx
  obtain ⟨d, hd, hd0, h, rfl⟩ := hy
  exact degreeClass_eq_of_sphereDegree_eq hc hc0 hd hd0 h.symm

/-- Negation reverses the degree. -/
theorem negClass (hx : HasDegree x m) : HasDegree (FieldDegree.negClass x) (-m) := by
  obtain ⟨c, hc, hc0, rfl, rfl⟩ := hx
  exact ⟨pushChain antipode 2 c, pushChain_mem_chainsWithin antipode (fun v hv => neg_ne_zero.2 hv)
      hc, by rw [← pushChain_singularBoundary, hc0, map_zero], sphereDegree_antipode hc hc0,
    (negClass_degreeClass c).symm⟩

end HasDegree

/-- A linear map without kernel multiplies the degree of a cycle by the sign of its
determinant. -/
theorem sphereDegree_pushChain_linear {L : E3 →L[ℝ] E3} (hL : L.det ≠ 0)
    {c : singularChains E3 2} (hc : c ∈ chainsWithin ({0}ᶜ : Set E3) 2)
    (hc0 : singularBoundary E3 1 c = 0) :
    sphereDegree (pushChain ⟨L, L.continuous⟩ 2 c) =
      (SignType.sign L.det : ℤ) * sphereDegree c := by
  obtain ⟨d, hd⟩ := exists_boundary_eq_of_cycle hc0
  have hinj : MapsTo (⟨L, L.continuous⟩ : C(E3, E3)) ({0}ᶜ : Set E3) {0}ᶜ := fun v hv h =>
    hv ((L.toContinuousLinearEquivOfDetNeZero hL).injective (h.trans (map_zero _).symm))
  rw [sphereDegree_eq hc hd, sphereDegree_eq (c := pushChain ⟨L, L.continuous⟩ 3 d)
      (pushChain_mem_chainsWithin _ hinj hc) (by rw [← pushChain_singularBoundary, hd]),
    chainDegree_pushChain hinj (isCycleAway_succ.2 (by rw [hd]; exact hc)),
    chainDegree_pushChain_linear hL, mul_comm]

variable {X : Type} [TopologicalSpace X] {T : C(X × E3, E3)}

/-- The classes of two families with the same ends over a cycle differ by that of a cycle. -/
theorem exists_hasDegree_cylinderClass_sub {G G' : C(X × ℝ, E3)} (hG : ∀ p, G p ≠ 0)
    (hG' : ∀ p, G' p ≠ 0) (h0 : ∀ x, G (x, 0) = G' (x, 0)) (h1 : ∀ x, G (x, 1) = G' (x, 1))
    {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    ∃ n, HasDegree (cylinderClass G z - cylinderClass G' z) n := by
  refine ⟨_, _, sub_mem (pushChain_mem_punctured hG _) (pushChain_mem_punctured hG' _), ?_, rfl,
    rfl⟩
  rw [map_sub, singularBoundary_pushChain_prismChain, singularBoundary_pushChain_prismChain, hz,
    show timeSlice G 1 = timeSlice G' 1 from ContinuousMap.ext h1,
    show timeSlice G 0 = timeSlice G' 0 from ContinuousMap.ext h0]
  simp

/-- Between two nonzero vectors runs a path of nonzero vectors. -/
theorem exists_path_ne_zero {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ γ : C(ℝ, E3), (∀ t, γ t ≠ 0) ∧ γ 0 = a ∧ γ 1 = b := by
  have := simplyConnectedSpace_punctured
  let p := PathConnectedSpace.somePath (⟨a, ha⟩ : {v : E3 // v ≠ 0}) ⟨b, hb⟩
  exact ⟨⟨fun t => (p.extend t).1, by fun_prop⟩, fun t => (p.extend t).2, by simp, by simp⟩

/-- A family with constant ends in a frame differs from the path between them by a cycle. -/
theorem exists_hasDegree_sub_arcClass (hT : IsFrame T) {G : C(X × ℝ, E3)} (hG : ∀ p, G p ≠ 0)
    {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) (h0 : ∀ x, G (x, 0) = T (x, a))
    (h1 : ∀ x, G (x, 1) = T (x, b)) {z : singularChains X 1} (hz : singularBoundary X 0 z = 0) :
    ∃ n, HasDegree (cylinderClass G z - arcClass T a b z) n := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_path_ne_zero ha hb
  rw [← cylinderClass_eq_arcClass hT (G := frameFamily T γ) γ (fun _ _ _ => rfl)
    (fun t _ => hγ t) hγ0 hγ1 hz]
  exact exists_hasDegree_cylinderClass_sub hG (fun p => hT.ne_zero _ _ (hγ _))
    (fun x => (h0 x).trans (congrArg (fun v => T (x, v)) hγ0.symm))
    (fun x => (h1 x).trans (congrArg (fun v => T (x, v)) hγ1.symm)) hz

end Canon.FieldDegree
