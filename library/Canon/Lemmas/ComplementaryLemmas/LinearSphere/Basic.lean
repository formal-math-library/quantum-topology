import Canon.AlgebraicTopology.Spectrum.Global.EilenbergMacLane

/-!
# Linear combinations of points of a sphere

Level `n` of the Eilenberg–MacLane spectrum of `A` consists of the linear combinations of points of
the `n`-sphere with coefficients in `A`, where the point at infinity counts as zero. This file
describes them by their coefficients, and the maps into and out of their space.

## Main definitions and results

* `ComplementaryLemmas.LinearSphere`: the space.
* `ComplementaryLemmas.LinearSphere.coeff`: the coefficients, with `ext`.
* `ComplementaryLemmas.LinearSphere.combination`: the linear combinations, with `coeff_combination`.
* `ComplementaryLemmas.LinearSphere.continuous_combination`, `ComplementaryLemmas.LinearSphere.continuous_iff`,
  `ComplementaryLemmas.LinearSphere.continuous_prod_iff`: the topology.
-/

open OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

/-- The linear combinations of points of the `n`-sphere with coefficients in `A`. -/
abbrev LinearSphere (A : Type) [AddCommMonoid A] (n : ℕ) : Type :=
  (OrthogonalSpectrum.reducedLinearization A).X n

namespace LinearSphere

variable {A : Type} [AddCommMonoid A] {n : ℕ}

/-- The coefficient at a point. -/
def coeff (f : LinearSphere A n) (x : Fin n → ℝ) : A :=
  (f : {f : OnePoint (Fin n → ℝ) →₀ A // f ∞ = 0}).1 x

@[ext]
theorem ext {f g : LinearSphere A n} (h : ∀ x, coeff f x = coeff g x) : f = g := by
  refine Subtype.ext (Finsupp.ext fun x => ?_)
  induction x using OnePoint.rec with
  | infty => exact (Subtype.property f).trans (Subtype.property g).symm
  | coe x => exact h x

/-- The linear combination of a finite family of points. -/
def combination {ι : Type} [Fintype ι] (a : ι → A) (y : ι → OnePoint (Fin n → ℝ)) :
    LinearSphere A n :=
  (⟨(∑ i, Finsupp.single (y i) (a i)).erase ∞, Finsupp.erase_same⟩ :
    {f : OnePoint (Fin n → ℝ) →₀ A // f ∞ = 0})

open Classical in
theorem coeff_combination {ι : Type} [Fintype ι] (a : ι → A) (y : ι → OnePoint (Fin n → ℝ))
    (x : Fin n → ℝ) :
    coeff (combination a y) x = ∑ i, if y i = x then a i else 0 := by
  refine (Finsupp.erase_ne (coe_ne_infty x)).trans ?_
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

/-- A linear combination does not depend on the labels of its points. -/
theorem combination_comp_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : κ → A)
    (y : κ → OnePoint (Fin n → ℝ)) : combination (a ∘ e) (y ∘ e) = combination a y := by
  classical
  ext x
  rw [coeff_combination, coeff_combination]
  exact e.sum_comp fun i => if y i = x then a i else 0

/-- Every element is a linear combination. -/
theorem exists_combination_eq (f : LinearSphere A n) :
    ∃ (j : ℕ) (a : Fin j → A) (y : Fin j → OnePoint (Fin n → ℝ)), combination a y = f := by
  let F : OnePoint (Fin n → ℝ) →₀ A := (f : {f : OnePoint (Fin n → ℝ) →₀ A // f ∞ = 0}).1
  refine ⟨_, fun i => F (F.support.equivFin.symm i), fun i => F.support.equivFin.symm i, ?_⟩
  refine (combination_comp_equiv F.support.equivFin.symm (fun i => F i) (fun i => i.1)).trans ?_
  refine Subtype.ext ?_
  change (∑ i : F.support, Finsupp.single i.1 (F i.1)).erase ∞ = F
  rw [Finset.sum_coe_sort F.support (fun x => Finsupp.single x (F x))]
  exact (congrArg _ F.sum_single).trans (Finsupp.erase_of_notMem_support
    (by simpa only [Finsupp.mem_support_iff, ne_eq, not_not] using Subtype.property f))

/-- Every element is a linear combination of finite points. -/
theorem exists_combination_coe_eq (f : LinearSphere A n) :
    ∃ (j : ℕ) (a : Fin j → A) (x : Fin j → Fin n → ℝ), combination a (fun i => x i) = f := by
  classical
  obtain ⟨j, a, y, rfl⟩ := exists_combination_eq f
  refine ⟨j, fun i => if y i = ∞ then 0 else a i, fun i => (y i).elim 0 id, ?_⟩
  ext x
  rw [coeff_combination, coeff_combination]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  generalize y i = z
  induction z using OnePoint.rec with
  | infty => simp only [if_true, ite_self, infty_ne_coe, if_false]
  | coe z => simp only [elim_some, id, coe_ne_infty, if_false]

/-- A linear combination depends continuously on its points. -/
theorem continuous_combination {ι : Type} [Fintype ι] (a : ι → A) :
    Continuous fun y : ι → OnePoint (Fin n → ℝ) => combination a y := by
  let e := (Fintype.equivFin ι).symm
  have h : Continuous fun y : Fin (Fintype.card ι) → OnePoint (Fin n → ℝ) =>
      combination (a ∘ e) y :=
    continuous_iSup_rng (i := Fintype.card ι)
      (continuous_iSup_rng (i := a ∘ e) continuous_coinduced_rng)
  exact (h.comp (continuous_pi fun i => continuous_apply (e i))).congr fun y =>
    combination_comp_equiv e a y

/-- A map is continuous if its values at linear combinations depend continuously on the points. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {F : LinearSphere A n → Z} :
    Continuous F ↔ ∀ (j : ℕ) (a : Fin j → A), Continuous fun y => F (combination a y) :=
  ⟨fun h _ a => h.comp (continuous_combination a), fun h => continuous_iSup_dom.2 fun j =>
    continuous_iSup_dom.2 fun a => continuous_coinduced_dom.2 (h j a)⟩

/-- A map that depends on a further point of a locally compact space is continuous if its values at
linear combinations depend continuously on all the points. -/
theorem continuous_prod_iff {P Z : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Z] {F : LinearSphere A n × P → Z} :
    Continuous F ↔ ∀ (j : ℕ) (a : Fin j → A),
      Continuous fun q : (Fin j → OnePoint (Fin n → ℝ)) × P => F (combination a q.1, q.2) := by
  refine ⟨fun h _ a => h.comp ((continuous_combination a).prodMap continuous_id), fun h => ?_⟩
  have hs (f : LinearSphere A n) : Continuous fun p => F (f, p) := by
    obtain ⟨j, a, y, rfl⟩ := exists_combination_eq f
    exact (h j a).comp (continuous_const.prodMk continuous_id)
  have hG : Continuous fun f => (⟨fun p => F (f, p), hs f⟩ : C(P, Z)) :=
    continuous_iff.2 fun j a => ContinuousMap.continuous_of_continuous_uncurry _ (h j a)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hG⟩

end LinearSphere

end ComplementaryLemmas
