import Canon.Lemmas.ComplementaryLemmas.SphereClass.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sphere classes on spheres

* `ComplementaryLemmas.SphereClass.IsSphereClass.of_homotopyEquiv`: sphere classes are carried along
  homotopy equivalences.
* `ComplementaryLemmas.SphereClass.exists_isSphereClass`: in a theory with linear boundary maps the sphere
  of dimension `n` has a sphere class of degree `n`. So the classes of degree `k` of a space `Y` are
  those of degree `n + k` on `Y × Sⁿ` that vanish on `Y × s`.
-/

universe u

open CategoryTheory Opposite TopPair unitInterval

namespace ComplementaryLemmas.SphereClass

variable {E : MultiplicativeCohomologyTheory.{u}} {S S' : Type} [TopologicalSpace S]
  [TopologicalSpace S']

/-- The map of products that is induced by a map of the second factors. -/
def timesRight (Y : TopCat.{u}) (g : C(S, S')) : times Y S ⟶ times Y S' :=
  TopCat.ofHom ⟨fun p => (p.1, g p.2), by fun_prop⟩

/-- Homotopic maps of the second factors induce homotopic maps. -/
theorem homotopic_timesRight (Y : TopCat.{u}) {g g' : C(S, S')} (h : g.Homotopic g') :
    (timesRight Y g).hom.Homotopic (timesRight Y g').hom := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨fun q => (q.2.1, H (q.1, q.2.2)), by fun_prop⟩, fun p => Prod.ext rfl (H.apply_zero _),
    fun p => Prod.ext rfl (H.apply_one _)⟩⟩

/-- The restrictions to copies of `Y` over points that are joined by a path are equal. -/
theorem pull_slice_eq_of_joined (E : CohomologyTheory.{u}) (n : ℤ) (Y : TopCat.{u}) {s s' : S}
    (h : Joined s s') (c : (incl.op ⋙ E.A n).obj (op (times Y S))) :
    pull E n (slice Y s) c = pull E n (slice Y s') c := by
  obtain ⟨γ⟩ := h
  exact pull_eq_of_homotopic E n ⟨⟨⟨fun q => (q.2, γ q.1), by fun_prop⟩,
    fun y => congrArg (Prod.mk y) γ.source, fun y => congrArg (Prod.mk y) γ.target⟩⟩ c

/-- A sphere class is one for every point that is joined with the given one. -/
theorem IsSphereClass.of_joined {s s' : S} (h : Joined s s') {n : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt S))} (hι : IsSphereClass E s ι) :
    IsSphereClass E s' ι where
  pull_slice := (pull_slice_eq_of_joined E.toCohomologyTheory n pt h ι).symm.trans hι.pull_slice
  existsUnique Y _ m e c hc :=
    hι.existsUnique Y e c ((pull_slice_eq_of_joined E.toCohomologyTheory m Y h c).trans hc)

/-- The pull-back of a sphere class along a homotopy equivalence is a sphere class. -/
theorem IsSphereClass.of_homotopyEquiv (g : C(S, S')) (g' : C(S', S))
    (h : (g'.comp g).Homotopic (.id S)) (h' : (g.comp g').Homotopic (.id S')) {s : S} {n : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt S'))} (hι : IsSphereClass E (g s) ι) :
    IsSphereClass E s (pull E.toCohomologyTheory n (timesRight pt g) ι) where
  pull_slice := (pull_pull E.toCohomologyTheory n (slice pt s) (timesRight pt g) ι).trans
    hι.pull_slice
  existsUnique Y k m e c hc := by
    have hg (a : (incl.op ⋙ E.A m).obj (op (times Y S))) :
        pull E.toCohomologyTheory m (timesRight Y g)
          (pull E.toCohomologyTheory m (timesRight Y g') a) = a :=
      (pull_pull E.toCohomologyTheory m _ _ a).trans ((pull_eq_of_homotopic E.toCohomologyTheory m
        (homotopic_timesRight Y h) a).trans (pull_id E.toCohomologyTheory m a))
    have hg' (a : (incl.op ⋙ E.A m).obj (op (times Y S'))) :
        pull E.toCohomologyTheory m (timesRight Y g')
          (pull E.toCohomologyTheory m (timesRight Y g) a) = a :=
      (pull_pull E.toCohomologyTheory m _ _ a).trans ((pull_eq_of_homotopic E.toCohomologyTheory m
        (homotopic_timesRight Y h') a).trans (pull_id E.toCohomologyTheory m a))
    have key (x : (incl.op ⋙ E.A k).obj (op Y)) :
        cross E Y e (pull E.toCohomologyTheory n (timesRight pt g) ι) x =
          pull E.toCohomologyTheory m (timesRight Y g) (cross E Y e ι x) := by
      have e₁ : timesMap (toPt Y) S ≫ timesRight pt g = timesRight Y g ≫ timesMap (toPt Y) S' := rfl
      have e₂ : proj Y S = timesRight Y g ≫ proj Y S' := rfl
      refine .trans (congrArg₂ (fun q q' => E.mul (times Y S) e q q') ?_ ?_)
        (E.map_mul (timesRight Y g) e _ _).symm
      · rw [pull_pull, e₁, ← pull_pull]
      · rw [e₂, ← pull_pull]
    have hs : Joined (g' (g s)) s := by
      obtain ⟨H⟩ := h
      exact ⟨H.evalAt s⟩
    obtain ⟨x, hx, hx'⟩ := hι.existsUnique Y e (pull E.toCohomologyTheory m (timesRight Y g') c)
      ((pull_pull E.toCohomologyTheory m _ _ c).trans
        ((pull_slice_eq_of_joined E.toCohomologyTheory m Y hs c).trans hc))
    refine ⟨x, (key x).trans ((congrArg _ hx).trans (hg c)), fun y hy => hx' y ?_⟩
    rw [← hy, key, hg']

/-- A linear isomorphism carries sphere classes along. -/
theorem exists_of_linearEquiv {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (f : V ≃L[ℝ] V') {n : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt {v : V' // v ≠ 0}))} {s : {v : V' // v ≠ 0}}
    (hι : IsSphereClass E s ι) :
    ∃ (s : {v : V // v ≠ 0}) (ι : (incl.op ⋙ E.A n).obj (op (times pt {v : V // v ≠ 0}))),
      IsSphereClass E s ι := by
  let g : C({v : V // v ≠ 0}, {v : V' // v ≠ 0}) :=
    ⟨fun v => ⟨f v.1, fun h => v.2 (f.map_eq_zero_iff.1 h)⟩, by fun_prop⟩
  let g' : C({v : V' // v ≠ 0}, {v : V // v ≠ 0}) :=
    ⟨fun v => ⟨f.symm v.1, fun h => v.2 (f.symm.map_eq_zero_iff.1 h)⟩, by fun_prop⟩
  have h : g'.comp g = .id _ := ContinuousMap.ext fun v => Subtype.ext (f.symm_apply_apply v.1)
  have h' : g.comp g' = .id _ := ContinuousMap.ext fun v => Subtype.ext (f.apply_symm_apply v.1)
  have hs : g (g' s) = s := congrArg (fun k => k s) h'
  exact ⟨g' s, _, .of_homotopyEquiv g g' (h ▸ .refl _) (h' ▸ .refl _) (hs.symm ▸ hι)⟩

/-- Sphere classes on the complement of the origin in a vector space. -/
theorem exists_isSphereClass_ne_zero (hE : IsBoundaryLinear E) (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n + 1 → ∃ (s : {v : V // v ≠ 0})
        (ι : (incl.op ⋙ E.A n).obj (op (times pt {v : V // v ≠ 0}))), IsSphereClass E s ι := by
  induction n with
  | zero =>
    intro V _ _ _ hV
    obtain ⟨ι, hι⟩ := exists_isSphereClass_line (E := E)
    exact exists_of_linearEquiv
      (.ofFinrankEq (hV.trans (Module.finrank_self ℝ).symm)) hι
  | succ n ih =>
    intro V _ _ _ hV
    obtain ⟨⟨e, he⟩, ι, hι⟩ := ih (EuclideanSpace ℝ (Fin (n + 1))) finrank_euclideanSpace_fin
    exact exists_of_linearEquiv (V' := EuclideanSpace ℝ (Fin (n + 1)) × ℝ)
      (.ofFinrankEq (by
        rw [hV, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]))
      (hι.susp hE)

/-- There is a sphere class of degree `n` on the sphere of dimension `n`. -/
theorem exists_isSphereClass (hE : IsBoundaryLinear E) (n : ℕ) :
    ∃ (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (ι : (incl.op ⋙ E.A n).obj
        (op (times pt (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))),
      IsSphereClass E s ι := by
  obtain ⟨s, ι, hι⟩ := exists_isSphereClass_ne_zero hE n (EuclideanSpace ℝ (Fin (n + 1)))
    finrank_euclideanSpace_fin
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let g : C(Metric.sphere (0 : V) 1, {v : V // v ≠ 0}) :=
    ⟨fun v => ⟨v.1, ne_zero_of_mem_unit_sphere v⟩, by fun_prop⟩
  have hn (v : {v : V // v ≠ 0}) : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  let g' : C({v : V // v ≠ 0}, Metric.sphere (0 : V) 1) :=
    ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn v)]⟩, by
        refine Continuous.subtype_mk (.smul (.inv₀ (by fun_prop) hn) (by fun_prop)) _⟩
  have h : g'.comp g = .id _ := ContinuousMap.ext fun v => Subtype.ext (by
    change ‖v.1‖⁻¹ • v.1 = v.1
    rw [mem_sphere_zero_iff_norm.1 v.2, inv_one, one_smul])
  have hc (t : I) (v : {v : V // v ≠ 0}) : ((1 - t) * ‖v.1‖⁻¹ + t : ℝ) ≠ 0 := by
    have h₁ := inv_pos.2 ((norm_nonneg v.1).lt_of_ne' (hn v))
    rcases t.2.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      simpa using hn v
    · have := mul_nonneg (sub_nonneg.2 t.2.2) h₁.le
      exact ne_of_gt (by linarith)
  have h' : (g.comp g').Homotopic (.id _) := by
    refine ⟨⟨⟨fun q => ⟨((1 - q.1) * ‖q.2.1‖⁻¹ + q.1 : ℝ) • q.2.1,
      smul_ne_zero (hc q.1 q.2) q.2.2⟩, ?_⟩, fun v => Subtype.ext ?_, fun v => Subtype.ext ?_⟩⟩
    · have h₁ : Continuous fun q : I × {v : V // v ≠ 0} => ‖q.2.1‖⁻¹ :=
        .inv₀ (by fun_prop) fun q => hn q.2
      fun_prop
    · change ((1 - 0) * ‖v.1‖⁻¹ + 0 : ℝ) • v.1 = ‖v.1‖⁻¹ • v.1
      rw [sub_zero, one_mul, add_zero]
    · change ((1 - 1) * ‖v.1‖⁻¹ + 1 : ℝ) • v.1 = v.1
      rw [sub_self, zero_mul, zero_add, one_smul]
  have hs : Joined s (g (g' s)) := by
    obtain ⟨H⟩ := h'
    exact ⟨(H.evalAt s).symm⟩
  exact ⟨g' s, _, .of_homotopyEquiv g g' (h ▸ .refl _) h' (hι.of_joined hs)⟩

end ComplementaryLemmas.SphereClass
