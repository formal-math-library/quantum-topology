/-
Families of configurations of points of the plane over a set.
-/
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationPaths
import Canon.Lemmas.FactorizationHomology.Particles.EdgeCocycles

/-!
# Families of points of the plane

Complex functions on a convex set without common values give simplices of finite sets of points. So
a cocycle has a primitive on the set, and does not change along a family of closed paths.

* `FactorizationHomology.AnnulusReversal.IsSheet`: families of points.
* `FactorizationHomology.AnnulusReversal.IsSheet.exists_primitive`: primitives.
* `FactorizationHomology.AnnulusReversal.IsCocycle.eq_of_isSheet`: families of closed paths.
-/

open CategoryTheory Simplicial Opposite Topology Set

noncomputable section

namespace FactorizationHomology.AnnulusReversal

variable {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)} {ι E : Type*} [TopologicalSpace E]

/-- Points of the space that depend on the points of a set and never meet. -/
structure IsSheet (z : C(X, ℂ)) (K : Set E) (g : ι → C(E, ℂ)) : Prop where
  /-- The values are points of the space. -/
  mem_range : ∀ i, ∀ x ∈ K, g i x ∈ range z
  /-- Different points do not meet. -/
  ne : ∀ i j, i ≠ j → ∀ x ∈ K, g i x ≠ g j x

/-- Two points that never meet. -/
theorem isSheet_pair {K : Set E} {g : Fin 2 → C(E, ℂ)}
    (h : ∀ x ∈ K, g 0 x ∈ range z ∧ g 1 x ∈ range z ∧ g 0 x ≠ g 1 x) : IsSheet z K g := by
  refine ⟨fun i x hx => ?_, fun i j hij x hx => ?_⟩
  · fin_cases i
    exacts [(h x hx).1, (h x hx).2.1]
  · fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, (h x hx).2.2, (h x hx).2.2.symm, (hij rfl).elim]

/-- The values of a pair. -/
theorem range_fin_two {α : Type*} (f : Fin 2 → α) : range f = {f 0, f 1} := by
  ext
  simp [Fin.exists_fin_two, eq_comm]

/-- The points over a simplex in the set are a configuration. -/
theorem IsSheet.exists_tracks_eq [Finite ι] {K : Set E} {g : ι → C(E, ℂ)} (h : IsSheet z K g)
    (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y) {n : ℕ} {u : C(stdSimplex ℝ (Fin (n + 1)), E)}
    (hu : ∀ p, u p ∈ K) :
    ∃ S : (TopCat.configurations X R) _⦋n⦌, tracks z S = range fun i => (g i).comp u := by
  refine AnnulusReversal.exists_tracks_eq hz hR (finite_range _) ?_ ?_
  · rintro _ ⟨i, rfl⟩ p
    exact h.mem_range i _ (hu p)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij p
    exact h.ne i j (fun e => hij (e ▸ rfl)) _ (hu p)

variable [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The affine simplex with given vertices. -/
def affineSimplex {n : ℕ} (a : Fin (n + 1) → E) : C(stdSimplex ℝ (Fin (n + 1)), E) :=
  ⟨fun p => ∑ j, p j • a j, continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).smul continuous_const⟩

/-- The faces of an affine simplex. -/
theorem affineSimplex_comp_face {n : ℕ} (a : Fin (n + 2) → E) (k : Fin (n + 2)) :
    (affineSimplex a).comp (face k) = affineSimplex (a ∘ k.succAbove) := by
  refine ContinuousMap.ext fun p => ?_
  change ∑ j, FunOnFinite.linearMap ℝ ℝ k.succAbove p j • a j = ∑ i, p i • a (k.succAbove i)
  rw [← Finset.sum_fiberwise _ k.succAbove]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The points of an affine simplex lie in a convex set with its vertices. -/
theorem affineSimplex_mem {n : ℕ} {K : Set E} (hK : Convex ℝ K) {a : Fin (n + 1) → E}
    (ha : ∀ j, a j ∈ K) (p) : affineSimplex a p ∈ K :=
  hK.sum_mem (fun j _ => p.2.1 j) p.2.2 fun j _ => ha j

variable {K : Set E} {g : ι → C(E, ℂ)}

/-- The faces of a configuration over an affine simplex. -/
theorem tracks_δ_eq_range {n : ℕ} {S : (TopCat.configurations X R) _⦋n + 1⦌} {a : Fin (n + 2) → E}
    (hS : tracks z S = range fun i => (g i).comp (affineSimplex a)) (k : Fin (n + 2))
    {a' : Fin (n + 1) → E} (h : a ∘ k.succAbove = a') :
    tracks z ((TopCat.configurations X R).δ k S) =
      range fun i => (g i).comp (affineSimplex a') := by
  rw [tracks_δ, hS, ← range_comp, ← h, ← affineSimplex_comp_face]
  rfl

variable [Finite ι] (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y)
include hz hR

/-- **A cocycle has a primitive on a convex set of configurations.** -/
theorem IsSheet.exists_primitive (h : IsSheet z K g) (hK : Convex ℝ K) {G : Type*} [AddCommGroup G]
    {c : (TopCat.configurations X R) _⦋1⦌ → G} (hc : IsCocycle c) :
    ∃ F : E → G, ∀ a ∈ K, ∀ b ∈ K, ∀ S,
      tracks z S = range (fun i => (g i).comp (affineSimplex ![a, b])) → c S = F b - F a := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨0, by simp⟩
  have key (b : E) : ∃ y, ∀ S : (TopCat.configurations X R) _⦋1⦌,
      tracks z S = range (fun i => (g i).comp (affineSimplex ![a₀, b])) → c S = y := by
    by_cases h : ∃ S : (TopCat.configurations X R) _⦋1⦌,
      tracks z S = range fun i => (g i).comp (affineSimplex ![a₀, b])
    · exact ⟨c h.choose, fun S hS => by rw [eq_of_tracks_eq hz (hS.trans h.choose_spec.symm)]⟩
    · exact ⟨0, fun S hS => absurd ⟨S, hS⟩ h⟩
  choose F hF using key
  refine ⟨F, fun a ha b hb S hS => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_tracks_eq hz hR (affineSimplex_mem hK (a := ![a₀, a, b])
    (by simp [Fin.forall_fin_succ, ha₀, ha, hb]))
  have h₀ := tracks_δ_eq_range hσ 0 (a' := ![a, b]) (by ext i; fin_cases i <;> rfl)
  have h₁ := tracks_δ_eq_range hσ 1 (a' := ![a₀, b]) (by ext i; fin_cases i <;> rfl)
  have h₂ := tracks_δ_eq_range hσ 2 (a' := ![a₀, a]) (by ext i; fin_cases i <;> rfl)
  have := hc σ
  rw [hF _ _ h₁, hF _ _ h₂, eq_of_tracks_eq hz (h₀.trans hS.symm)] at this
  rw [this, add_sub_cancel_left]

/-- **A cocycle has the same value on all closed paths of a family.** -/
theorem IsCocycle.eq_of_isSheet {G : Type*} [AddCommGroup G]
    {c : (TopCat.configurations X R) _⦋1⦌ → G} (hc : IsCocycle c) {g : ι → C(ℝ × ℝ, ℂ)}
    (h : IsSheet z (Icc 0 1 ×ˢ Icc 0 1) g) (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g i (s, 0) = g i (s, 1))
    {S S' : (TopCat.configurations X R) _⦋1⦌} {f f' : ι → C(stdSimplex ℝ (Fin 2), ℂ)}
    (hS : tracks z S = range f) (hf : ∀ i p, f i p = g i (0, p 1)) (hS' : tracks z S' = range f')
    (hf' : ∀ i p, f' i p = g i (1, p 1)) : c S = c S' := by
  have hK : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  obtain ⟨F, hF⟩ := h.exists_primitive hz hR hK hc
  obtain ⟨T, hT⟩ := h.exists_tracks_eq hz hR (affineSimplex_mem hK (a := ![(0, 0), (1, 0)]) (by
    simp [Fin.forall_fin_succ]))
  have e (a b : ℝ × ℝ) (p) :
      affineSimplex ![a, b] p = (p 0 * a.1 + p 1 * b.1, p 0 * a.2 + p 1 * b.2) :=
    Prod.ext (by simp [affineSimplex]) (by simp [affineSimplex])
  have h₁ := hF (0, 0) (by simp) (0, 1) (by simp) S (hS.trans (congrArg range (funext fun i =>
    ContinuousMap.ext fun p => (hf i p).trans (congrArg (g i) (by simp [e])))))
  have h₂ := hF (1, 0) (by simp) (1, 1) (by simp) S' (hS'.trans (congrArg range (funext fun i =>
    ContinuousMap.ext fun p => (hf' i p).trans (congrArg (g i) (by
      simp [e, stdSimplex.add_eq_one p])))))
  have h₃ := hF (0, 0) (by simp) (1, 0) (by simp) T hT
  have h₄ := hF (0, 1) (by simp) (1, 1) (by simp) T (hT.trans (congrArg range (funext fun i =>
    ContinuousMap.ext fun p => by
      simp [e, stdSimplex.add_eq_one p, hg i (p 1) ⟨p.2.1 1, stdSimplex.le_one p 1⟩])))
  rw [h₁, h₂, sub_eq_sub_iff_add_eq_add, add_comm]
  exact sub_eq_sub_iff_add_eq_add.1 (h₃.symm.trans h₄)

/-- What is the same at both ends of every edge does not change along a path of configurations. -/
theorem eq_of_isSheet {α : Type*} {N : (TopCat.configurations X R) _⦋0⦌ → α}
    (hN : ∀ e, N ((TopCat.configurations X R).δ 0 e) = N ((TopCat.configurations X R).δ 1 e))
    {g : ι → C(ℝ, ℂ)} (h : IsSheet z (Icc 0 1) g) {S S' : (TopCat.configurations X R) _⦋0⦌}
    (hS : points z S = range fun i => g i 0) (hS' : points z S' = range fun i => g i 1) :
    N S = N S' := by
  obtain ⟨T, hT⟩ := h.exists_tracks_eq hz hR (affineSimplex_mem (convex_Icc 0 1) (a := ![0, 1])
    (by simp [Fin.forall_fin_succ]))
  have e (t : ℝ) (i : ι) : (g i).comp (affineSimplex ![t]) = .const _ (g i t) :=
    ContinuousMap.ext fun p => congrArg (g i) (by simp [affineSimplex])
  have h₀ := tracks_δ_eq_range hT 0 (a' := ![1]) (by ext i; fin_cases i; rfl)
  have h₁ := tracks_δ_eq_range hT 1 (a' := ![0]) (by ext i; fin_cases i; rfl)
  simp only [e] at h₀ h₁
  have hS₁ := (tracks_eq_image_points S).trans (congrArg _ hS)
  have hS₁' := (tracks_eq_image_points S').trans (congrArg _ hS')
  rw [← range_comp] at hS₁ hS₁'
  rw [eq_of_tracks_eq hz (hS₁.trans h₁.symm), eq_of_tracks_eq hz (hS₁'.trans h₀.symm), hN]

omit [Finite ι] in
/-- A cocycle vanishes where no point moves. -/
theorem IsCocycle.eq_zero_of_const {G : Type*} [AddCommGroup G]
    {c : (TopCat.configurations X R) _⦋1⦌ → G} (hc : IsCocycle c)
    {S : (TopCat.configurations X R) _⦋1⦌}
    (hS : ∀ f ∈ tracks z S, ∀ p, f p = f (stdSimplex.vertex 0)) : c S = 0 := by
  let g : tracks z S → C(ℝ, ℂ) := fun f => .const _ (f.1 (stdSimplex.vertex 0))
  have : Finite (tracks z S) := finite_tracks S
  have hg : IsSheet z {0} g := ⟨fun f x _ => mem_range_of_mem_tracks f.2 _, fun f g hfg x _ =>
    ne_of_mem_tracks hz hR f.2 g.2 (fun h => hfg (Subtype.ext h)) _⟩
  obtain ⟨F, hF⟩ := hg.exists_primitive hz hR (convex_singleton 0) hc
  rw [hF 0 rfl 0 rfl S, sub_self]
  refine Subtype.range_val.symm.trans (congrArg range (funext fun f => ?_))
  exact ContinuousMap.ext (hS f f.2)

end FactorizationHomology.AnnulusReversal
