/-
Cocycles on the lifted edges of a polyhedron that fills a simply connected covering.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside
import Canon.Other.Proofs.Lemmas.Topology.LocalPotential

/-!
# Potentials of simplicial cocycles

When a covered polyhedron is all of the manifold, each point of the covering lies in one open
lifted simplex, whose vertices are carried by its carrier. A cocycle on the lifted edges of a
simply connected covering is then the difference of a function of the vertices, and a function
that agrees at the two ends of every lifted edge is constant.

## Main definitions

* `TorusTheorem.carrier`: the lifted simplex that holds a point.

## Main results

* `TorusTheorem.eventually_carrier_subset`: nearby carriers are larger.
* `TorusTheorem.exists_vertexPotential`: potentials of cocycles.
* `TorusTheorem.eq_of_forall_edge`: functions constant on edges are constant.
-/

open Set Topology Geometry Filter
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (openFace openFace_singleton openFace_subset_convexHull openFace_subset_space)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron IsSimplexLift liftedFaces)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- The vertices of the open lifted simplex that holds a point. -/
def carrier (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (z : T) : Finset T :=
  if h : ∃ a, ∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧
      (∃ y ∈ openFace s, σ y = z) ∧ a = s.image σ then h.choose else ∅

variable (h : IsCoveredPolyhedron p K K ρ coord) (hfull : ρ '' K.space = univ)

include h

/-- The carrier of a point of a lifted open simplex is that simplex. -/
theorem carrier_eq {s : Finset E} (hs : s ∈ K.faces) {σ : E → T} (hσ : IsSimplexLift p ρ s σ)
    {y : E} (hy : y ∈ openFace s) : carrier p K ρ (σ y) = s.image σ := by
  have hex : ∃ a, ∃ s' ∈ K.faces, ∃ σ', IsSimplexLift p ρ s' σ' ∧
      (∃ y' ∈ openFace s', σ' y' = σ y) ∧ a = s'.image σ' :=
    ⟨_, s, hs, σ, hσ, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨s', hs', σ', hσ', ⟨y', hy', he⟩, ha⟩ := hex.choose_spec
  rw [carrier, dif_pos hex, ha]
  exact h.carrier_unique hs' hs hσ' hσ hy' hy he

/-- A vertex of a lifted simplex is its own carrier. -/
theorem carrier_vertex {a : Finset T} (ha : a ∈ liftedFaces p K ρ) {v : T} (hv : v ∈ a) :
    carrier p K ρ v = {v} := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  have hsub : ({x} : Finset E) ⊆ s := Finset.singleton_subset_iff.2 hx
  rw [carrier_eq h (K.down_closed hs hsub (Finset.singleton_nonempty x)) (hσ.mono hsub)
    (by simp [openFace_singleton] : x ∈ openFace {x}), Finset.image_singleton]

include hfull

/-- The carrier of a point is a lifted face. -/
theorem carrier_mem (z : T) : carrier p K ρ z ∈ liftedFaces p K ρ := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through (z := z) (hfull ▸ mem_univ (p z))
  exact ⟨s, hs, σ, hσ, carrier_eq h hs hσ hy⟩

/-- The carrier of a point is not empty. -/
theorem carrier_nonempty (z : T) : (carrier p K ρ z).Nonempty := by
  obtain ⟨s, hs, σ, -, e⟩ := carrier_mem h hfull z
  exact e ▸ (K.nonempty_of_mem_faces hs).image σ

/-- The carrier of a nearby point is larger. -/
theorem eventually_carrier_subset (z : T) :
    ∀ᶠ w in 𝓝 z, carrier p K ρ z ⊆ carrier p K ρ w := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through (z := z) (hfull ▸ mem_univ (p z))
  obtain ⟨U, hU, hUl⟩ := h.exists_nhds_lift_through hs hσ hy
  filter_upwards [hU] with w hw
  obtain ⟨t, ht, -, τ, hτ, -, hst, y', hy', rfl⟩ := hUl w hw (hfull ▸ mem_univ (p w))
  rw [carrier_eq h hs hσ hy, carrier_eq h ht hτ hy']
  exact hst

/-- The points whose carrier has a given vertex form an open set. -/
theorem isOpen_setOf_mem_carrier (v : T) : IsOpen {z | v ∈ carrier p K ρ z} :=
  isOpen_iff_mem_nhds.2 fun z hz =>
    (eventually_carrier_subset h hfull z).mono fun _ hw => hw hz

/-- A cocycle on the lifted edges is the difference of a function of the vertices. -/
theorem exists_vertexPotential [SimplyConnectedSpace T] {A : Type*} [AddCommGroup A]
    (φ : T → T → A)
    (hφ : ∀ a ∈ liftedFaces p K ρ, ∀ u ∈ a, ∀ v ∈ a, ∀ w ∈ a, φ u v + φ v w = φ u w) :
    ∃ ψ : T → A, ∀ a ∈ liftedFaces p K ρ, ∀ u ∈ a, ∀ v ∈ a, φ u v = ψ v - ψ u := by
  have hne := carrier_nonempty h hfull
  choose m hm using hne
  have hface : ∀ z u v w, u ∈ carrier p K ρ z → v ∈ carrier p K ρ z → w ∈ carrier p K ρ z →
      φ u v + φ v w = φ u w :=
    fun z u v w hu hv hw => hφ _ (carrier_mem h hfull z) u hu v hv w hw
  have hφ0 : ∀ z u, u ∈ carrier p K ρ z → φ u u = 0 := fun z u hu => by
    simpa using hface z u u u hu hu hu
  have hφs : ∀ z u v, u ∈ carrier p K ρ z → v ∈ carrier p K ρ z → φ v u = -φ u v :=
    fun z u v hu hv => eq_neg_of_add_eq_zero_right ((hface z u v u hu hv hu).trans (hφ0 z u hu))
  let U : T → Set T := fun z => {q | m z ∈ carrier p K ρ q}
  let τ : T → T → Multiplicative A := fun a b => Multiplicative.ofAdd
    (if hw : ∃ w, w ∈ carrier p K ρ a ∧ w ∈ carrier p K ρ b
      then φ (m a) hw.choose + φ hw.choose (m b) else 0)
  have hτeq : ∀ a b w, w ∈ carrier p K ρ a → w ∈ carrier p K ρ b →
      τ a b = Multiplicative.ofAdd (φ (m a) w + φ w (m b)) := fun a b w ha hb => by
    have hw : ∃ w, w ∈ carrier p K ρ a ∧ w ∈ carrier p K ρ b := ⟨w, ha, hb⟩
    simp only [τ, dif_pos hw]
    congr 1
    rw [← hface a (m a) w hw.choose (hm a) ha hw.choose_spec.1,
      ← hface b w hw.choose (m b) hb hw.choose_spec.2 (hm b)]
    abel
  have hτ : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, ∀ c ∈ U z, τ a b * τ b c = τ a c := by
    intro z a ha b hb c hc
    rw [hτeq a b _ ha hb, hτeq b c _ hb hc, hτeq a c _ ha hc, ← ofAdd_add,
      hφs b (m z) (m b) hb (hm b)]
    congr 1
    abel
  obtain ⟨ψ, hψ⟩ :=
    Canon.exists_potential_of_localCocycle (fun z => isOpen_setOf_mem_carrier h hfull (m z)) hm τ hτ
  refine ⟨fun v => Multiplicative.toAdd (ψ v), fun a ha u hu v hv => ?_⟩
  have hcu := carrier_vertex h ha hu
  have hcv := carrier_vertex h ha hv
  have hmu : m u = u := by simpa [hcu] using hm u
  have hmv : m v = v := by simpa [hcv] using hm v
  rcases eq_or_ne u v with rfl | huv
  · rw [sub_self]
    exact hφ0 u u (by simp [hcu])
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hv
  have hxx : x ≠ x' := fun e => huv (e ▸ rfl)
  have hes : ({x, x'} : Finset E) ⊆ s := by simp [Finset.insert_subset_iff, hx, hx']
  have he : ({x, x'} : Finset E) ∈ K.faces := K.down_closed hs hes (Finset.insert_nonempty _ _)
  let f : unitInterval → E := fun l => (1 - (l : ℝ)) • x + (l : ℝ) • x'
  have hopen : ∀ l : unitInterval, 0 < (l : ℝ) → (l : ℝ) < 1 → f l ∈ openFace {x, x'} := by
    intro l h0 h1
    refine ⟨fun z => if z = x then 1 - (l : ℝ) else l, fun z _ => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · simp [Finset.sum_pair hxx, hxx.symm]
    · simp [Finset.sum_pair hxx, hxx.symm, f]
  have hfs : ∀ l, f l ∈ convexHull ℝ (s : Set E) := fun l =>
    convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hx')
      (by linarith [l.2.2]) l.2.1 (by ring)
  have hcar : ∀ l : unitInterval, ((l : ℝ) < 1 → σ x ∈ carrier p K ρ (σ (f l))) ∧
      (0 < (l : ℝ) → σ x' ∈ carrier p K ρ (σ (f l))) := by
    intro l
    rcases l.2.1.eq_or_lt with h0 | h0
    · refine ⟨fun _ => ?_, fun hh => absurd hh h0.not_lt⟩
      simp [f, ← h0, hcu]
    rcases l.2.2.eq_or_lt with h1 | h1
    · refine ⟨fun hh => absurd hh h1.not_lt, fun _ => ?_⟩
      simp [f, h1, hcv]
    rw [carrier_eq h he (hσ.mono hes) (hopen l h0 h1)]
    exact ⟨fun _ => Finset.mem_image_of_mem σ (by simp),
      fun _ => Finset.mem_image_of_mem σ (by simp)⟩
  let γ : Path (σ x) (σ x') :=
    ⟨⟨fun l => σ (f l), hσ.1.comp_continuous (by fun_prop) hfs⟩, by simp [f], by simp [f]⟩
  let half : unitInterval := ⟨2⁻¹, by constructor <;> norm_num⟩
  have h1 : ψ (σ x) * τ (σ x) (γ half) = ψ (γ half) := by
    refine hψ (σ x) _ _ ((γ.subpath 0 half).cast γ.source.symm rfl) ?_
    rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ half.2.1]
    rintro _ ⟨l, hl, rfl⟩
    show m (σ x) ∈ carrier p K ρ (σ (f l))
    rw [hmu]
    exact (hcar l).1 (lt_of_le_of_lt (show (l : ℝ) ≤ 2⁻¹ from hl.2) (by norm_num))
  have h3 : ψ (γ half) * τ (γ half) (σ x') = ψ (σ x') := by
    refine hψ (σ x') _ _ ((γ.subpath half 1).cast rfl γ.target.symm) ?_
    rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ half.2.2]
    rintro _ ⟨l, hl, rfl⟩
    show m (σ x') ∈ carrier p K ρ (σ (f l))
    rw [hmv]
    exact (hcar l).2 (lt_of_lt_of_le (by norm_num) (show (2⁻¹ : ℝ) ≤ l.1 from hl.1))
  have hhu : σ x ∈ carrier p K ρ (γ half) := (hcar half).1 (by norm_num [half])
  have hhv : σ x' ∈ carrier p K ρ (γ half) := (hcar half).2 (by norm_num [half])
  rw [hτeq (σ x) (γ half) (σ x) (by simp [hcu]) hhu, hmu] at h1
  rw [hτeq (γ half) (σ x') (σ x') hhv (by simp [hcv]), hmv] at h3
  have e1 := congrArg Multiplicative.toAdd h1
  have e3 := congrArg Multiplicative.toAdd h3
  simp only [toAdd_mul, toAdd_ofAdd, hφ0 (σ x) (σ x) (by simp [hcu]),
    hφ0 (σ x') (σ x') (by simp [hcv]), zero_add, add_zero] at e1 e3
  show _ = Multiplicative.toAdd (ψ (σ x')) - Multiplicative.toAdd (ψ (σ x))
  rw [← e3, ← e1, ← hface (γ half) (σ x) (m (γ half)) (σ x') hhu (hm _) hhv]
  abel

/-- A function of the vertices with one value at the ends of each lifted edge is constant. -/
theorem eq_of_forall_edge [PreconnectedSpace T] {A : Type*} (f : T → A)
    (hf : ∀ a ∈ liftedFaces p K ρ, ∀ u ∈ a, ∀ v ∈ a, f u = f v) {a b : Finset T}
    (ha : a ∈ liftedFaces p K ρ) (hb : b ∈ liftedFaces p K ρ) {u v : T} (hu : u ∈ a) (hv : v ∈ b) :
    f u = f v := by
  have hne := carrier_nonempty h hfull
  choose m hm using hne
  have hl : IsLocallyConstant fun z => f (m z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      (eventually_carrier_subset h hfull z).mono fun w hw =>
        hf _ (carrier_mem h hfull w) _ (hm w) _ (hw (hm z))
  have hmu : m u = u := by simpa [carrier_vertex h ha hu] using hm u
  have hmv : m v = v := by simpa [carrier_vertex h hb hv] using hm v
  simpa [hmu, hmv] using hl.apply_eq_of_preconnectedSpace u v

end TorusTheorem
