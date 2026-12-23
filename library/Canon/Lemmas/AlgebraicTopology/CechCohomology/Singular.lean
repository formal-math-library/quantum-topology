/-
The singular cohomology class of an integral Čech class.
-/
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Prism
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Refinement
import Canon.Lemmas.SingularCohomology.SmallCocycle

/-!
# From Čech to singular cohomology

On a paracompact Hausdorff space an integral Čech class gives a singular class: a cocycle `m` on a
fine cover is, read at the vertices of small simplices, a singular cocycle.

## Main definitions

* `CechCohomology.vertexCochain`: the singular cochain of a family of functions.
* `CechCohomology.toSingular`: the map from Čech to singular cohomology.

## Main results

* `CechCohomology.toSingular_mk`: the class of a cocycle.
-/

open Set Filter TopologicalSpace Topology CategoryTheory Simplicial AlgebraicTopology

universe u

noncomputable section

namespace CechCohomology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The singular cochain of a family `m` of functions, one for each tuple of points: its value on a
simplex is that of the function of the vertices at the first vertex. -/
def vertexCochain (m : (Fin (n + 1) → X) → X → ℤ) : singularCochain X ℤ n := fun σ =>
  m (fun i => SingularSimplex.toMap σ (stdSimplex.vertex i))
    (SingularSimplex.toMap σ (stdSimplex.vertex 0))

/-- If the functions of a family are continuous on a simplex, they are constant there, so the
coboundaries agree. -/
theorem singularCoboundary_vertexCochain {e : (Fin (n + 1) → X) → X → ℤ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌}
    (h : ∀ (i : Fin (n + 2)) t, ContinuousAt
      (e (i.removeNth fun j => SingularSimplex.toMap σ (stdSimplex.vertex j)))
        (SingularSimplex.toMap σ t)) :
    singularCoboundary ℤ X ℤ n (vertexCochain e) σ = vertexCochain (coboundary e) σ := by
  rw [singularCoboundary_apply_eq_sum, vertexCochain, coboundary_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply]
  congr 1
  simp only [vertexCochain, SingularSimplex.toMap_δ_apply, stdSimplex.map_vertex]
  exact PreconnectedSpace.constant (α := stdSimplex ℝ (Fin (n + 2))) inferInstance
    (f := fun t => e _ (SingularSimplex.toMap σ t)) (continuous_iff_continuousAt.2 fun t =>
      (h i t).comp (SingularSimplex.toMap σ).continuous.continuousAt)

/-- A singular cochain `ω` is **read off** from a family `m` of functions: this is a cocycle on a
cover `U`, and `ω` agrees with the singular cochain of `m` on the simplices in the members of some
cover `W`, each of which lies in `U y` for all its points `y`. -/
def IsReadOff (m : (Fin (n + 1) → X) → X → ℤ) (ω : singularCochain X ℤ n) : Prop :=
  ∃ U W : (x : X) → OpenNhdsOf x,
    (∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (m s) x) ∧
      (∀ s x, (∀ i, x ∈ U (s i)) → coboundary m s x = 0) ∧
        (∀ x, ∀ y ∈ W x, (W x : Set X) ⊆ U y) ∧
          ∀ σ x, (∀ t, SingularSimplex.toMap σ t ∈ W x) → ω σ = vertexCochain m σ

theorem IsReadOff.add {m m' : (Fin (n + 1) → X) → X → ℤ} {ω ω' : singularCochain X ℤ n}
    (h : IsReadOff m ω) (h' : IsReadOff m' ω') : IsReadOff (m + m') (ω + ω') := by
  obtain ⟨U, W, hc, hd, hW, hω⟩ := h
  obtain ⟨U', W', hc', hd', hW', hω'⟩ := h'
  refine ⟨fun x => U x ⊓ U' x, fun x => W x ⊓ W' x, fun s x hx => ?_, fun s x hx => ?_,
    fun x y hy => ?_, fun σ x hσ => ?_⟩
  · exact (hc s x fun i => (hx i).1).add (hc' s x fun i => (hx i).2)
  · rw [map_add, Pi.add_apply, Pi.add_apply, hd s x fun i => (hx i).1, hd' s x fun i => (hx i).2,
      add_zero]
  · exact inter_subset_inter (hW x y hy.1) (hW' x y hy.2)
  · rw [Pi.add_apply, hω σ x fun t => (hσ t).1, hω' σ x fun t => (hσ t).2]
    rfl

theorem IsReadOff.neg {m : (Fin (n + 1) → X) → X → ℤ} {ω : singularCochain X ℤ n}
    (h : IsReadOff m ω) : IsReadOff (-m) (-ω) := by
  obtain ⟨U, W, hc, hd, hW, hω⟩ := h
  refine ⟨U, W, fun s x hx => (hc s x hx).neg, fun s x hx => ?_, hW, fun σ x hσ => ?_⟩
  · rw [map_neg, Pi.neg_apply, Pi.neg_apply, hd s x hx, neg_zero]
  · rw [Pi.neg_apply, hω σ x hσ]
    rfl

theorem exists_forall_of_mem_cocycles {m : (Fin (n + 1) → X) → X → ℤ} (hm : m ∈ cocycles X ℤ n) :
    ∃ U : (x : X) → OpenNhdsOf x, (∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (m s) x) ∧
      ∀ s x, (∀ i, x ∈ U (s i)) → coboundary m s x = 0 := by
  obtain ⟨U, hU⟩ := eventually_overlaps.1 hm.1
  obtain ⟨V, hV⟩ := eventually_overlaps.1 hm.2
  exact ⟨fun x => U x ⊓ V x, fun s x hx => hU s x fun i => (hx i).1,
    fun s x hx => hV s x fun i => (hx i).2⟩

theorem iUnion_interior (W : (x : X) → OpenNhdsOf x) :
    ⋃ V ∈ range fun x => (W x : Set X), interior V = univ :=
  eq_univ_of_forall fun x => mem_biUnion (mem_range_self x)
    ((W x).isOpen.interior_eq.symm ▸ (W x).mem)

variable [T2Space X] [ParacompactSpace X]

/-- Each cover `U` has a refinement `V` such that each `V x` lies, for all its points `y`, in the
member of `U` chosen for `y`. -/
theorem exists_subset_of_mem (U : (x : X) → OpenNhdsOf x) :
    ∃ (t : X → X) (V : (x : X) → OpenNhdsOf x), ∀ x, ∀ y ∈ V x, (V x : Set X) ⊆ U (t y) := by
  obtain ⟨t, V, -, h⟩ := exists_refinement U (fun (s : Fin 2 → X) N => N ⊆ U (s 1))
    (fun s N N' h h' => h.trans h') fun s x hx => ⟨U (s 1), (U (s 1)).isOpen.mem_nhds (hx 1),
      subset_rfl⟩
  refine ⟨t, V, fun x y hy => h ![x, y] y (fun i => ?_) 0⟩
  fin_cases i
  exacts [hy, (V y).mem]

/-- Each Čech class has a cocycle from which a singular cocycle is read off. -/
theorem exists_isReadOff (v : CechCohomology X ℤ n) :
    ∃ (m : cocycles X ℤ n) (ω : singularCocyclesB ℤ X ℤ n), v = m ∧ IsReadOff m.1 ω.1 := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨U, hc, hd⟩ := exists_forall_of_mem_cocycles hm
  obtain ⟨t, V, hV⟩ := exists_subset_of_mem U
  have ht (x : X) : x ∈ U (t x) := hV x x (V x).mem (V x).mem
  obtain ⟨h, h', hh⟩ := exists_mk_comp_eq (fun x => (U x).isOpen) hc hd (r := id) (r' := t)
    (fun x => (U x).mem) ht
  obtain ⟨ω, hω, hω', -⟩ := exists_cocycle_eq_on_small (R := ℤ) (iUnion_interior V)
    (ψ := vertexCochain fun s => m (t ∘ s)) (by
      rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
      have hσ' (a b) : SingularSimplex.toMap σ a ∈ U (t (SingularSimplex.toMap σ b)) :=
        hV x _ (hσ ⟨b, rfl⟩) (hσ ⟨a, rfl⟩)
      exact (singularCoboundary_vertexCochain (e := fun s => m (t ∘ s)) fun i a =>
        hc _ _ fun j => hσ' a _).trans (hd _ _ fun j => hσ' _ _))
  exact ⟨⟨_, h'⟩, ⟨ω, hω⟩, hh.symm, fun x => ⟨(U (t x)).toOpens, ht x⟩, V,
    fun s x hx => hc _ x hx, fun s x hx => hd _ x hx, hV,
    fun σ x hσ => hω' σ ⟨_, mem_range_self x, hσ⟩⟩

/-- A cocycle that is read off from a coboundary is a coboundary. -/
theorem IsReadOff.mem_coboundaries {m : (Fin (n + 1) → X) → X → ℤ} {ω : singularCochain X ℤ n}
    (h : IsReadOff m ω) (hω : ω ∈ singularCocyclesB ℤ X ℤ n) (hm : m ∈ cocycles X ℤ n)
    (hm' : (⟨m, hm⟩ : cocycles X ℤ n) ∈ coboundaries X ℤ n) :
    ω ∈ singularCoboundariesB ℤ X ℤ n := by
  obtain ⟨U₁, W, hc, hd, hW, hωm⟩ := h
  obtain ⟨b, hb0, hb, hmb⟩ := hm'
  obtain ⟨U₂, hb⟩ := eventually_overlaps.1 hb
  obtain ⟨U₃, hmb⟩ := eventually_overlaps.1 hmb
  obtain ⟨t, V, hV⟩ := exists_subset_of_mem fun x => U₁ x ⊓ U₂ x ⊓ U₃ x
  -- all points of a small simplex lie in the members of the cover chosen for its points
  have hσV {k : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} {x : X}
      (hσ : ∀ a, SingularSimplex.toMap σ a ∈ W x ⊓ V x) (a b) :
      SingularSimplex.toMap σ a ∈ U₁ (SingularSimplex.toMap σ b) ∧
        SingularSimplex.toMap σ a ∈ U₁ (t (SingularSimplex.toMap σ b)) ⊓
          U₂ (t (SingularSimplex.toMap σ b)) ⊓ U₃ (t (SingularSimplex.toMap σ b)) :=
    ⟨hW x _ (hσ b).1 (hσ a).1, hV x _ (hσ b).2 (hσ a).2⟩
  have key {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} {x : X}
      (hσ : ∀ a, SingularSimplex.toMap σ a ∈ W x ⊓ V x) :
      ω σ = vertexCochain (coboundary ((fun s => b (t ∘ s)) - prism id t n m)) σ := by
    set v := fun i => SingularSimplex.toMap σ (stdSimplex.vertex i) with hv
    have h1 := congrFun (coboundary_prism id t m v) (v 0)
    have h2 : prism id t (n + 1) (coboundary m) v (v 0) = 0 :=
      prism_mem id t (Pi.evalAddMonoidHom (fun _ : X => ℤ) (v 0)).ker fun u hu => hd u _ fun i => by
        obtain ⟨j, hj | hj⟩ := hu i
        · exact hj ▸ (hσV hσ _ _).1
        · exact hj ▸ (hσV hσ _ _).2.1.1
    have h3 : m (t ∘ v) (v 0) = coboundary b (t ∘ v) (v 0) :=
      hmb _ _ fun i => (hσV hσ _ _).2.2
    rw [Pi.add_apply, h2, add_zero, Pi.sub_apply, h3] at h1
    rw [hωm σ x fun a => (hσ a).1, vertexCochain, vertexCochain, map_sub, Pi.sub_apply,
      Pi.sub_apply]
    exact (sub_sub_cancel _ _).symm.trans (congrArg _ h1.symm)
  have hops := exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (iUnion_interior fun x => W x ⊓ V x)
  have hω' := mem_singularCocycles_iff.1 hω
  cases n with
  | zero =>
    have h0 : ω = 0 := hops.2.1 ω (by
      rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
      refine (key fun a => hσ ⟨a, rfl⟩).trans ?_
      rw [hb0 rfl]
      exact congrFun (congrFun (map_zero coboundary) _) _) hω'
    exact h0 ▸ Submodule.zero_mem _
  | succ k =>
    set e := (fun s => b (t ∘ s)) - prism id t (k + 1) m with he
    obtain ⟨ζ, -, hζ⟩ := hops.2.2 k (ω - singularCoboundary ℤ X ℤ k (vertexCochain e)) (by
      rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
      have hσ (a) : SingularSimplex.toMap σ a ∈ W x ⊓ V x := hσ ⟨a, rfl⟩
      refine sub_eq_zero.2 ((key hσ).trans (singularCoboundary_vertexCochain fun i a => ?_).symm)
      refine (hb _ _ fun j => (hσV hσ a _).2.1.2).sub
        (prism_mem id t (continuousAtSubgroup ℤ _) fun u hu => hc u _ fun i => ?_)
      obtain ⟨j, hj | hj⟩ := hu i
      · exact hj ▸ (hσV hσ _ _).1
      · exact hj ▸ (hσV hσ _ _).2.1.1)
      (by rw [map_sub, hω', singularCoboundary_sq_apply, sub_zero])
    exact mem_singularCoboundaries_succ_iff.2 ⟨vertexCochain e + ζ,
      by rw [map_add, hζ, add_sub_cancel]⟩

/-- The class of a singular cocycle that is read off depends on the Čech class alone. -/
theorem IsReadOff.mk_eq_mk {m m' : cocycles X ℤ n} {ω ω' : singularCocyclesB ℤ X ℤ n}
    (h : IsReadOff m.1 ω.1) (h' : IsReadOff m'.1 ω'.1)
    (hm : (m : CechCohomology X ℤ n) = m') :
    @Eq (singularCohomologyB ℤ X ℤ n) (Submodule.Quotient.mk ω) (Submodule.Quotient.mk ω') := by
  have hm : m + -m' ∈ coboundaries X ℤ n :=
    sub_eq_add_neg m m' ▸ QuotientAddGroup.eq_iff_sub_mem.1 hm
  rw [singularCohomologyB.mk_eq_mk_iff, sub_eq_add_neg]
  exact (h.add h'.neg).mem_coboundaries (ω + -ω').2 (m + -m').2 hm

variable (X n) in
/-- **The map from Čech to singular cohomology** with integral coefficients. -/
def toSingular : CechCohomology X ℤ n →+ singularCohomologyB ℤ X ℤ n :=
  .mk' (fun v => Submodule.Quotient.mk (exists_isReadOff v).choose_spec.choose) fun v w => by
    obtain ⟨hv, hv'⟩ := (exists_isReadOff v).choose_spec.choose_spec
    obtain ⟨hw, hw'⟩ := (exists_isReadOff w).choose_spec.choose_spec
    obtain ⟨h, h'⟩ := (exists_isReadOff (v + w)).choose_spec.choose_spec
    exact h'.mk_eq_mk (m' := _ + _) (ω' := _ + _) (hv'.add hw') (h.symm.trans (congrArg₂ _ hv hw))

/-- **The singular class of a Čech cocycle** `m` on a cover `U` is that of each singular cocycle
which agrees with the singular cochain of `m` on the simplices in the members of an open cover `W`,
if these lie in `U x` for all their points `x`. -/
theorem toSingular_mk {m : (Fin (n + 1) → X) → X → ℤ} (hm : m ∈ cocycles X ℤ n)
    {U : (x : X) → OpenNhdsOf x} (hc : ∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (m s) x)
    (hd : ∀ s x, (∀ i, x ∈ U (s i)) → coboundary m s x = 0) {W : Set (Set X)}
    (hW : ∀ V ∈ W, IsOpen V) (hWX : ⋃₀ W = univ) (hWU : ∀ V ∈ W, ∀ x ∈ V, V ⊆ U x)
    {ω : singularCochain X ℤ n} (hω : ω ∈ singularCocyclesB ℤ X ℤ n)
    (h : ∀ σ, (∃ V ∈ W, ∀ t, SingularSimplex.toMap σ t ∈ V) → ω σ = vertexCochain m σ) :
    toSingular X n (QuotientAddGroup.mk ⟨m, hm⟩) = Submodule.Quotient.mk ⟨ω, hω⟩ := by
  choose V hV hxV using fun x => mem_sUnion.1 (hWX.ge (mem_univ x))
  obtain ⟨hv, hv'⟩ := (exists_isReadOff (QuotientAddGroup.mk ⟨m, hm⟩)).choose_spec.choose_spec
  exact hv'.mk_eq_mk (m' := ⟨m, hm⟩) (ω' := ⟨ω, hω⟩) ⟨U, fun x => ⟨⟨V x, hW _ (hV x)⟩, hxV x⟩, hc,
    hd, fun x => hWU _ (hV x), fun σ x hσ => h σ ⟨_, hV x, hσ⟩⟩ hv.symm

end CechCohomology
