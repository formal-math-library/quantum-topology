/-
The singly pointed diagram of subfamilies with connected complements.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.FloerAnalysis.CLS.Bridge

/-!
# Subfamilies as a singly pointed diagram

If `D.genus` circles of each family of a pointed diagram have connected complement, then they
form, with any one of the basepoints, a singly pointed diagram on the same surface, and it is a
diagram of every manifold of which the large one is a diagram: the circles bound discs in the same
handlebodies.

## Main results

* `FloerAnalysis.INV.subDiagram`: the diagram.
* `FloerAnalysis.INV.isDiagramOf_subDiagram`: it is a diagram of the manifold.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {D : PointedDiagram} {eA eB : Fin D.genus → Fin D.d}

/-- What is needed of two selections of circles to make a singly pointed diagram. -/
structure IsSelection (D : PointedDiagram) (eA eB : Fin D.genus → Fin D.d) : Prop where
  /-- There is a circle in each selection. -/
  genus_pos : 0 < D.genus
  /-- No lower circle is selected twice. -/
  lower_injective : Injective eA
  /-- No upper circle is selected twice. -/
  upper_injective : Injective eB
  /-- The selected lower circles do not separate the surface. -/
  lower_compl : IsPreconnected (⋃ i, range (D.lower (eA i)))ᶜ
  /-- The selected upper circles do not separate the surface. -/
  upper_compl : IsPreconnected (⋃ i, range (D.upper (eB i)))ᶜ

/-- The singly pointed diagram of the selected circles and the basepoint `m₀`. -/
abbrev subDiagram (h : IsSelection D eA eB) (m₀ : Fin D.k) : PointedDiagram :=
  { D with
    k := 1
    d := D.genus
    d_add_one := rfl
    d_pos := h.genus_pos
    lower := D.lower ∘ eA
    upper := D.upper ∘ eB
    w := fun _ => D.w m₀
    lower_isSmoothEmbedding := fun i => D.lower_isSmoothEmbedding (eA i)
    upper_isSmoothEmbedding := fun i => D.upper_isSmoothEmbedding (eB i)
    lower_disjoint := fun _ _ hij => D.lower_disjoint (h.lower_injective.ne hij)
    upper_disjoint := fun _ _ hij => D.upper_disjoint (h.upper_injective.ne hij)
    transverse := fun i j => D.transverse (eA i) (eB j)
    w_injective := fun i j _ => Subsingleton.elim i j
    w_notMem := fun _ hm => D.w_notMem m₀ (hm.imp
      (fun hx => by obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact mem_iUnion.2 ⟨eA i, hi⟩)
      fun hx => by obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact mem_iUnion.2 ⟨eB i, hi⟩)
    lower_component := fun p hp => ⟨0, h.lower_compl.subset_connectedComponentIn hp subset_rfl
      fun hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact D.w_notMem m₀ (Or.inl (mem_iUnion.2 ⟨eA i, hi⟩)),
      fun _ _ => Subsingleton.elim _ _⟩
    upper_component := fun p hp => ⟨0, h.upper_compl.subset_connectedComponentIn hp subset_rfl
      fun hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact D.w_notMem m₀ (Or.inr (mem_iUnion.2 ⟨eB i, hi⟩)),
      fun _ _ => Subsingleton.elim _ _⟩ }

/-- **The subfamilies present the same manifold.** -/
theorem isDiagramOf_subDiagram (h : IsSelection D eA eB) (m₀ : Fin D.k) {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (hD : D.IsDiagramOf o) :
    (subDiagram h m₀).IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, hc⟩ := hD
  set E := subDiagram h m₀
  have hι := hc.complexStructure.isEmbedding
  set castE := Fin.cast E.genus_add_k_sub_one
  set old : Fin D.d → Fin (D.genus + D.k - 1) := Fin.cast D.genus_add_k_sub_one.symm
  have hcast : Surjective castE := fun i => ⟨Fin.cast E.genus_add_k_sub_one.symm i, rfl⟩
  have hset : ∀ c : Fin E.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => ι ∘ c (castE i)) = ι '' ⋃ i, range (c i) := fun c => by
    rw [Manifold3.circleSet_comp]
    exact congrArg _ (hcast.iUnion_comp fun i => range (c i))
  have hcomp : ∀ c : Fin E.d → Circle → D.Surface,
      (∀ p ∉ ⋃ i, range (c i), ∃! m, E.w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      ∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (castE i)),
        ∃! m, (ι ∘ E.w) m ∈ connectedComponentIn
          ((H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (castE i))) x := fun c hc' x hx => by
    have hdiff : (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (castE i)) =
        ι '' (⋃ i, range (c i))ᶜ := by
      rw [hset, image_compl_eq_range_sdiff_image hι.injective, hc.complexStructure.range_eq]
    rw [hdiff] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hι rfl p]
    simpa only [comp_apply, hι.injective.mem_set_image] using hc' p hp
  have hinj : ∀ e : Fin D.genus → Fin D.d, Injective e →
      Injective fun i => old (e (castE i)) :=
    fun e he => (Fin.cast_injective _).comp (he.comp (Fin.cast_injective _))
  refine ⟨H₁, H₂, ι,
    { isPointed := ?_
      complexStructure := hc.complexStructure
      lower_isSmoothEmbedding := fun i => hc.lower_isSmoothEmbedding (old (eA (castE i)))
      upper_isSmoothEmbedding := fun i => hc.upper_isSmoothEmbedding (old (eB (castE i)))
      exists_crossing := fun i j =>
        hc.exists_crossing (old (eA (castE i))) (old (eB (castE j))) }⟩
  have hp := hc.isPointed
  exact
    { isHeegaardSplitting := hp.isHeegaardSplitting
      lower_isEmbedding := fun i => hp.lower_isEmbedding (old (eA (castE i)))
      upper_isEmbedding := fun i => hp.upper_isEmbedding (old (eB (castE i)))
      lower_subset := fun i => hp.lower_subset (old (eA (castE i)))
      upper_subset := fun i => hp.upper_subset (old (eB (castE i)))
      lower_disjoint := fun _ _ hij => hp.lower_disjoint ((hinj eA h.lower_injective).ne hij)
      upper_disjoint := fun _ _ hij => hp.upper_disjoint ((hinj eB h.upper_injective).ne hij)
      lower_bounds := fun i => hp.lower_bounds (old (eA (castE i)))
      upper_bounds := fun i => hp.upper_bounds (old (eB (castE i)))
      transverse := fun x hx => by
        rw [hset E.lower, hset E.upper, ← image_inter hι.injective] at hx
        obtain ⟨p, hp', rfl⟩ := hx
        obtain ⟨c, hc'⟩ := E.exists_isCrossingChart hp'
        have h1 : IsEmbedding ι := hι
        have key := hc'.imageChart h1
        rw [hset E.lower, hset E.upper, ← hc.complexStructure.range_eq, ← image_univ]
        exact ⟨_, key⟩
      basepoint_pos := one_pos
      basepoint_injective := fun i j _ => Subsingleton.elim i j
      basepoint_mem := fun i => ⟨(hp.basepoint_mem m₀).1, by
        rw [hset E.lower, hset E.upper, ← image_union]
        simpa only [comp_apply, hι.injective.mem_set_image] using E.w_notMem i⟩
      lower_component := hcomp E.lower E.lower_component
      upper_component := hcomp E.upper E.upper_component }

end FloerAnalysis.INV

end
