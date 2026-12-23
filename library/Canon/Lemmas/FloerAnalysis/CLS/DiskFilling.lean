/-
Whitney disks that miss the divisor of a point, with given boundary arcs.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.PathHomotopy
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Filling boundary arcs away from a point

Homotopic paths in the two tori are the boundary arcs of a Whitney disk.  A connected surface
stays connected without one point `o`, and its symmetric product maps into that of the whole
surface missing the divisor of `o`.  So arcs which no additive invariant of paths of the
punctured surface tells apart bound a Whitney disk of multiplicity zero at `o`.

## Main results

* `FloerAnalysis.exists_isWhitneyDisk_of_homotopic`: homotopic arcs bound a disk.
* `FloerAnalysis.pathConnectedSpace_puncture`: the punctured surface is connected.
* `FloerAnalysis.exists_isWhitneyDisk_avoiding`: the filling away from a point.
-/

noncomputable section

namespace FloerAnalysis

open Set Topology HeegaardFloer

/-- Homotopic paths in two subsets are the boundary arcs of a Whitney disk. -/
theorem exists_isWhitneyDisk_of_homotopic {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}
    {x y : X} {pa pb : Path x y} (ha : ∀ t, pa t ∈ Tα) (hb : ∀ t, pb t ∈ Tβ)
    (H : Path.Homotopy pb pa) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      (∀ t, u (WhitneyPath.strip (t, 1)) = pa t ∧ u (WhitneyPath.strip (t, 0)) = pb t) ∧
      range u ⊆ range H := by
  have hx : x ∈ Tα ∩ Tβ := ⟨pa.source ▸ ha 0, pb.source ▸ hb 0⟩
  have hy : y ∈ Tα ∩ Tβ := ⟨pa.target ▸ ha 1, pb.target ▸ hb 1⟩
  let sq : C(unitInterval × unitInterval, X) :=
    H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  let γ : Path (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) :=
    { toFun := fun t => ⟨sq.curry t,
        by change H (0, t) ∈ Tβ; rw [H.apply_zero]; exact hb t,
        by change H (1, t) ∈ Tα; rw [H.apply_one]; exact ha t⟩
      continuous_toFun := Continuous.subtype_mk sq.curry.continuous _
      source' := Subtype.ext (ContinuousMap.ext fun s => H.source s)
      target' := Subtype.ext (ContinuousMap.ext fun s => H.target s) }
  refine ⟨WhitneyPath.toDiskMap γ, WhitneyPath.isWhitneyDisk_toDiskMap γ,
    fun t => ⟨?_, ?_⟩, ?_⟩
  · rw [WhitneyPath.toDiskMap_strip]
    exact H.apply_one t
  · rw [WhitneyPath.toDiskMap_strip]
    exact H.apply_zero t
  · rintro _ ⟨z, rfl⟩
    exact ⟨((WhitneyPath.lift z).2, (WhitneyPath.lift z).1), rfl⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- The surface without the point `o`. -/
def puncture (o : S) : TopologicalSpace.Opens S := ⟨{o}ᶜ, isClosed_singleton.isOpen_compl⟩

variable [ChartedSpace ℂ S]

omit [T2Space S] in
/-- A point of a space with charts in the plane has a neighbourhood that stays connected without
the point and is not the point alone. -/
theorem exists_punctured_nhds (o : S) :
    ∃ B : Set S, B ∈ 𝓝 o ∧ IsConnected (B \ {o}) := by
  set c := chartAt ℂ o
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 c.open_target (c o) (c.map_source (mem_chart_source ℂ o))
  refine ⟨c.symm '' Metric.ball (c o) r, ?_, ?_⟩
  · have h := c.symm.image_mem_nhds (x := c o) (c.map_source (mem_chart_source ℂ o))
      (Metric.ball_mem_nhds _ hr)
    rwa [c.left_inv (mem_chart_source ℂ o)] at h
  · have heq : c.symm '' Metric.ball (c o) r \ {o} =
        c.symm '' (Metric.ball (c o) r \ {c o}) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hz⟩
        exact ⟨w, ⟨hw, fun h => hz (by rw [mem_singleton_iff.1 h, mem_singleton_iff,
          c.left_inv (mem_chart_source ℂ o)])⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, fun h => hne (by
          rw [mem_singleton_iff, ← c.right_inv (hball hw), mem_singleton_iff.1 h])⟩
    rw [heq]
    refine IsConnected.image ?_ _ (c.continuousOn_symm.mono (sdiff_subset.trans hball))
    have h1 : IsConnected (Metric.ball (0 : ℂ) r \ {0}) := by
      have hpc : IsConnected (Ioo 0 r ×ˢ (univ : Set ℝ)) :=
        (isConnected_Ioo hr).prod isConnected_univ
      have himg : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
          (Ioo 0 r ×ˢ univ) = Metric.ball (0 : ℂ) r \ {0} := by
        ext z
        simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists, mem_sdiff,
          Metric.mem_ball, dist_zero_right, mem_singleton_iff]
        constructor
        · rintro ⟨a, θ, ⟨ha, har⟩, rfl⟩
          refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') (Complex.exp_ne_zero _)⟩
          simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos ha, har]
        · rintro ⟨hz, hz0⟩
          exact ⟨‖z‖, z.arg, ⟨norm_pos_iff.2 hz0, hz⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      rw [← himg]
      exact hpc.image _ (by fun_prop)
    have h2 : (fun w => c o + w) '' (Metric.ball (0 : ℂ) r \ {0}) =
        Metric.ball (c o) r \ {c o} := by
      rw [image_sdiff (add_right_injective _), image_singleton, add_zero,
        image_add_left, preimage_add_ball]
      simp
    rw [← h2]
    exact h1.image _ (by fun_prop)

/-- A connected surface stays path connected without a point. -/
theorem pathConnectedSpace_puncture [ConnectedSpace S] (o : S) :
    PathConnectedSpace (puncture o) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨B, hB, hBc⟩ := exists_punctured_nhds o
  obtain ⟨b, hb⟩ := hBc.nonempty
  set C := connectedComponentIn ({o}ᶜ : Set S) b with hC
  have hCo : IsOpen C := isClosed_singleton.isOpen_compl.connectedComponentIn
  have hBC : B \ {o} ⊆ C := hBc.isPreconnected.subset_connectedComponentIn hb fun z hz => hz.2
  have hall : ({o}ᶜ : Set S) ⊆ C := by
    intro z hz
    by_contra hzC
    set D := connectedComponentIn ({o}ᶜ : Set S) z with hD
    have hDC : Disjoint D C := Set.disjoint_left.2 fun w hwD hwC => hzC (by
      rw [hC, connectedComponentIn_eq hwC, ← connectedComponentIn_eq hwD]
      exact mem_connectedComponentIn hz)
    have hclosed : IsClosed D := by
      refine closure_subset_iff_isClosed.1 fun w hw => ?_
      by_cases hwo : w = o
      · subst hwo
        obtain ⟨v, hvB, hvD⟩ := mem_closure_iff_nhds.1 hw B hB
        exact absurd (hBC ⟨hvB, connectedComponentIn_subset _ _ hvD⟩)
          (Set.disjoint_left.1 hDC hvD)
      · obtain ⟨v, hvE, hvD⟩ := mem_closure_iff_nhds.1 hw _
          ((isClosed_singleton.isOpen_compl.connectedComponentIn).mem_nhds
            (mem_connectedComponentIn (F := ({o}ᶜ : Set S)) hwo))
        rw [hD, connectedComponentIn_eq hvD, ← connectedComponentIn_eq hvE]
        exact mem_connectedComponentIn hwo
    have huniv : D = univ :=
      IsClopen.eq_univ ⟨hclosed, isClosed_singleton.isOpen_compl.connectedComponentIn⟩
        ⟨z, mem_connectedComponentIn hz⟩
    exact (connectedComponentIn_subset _ _ (huniv ▸ mem_univ o : o ∈ D)) rfl
  have hconn : IsConnected ({o}ᶜ : Set S) := by
    have : ({o}ᶜ : Set S) = C := hall.antisymm (connectedComponentIn_subset _ _)
    rw [this]
    exact ⟨⟨b, mem_connectedComponentIn hb.2⟩, isPreconnected_connectedComponentIn⟩
  have : ConnectedSpace (puncture o) := isConnected_iff_connectedSpace.1 hconn
  have : LocallyPathConnectedSpace (puncture o) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (puncture o)
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ConnectedSpace S] {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S] in
/-- The inclusion of an open part of the surface maps the symmetric products continuously. -/
theorem continuous_map_subtype (U : TopologicalSpace.Opens S) :
    Continuous (SymmetricProductSpace.map (d := d) ((↑) : U → S)) := by
  refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 ?_
  refine Continuous.congr (f := fun p : Fin d → U => SymmetricProductSpace.mk fun k => (p k : S))
    (SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
      continuous_subtype_val.comp (continuous_apply k))) fun p => ?_
  exact (SymmetricProductSpace.map_mk _ p).symm

omit [Nonempty S] in
/-- Arcs in the tori that avoid `o`, given by tuples of paths of the punctured surface on which
all additive homotopy invariants of paths have equal sums, bound a Whitney disk of multiplicity
zero at `o`. -/
theorem exists_isWhitneyDisk_avoiding (hd : 2 ≤ d) (o : S) {a b : Fin d → Set S}
    {p q p' q' : Fin d → puncture o} (P : ∀ k, Path (p k) (q k))
    (Q : ∀ k, Path (p' k) (q' k))
    (hp : SymmetricProductSpace.mk p = SymmetricProductSpace.mk p')
    (hq : SymmetricProductSpace.mk q = SymmetricProductSpace.mk q')
    {x y : SymmetricProductSpace S d} (hx : SymmetricProductSpace.mk (fun k => (p k : S)) = x)
    (hy : SymmetricProductSpace.mk (fun k => (q k : S)) = y)
    (ha : ∀ t k, (P k t : S) ∈ a k) (hb : ∀ t k, (Q k t : S) ∈ b k)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ x y : puncture o, Path x y → G),
      (∀ x y z (γ : Path x y) (δ : Path y z), Θ x z (γ.trans δ) = Θ x y γ + Θ y z δ) →
      (∀ x y (γ γ' : Path x y), γ.Homotopic γ' → Θ x y γ = Θ x y γ') →
      ∑ k, Θ (p k) (q k) (P k) = ∑ k, Θ (p' k) (q' k) (Q k)) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus a) (torus b) x y u ∧
      HasMultiplicity SymmetricProductSpace.mk o u 0 ∧
      ∀ t, u (WhitneyPath.strip (t, 1)) = SymmetricProductSpace.mk (fun k => (P k t : S)) ∧
        u (WhitneyPath.strip (t, 0)) = SymmetricProductSpace.mk (fun k => (Q k t : S)) := by
  have := pathConnectedSpace_puncture o
  have : Nonempty (puncture o) := this.nonempty
  let ι : C(SymmetricProductSpace (puncture o) d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map Subtype.val, continuous_map_subtype _⟩
  have hι : ∀ r : Fin d → puncture o,
      ι (SymmetricProductSpace.mk r) = SymmetricProductSpace.mk fun k => (r k : S) :=
    fun r => SymmetricProductSpace.map_mk _ r
  obtain ⟨H₀⟩ := (PathHomotopy.homotopic_of_forall_additive hd P Q hp hq h).symm
  have hxe : x = ι (SymmetricProductSpace.mk p) := by rw [hι, hx]
  have hye : y = ι (SymmetricProductSpace.mk q) := by rw [hι, hy]
  subst hxe hye
  obtain ⟨u, hu, hbd, hrange⟩ := exists_isWhitneyDisk_of_homotopic
    (Tα := torus a) (Tβ := torus b)
    (pa := (PathHomotopy.tuplePath P).map ι.continuous)
    (pb := ((PathHomotopy.tuplePath Q).cast hp hq).map ι.continuous)
    (fun t => ⟨fun k => (P k t : S), fun k => ha t k, (hι _).symm⟩)
    (fun t => ⟨fun k => (Q k t : S), fun k => hb t k, (hι _).symm⟩) (H₀.map ι)
  refine ⟨u, hu, ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty _),
    fun z hz => absurd hz (Finset.notMem_empty _), by simp⟩, fun t => ?_⟩
  · rintro ⟨r, hr, k, hk⟩
    obtain ⟨e, he⟩ := hrange ⟨⟨z, hz⟩, rfl⟩
    rw [diskExtension, dif_pos hz, ← he] at hr
    have hmem : o ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk r) :=
      SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
    obtain ⟨s', hs'⟩ := SymmetricProductSpace.mk_surjective (H₀ e)
    rw [hr, show (H₀.map ι) e = ι (H₀ e) from rfl, ← hs'] at hmem
    rw [hι, SymmetricProductSpace.mem_points_mk] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact (s' j).2 hj
  · exact ⟨(hbd t).1.trans (hι _), (hbd t).2.trans (hι _)⟩

end FloerAnalysis
