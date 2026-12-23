/-
Surgery along a family of solid tori: invariance, uniqueness of the result, the empty family.
-/
import Canon.Clasper.YSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Clasper.GraphTransport

/-!
# Surgery along a family of solid tori

Facts on the relation `Clasper.IsTubeSurgery oM κ oN`, which says that the oriented 3-manifold
`(N, oN)` is obtained from `(M, oM)` by surgery along the solid tori `κ i`, framed by their
parallels.

## Main results

* `Clasper.IsTubeSurgery.congr_right`: the relation is invariant under orientation-preserving
  diffeomorphisms of the result.
* `Clasper.IsTubeSurgery.diffeomorphic`: two results of the surgery along the same solid tori
  are related by an orientation-preserving diffeomorphism.
* `Clasper.isTubeSurgery_of_isEmpty_iff`: surgery along the empty family is
  orientation-preserving diffeomorphism.
* `Clasper.IsTubeSurgery.reindex`: the indexing of the solid tori does not matter.
* `Clasper.IsTubeSurgery.exists_regluing`: the result of a surgery contains a copy of the
  complement of the cores and is the union of this copy and of new solid tori, in which the
  parallels of the old solid tori are meridians.
* `Clasper.IsTubeSurgery.connectedSpace_iff`: the result of a surgery is connected exactly when
  the manifold is.
* `Clasper.TubeSurgery.isOrientedDehnSurgery_of_exchange`: a manifold which receives a map of
  the complement of the link and new solid tori, the map exchanging the two angular coordinates
  of each punctured solid torus, is a result of the surgery with coefficient `0 / 1`.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {ι : Type*} {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

namespace TubeSurgery

/-- Uniqueness of the result of a surgery along a tube, with the second set of gluing data
given on an open set that is equal to the complement of the link. -/
theorem diffeomorphic_of_surgeryData {c : ℕ} {L : Knot.Link (𝓡 3) M c} {T : Knot.Tube L}
    (h : Manifold3.IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN) [T2Space N']
    (U : TopologicalSpace.Opens M) (hU : U = L.complement) (f' : U → N')
    (g' : Fin c → ℝ × ℂ → N') (r' s' : Fin c → ℤ)
    (hf' : Topology.IsOpenEmbedding f') (hfs' : ContMDiff (𝓡 3) (𝓡 3) ∞ f')
    (hfo' : ∃ oU : Manifold.Orientation (𝓡 3) U, oU.Preserves oM Subtype.val ∧
      oU.Preserves oN' f')
    (hgs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g' i))
    (hgo' : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oN' (g' i))
    (hcov' : (Set.range f' ∪ ⋃ i, Set.range (g' i)) = Set.univ)
    (hdet' : ∀ i, s' i * (0 : ℤ) - 1 * r' i = 1)
    (hglue' : ∀ (i : Fin c) (y : U) (t u θ : ℝ),
      (y : M) = T i (((1 : ℤ) : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + ((((0 : ℤ) : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      f' y = g' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    oN.Diffeomorphic oN' := by
  subst hU
  obtain ⟨hN2, hTo, f, g, r, s, hf, hfs, hfo, hgs, hgo, hcov, hdet, hglue⟩ := h
  have := hN2
  obtain ⟨φ, hφ, -⟩ := Manifold3.SurgeryData.exists_diffeomorph (oY := oM) (oM := oN)
    (oM' := oN') (T := T) (p := fun _ => 0) (q := fun _ => 1) hf hfs hfo hgs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue
    hf' hfs' hfo' hgs'
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo' i x)) hcov' hdet'
    hglue'
  exact ⟨φ, hφ⟩

end TubeSurgery

open TubeSurgery

/-- The relation `IsTubeSurgery` is invariant under orientation-preserving diffeomorphisms of
the result of the surgery. -/
theorem IsTubeSurgery.congr_right (h : IsTubeSurgery oM κ oN) (hN : oN.Diffeomorphic oN') :
    IsTubeSurgery oM κ oN' := by
  obtain ⟨c, e, L, T, hT, hN2, hTo, f, g, r, s, hf, hfs, ⟨oU, hU1, hU2⟩, hgs, hgo, hcov, hdet,
    hglue⟩ := h
  obtain ⟨φ, hφ⟩ := hN
  have hφd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x => φ.mdifferentiable (by simp) x
  refine ⟨c, e, L, T, hT, ?_, hTo, φ ∘ f, fun i => φ ∘ g i, r, s, ?_, ?_, ⟨oU, hU1, ?_⟩, ?_, ?_,
    ?_, hdet, ?_⟩
  · have := hN2
    exact φ.toHomeomorph.t2Space
  · exact φ.toHomeomorph.isOpenEmbedding.comp hf
  · exact φ.contMDiff.comp hfs
  · intro y
    exact (hφ (f y)).comp (hU2 y) (hφd _) ((hfs y).mdifferentiableAt (by simp))
  · intro i
    exact φ.contMDiff.comp (hgs i)
  · intro i x
    exact (hφ (g i x)).comp (hgo i x) (hφd _) ((hgs i x).mdifferentiableAt (by simp))
  · ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true,
      Function.comp_apply]
    have hm : φ.symm m ∈ Set.range f ∪ ⋃ i, Set.range (g i) := by rw [hcov]; trivial
    rcases hm with ⟨y, hy⟩ | hm
    · exact Or.inl ⟨y, by rw [hy, φ.apply_symm_apply]⟩
    · obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hm
      exact Or.inr ⟨i, x, by rw [hx, φ.apply_symm_apply]⟩
  · intro i y t u θ hy
    simp only [Function.comp_apply]
    rw [hglue i y t u θ hy]

/-- Two results of the surgery along the same family of solid tori are related by an
orientation-preserving diffeomorphism: neither the order in which the solid tori are listed nor
the gluing maps matter. -/
theorem IsTubeSurgery.diffeomorphic (h : IsTubeSurgery oM κ oN) (h' : IsTubeSurgery oM κ oN') :
    oN.Diffeomorphic oN' := by
  obtain ⟨c, e, L, T, hT, hS⟩ := h
  obtain ⟨c', e', L', T', hT', hN2', hTo', f', g', r', s', hf', hfs', hfo', hgs', hgo', hcov',
    hdet', hglue'⟩ := h'
  have hc : c' = c := Fin.equiv_iff_eq.1 ⟨e'.trans e.symm⟩
  subst hc
  set σ : Fin c' ≃ Fin c' := e'.trans e.symm with hσdef
  have hσ : ∀ j, T' j = T (σ j) := fun j => by
    rw [hT', hT]
    simp [hσdef]
  have hLL : L'.complement = L.complement := by
    ext x
    simp only [SetLike.mem_coe, Knot.Link.mem_complement]
    constructor
    · intro h i t
      have := h (σ.symm i) t
      rwa [← T'.core, hσ, σ.apply_symm_apply, T.core] at this
    · intro h i t
      have := h (σ i) t
      rwa [← T.core, ← hσ, T'.core] at this
  have := hN2'
  refine diffeomorphic_of_surgeryData hS L'.complement hLL f' (fun i => g' (σ.symm i))
    (fun i => r' (σ.symm i)) (fun i => s' (σ.symm i)) hf' hfs' hfo' (fun i => hgs' _)
    (fun i => hgo' _) ?_ (fun i => hdet' _) ?_
  · rw [← hcov']
    congr 1
    exact σ.symm.iSup_comp (g := fun i => Set.range (g' i))
  · intro i y t u θ hy
    refine hglue' (σ.symm i) y t u θ ?_
    rw [hσ, σ.apply_symm_apply]
    exact hy

/-- Given one result `(N, oN)` of the surgery along the solid tori `κ`, the results of that
surgery are exactly the oriented manifolds related to `(N, oN)` by an orientation-preserving
diffeomorphism. -/
theorem IsTubeSurgery.iff_diffeomorphic (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery oM κ oN' ↔ oN.Diffeomorphic oN' :=
  ⟨fun h' => h.diffeomorphic h', fun h' => h.congr_right h'⟩

/-- Surgery along the empty family of solid tori gives the oriented manifold back. -/
theorem isTubeSurgery_of_isEmpty_self [IsEmpty ι] (oM : Manifold.Orientation (𝓡 3) M)
    (κ : ι → ℝ × ℂ → M) : IsTubeSurgery oM κ oM :=
  ⟨0, Equiv.equivOfIsEmpty _ _, emptyLink M, emptyTube M, fun j => j.elim0,
    isOrientedDehnSurgery_emptyTube oM _ _⟩

/-- Surgery along the empty family of solid tori is orientation-preserving diffeomorphism. -/
theorem isTubeSurgery_of_isEmpty_iff [IsEmpty ι] (oM : Manifold.Orientation (𝓡 3) M)
    (κ : ι → ℝ × ℂ → M) (oN : Manifold.Orientation (𝓡 3) N) :
    IsTubeSurgery oM κ oN ↔ oM.Diffeomorphic oN :=
  (isTubeSurgery_of_isEmpty_self oM κ).iff_diffeomorphic

/-- The indexing of the solid tori does not matter. -/
theorem IsTubeSurgery.reindex {ι' : Type*} (f : ι' ≃ ι) (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery oM (fun j => κ (f j)) oN := by
  obtain ⟨c, e, L, T, hT, hS⟩ := h
  exact ⟨c, e.trans f.symm, L, T, fun j => by simp [hT], hS⟩

/-- The indexing of the solid tori does not matter. -/
theorem isTubeSurgery_reindex_iff {ι' : Type*} (f : ι' ≃ ι) :
    IsTubeSurgery oM (fun j => κ (f j)) oN ↔ IsTubeSurgery oM κ oN := by
  refine ⟨fun h => ?_, fun h => h.reindex f⟩
  have h' := h.reindex f.symm
  simpa using h'

/-- The result of a surgery along a non-empty family of solid tori is not empty. -/
theorem IsTubeSurgery.nonempty [Nonempty ι] (h : IsTubeSurgery oM κ oN) : Nonempty N := by
  obtain ⟨c, e, L, T, hT, hN2, hTo, f, g, r, s, -⟩ := h
  exact ⟨g (e.symm (Classical.arbitrary ι)) (0, 0)⟩

/-- The solid tori of a surgery are embedded and pairwise disjoint: two points with the same
image lie in the same solid torus, have the same disc coordinate, and their circle coordinates
differ by a multiple of `2π`. -/
theorem IsTubeSurgery.eq_of_apply_eq (h : IsTubeSurgery oM κ oN) {i j : ι} {s t : ℝ} {w w' : ℂ}
    (hij : κ i (s, w) = κ j (t, w')) : i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨c, e, L, T, hT, -⟩ := h
  have h1 : T (e.symm i) (s, w) = T (e.symm j) (t, w') := by
    rw [hT, hT]
    simpa using hij
  obtain ⟨h2, h3⟩ := T.injective h1
  exact ⟨e.symm.injective h2, h3⟩

/-- The solid tori of a surgery are smooth. -/
theorem IsTubeSurgery.contMDiff (h : IsTubeSurgery oM κ oN) (i : ι) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (κ i) := by
  obtain ⟨c, e, L, T, hT, -⟩ := h
  have h1 := T.contMDiff_self (e.symm i)
  rw [hT] at h1
  simpa using h1

/-- The solid tori of a surgery preserve orientation. -/
theorem IsTubeSurgery.preserves (h : IsTubeSurgery oM κ oN) (i : ι) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oM (κ i) := by
  obtain ⟨c, e, L, T, hT, hN2, hTo, -⟩ := h
  have h1 := hTo (e.symm i)
  rw [hT] at h1
  simpa using h1

/-- A non-empty family of solid tori cannot be used for surgery both in an oriented manifold and
in the same manifold with the opposite orientation: the solid tori have to be positively
oriented. -/
theorem IsTubeSurgery.not_neg [Nonempty ι] (h : IsTubeSurgery oM κ oN) :
    ¬ IsTubeSurgery (-oM) κ oN' := fun h' =>
  (h.preserves (Classical.arbitrary ι) 0).not_neg (h'.preserves (Classical.arbitrary ι) 0)

/-- The result of a surgery along a family of solid tori is Hausdorff. -/
theorem IsTubeSurgery.t2Space (h : IsTubeSurgery oM κ oN) : T2Space N := by
  obtain ⟨c, e, L, T, -, hN2, -⟩ := h
  exact hN2

/-- The result of a surgery along a family of solid tori in a compact manifold is compact. -/
theorem IsTubeSurgery.compactSpace [CompactSpace M] (h : IsTubeSurgery oM κ oN) :
    CompactSpace N := by
  obtain ⟨c, e, L, T, -, hN2, -, f, g, r, s, hf, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  have := hN2
  exact Manifold3.SurgeryData.compactSpace hf.isEmbedding hgs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue

/-! ### Locality -/

section Locality

open Set

/-- The points of the solid tori of a surgery with non-zero disc coordinate do not lie on the
cores. -/
theorem IsTubeSurgery.notMem_tubeCores (h : IsTubeSurgery oM κ oN) (x : ι) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) : κ x (t, w) ∉ GraphClasper.tubeCores κ := by
  intro hm
  obtain ⟨y, s, hs⟩ := mem_iUnion.1 hm
  exact hw (h.eq_of_apply_eq hs.symm).2.1

/-- Locality of a surgery along solid tori: the result contains a copy of the complement of
the cores, and is the union of this copy and of new solid tori, whose cores are not in the
copy; the punctured solid torus around each core is carried onto the punctured new solid torus
with the two angular coordinates exchanged, so that the parallels of the old solid torus become
meridians of the new one. -/
theorem IsTubeSurgery.exists_regluing (h : IsTubeSurgery oM κ oN) :
    ∃ (f : ↥(GraphClasper.tubeCores κ)ᶜ → N) (ν : ι → ℝ × ℂ → N),
      Topology.IsOpenEmbedding f ∧ (∀ x, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν x)) ∧
      (∀ x s, ν x (s, 0) ∉ range f) ∧ (range f ∪ ⋃ x, range (ν x)) = univ ∧
      ∀ (x : ι) (t φ r : ℝ) (_ : 0 < r)
        (hm : κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
          (GraphClasper.tubeCores κ)ᶜ),
        f ⟨_, hm⟩ = ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨c, eqv, L, T, hT, hN2, -, e, g, r, s, he, -, -, hgs, -, hcov, hdet, hglue⟩ := h
  have hset : (L.complement : Set M) = (GraphClasper.tubeCores κ)ᶜ := by
    ext p
    change p ∈ L.complement ↔ _
    rw [Knot.Link.mem_complement, mem_compl_iff, GraphClasper.tubeCores, mem_iUnion]
    constructor
    · rintro hp ⟨x, t, hx⟩
      refine hp (eqv.symm x) t ?_
      rw [← T.core, hT, Equiv.apply_symm_apply]
      exact hx
    · rintro hp i t hi
      refine hp ⟨eqv i, t, ?_⟩
      rw [← hi, ← T.core, hT]
  have hr : ∀ i, r i = -1 := fun i => by have := hdet i; linarith
  let Φ : ↥(GraphClasper.tubeCores κ)ᶜ ≃ₜ ↥(L.complement : Set M) := Homeomorph.setCongr hset.symm
  refine ⟨fun p => e (Φ p), fun x => g (eqv.symm x) ∘ Manifold3.SurgeryData.shear (s (eqv.symm x)),
    he.comp Φ.isOpenEmbedding, fun x => ?_, fun x a => ?_, ?_, fun x t φ ρ hρ hm => ?_⟩
  · exact (hgs _).comp (Manifold3.SurgeryData.contDiff_shear _).contMDiff
  · rintro ⟨p, hp⟩
    refine Manifold3.SurgeryData.core_notMem_range he.isInducing (fun i => (hgs i).continuous)
      hglue (eqv.symm x) a ⟨Φ p, ?_⟩
    have hp' : e (Φ p) = g (eqv.symm x) (Manifold3.SurgeryData.shear (s (eqv.symm x)) (a, 0)) :=
      hp
    rw [hp']
    simp [Manifold3.SurgeryData.shear]
  · refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ range e ∪ ⋃ i, range (g i) := hcov ▸ mem_univ z
    rcases hz with ⟨y, rfl⟩ | hz
    · exact Or.inl ⟨Φ.symm y, by simp⟩
    · obtain ⟨i, ⟨a, w⟩, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨x, rfl⟩ : ∃ x, eqv.symm x = i := ⟨eqv i, by simp⟩
      refine Or.inr (mem_iUnion.2 ⟨x, (a, Complex.exp ((((s (eqv.symm x) : ℝ) * a : ℝ) : ℂ) *
        Complex.I) * w), ?_⟩)
      simp only [Function.comp_apply, Manifold3.SurgeryData.shear]
      rw [← mul_assoc, ← Complex.exp_add]
      simp
  · have hx : ((Φ ⟨_, hm⟩ : ↥(L.complement : Set M)) : M) =
        T (eqv.symm x) (((1 : ℤ) : ℝ) * (t + (s (eqv.symm x) : ℝ) * φ) +
            (s (eqv.symm x) : ℝ) * (-φ),
          Complex.exp (((Real.log ρ : ℝ) : ℂ) +
            ((((0 : ℤ) : ℝ) * (t + (s (eqv.symm x) : ℝ) * φ) +
              (r (eqv.symm x) : ℝ) * (-φ) : ℝ) : ℂ) * Complex.I)) := by
      rw [hT, Equiv.apply_symm_apply, hr]
      change κ x (t, (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = _
      congr 2
      · push_cast
        ring
      · rw [Complex.exp_add, Complex.ofReal_log hρ.le, Complex.exp_log (by exact_mod_cast hρ.ne')]
        congr 2
        push_cast
        ring
    have h1 := hglue (eqv.symm x) (Φ ⟨_, hm⟩) (-φ) (Real.log ρ) (t + (s (eqv.symm x) : ℝ) * φ) hx
    change e (Φ ⟨_, hm⟩) = g (eqv.symm x) (Manifold3.SurgeryData.shear (s (eqv.symm x)) _)
    rw [h1]
    congr 1
    simp only [Manifold3.SurgeryData.shear]
    refine Prod.ext rfl ?_
    simp only
    rw [Complex.exp_add, Complex.ofReal_log hρ.le, Complex.exp_log (by exact_mod_cast hρ.ne'),
      mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Locality

/-! ### Connectedness -/

section Connectedness

open Set

/-- Removing from a preconnected space pieces `V i ∩ Cᶜ` of pairwise disjoint open sets `V i`
whose remaining parts `V i ∩ C` are preconnected leaves a preconnected set: if `C` is open, and
together with the `V i` covers the space, then `C` is preconnected. -/
theorem isPreconnected_of_cover {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {ι : Type*} {C : Set X} {V : ι → Set X} (hC : IsOpen C) (hV : ∀ i, IsOpen (V i))
    (hcov : C ∪ ⋃ i, V i = univ) (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hVC : ∀ i, IsPreconnected (V i ∩ C)) : IsPreconnected C := by
  classical
  intro u v hu hv hCuv hCu hCv
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  -- each piece lies on one side
  have hside : ∀ i, V i ∩ C ⊆ u ∨ V i ∩ C ⊆ v := by
    intro i
    by_contra hcon
    rw [not_or, Set.not_subset, Set.not_subset] at hcon
    obtain ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩⟩ := hcon
    have hav : a ∈ v := (hCuv ha.2).resolve_left hau
    have hbu : b ∈ u := (hCuv hb.2).resolve_right hbv
    obtain ⟨z, hz, hzu, hzv⟩ := hVC i u v hu hv (inter_subset_right.trans hCuv)
      ⟨b, hb, hbu⟩ ⟨a, ha, hav⟩
    have : z ∈ C ∩ (u ∩ v) := ⟨hz.2, hzu, hzv⟩
    rw [hne] at this
    exact this
  let A : Set X := (C ∩ u) ∪ ⋃ i ∈ {i | V i ∩ C ⊆ u}, V i
  let B : Set X := (C ∩ v) ∪ ⋃ i ∈ {i | ¬ V i ∩ C ⊆ u}, V i
  have hA : IsOpen A := (hC.inter hu).union (isOpen_biUnion fun i _ => hV i)
  have hB : IsOpen B := (hC.inter hv).union (isOpen_biUnion fun i _ => hV i)
  have hAB : univ ⊆ A ∪ B := by
    intro x _
    have hx : x ∈ C ∪ ⋃ i, V i := hcov ▸ mem_univ x
    rcases hx with hx | hx
    · rcases hCuv hx with h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hiu : V i ∩ C ⊆ u
      · exact Or.inl (Or.inr (mem_biUnion hiu hi))
      · exact Or.inr (Or.inr (mem_biUnion hiu hi))
  obtain ⟨a, ha⟩ := hCu
  obtain ⟨b, hb⟩ := hCv
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_univ A B hA hB hAB ⟨a, mem_univ a, Or.inl ha⟩
    ⟨b, mem_univ b, Or.inl hb⟩
  rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
  · have : z ∈ C ∩ (u ∩ v) := ⟨hzA.1, hzA.2, hzB.2⟩
    rw [hne] at this
    exact this
  · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzB
    rcases hside j with h | h
    · exact hj h
    · have : z ∈ C ∩ (u ∩ v) := ⟨hzA.1, hzA.2, h ⟨hzj, hzA.1⟩⟩
      rw [hne] at this
      exact this
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzA
    have : z ∈ C ∩ (u ∩ v) := ⟨hzB.1, hi ⟨hzi, hzB.1⟩, hzB.2⟩
    rw [hne] at this
    exact this
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzA
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzB
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact (hdisj hij).le_bot ⟨hzi, hzj⟩

/-- A space covered by a preconnected set `C` and preconnected sets `V i` which all meet `C` is
preconnected. -/
theorem preconnectedSpace_of_cover {X : Type*} [TopologicalSpace X] {ι : Type*} {C : Set X}
    {V : ι → Set X} (hcov : C ∪ ⋃ i, V i = univ) (hC : IsPreconnected C)
    (hV : ∀ i, IsPreconnected (V i)) (hVC : ∀ i, (V i ∩ C).Nonempty) : PreconnectedSpace X := by
  refine ⟨?_⟩
  rw [← hcov]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hC
  · have h1 : ∀ i, IsPreconnected (C ∪ V i) := fun i =>
      IsPreconnected.union' ((hVC i).mono (by rw [inter_comm])) hC (hV i)
    have h2 : C ∪ ⋃ i, V i = ⋃ i, (C ∪ V i) := by rw [union_iUnion]
    rw [h2]
    obtain ⟨i₀⟩ := hι
    obtain ⟨x, -, hxC⟩ := hVC i₀
    exact isPreconnected_iUnion ⟨x, mem_iInter.2 fun i => Or.inl hxC⟩ h1

section Tube

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Knot.Link (𝓡 3) Y n}

/-- The part of a solid torus of a tube off its core: the image of the points with non-zero
disc coordinate. -/
theorem range_tube_inter_complement (T : Knot.Tube L) (i : Fin n) :
    range (T i) ∩ (L.complement : Set Y) = T i '' (univ ×ˢ ({0}ᶜ : Set ℂ)) := by
  ext y
  constructor
  · rintro ⟨⟨⟨t, w⟩, rfl⟩, hy⟩
    refine ⟨(t, w), ⟨mem_univ _, ?_⟩, rfl⟩
    rintro (rfl : w = 0)
    exact (L.mem_complement _).1 hy i t (T.core i t).symm
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨mem_range_self _, T.mem_complement i t hw⟩

/-- The part of a solid torus of a tube off its core is preconnected. -/
theorem isPreconnected_range_tube_inter_complement (T : Knot.Tube L) (i : Fin n) :
    IsPreconnected (range (T i) ∩ (L.complement : Set Y)) := by
  rw [range_tube_inter_complement]
  have h1 : IsPreconnected (univ ×ˢ ({0}ᶜ : Set ℂ) : Set (ℝ × ℂ)) :=
    isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  exact h1.image _ (T.continuous i).continuousOn

/-- The complement of a link and the solid tori of a tube cover the manifold. -/
theorem complement_union_iUnion_range_tube (T : Knot.Tube L) :
    (L.complement : Set Y) ∪ ⋃ i, range (T i) = univ := by
  refine eq_univ_of_forall fun y => ?_
  by_cases hy : y ∈ L.complement
  · exact Or.inl hy
  · rw [Knot.Link.mem_complement] at hy
    push Not at hy
    obtain ⟨i, t, rfl⟩ := hy
    exact Or.inr (mem_iUnion.2 ⟨i, (t, 0), T.core i t⟩)

/-- A 3-manifold is preconnected exactly when the complement of a link with a tube is. -/
theorem preconnectedSpace_iff_isPreconnected_complement (T : Knot.Tube L) :
    PreconnectedSpace Y ↔ IsPreconnected (L.complement : Set Y) := by
  constructor
  · intro hY
    refine isPreconnected_of_cover (V := fun i => range (T i)) L.complement.isOpen
      (fun i => (T.isOpenMap i).isOpen_range) (complement_union_iUnion_range_tube T) ?_
      (isPreconnected_range_tube_inter_complement T)
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨⟨t, w⟩, rfl⟩ ⟨⟨t', w'⟩, h⟩
    exact hij (T.injective h).1.symm
  · intro hC
    refine preconnectedSpace_of_cover (V := fun i => range (T i))
      (complement_union_iUnion_range_tube T) hC
      (fun i => isPreconnected_range (T.continuous i)) fun i => ?_
    exact ⟨T i (0, 1), mem_range_self _, T.mem_complement i 0 one_ne_zero⟩

end Tube

/-- A Dehn surgery along a tube does not change the number of pieces: the new manifold is
preconnected exactly when the old one is. -/
theorem preconnectedSpace_iff_of_isOrientedDehnSurgery {c : ℕ} {L : Knot.Link (𝓡 3) M c}
    {T : Knot.Tube L} {p q : Fin c → ℤ}
    (h : Manifold3.IsOrientedDehnSurgery oM T p q oN) :
    PreconnectedSpace M ↔ PreconnectedSpace N := by
  obtain ⟨hN2, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  have := hN2
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hgs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hdet hglue
  have hK : ∀ i t, K i t = g i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hgs i).continuous) hcov hglue hK
  rw [preconnectedSpace_iff_isPreconnected_complement T,
    preconnectedSpace_iff_isPreconnected_complement T', ← hr, ← image_univ,
    he.isInducing.isPreconnected_image, isPreconnected_iff_preconnectedSpace]
  exact ⟨fun h => isPreconnected_univ, fun h => ⟨h⟩⟩

/-- A surgery along a family of solid tori does not change the number of pieces: the new
manifold is preconnected exactly when the old one is. -/
theorem IsTubeSurgery.preconnectedSpace_iff (h : IsTubeSurgery oM κ oN) :
    PreconnectedSpace M ↔ PreconnectedSpace N := by
  obtain ⟨c, e, L, T, -, hs⟩ := h
  exact preconnectedSpace_iff_of_isOrientedDehnSurgery hs

/-- A surgery along a family of solid tori gives a non-empty manifold exactly when the manifold
is not empty. -/
theorem IsTubeSurgery.nonempty_iff (h : IsTubeSurgery oM κ oN) : Nonempty M ↔ Nonempty N := by
  obtain ⟨c, e, L, T, -, -, -, f, g, r, s, -, -, -, -, -, hcov, -, -⟩ := h
  constructor
  · rintro ⟨x⟩
    by_cases hx : x ∈ L.complement
    · exact ⟨f ⟨x, hx⟩⟩
    · rw [Knot.Link.mem_complement] at hx
      push Not at hx
      obtain ⟨i, -⟩ := hx
      exact ⟨g i (0, 0)⟩
  · rintro ⟨y⟩
    have hy : y ∈ Set.range f ∪ ⋃ i, Set.range (g i) := hcov ▸ Set.mem_univ y
    rcases hy with ⟨x, -⟩ | hy
    · exact ⟨x.1⟩
    · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy
      exact ⟨T i (0, 0)⟩

/-- The result of a surgery along a family of solid tori is connected exactly when the manifold
is. -/
theorem IsTubeSurgery.connectedSpace_iff (h : IsTubeSurgery oM κ oN) :
    ConnectedSpace M ↔ ConnectedSpace N := by
  constructor
  · intro hM
    have := h.preconnectedSpace_iff.1 inferInstance
    exact ⟨h.nonempty_iff.1 inferInstance⟩
  · intro hN
    have := h.preconnectedSpace_iff.2 inferInstance
    exact ⟨h.nonempty_iff.2 inferInstance⟩

end Connectedness

/-! ### Surgery presented by maps -/

namespace TubeSurgery

section Exchange

open Set Filter Topology Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n}

/-- The surgery map which exchanges the two angular coordinates of a tube sends the point
`T i (t, exp (u + θ i))` to the point `T i (θ, exp (u - t i))`. -/
theorem surgeryMap_exchange_apply (T : Knot.Tube L) (i : Fin n) (t u θ : ℝ) :
    surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0)
        (T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T i (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
  have h := surgeryMap_apply T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0) i
    (t, (u : ℂ) + (θ : ℂ) * Complex.I)
  rw [expCoord_angleChange] at h
  have h1 : expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I) =
      (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := rfl
  rw [h1] at h
  rw [h]
  simp

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

/-- A surgery presented by maps.  Let `T` be an orientation-preserving tube of a link `L` in
`(Y, oY)`; let `f : Y → N` be smooth, injective and orientation preserving on the complement of
`L`, and let the maps `ν i` be smooth and orientation preserving on the open solid torus
`‖w‖ < 1`.  Suppose that the image of the complement under `f` and the images of the open solid
tori under the `ν i` cover the Hausdorff manifold `N`, and that `f` carries the punctured open
solid torus of `T i` to that of `ν i` with the two angular coordinates exchanged:
`f (T i (t, r e^{iφ})) = ν i (-φ, r e^{it})` for `0 < r < 1`.  Then `(N, oN)` is a result of the
surgery along `T` with coefficient `0 / 1` on every component. -/
theorem isOrientedDehnSurgery_of_exchange [T2Space N] {oY : Manifold.Orientation (𝓡 3) Y}
    (T : Knot.Tube L) (hT : T.PreservesOrientation oY) {f : Y → N} {ν : Fin n → ℝ × ℂ → N}
    (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f L.carrierᶜ) (hinj : InjOn f L.carrierᶜ)
    (hor : ∀ p ∈ L.carrierᶜ, oY.PreservesAt oN f p)
    (hνs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν i) (univ ×ˢ Metric.ball (0 : ℂ) 1))
    (hνo : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oN
        (ν i) q)
    (hcov : (f '' L.carrierᶜ ∪ ⋃ i, ν i '' (univ ×ˢ Metric.ball (0 : ℂ) 1)) = univ)
    (hglue : ∀ (i : Fin n) (t φ r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      f (T i (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        ν i (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oN := by
  classical
  set σ : Y → Y := surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0)
  have hopen : IsOpen L.carrierᶜ := L.isClosed_carrier.isOpen_compl
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  -- the exchanged point, in exponential coordinates
  have hσT : ∀ (i : Fin n) (t u θ : ℝ),
      σ (T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
        T i (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := fun i t u θ =>
    surgeryMap_exchange_apply T i t u θ
  have hσmem : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → σ (T i p) ∈ L.carrierᶜ := by
    intro i p hp
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hp
    have hp' : p = (p.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hw.symm
    rw [hp', hσT]
    exact T.mem_complement i _ (Complex.exp_ne_zero _)
  -- on the punctured open solid torus the two descriptions of the new solid torus agree
  have hkey : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < 1 → ν i p = f (σ (T i p)) := by
    intro i p hp hlt
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hp
    have hp' : p = (p.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hw.symm
    have hu : Real.exp u < 1 := by
      have h1 : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
        rw [Complex.norm_exp]
        simp
      rw [← h1, hw]
      exact hlt
    have e1 : ∀ a : ℝ, Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        ((Real.exp u : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I) := fun a => by
      rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hp', hσT, e1, e1, hglue i θ (-p.1) (Real.exp u) ⟨Real.exp_pos u, hu⟩, neg_neg]
  set h : Fin n → ℝ × ℂ → N := fun i p => if ‖p.2‖ < 1 then ν i p else f (σ (T i p))
  have hh1 : ∀ (i : Fin n) (p : ℝ × ℂ), ‖p.2‖ < 1 → h i p = ν i p := fun i p hp => if_pos hp
  have hh2 : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → h i p = f (σ (T i p)) := by
    intro i p hp
    by_cases hlt : ‖p.2‖ < 1
    · rw [hh1 i p hlt, hkey i p hp hlt]
    · exact if_neg hlt
  have hev1 : ∀ (i : Fin n) (p : ℝ × ℂ), ‖p.2‖ < 1 → h i =ᶠ[𝓝 p] ν i := by
    intro i p hp
    have h1 : {q : ℝ × ℂ | ‖q.2‖ < 1} ∈ 𝓝 p :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp
    filter_upwards [h1] with q hq using hh1 i q hq
  have hev2 : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → h i =ᶠ[𝓝 p] fun q => f (σ (T i q)) := by
    intro i p hp
    have h1 : {q : ℝ × ℂ | q.2 ≠ 0} ∈ 𝓝 p :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp
    filter_upwards [h1] with q hq using hh2 i q hq
  have hfAt : ∀ y ∈ L.carrierᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y := fun y hy =>
    hsm.contMDiffAt (hopen.mem_nhds hy)
  have hνAt : ∀ (i : Fin n) (p : ℝ × ℂ), ‖p.2‖ < 1 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν i) p := fun i p hp =>
    (hνs i).contMDiffAt (hball.mem_nhds ⟨mem_univ _, by simpa using hp⟩)
  have hσAt : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T i p) := by
    intro i p hp
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hp
    have hp' : p = expCoord (p.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hp']
    exact contMDiffAt_surgeryMap T _ _ _ _ i _
  have hσor : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 → oY.PreservesAt oY σ (T i p) := by
    intro i p hp
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hp
    have hp' : p = expCoord (p.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hp']
    exact preservesAt_surgeryMap T hT (fun _ => by norm_num) i _
  have hcomp : ∀ (i : Fin n) (p : ℝ × ℂ), p.2 ≠ 0 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q => f (σ (T i q))) p := by
    intro i p hp
    exact (hfAt _ (hσmem i p hp)).comp p ((hσAt i p hp).comp p (T.contMDiff_self i p))
  have hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i) := by
    intro i p
    by_cases hp : ‖p.2‖ < 1
    · exact (hνAt i p hp).congr_of_eventuallyEq (hev1 i p hp)
    · have hp0 : p.2 ≠ 0 := fun h0 => hp (by rw [h0]; simp)
      exact (hcomp i p hp0).congr_of_eventuallyEq (hev2 i p hp0)
  have hho : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oN (h i) := by
    intro i p
    by_cases hp : ‖p.2‖ < 1
    · exact (hνo i p ⟨mem_univ _, by simpa using hp⟩).congr_of_eventuallyEq (hev1 i p hp).symm
    · have hp0 : p.2 ≠ 0 := fun h0 => hp (by rw [h0]; simp)
      have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p :=
        (T.contMDiff_self i p).mdifferentiableAt (by simp)
      have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) σ (T i p) :=
        (hσAt i p hp0).mdifferentiableAt (by simp)
      have d3 : MDifferentiableAt (𝓡 3) (𝓡 3) f (σ (T i p)) :=
        (hfAt _ (hσmem i p hp0)).mdifferentiableAt (by simp)
      have p1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
          oY (σ ∘ T i) p :=
        Manifold.Orientation.PreservesAt.comp (hσor i p hp0) (hT i p) d2 d1
      have p2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
          oN (f ∘ (σ ∘ T i)) p :=
        Manifold.Orientation.PreservesAt.comp (hor _ (hσmem i p hp0)) p1 d3 (d2.comp p d1)
      exact p2.congr_of_eventuallyEq (hev2 i p hp0).symm
  -- the complement of the link, embedded by `f`
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : L.complement → Y) := contMDiff_subtype_val
  have hes : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : L.complement => f y :=
    hsm.comp_contMDiff hval fun y => y.2
  have hemb : Topology.IsOpenEmbedding fun y : L.complement => f y := by
    refine .of_continuous_injective_isOpenMap hes.continuous (fun y y' hyy' => ?_) ?_
    · exact Subtype.ext (hinj y.2 y'.2 hyy')
    · refine isOpenMap_iff_nhds_le.2 fun y => ?_
      have h1 : Filter.map f (𝓝 (y : Y)) = 𝓝 (f y) :=
        Manifold.map_nhds_eq_of_bijective_mfderiv ((hfAt y y.2).of_le (by simp))
          (SurgeryData.bijective_mfderiv_of_preservesAt (hor y y.2))
      have h2 : Filter.map (Subtype.val : L.complement → Y) (𝓝 y) = 𝓝 (y : Y) :=
        map_nhds_subtype_coe_eq_nhds y.2 (hopen.mem_nhds y.2)
      have h3 : Filter.map (fun y : L.complement => f y) (𝓝 y) = 𝓝 (f y) := by
        rw [← h1, ← h2, Filter.map_map]
        rfl
      exact h3.ge
  refine ⟨inferInstance, hT, fun y => f y, h, fun _ => -1, fun _ => 0, hemb, hes,
    ⟨oY.restrictOpens L.complement, oY.restrictOpens_preserves L.complement, fun y => ?_⟩,
    hhs, hho, ?_, fun _ => by norm_num, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor y y.2)
      (oY.restrictOpens_preserves L.complement y)
      ((hfAt y y.2).mdifferentiableAt (by simp)) ((hval y).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun y => ?_
    have hy : y ∈ f '' L.carrierᶜ ∪ ⋃ i, ν i '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [hcov]
      exact mem_univ y
    rcases hy with ⟨p, hp, rfl⟩ | hy
    · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
      have hq1 : ‖q.2‖ < 1 := by simpa using hq.2
      exact Or.inr (mem_iUnion.2 ⟨i, q, hh1 i q hq1⟩)
  · intro i y t u θ hy
    rw [hh2 i _ (Complex.exp_ne_zero _), hσT]
    change f (y : Y) = _
    rw [hy]
    simp

end Exchange

end TubeSurgery

end Clasper
