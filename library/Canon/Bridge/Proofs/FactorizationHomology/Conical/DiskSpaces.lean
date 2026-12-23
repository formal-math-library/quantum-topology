/-
Disjoint unions of basics shrink around the centres of their charts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelsOver
import Canon.Lemmas.Topology.Conical.DiskOpens
import Canon.Lemmas.Topology.Conical.ParameterShrink
import Canon.Lemmas.Topology.Conical.Pruned

/-!
# Disk spaces

A singular manifold covered by finitely many basics embedded with disjoint images is isomorphic
to their disjoint union, by families of open embeddings, and so shrinks around finitely many
centres.  The models of the disks of a singular manifold are such manifolds.

## Main results

* `Topology.exists_isShrinking_of_basics`.
* `Topology.Model.exists_basics_ofOpens`.
-/

open CategoryTheory Simplicial Opposite Set Topology TopologicalSpace

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace

/-- A singular manifold covered by finitely many basics that are embedded with disjoint images
shrinks around finitely many centres. -/
theorem exists_isShrinking_of_basics {D : ConicallySmoothStratifiedSpace} {ι : Type} [Finite ι]
    {U : ι → ConicallySmoothStratifiedSpace} {f : ∀ i, (U i).carrier → D.carrier}
    (hf : ∀ i, IsConicallySmoothOpenEmbedding (f i)) (hU : ∀ i, (U i).IsBasic)
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hcov : ⋃ i, range (f i) = univ) : ∃ C s, IsShrinking D C s := by
  have : Fintype ι := Fintype.ofFinite ι
  choose φ hφ hφU using hU
  let U' := disjointUnion U
  obtain ⟨s₀, hs₀⟩ := exists_isShrinking (X := U') (fun i => pushChart U i (φ i))
    (fun i => push_mem_charts U i (hφ i)) (fun i j hij => disjoint_left.2 fun x hi hj => by
      obtain ⟨w, rfl⟩ := hi
      obtain ⟨w', hw'⟩ := hj
      exact hij (congrArg Sigma.fst hw').symm) fun ⟨i, x⟩ => by
      obtain ⟨w, rfl⟩ : x ∈ range (φ i).map := (hφU i).ge trivial
      exact ⟨i, w, rfl⟩
  let e : ℝ × U'.carrier → D.carrier := copair U fun i z => f i z.2
  have he : IsOpenEmbeddingFamily ℝ e := isOpenEmbeddingFamily_copair
    (fun i => (hf i).isOpenEmbeddingFamily ℝ) fun i j hij _ => hdisj hij
  have hsurj : ∀ x : D.carrier, ∃ w : U'.carrier, e (0, w) = x := fun x => by
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    exact ⟨pointMk U i w, rfl⟩
  choose g hg using hsurj
  have hg' : IsOpenEmbeddingFamily ℝ fun z : ℝ × D.carrier => g z.2 :=
    he.of_comp isOpenEmbeddingFamily_id fun z => hg z.2
  refine ⟨(fun w => e (0, w)) '' range fun i => (pushChart U i (φ i)).map (0, OpenCone.apex),
    fun z => e (z.1, s₀ (z.1, g z.2)),
    { finite := hs₀.finite.image _
      family := he.comp (hs₀.family.comp hg')
      zero := fun p => (congrArg (fun w => e (0, w)) (hs₀.zero (g p))).trans (hg p)
      fix := ?_
      exists_subset := fun W hW hCW => ?_ }⟩
  · rintro r _ ⟨c, hc, rfl⟩
    have hgc : g (e (0, c)) = c := congrArg Prod.snd
      (he.1.injective (a₁ := ((0 : ℝ), g (e (0, c)))) (a₂ := (0, c))
        (Prod.ext rfl (hg (e (0, c)))))
    show e (r, s₀ (r, g (e (0, c)))) = e (0, c)
    rw [hgc, hs₀.fix r c hc]
    rfl
  · obtain ⟨r, hr⟩ := hs₀.exists_subset ((fun w => e (0, w)) ⁻¹' W)
      (hW.preimage ((continuous_snd.comp he.1.continuous).comp
        (continuous_const.prodMk continuous_id)))
      fun c hc => hCW (mem_image_of_mem _ hc)
    exact ⟨r, fun p => (hr (g p) : e (r, s₀ (r, g p)) ∈ W)⟩

namespace Model

variable {M : SnglrInfty}

/-- The model of a disk is covered by finitely many basics embedded with disjoint images. -/
theorem exists_basics_ofOpens {V : Opens M.space.carrier} (hV : V ∈ M.space.diskOpens) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of (ofOpens V).src.space),
      (∀ i, (U i).toSpace.IsBasic) ∧
        Pairwise (fun i j => Disjoint (range (f i).1) (range (f j).1)) ∧
          ⋃ i, range (f i).1 = univ := by
  obtain ⟨s, hs, hsd, rfl⟩ := hV
  have := M.space.paracompactSpace_opens (s.sup id)
  have hp := M.space.paracompactSpace_opens
  choose φ hφ hc using hs
  let U : s → Snglr := fun c =>
    haveI := hp c.1
    M.space.openSubspace c.1.isOpen
  have hle : ∀ c : s, c.1 ≤ s.sup id := fun c => Finset.le_sup (f := id) c.2
  let f : ∀ c : s, (U c).toSpace.carrier → (ofOpens (s.sup id)).src.space.carrier :=
    fun c x => ⟨x.1, hle c x.2⟩
  have hf : ∀ c, IsConicallySmoothOpenEmbedding (f c) := fun c => by
    have := hp c.1
    exact (M.space.isOpenEmbeddingFamily_codRestrict (s.sup id).isOpen
      (M.space.isOpenEmbeddingFamily_val c.1.isOpen (Fin 0 → ℝ))
      fun z => hle c z.2.2).isConicallySmoothOpenEmbedding
        ⟨⟨f c, (continuous_subtype_val).subtype_mk _⟩, ContinuousMap.id _, fun _ => rfl⟩
        (fun _ => rfl) fun _ _ h => h
  refine ⟨s, inferInstance, U, fun c => ⟨f c, hf c⟩, fun c => ?_, fun c c' hne => ?_, ?_⟩
  · have := hp c.1
    let ψ := φ c.1 c.2
    have hmem : ∀ z, ψ.map z ∈ (c.1 : Set M.space.carrier) := fun z => by
      rw [hc c.1 c.2]
      exact mem_range_self z
    refine ⟨⟨ψ.dim, ψ.link, ψ.str, fun z => ⟨ψ.map z, hmem z⟩⟩,
      M.space.mem_charts_openSubspace c.1.isOpen (hφ c.1 c.2).1, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨z, hz⟩ := (hc c.1 c.2).le x.2
    exact ⟨z, Subtype.ext hz⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact disjoint_left.1 (Opens.coe_disjoint.2 (hsd c.2 c'.2 fun e => hne (Subtype.ext e)))
      x.2 ((congrArg Subtype.val hx' : x'.1 = x.1) ▸ x'.2)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨c, hc', hxc⟩ : ∃ c ∈ s, x.1 ∈ c := by
      simpa [Finset.sup_eq_iSup] using x.2
    exact mem_iUnion.2 ⟨⟨c, hc'⟩, ⟨x.1, hxc⟩, rfl⟩

end Model

end Topology

end
