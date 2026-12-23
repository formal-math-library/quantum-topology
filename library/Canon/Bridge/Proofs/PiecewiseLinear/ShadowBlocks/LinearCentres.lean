/-
Changes of centres that are linear on chains.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.DerivedIso
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets

/-!
# Maps linear on chains

Two systems of centres of a complex are matched by a bijection of the space that is linear on each
chain, and a bijection affine on the faces carries the chains at given centres to those at the
images of the centres.

## Main results

* `HandleCalculus.exists_bijOn_centres_linear`, `HandleCalculus.eqOn_id_of_linear`: centres moved.
* `HandleCalculus.map_sum_smul_of_affineOn`, `HandleCalculus.isCentreMap_image`,
  `HandleCalculus.image_dualCell_of_affineOn`: centres carried.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {T : SimplicialComplex ℝ E} {c d : Finset E → E}

/-- Two systems of centres are matched by a bijection linear on chains, which carries each dual
cell to the dual cell. -/
theorem exists_bijOn_centres_linear (hT : T.faces.Finite) (hc : IsCentreMap T c)
    (hd : IsCentreMap T d) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h T.space T.space ∧
      (∀ s ∈ T.faces, h '' dualCell T c s = dualCell T d s) ∧
      ∀ C : Finset (Finset E), IsFaceChain T C → ∀ l : Finset E → ℝ, (∀ r ∈ C, 0 ≤ l r) →
        ∑ r ∈ C, l r = 1 → h (∑ r ∈ C, l r • c r) = ∑ r ∈ C, l r • d r := by
  obtain ⟨h, hh, -, hcell, haff⟩ := exists_bijOn_chains (i := id) (p := fun _ ↦ True)
    (A := derived T c hc) hT hc hd (fun x ↦ by simp only [mem_derived, imp_true_iff, true_and])
    (by simpa using bijOn_id _) fun r _ _ s _ _ ↦ Iff.rfl
  rw [(isSubdivision_derived hc).space_eq] at hh
  refine ⟨h, hh, fun s hs ↦ hcell s hs trivial fun _ _ _ ↦ trivial, fun C hC l hl hl1 ↦ ?_⟩
  have hne : C.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
  obtain ⟨g, hg⟩ := exists_affine_interpolation
    ((derived T c hc).indep (mem_derived.2 ⟨C, hC, hne, rfl⟩)) fun z ↦ d (invFunOn c T.faces z)
  have hgv : ∀ r ∈ C, g (c r) = d r := fun r hr ↦ by
    rw [hg _ (Finset.mem_image_of_mem c hr), hc.injOn.leftInvOn_invFunOn (hC.1 r hr)]
  have hmem : ∑ r ∈ C, l r • c r ∈ convexHull ℝ ((C.image c : Finset E) : Set E) :=
    (convex_convexHull ℝ _).sum_mem hl hl1 fun r hr ↦
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem c hr))
  rw [haff g C hC hne (fun _ _ ↦ trivial) hgv hmem, affine_map_finsetSum g C hl1]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [hgv r hr]

omit [FiniteDimensional ℝ E] in
/-- Such a bijection is the identity on a face on whose faces the centres agree. -/
theorem eqOn_id_of_linear (hc : IsCentreMap T c) {h : E → E}
    (hlin : ∀ C : Finset (Finset E), IsFaceChain T C → ∀ l : Finset E → ℝ, (∀ r ∈ C, 0 ≤ l r) →
      ∑ r ∈ C, l r = 1 → h (∑ r ∈ C, l r • c r) = ∑ r ∈ C, l r • d r)
    {t : Finset E} (ht : t ∈ T.faces) (hagree : ∀ r ∈ T.faces, r ⊆ t → c r = d r) :
    EqOn h id (convexHull ℝ (t : Set E)) := fun y hy ↦ by
  have hmem : y ∈ chainSet T c {r | r ⊆ t} := by
    rw [chainSet_eq_biUnion (S := {r | r ⊆ t}) hc fun r hr q hq _ ↦ hq.trans hr]
    exact mem_biUnion (x := t) (show t ∈ {r ∈ T.faces | r ∈ {r | r ⊆ t}} from
      ⟨ht, Finset.Subset.refl t⟩) hy
  obtain ⟨C, l, hC, hCt, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc hmem
  rw [hlin C hC l (fun r _ ↦ hl r) hl1, id]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [hagree r (hC.1 r hr) (hCt hr)]

omit [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F] in
/-- A map affine on a face is linear on combinations of its points. -/
theorem map_sum_smul_of_affineOn {f : E → F} {t : Finset E} {g : E →ᴬ[ℝ] F}
    (hg : EqOn f g (convexHull ℝ (t : Set E))) {ι : Type*} {I : Finset ι} {l : ι → ℝ}
    {z : ι → E} (hl : ∀ i ∈ I, 0 ≤ l i) (hl1 : ∑ i ∈ I, l i = 1)
    (hz : ∀ i ∈ I, z i ∈ convexHull ℝ (t : Set E)) :
    f (∑ i ∈ I, l i • z i) = ∑ i ∈ I, l i • f (z i) := by
  rw [hg ((convex_convexHull ℝ _).sum_mem hl hl1 hz), affine_map_finsetSum g I hl1]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hg (hz i hi)]

variable {T' : SimplicialComplex ℝ F} {f : E → F} {f' : F → E}

omit [FiniteDimensional ℝ E] in
/-- A bijection affine on the faces carries centres to centres. -/
theorem isCentreMap_image (hc : IsCentreMap T c) (hinv : LeftInvOn f' f T.space)
    (haff : ∀ s ∈ T.faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hfaces : T'.faces = Finset.image f '' T.faces) :
    IsCentreMap T' fun r ↦ f (c (r.image f')) := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := hfaces.subset hr
  have hvert : ∀ v ∈ s, f' (f v) = v := fun v hv ↦
    hinv (T.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
  have hinj : InjOn f ↑s := fun u hu v hv h ↦ by rw [← hvert u hu, h, hvert v hv]
  have hback : (s.image f).image f' = s := by
    rw [Finset.image_image]
    exact (Finset.image_congr hvert).trans Finset.image_id
  show f (c ((s.image f).image f')) ∈ _
  rw [hback]
  obtain ⟨w, hw, hw1, hwc⟩ := hc s hs
  obtain ⟨g, hg⟩ := haff s hs
  refine ⟨fun z ↦ w (f' z), fun z hz ↦ ?_, ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    dsimp only
    rw [hvert v hv]
    exact hw v hv
  · rw [Finset.sum_image hinj, ← hw1]
    exact Finset.sum_congr rfl fun v hv ↦ by simp only [hvert v hv]
  · rw [Finset.sum_image hinj, ← hwc, map_sum_smul_of_affineOn hg (fun v hv ↦ (hw v hv).le) hw1
      fun v hv ↦ subset_convexHull ℝ _ hv]
    exact Finset.sum_congr rfl fun v hv ↦ by simp only [hvert v hv]

omit [FiniteDimensional ℝ E] in
/-- A bijection affine on the faces carries the dual cell of a face to the dual cell of its image
at the carried centres. -/
theorem image_dualCell_of_affineOn (hc : IsCentreMap T c) (hinv : LeftInvOn f' f T.space)
    (haff : ∀ s ∈ T.faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hfaces : T'.faces = Finset.image f '' T.faces) {s : Finset E} (hs : s ∈ T.faces) :
    f '' dualCell T c s = dualCell T' (fun r ↦ f (c (r.image f'))) (s.image f) := by
  have hvert : ∀ r ∈ T.faces, ∀ v ∈ r, f' (f v) = v := fun r hr v hv ↦
    hinv (T.convexHull_subset_space hr (subset_convexHull ℝ _ hv))
  have hback : ∀ r ∈ T.faces, (r.image f).image f' = r := fun r hr ↦ by
    rw [Finset.image_image]
    exact (Finset.image_congr (hvert r hr)).trans Finset.image_id
  have hval : ∀ C : Finset (Finset E), IsFaceChain T C → ∀ l : Finset E → ℝ, (∀ r ∈ C, 0 ≤ l r) →
      ∑ r ∈ C, l r = 1 →
      f (∑ r ∈ C, l r • c r) = ∑ r ∈ C, l r • f (c ((r.image f).image f')) := by
    intro C hC l hl hl1
    obtain ⟨t, ht, hle⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
    obtain ⟨g, hg⟩ := haff t (hC.1 t ht)
    rw [map_sum_smul_of_affineOn hg hl hl1 fun r hr ↦ convexHull_mono
      (Finset.coe_subset.2 (hle r hr)) (openFace_subset_convexHull r (hc r (hC.1 r hr)))]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hback r (hC.1 r hr)]
  have hc' := isCentreMap_image hc hinv haff hfaces
  rw [dualCell_eq_chainSet, dualCell_eq_chainSet]
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, l, hC, hCs, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc hx
    rw [hval C hC l (fun r _ ↦ hl r) hl1]
    refine sum_smul_mem_chainSet (h := fun r : Finset E ↦ r.image f)
      (c := fun r ↦ f (c (r.image f'))) ⟨?_, ?_⟩
      (fun r hr ↦ Finset.image_subset_image (hCs hr)) (fun r _ ↦ hl r) hl1
    · simp only [Finset.forall_mem_image]
      exact fun r hr ↦ hfaces ▸ mem_image_of_mem _ (hC.1 r hr)
    · simp only [Finset.forall_mem_image]
      exact fun r hr q hq ↦ (hC.2 r hr q hq).imp Finset.image_subset_image
        Finset.image_subset_image
  · obtain ⟨D, m, hD, hDs, hm, -, hm1, rfl⟩ := exists_weights_of_mem_chainSet hc' hy
    have hpre : ∀ r ∈ D, r.image f' ∈ T.faces ∧ (r.image f').image f = r := fun r hr ↦ by
      obtain ⟨q, hq, rfl⟩ := hfaces.subset (hD.1 r hr)
      rw [hback q hq]
      exact ⟨hq, rfl⟩
    have hinj : InjOn (Finset.image f') ↑D := fun r hr q hq h ↦ by
      rw [← (hpre r hr).2, h, (hpre q hq).2]
    have hC : IsFaceChain T (D.image (Finset.image f')) := by
      refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
      · exact fun r hr ↦ (hpre r hr).1
      · exact fun r hr q hq ↦ (hD.2 r hr q hq).imp Finset.image_subset_image
          Finset.image_subset_image
    have hsum : ∑ r ∈ D.image (Finset.image f'), m (r.image f) = 1 := by
      rw [Finset.sum_image hinj, ← hm1]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [(hpre r hr).2]
    refine ⟨∑ r ∈ D.image (Finset.image f'), m (r.image f) • c r,
      sum_smul_mem_chainSet (h := fun r ↦ r) (S := {r | s ⊆ r}) (by rwa [Finset.image_id'])
        (fun r hr ↦ ?_) (fun r _ ↦ hm _) hsum, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      have := Finset.image_subset_image (f := f') (hDs hq : s.image f ⊆ q)
      rwa [hback s hs] at this
    · rw [hval _ hC _ (fun r _ ↦ hm _) hsum, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [(hpre r hr).2]

end HandleCalculus
