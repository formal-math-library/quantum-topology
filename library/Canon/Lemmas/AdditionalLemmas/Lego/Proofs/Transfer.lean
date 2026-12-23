/-
Complexes of moves of homeomorphic surfaces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PulledOrientation
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PushWalks
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Complexes of moves of homeomorphic surfaces

A homeomorphism of surfaces which preserves orientation and marked points carries markings to
markings and moves to moves.  Surfaces of one type are homeomorphic, marked points to marked points,
and a mirror of one of them corrects the orientation.

## Main results

* `AdditionalLemmas.Lego.exists_homeomorph_markedPoints`: the homeomorphism.
* `AdditionalLemmas.Lego.isSimplyConnectedWith_of_mirror`: one surface of each type is enough.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface SimpleGraph BordismPresentation BordismPresentation.Markings
  BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

/-- The step between neighbours is the edge. -/
theorem stepWalk_copy {V : Type*} {G : SimpleGraph V} {a b x y : V} (h : Near G a b) (ha : a = x)
    (hb : b = y) (hxy : G.Adj x y) :
    ((stepWalk h).append .nil).copy ha hb = .cons hxy .nil := by
  subst ha hb
  rw [stepWalk_of_adj hxy]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y} {g n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A surface has a parametrisation of its boundary circles from the marked points. -/
theorem exists_marked_circles (X : ESurface I S) (hS : IsOfType S g n 0) :
    ∃ γ : Fin n → Circle → S, (∀ i, Continuous (γ i)) ∧ (∀ i, Injective (γ i)) ∧
      (∀ i z, ¬ IsPlanarAt (γ i z)) ∧ (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (∀ d, IsBoundaryCircle I d ↔ ∃ i, range (γ i) = d) ∧ X.markedPoints = range fun i => γ i 1 := by
  have := X.t2Space
  obtain ⟨γ, hc, hi, hb, hd, hcov⟩ := exists_boundary_circles hS
  have hB : I.boundary S = ⋃ i, range (γ i) := by
    rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
    ext x
    rw [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i, z, rfl⟩ := hcov x hx
      exact ⟨i, mem_range_self z⟩
    · rintro ⟨i, z, rfl⟩
      exact hb i z
  have hcirc : ∀ i z, connectedComponentIn (I.boundary S) (γ i z) = range (γ i) := fun i z => by
    rw [hB]
    exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun i => isConnected_range (hc i))
      (fun i => (isCompact_range (hc i)).isClosed) hd (mem_range_self z)
  have hmem : ∀ i z, γ i z ∈ I.boundary S := fun i z => hB ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩
  have hp : ∀ i, ∃ w, γ i w ∈ X.markedPoints := fun i => by
    obtain ⟨p, ⟨hp, hpd⟩, -⟩ := X.existsUnique_markedPoint _ (hmem i 1)
    rw [hcirc] at hpd
    obtain ⟨w, rfl⟩ := hpd
    exact ⟨w, hp⟩
  choose w hw using hp
  have hr : ∀ i, range (fun z => γ i (w i * z)) = range (γ i) := fun i =>
    (Equiv.mulLeft (w i)).surjective.range_comp (γ i)
  refine ⟨fun i z => γ i (w i * z), fun i => (hc i).comp (continuous_const.mul continuous_id),
    fun i z z' h => mul_left_cancel (hi i h), fun i z => hb i _, fun i j hij => ?_, fun d => ?_, ?_⟩
  · show Disjoint (range fun z => γ i (w i * z)) (range fun z => γ j (w j * z))
    rw [hr, hr]
    exact hd hij
  · simp only [hr]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (hB.subset hx)
      exact ⟨i, (hcirc i z).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, hmem i 1, (hcirc i 1).symm⟩
  · ext x
    simp only [mul_one]
    constructor
    · intro hx
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (hB.subset (X.markedPoints_subset hx))
      exact ⟨i, (X.existsUnique_markedPoint _ (hmem i z)).unique ⟨hw i, hcirc i z ▸ mem_range_self _⟩
        ⟨hx, hcirc i z ▸ mem_range_self _⟩⟩
    · rintro ⟨i, rfl⟩
      exact hw i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Surfaces of one type are homeomorphic, marked points to marked points. -/
theorem exists_homeomorph_markedPoints (Z : ESurface I' Y) (X : ESurface I S) (hY : IsOfType Y g n 0)
    (hS : IsOfType S g n 0) : ∃ h : Y ≃ₜ S, h '' Z.markedPoints = X.markedPoints := by
  obtain ⟨γ, hγ, hγi, hγb, hγd, -, hγm⟩ := exists_marked_circles Z hY
  obtain ⟨δ, hδ, hδi, hδb, hδd, -, hδm⟩ := exists_marked_circles X hS
  obtain ⟨h, ε, hh⟩ := hY.exists_homeomorph_of_circles hS hγ hγi hγb hγd hδ hδi hδb hδd
  refine ⟨h, ?_⟩
  rw [hγm, hδm, ← range_comp]
  congr 1
  funext i
  simp [hh]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Homeomorphisms carry the boundary to the boundary. -/
theorem apply_mem_boundary_iff (Z : ESurface I' Y) (X : ESurface I S) (h : Y ≃ₜ S) {y : Y} :
    h y ∈ I.boundary S ↔ y ∈ I'.boundary Y := by
  rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two,
    boundary_eq_setOf_not_isPlanarAt I' Z.finrank_eq_two, mem_ofPred_eq, mem_ofPred_eq,
    isPlanarAt_homeomorph_iff]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A homeomorphism which preserves orientation and marked points is a model of the interior. -/
theorem isInnerModel_homeomorph (hY : IsOfType Y g n 0) (h : Y ≃ₜ S)
    (ho : PreservesInside Z.orientation X.orientation h)
    (hm : h '' Z.markedPoints = X.markedPoints) (M : Marking X) :
    IsInnerModel Z M (I.interior S) h := by
  have := Z.t2Space
  obtain ⟨γ, hγ, hγi, -, -, hγc, -⟩ := exists_marked_circles Z hY
  have hb : h '' I'.boundary Y = I.boundary S := by
    ext x
    rw [h.image_eq_preimage_symm, mem_preimage, ← apply_mem_boundary_iff Z X h, h.apply_symm_apply]
  have hi : h '' (I'.boundary Y)ᶜ = I.interior S := by
    rw [image_compl_eq h.bijective, hb, ModelWithCorners.compl_boundary]
  refine ⟨⟨h.continuous, h.injective.injOn, ?_, ho, ?_, fun d hd => ?_, fun d hd => h.injective.injOn,
    fun d hd => .inr ?_, fun y hy => .inr (hm ▸ mem_image_of_mem h hy)⟩, hi⟩
  · rw [hi]
    exact isCutComponent_outer
      (isAdapted_interior (isConnected_interior X (hY.of_homeomorph h)) M)
  · exact (finite_range fun i => range (γ i)).subset fun d hd => (hγc d).1 hd
  · obtain ⟨i, rfl⟩ := (hγc d).1 hd
    exact ⟨γ i, ((hγ i).isClosedEmbedding (hγi i)).isEmbedding, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hd
    exact ⟨h y, hb ▸ mem_image_of_mem h hy, by rw [h.image_connectedComponentIn hy, hb]⟩

/-- A model of the interior carries a marking to its image. -/
theorem push_interior {π : Y → S} {M : Marking X} (hπ : IsInnerModel Z M (I.interior S) π)
    (R : Marking Z) : (hπ.push R).curves = (fun c => π '' c) '' R.curves ∧
      (hπ.push R).points = π '' R.points ∧ (hπ.push R).seams = (fun s => π '' s) '' R.seams := by
  refine ⟨?_, ?_, ?_⟩
  · show outer M (I.interior S) ∪ _ = _
    rw [eq_empty_of_forall_notMem (s := outer M (I.interior S)) fun c hc =>
      hc.2 (curve_subset_interior M hc.1), empty_union]
  · show M.points \ I.interior S ∪ _ = _
    rw [sdiff_eq_empty.2 (M.points_subset.trans (sUnion_subset fun c => curve_subset_interior M)),
      empty_union]
  · show M.seams \ seamsIn M.seams (I.interior S) ∪ _ = _
    rw [seamsIn_interior, sdiff_self, empty_union]

/-- A homeomorphism and its inverse carry markings to and fro. -/
theorem push_push_symm {h : Y ≃ₜ S} {M : Marking X} {R : Marking Z}
    (hπ : IsInnerModel Z M (I.interior S) h) (hρ : IsInnerModel X R (I'.interior Y) h.symm)
    (N : Marking X) : hπ.push (hρ.push N) = N := by
  obtain ⟨a₁, a₂, a₃⟩ := push_interior hπ (hρ.push N)
  obtain ⟨b₁, b₂, b₃⟩ := push_interior hρ N
  refine Marking.ext ?_ ?_ ?_
  · simp [a₁, b₁, image_image]
  · simp [a₂, b₂, image_image]
  · simp [a₃, b₃, image_image]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The inverse of a homeomorphism which preserves orientation does so, too. -/
theorem preservesInside_symm {h : Y ≃ₜ S} (ho : PreservesInside Z.orientation X.orientation h) :
    PreservesInside X.orientation Z.orientation h.symm := by
  intro x hx
  obtain ⟨f, u, W, hW, hu, hc, hi, hf, h₁, h₂⟩ := ho (h.symm x) (by
    rwa [← apply_mem_boundary_iff Z X h, h.apply_symm_apply])
  refine ⟨h ∘ f, u, W, hW, hu, h.continuous.comp_continuousOn hc, h.injective.comp_injOn hi, ?_, h₂, ?_⟩
  · rw [comp_apply, hf, h.apply_symm_apply]
  · rwa [← comp_assoc, h.symm_comp_self, id_comp]

variable [T2Space S] [T2Space Y]

/-- **Homeomorphic surfaces.**  If the complex of moves of a surface is simply connected, then so is
that of every surface with a homeomorphism which preserves orientation and marked points. -/
theorem isSimplyConnectedWith_of_homeomorph (hY : IsOfType Y g n 0) (hgn : 2 < 2 * g + n)
    (h : Y ≃ₜ S) (ho : PreservesInside Z.orientation X.orientation h)
    (hm : h '' Z.markedPoints = X.markedPoints)
    (hZ : (Surface.legoGraph Z).IsSimplyConnectedWith (relatorCells Z)) :
    (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X) := by
  have hS := hY.of_homeomorph h
  obtain ⟨M, hM⟩ := exists_isStandard X hS hgn
  obtain ⟨R, hR⟩ := exists_isStandard Z hY hgn
  have hπ := isInnerModel_homeomorph hY h ho hm M
  have hρ := isInnerModel_homeomorph hS h.symm (preservesInside_symm ho)
    (by rw [← hm, ← image_comp, h.symm_comp_self, image_id]) R
  have hπρ : ∀ a, pushClass hπ hM (pushClass hρ hR a) = a := by
    rintro ⟨_, N, rfl, hN⟩
    exact Subtype.ext (congrArg Marking.toClass (push_push_symm hπ hρ N))
  have hρπ : ∀ a, pushClass hρ hR (pushClass hπ hM a) = a := by
    rintro ⟨_, N, rfl, hN⟩
    exact Subtype.ext (congrArg Marking.toClass (push_push_symm (h := h.symm) hρ hπ N))
  refine hZ.of_mapWalk (pushClass hπ hM) (fun a => ⟨_, hπρ a⟩)
    (fun _ _ h => stepWalk (near_push hπ hM h)) (fun _ _ _ => stepWalk_append_homotopic _ _)
    (fun _ _ hc => .of_mem (pushWalk_mem hπ hM hc)) (fun a a' he => ?_) fun x y hxy => ?_
  · obtain rfl : a = a' := by rw [← hρπ a, he, hρπ]
    exact ⟨.nil, .refl _⟩
  · have hadj := (near_push hρ hR hxy).resolve_left fun e => hxy.ne (by rw [← hπρ x, e, hπρ])
    exact ⟨_, _, .cons hadj .nil, hπρ x, hπρ y, .of_eq (stepWalk_copy _ _ _ hxy)⟩

omit [T2Space S] [T2Space Y] in
/-- Homeomorphisms which preserve orientations compose. -/
theorem PreservesInside.comp {o₁ o₂ : Manifold.Orientation I' Y} {o : Manifold.Orientation I S}
    {h : Y → S} {r : Y ≃ₜ Y} (Z : ESurface I' Y) (hr : PreservesInside o₁ o₂ r)
    (hh : PreservesInside o₂ o h) : PreservesInside o₁ o (h ∘ r) := by
  intro y hy
  obtain ⟨f, u, W, hW, hu, hc, hi, hf, h₁, h₂⟩ := hr y hy
  obtain ⟨f', u', W', hW', hu', hc', hi', hf', h₁', h₂'⟩ :=
    hh (r y) (by rwa [apply_mem_boundary_iff Z Z r])
  refine ⟨f, u, W, hW, hu, hc, hi, hf, h₁, ?_⟩
  exact (preservesOrientationAt_comp_iff Z.finrank_eq_two hW' hc' hi' hu' h₁' h₂' hW
    (r.continuous.comp_continuousOn hc) (r.injective.comp_injOn hi) hu (by rw [hf', comp_apply, hf])).2 h₂

/-- **One surface of each type is enough.**  If the complex of moves of a surface with a mirror is
simply connected, then so are those of all surfaces of its type. -/
theorem isSimplyConnectedWith_of_mirror (hY : IsOfType Y g n 0) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) {r : Y ≃ₜ Y} (hr : PreservesInside Z.orientation (-Z.orientation) r)
    (hrm : r '' Z.markedPoints = Z.markedPoints)
    (hZ : (Surface.legoGraph Z).IsSimplyConnectedWith (relatorCells Z)) :
    (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X) := by
  obtain ⟨h, hm⟩ := exists_homeomorph_markedPoints Z X hY hS
  have hc : IsPreconnected (I'.boundary Y)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact (isConnected_interior Z hY).isPreconnected
  rcases preservesInside_or_neg X.finrank_eq_two Z.finrank_eq_two X.orientation Z.orientation
    h.continuous h.injective.injOn hc with ho | ho
  · exact isSimplyConnectedWith_of_homeomorph hY hgn h ho hm hZ
  · exact isSimplyConnectedWith_of_homeomorph hY hgn (r.trans h) (hr.comp Z ho)
      ((image_comp h r _).trans (by rw [hrm, hm])) hZ

end AdditionalLemmas.Lego
