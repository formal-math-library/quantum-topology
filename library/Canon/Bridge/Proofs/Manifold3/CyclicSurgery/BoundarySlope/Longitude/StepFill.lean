/-
One more strand filled: what happens to the group and to the other half.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfEnd
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SideManifold
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Peripheral

/-!
# Filling the strand between two halves

Filling one more strand kills, over those filled before, the circle of one half at the strand
only.  After the filling the other half goes, off the punctures of the rest, to what the surface
of the stage has outside the first, and all loops of either half are peripheral in the stage.  The
punctures of the halves stay alive before the filling.

## Main results

* `CyclicSurgery.Split.DoubledHalves.circleKernel_insert_le`
* `CyclicSurgery.Split.DoubledHalves.exists_other_half`
* `CyclicSurgery.Split.DoubledHalves.isPeripheralClass_half`
* `CyclicSurgery.Split.DoubledHalves.isAlive_of_dead`
* `CyclicSurgery.Split.image_tubedAt_eq`
-/

open Set Function Metric Topology Real FundamentalGroup Canon
open scoped Manifold ContDiff NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

open TubedPosition.SolidParam

/-- A map carries the class along a path. -/
theorem exists_trans_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) {x₁ x₂ : X} (p : Path x₂ x₁) {y₁ y₂ : Y} (h₁ : r x₁ = y₁) (h₂ : r x₂ = y₂) :
    ∃ q : Path.Homotopic.Quotient y₁ y₂, ∀ z,
      (mapOfEq r h₁ (fundamentalGroupMulEquivOfPath p z)).toPath.trans q =
        q.trans (mapOfEq r h₂ z).toPath := by
  subst h₁ h₂
  refine ⟨qmk (p.map r.continuous).symm, fun z => ?_⟩
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, map_fundamentalGroupMulEquivOfPath,
    fundamentalGroupMulEquivOfPath_apply]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- A connected set in two disjoint closed sets that meets one of them lies in it. -/
theorem subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {A B s : Set X}
    (hs : IsPreconnected s) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hsub : s ⊆ A ∪ B) {x : X} (hx : x ∈ s) (hxA : x ∈ A) : s ⊆ A := fun y hy =>
  (hsub hy).resolve_right fun hyB => by
    obtain ⟨z, -, h1, h2⟩ := isPreconnected_closed_iff.1 hs A B hA hB hsub ⟨x, hx, hxA⟩
      ⟨y, hy, hyB⟩
    exact disjoint_left.1 hAB h1 h2

/-- A composite with a map at a name of the image. -/
theorem map_eq_mapOfEq_comp {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {i : C(A, D)} {ι : C(A, B)} {k : C(C, B)}
    {back : C(B, D)} (hi : i = back.comp ι) {a : A} {c : C} (hb : ι a = k c)
    (hr : (back.comp k) c = i a) {y : FundamentalGroup A a} {x : FundamentalGroup C c}
    (hy : mapOfEq ι hb y = FundamentalGroup.map k c x) :
    FundamentalGroup.map i a y = mapOfEq (back.comp k) hr x := by
  subst hi
  obtain ⟨ly, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
  obtain ⟨lx, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  have e := congrArg (mapOfEq back (show back (k c) = (back.comp ι) a from hr)) hy
  simp only [mapOfEq_apply] at e ⊢
  exact (congrArg qmk (Path.ext rfl)).trans (e.trans (congrArg qmk (Path.ext rfl)))

/-- The image of a homomorphism is infinite when it kills no more than a subgroup of infinite
index. -/
theorem infinite_range_of_ker_le_normal {G G' : Type*} [Group G] [Group G'] (N : Subgroup G)
    [N.Normal] [Infinite (G ⧸ N)] (f : G →* G') (hf : f.ker ≤ N) : Infinite f.range := by
  have : Infinite (G ⧸ f.ker) := Infinite.of_surjective
    (QuotientGroup.map f.ker N (MonoidHom.id G) hf) fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk g, rfl⟩
  exact Infinite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective

section Kernel

variable {M : Type} [TopologicalSpace M] {S : Split M} (H : S.DoubledHalves)
  [PathConnectedSpace S.pieceOne]

/-- **The kernel of one more strand.** -/
theorem circleKernel_insert_le (L : Finset ℕ) {i : ℕ} {c : Bool} {a b : ℕ}
    (h : S.AnnulusHalves (2 * i + 1) (H.half c) (H.half !c) a b) :
    S.circleKernel (Set.inclusion (H.half_subset c) h.base) (filledCircles (insert i L)) ≤
      S.circleKernel (Set.inclusion (H.half_subset c) h.base) (filledCircles L) ⊔
        Subgroup.normalClosure {FundamentalGroup.map
          ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩ h.base h.boundary} := by
  let inc₁ : C(H.half c, S.pieceOne) :=
    ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩
  let inc₂ : C(H.half !c, S.pieceOne) :=
    ⟨Set.inclusion (H.half_subset !c), continuous_inclusion _⟩
  let incT : C(S.tubedAt (2 * i + 1), S.pieceOne) :=
    ⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩
  show S.circleKernel (inc₁ h.base) _ ≤ S.circleKernel (inc₁ h.base) (filledCircles L) ⊔
    Subgroup.normalClosure {FundamentalGroup.map inc₁ h.base h.boundary}
  set N := S.circleKernel (inc₁ h.base) (filledCircles L) ⊔
    Subgroup.normalClosure {FundamentalGroup.map inc₁ h.base h.boundary}
  rw [← QuotientGroup.ker_mk' N]
  refine S.circleKernel_le_of_representsLoop _ fun l hl f hf => ?_
  obtain ⟨m, hm, hlm⟩ := hl
  rcases Finset.mem_insert.1 hm with rfl | hm
  · have hab : l = a ∨ l = b := by
      rcases h.ends with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hlm with el | el
      exacts [.inl (el.trans e.symm), .inr (el.trans e'.symm), .inr (el.trans e'.symm),
        .inl (el.trans e.symm)]
    refine ⟨_, ?_, (QuotientGroup.eq_one_iff _).2
      (Subgroup.mem_sup_right (Subgroup.subset_normalClosure rfl))⟩
    rcases hab with rfl | rfl
    · rw [show f = inc₁.comp h.leftCircle from ContinuousMap.ext fun u => Subtype.ext (hf u)]
      exact (representsLoop_circleClass _).map inc₁
    · let seg : Path (h.symm.incl h.symm.base) (h.incl h.base) :=
        S.tubeSegment h.symm.height h.height
      let segP : Path (inc₂ h.symm.base) (inc₁ h.base) := seg.map incT.continuous
      have e : FundamentalGroup.map inc₁ h.base h.boundary = fundamentalGroupMulEquivOfPath segP
          (FundamentalGroup.map inc₂ h.symm.base h.symm.boundary) := by
        have e₀ : FundamentalGroup.map inc₁ h.base h.boundary =
            FundamentalGroup.map incT _ (h.carried h.symm.boundary) := by
          rw [← h.map_circleClass_eq, ← map_comp_apply incT]
          rfl
        exact e₀.trans ((map_fundamentalGroupMulEquivOfPath incT seg _).trans
          (congrArg _ (map_comp_apply incT h.symm.incl h.symm.base _).symm))
      rw [e, representsLoop_mulEquivOfPath_iff,
        show f = inc₂.comp h.symm.leftCircle from ContinuousMap.ext fun u => Subtype.ext (hf u)]
      exact (representsLoop_circleClass _).map _
  · obtain ⟨g, hg⟩ := exists_representsLoop (inc₁ h.base) f
    exact ⟨g, hg, (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left
      (S.mem_circleKernel_of_representsLoop (show l ∈ filledCircles L from ⟨m, hm, hlm⟩) f hf
        hg))⟩

end Kernel

section Stage

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
  [SecondCountableTopology W] {S : Split M} (H : S.DoubledHalves)
  {P : TubedPosition W} (E : P.SolidParam) (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} {J K : Finset ℕ}

include hW hflat in
/-- **The other half after the filling.** -/
theorem exists_other_half (hJ : J ⊆ Finset.range P.num)
    (hKdef : K = Finset.range P.num \ J) {C : Bool → Set W}
    (hC : ∀ b, C b ⊆ E.stageSurface (negAngles P.num)) (hCc : ∀ b, IsClosed (C b))
    (hCY : ∀ b, j '' H.half b = C b \ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num)))
    (hCdis : ∀ b, Disjoint (C b) (C !b))
    (hCun : ∀ b, C b ∪ C (!b) = E.stageSurface (negAngles P.num)) {c : Bool} {N : Type}
    [TopologicalSpace N] (ν : N ≃ₜ W) {X₁ : ClosedOrientedManifold 2}
    [ConnectedSpace X₁.carrier] {P₁ : Set X₁.carrier} (hP₁ : P₁.Finite) {incl : X₁.carrier → N}
    (hcont : Continuous (P₁ᶜ.domRestrict incl))
    (hmem : ∀ p ∉ P₁, ν (incl p) ∈
      E.stageSurface (strandArcs P.num J) \ E.band (strandArcs P.num K))
    {p₁ : X₁.carrier} (hp₁ : p₁ ∉ P₁) {x₁ : H.half c} (hp₁v : ν (incl p₁) = j x₁)
    {X₂ : ClosedOrientedManifold 2} [ConnectedSpace X₂.carrier] (Φ₂ : X₂.carrier ≃ₜ C !c)
    {R₂ : Set X₂.carrier} (hR₂ : R₂.Finite)
    (hR₂c : ∀ p, (Φ₂ p : W) ∈ E.centres (strandArcs P.num K) → p ∈ R₂)
    {s₂ : C(H.half !c, (R₂ᶜ : Set X₂.carrier))} (hs₂ : ∀ y, (Φ₂ (s₂ y) : W) = j y)
    (x₂ : H.half !c) :
    ∃ v : C((R₂ᶜ : Set X₂.carrier), W),
      (∀ p, v p ∈ E.stageSurface (strandArcs P.num J)) ∧ (∀ y, v (s₂ y) = j y) ∧
      ∀ p, ∀ q ∉ P₁, ν (incl q) ≠ v p := by
  have hpn := P.num_pos
  have hall : strandArcs P.num J ∪ strandArcs P.num K = negAngles P.num := by
    rw [← strandArcs_union, hKdef, Finset.union_sdiff_of_subset hJ, strandArcs_range hpn]
  obtain ⟨er, her, herb⟩ := E.exists_retract_discs hW hflat
    (A := strandArcs P.num J) (B := strandArcs P.num K)
    ((isArcs_strandArcs hpn J).union (isArcs_strandArcs hpn K))
  have hstage : ∀ y, y ∈ E.stageSurface (strandArcs P.num J) \
      E.band (strandArcs P.num K) → y ∈ C c ∪ C !c := by
    rintro y ⟨hy, hyb⟩
    rw [hCun]
    by_cases hb : y ∈ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num J))
    · obtain ⟨⟨z, η⟩, ⟨-, hη⟩, rfl⟩ := hb
      exact E.hat_cap_mem_stageSurface ⟨hall ▸ .inl hη.1, hη.2⟩ z
    · have h1 := (E.stageSurface_diff_balls _).le ⟨hy, hb⟩
      rw [negAngles_diff_strandArcs hpn hJ, ← hKdef] at h1
      exact E.surface_subset_stageSurface (h1.resolve_right hyb)
  have hin : ∀ {d : Bool} (y : H.half d), j y ∈ C d := fun {d} y =>
    ((hCY d).subset (mem_image_of_mem j y.2)).1
  have hnd : ∀ y : H.half !c, j y ∉ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num K)) :=
    fun y hy => ((hCY _).subset (mem_image_of_mem j y.2)).2
      (image_mono (prod_mono subset_rfl (show caps P (strandArcs P.num K) ⊆ caps P (negAngles P.num)
        from fun η hη => ⟨hall ▸ .inr hη.1, hη.2⟩)) hy)
  -- the filled surface of the first half stays in its part
  have hin₁ : ∀ q ∉ P₁, ν (incl q) ∈ C c := fun q hq => by
    have : PathConnectedSpace (P₁ᶜ : Set X₁.carrier) := pathConnectedSpace_compl hP₁ ⟨p₁, hp₁⟩
    have hc : Continuous fun p : (P₁ᶜ : Set X₁.carrier) => ν (incl p) := ν.continuous.comp hcont
    refine subset_of_isPreconnected (isPreconnected_range hc) (hCc c) (hCc !c)
      (hCdis c) (range_subset_iff.2 fun q => hstage _ (hmem q q.2))
      (mem_range_self (⟨p₁, hp₁⟩ : (P₁ᶜ : Set X₁.carrier))) ?_
      (mem_range_self (⟨q, hq⟩ : (P₁ᶜ : Set X₁.carrier)))
    rw [show ν (incl (⟨p₁, hp₁⟩ : (P₁ᶜ : Set X₁.carrier))) = j x₁ from hp₁v]
    exact hin x₁
  have hdom : ∀ p : (R₂ᶜ : Set X₂.carrier),
      (Φ₂ p : W) ∈ E.stageSurface (strandArcs P.num J ∪ strandArcs P.num K) \
        E.centres (strandArcs P.num K) := fun p =>
    ⟨hall.symm ▸ hC (!c) (Φ₂ p).2, fun hp => p.2 (hR₂c _ hp)⟩
  let v : C((R₂ᶜ : Set X₂.carrier), W) :=
    ⟨fun p => er ⟨Φ₂ p, hdom p⟩, continuous_subtype_val.comp (er.continuous.comp
      ((continuous_subtype_val.comp (Φ₂.continuous.comp continuous_subtype_val)).subtype_mk _))⟩
  have hv₂ : ∀ y, v (s₂ y) = j y := fun y =>
    (her _ fun hb => hnd y ((hs₂ y) ▸ hb)).trans (hs₂ y)
  refine ⟨v, fun p => (er ⟨Φ₂ p, hdom p⟩).2, hv₂, fun p q hq e => ?_⟩
  have : PathConnectedSpace (R₂ᶜ : Set X₂.carrier) :=
    pathConnectedSpace_compl hR₂ ⟨s₂ x₂, (s₂ x₂).2⟩
  refine disjoint_left.1 (hCdis c) (hin₁ q hq) (e ▸ ?_)
  refine subset_of_isPreconnected (isPreconnected_range v.continuous) (hCc !c)
    (hCc c) (hCdis c).symm (range_subset_iff.2 fun p => ?_) (mem_range_self (s₂ x₂)) ?_
    (mem_range_self p)
  · rw [union_comm, hCun]
    by_cases hb : (Φ₂ p : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num K))
    · obtain ⟨⟨z, η⟩, ⟨-, hη⟩, e'⟩ := herb ⟨Φ₂ p, hdom p⟩ hb
      exact (show v p = E.hat (z, η) from e'.symm) ▸
        E.hat_cap_mem_stageSurface ⟨hall ▸ .inr hη.1, hη.2⟩ z
    · rw [show v p = Φ₂ p from her _ hb]
      exact hC (!c) (Φ₂ p).2
  · rw [hv₂]
    exact hin x₂

omit [SecondCountableTopology W] in
include hW hflat in
/-- **The loops of a half are peripheral in each stage.** -/
theorem isPeripheralClass_half (hsurf : P.surface = j '' S.surface)
    (k : C(S.pieceOne, E.stage (strandArcs P.num J))) (hk : ∀ z, (k z : W) = j z) {d : Bool}
    (x : H.half d) (g : FundamentalGroup (H.half d) x) {z : E.stage (strandArcs P.num J)}
    (p : Path (k (Set.inclusion (H.half_subset d) x)) z) :
    Manifold3.IsPeripheralClass (fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map k _ (FundamentalGroup.map
        ⟨Set.inclusion (H.half_subset d), continuous_inclusion _⟩ x g))) := by
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine ⟨_, (l.map (continuous_inclusion (H.half_subset d))).map k.continuous, p, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  have hX := isArcs_strandArcs P.num_pos J
  rw [(E.hasHalfCharts_stage hX hflat).boundary_eq (E.isClosed_stage hX.isClosed) hW,
    mem_preimage, E.frontier_stage hX hflat]
  refine E.surface_subset_stageSurface (hsurf ▸ ⟨(l t : M), H.half_subset_surface d (l t).2, ?_⟩)
  exact (hk (Set.inclusion (H.half_subset d) (l t))).symm

end Stage

section Punctures

variable {M : Type} [TopologicalSpace M] {S : Split M} (H : S.DoubledHalves)

include H in
/-- A strand's tubed surface is made up of whole rays off its arc. -/
theorem collar_mem_tubedAt {i : ℕ} {q : (Circle × Circle) × ℝ≥0}
    (hq : S.collar q ∈ S.tubedAt (2 * i + 1)) (hqZ : q.1.2 ∉ arc S.num (2 * i + 1)) (r : ℝ≥0) :
    S.collar (q.1, r) ∈ S.tubedAt (2 * i + 1) := by
  rcases hq with hq | ⟨⟨v, t⟩, ⟨-, ht⟩, he⟩
  · rw [← H.union] at hq
    exact .inl (hq.elim (fun hq => H.half_subset_surface true (H.collar_mem_half hq r))
      fun hq => H.half_subset_surface false (H.collar_mem_half hq r))
  · exact absurd ⟨t, ht, congrArg (fun x : (Circle × Circle) × ℝ≥0 => x.1.2)
      (S.isOpenEmbedding_collar.injective he)⟩ hqZ

/-- **The punctures of an end stay alive.**  They are circles of strands left, and the strand of
the foot is left too. -/
theorem isAlive_of_dead {L K : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ} (hi : i < S.num)
    (hiL : i ∉ L) (hK : ∀ m ∈ K, m < S.num ∧ m ∉ L ∧ i ≠ m) {d : Bool}
    {T : ClosedOrientedManifold 2} {Q : Set T.carrier} {y₀ : (Qᶜ : Set T.carrier)} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {Ls : LevelSide T Q N}
    {En : TubeEnd y₀} {x : H.half d}
    {s : C(H.half d, ((insert En.foot En.punctures)ᶜ : Set En.surface.carrier))}
    {hs : s x = En.base}
    (hper : ∀ p ∈ En.punctures, ∃ (k : ℕ) (f : C(Circle, H.half d)), k ∈ filledCircles K ∧
      (∀ u, (f u : M) = S.circle k u) ∧ ∀ g, RepresentsLoop g f → ∃ v : Piece En.base
        (Subtype.val ⁻¹' range (En.disc p) :
          Set ((insert En.foot En.punctures)ᶜ : Set En.surface.carrier)),
        mapOfEq s hs g • v = v)
    (hdead : ∀ g, En.sideHom Ls (mapOfEq s hs g) = 1 → g ∈ S.circleKernel x (filledCircles L)) :
    En.IsAlive Ls := fun p hp => by
  obtain ⟨l, f, ⟨m, hm, hlm⟩, hf, hv⟩ := hper p hp
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected d)
  obtain ⟨g, hg⟩ := exists_representsLoop x f
  refine ⟨_, hv g hg, fun h1 => ?_⟩
  obtain ⟨hm', hmL, hne⟩ := hK m hm
  exact H.zpow_notMem_filledCircles hL hm' hmL hlm hf hg (.inr ⟨i, hi, hiL, hne⟩) one_ne_zero
    (by rw [zpow_one]; exact hdead g h1)

end Punctures

end CyclicSurgery.Split.DoubledHalves

namespace CyclicSurgery.Split

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (S : Split M)
  {P : TubedPosition W} (E : P.SolidParam) {j : M → W}

/-- A tubed surface is what its stage surface has off the open discs. -/
theorem image_tubedAt_eq (hnum : P.num = S.num)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    (hsurf : P.surface = j '' S.surface) {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num) {i : ℕ}
    (hi : i ∈ Finset.range P.num) (hiL : i ∉ L) (hKdef : K = Finset.range P.num \ insert i L) :
    j '' S.tubedAt (2 * i + 1) = E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K) \
      E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num L ∪ strandArcs P.num K)) := by
  rw [E.stageSurface_diff_balls, ← strandArcs_union,
    negAngles_diff_strandArcs P.num_pos (Finset.union_subset hL (hKdef ▸ Finset.sdiff_subset)),
    show Finset.range P.num \ (L ∪ K) = {i} from ?_, strandArcs_singleton,
    E.band_arc S hnum hpos, hsurf, Split.tubedAt, image_union]
  ext k
  simp only [hKdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_range,
    Finset.mem_insert]
  constructor
  · rintro ⟨hk, hk'⟩
    by_contra hki
    exact hk' (.inr ⟨hk, fun h => h.elim hki fun hkL => hk' (.inl hkL)⟩)
  · rintro rfl
    exact ⟨Finset.mem_range.1 hi, fun h => h.elim hiL fun h => h.2 (.inl rfl)⟩

end CyclicSurgery.Split

end
