/-
The Euler characteristics of the regions of a glued disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Collar
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Parts
import Canon.Lemmas.Checks.DisorientedCobordism.Regions
import Canon.Lemmas.SingularHomology.EulerTwoSided

/-!
# The Euler characteristics of the regions of a glued surface

The Euler characteristic of a region of a glued surface is the sum of those of its parts, less one
for each interval along which they are glued.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.Gluing.eulerCharacteristic_regionSet_add`.
-/

open Set Filter Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

/-- The Euler characteristic of open intervals and circles is the number of the intervals. -/
theorem eulerCharacteristic_openCurve (α β : Type) [Finite α] [Finite β] :
    (∃ n, IsHomologyFinite (OpenCurve α β) n) ∧
      eulerCharacteristic (OpenCurve α β) = Nat.card α := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let f : ∀ x : α ⊕ β, Set (OpenCurve α β) := Sum.elim
    (fun i => range fun s : Ioo (0 : ℝ) 1 => inl ⟨i, s⟩) fun c => range fun z : Circle => inr ⟨c, z⟩
  have hI (i : α) : IsOpenEmbedding fun s : Ioo (0 : ℝ) 1 => (inl ⟨i, s⟩ : OpenCurve α β) :=
    IsOpenEmbedding.inl.comp .sigmaMk
  have hC (c : β) : IsOpenEmbedding fun z : Circle => (inr ⟨c, z⟩ : OpenCurve α β) :=
    IsOpenEmbedding.inr.comp .sigmaMk
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 1) Circle
  obtain ⟨h1, h2⟩ := exists_isHomologyFinite_sum_of_partition f
    (by
      rintro (i | c)
      exacts [(hI i).isOpen_range, (hC c).isOpen_range])
    (by
      rintro (i | c) (i' | c') h <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨s, rfl⟩ ⟨s', h'⟩
      · exact h (congrArg inl (congrArg Sigma.fst (inl_injective h')).symm)
      · exact inl_ne_inr h'.symm
      · exact inl_ne_inr h'
      · exact h (congrArg inr (congrArg Sigma.fst (inr_injective h')).symm))
    (eq_univ_of_forall fun x => mem_iUnion.2 (by
      rcases x with ⟨i, s⟩ | ⟨c, z⟩
      exacts [⟨inl i, s, rfl⟩, ⟨inr c, z, rfl⟩]))
    (by
      rintro (i | c)
      exacts [⟨1, isHomologyFinite_of_contractibleSpace.of_homeomorph
        (hI i).isEmbedding.toHomeomorph⟩, ⟨n, hn.of_homeomorph (hC c).isEmbedding.toHomeomorph⟩])
  refine ⟨h1, h2.trans ?_⟩
  have h3 (i : α) : eulerCharacteristic (f (inl i)) = 1 :=
    (eulerCharacteristic_eq_of_homeomorph (hI i).isEmbedding.toHomeomorph).symm.trans
      (BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _)
  have h4 (c : β) : eulerCharacteristic (f (inr c)) = 0 :=
    (eulerCharacteristic_eq_of_homeomorph (hC c).isEmbedding.toHomeomorph).symm.trans
      BordismB.eulerCharacteristic_circle
  simp [Fintype.sum_sum_type, h3, h4]

/-- A continuous map off the seams from a connected space stays in one region. -/
theorem mem_regionSet_of_preconnectedSpace {S T : DisorientedSmoothing} {M : SmoothCobordism S T}
    {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → M.carrier} (hf : Continuous f)
    (h : ∀ z, f z ∉ M.seam) {R : M.Region} {z : Z} (hz : f z ∈ M.regionSet R) (z' : Z) :
    f z' ∈ M.regionSet R :=
  ⟨h z', .trans (congrArg (hf.subtype_mk h).connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk z') (.mk z))) hz.2⟩

section Copy

variable {S T S' T' : DisorientedSmoothing} {M : SmoothCobordism S T} {N : SmoothCobordism S' T'}
  {j : M.carrier → N.carrier}

open scoped Classical in
/-- The part of a region in the copy of another, off the boundary. -/
private theorem exists_isHomologyFinite_copy (hj : IsClosedEmbedding j)
    (hs : ∀ x, j x ∈ N.seam ↔ x ∈ M.seam) {Z : Set N.carrier}
    (hZ : j ⁻¹' Z ⊆ (𝓡∂ 2).boundary M.carrier) (R : N.Region) {U : Set (N.regionSet R)}
    (hU : ∀ u : N.regionSet R, u ∈ U ↔ ¬((u : N.carrier) ∈ range j ∧ (u : N.carrier) ∈ Z))
    {φ : M.Region → N.Region} (hφ : ∀ x h h', φ (M.region x h) = N.region (j x) h') (r : M.Region) :
    (∃ n, IsHomologyFinite {u : U | ∃ x ∈ M.regionSet r, j x = u} n) ∧
      eulerCharacteristic {u : U | ∃ x ∈ M.regionSet r, j x = u} =
        if φ r = R then eulerCharacteristic (M.regionSet r) else 0 := by
  split_ifs with h
  · subst h
    have hR (x) (hx : x ∈ M.regionSet r) : j x ∈ N.regionSet (φ r) := by
      obtain ⟨hx, rfl⟩ := hx
      exact ⟨(hs x).not.2 hx, (hφ x hx _).symm⟩
    let f : ↥(M.regionSet r \ j ⁻¹' Z) → U := fun x =>
      ⟨⟨j x, hR x x.2.1⟩, (hU _).2 fun h => x.2.2 h.2⟩
    have hf : IsEmbedding f := by
      refine .of_comp (hj.continuous.comp continuous_subtype_val |>.subtype_mk _ |>.subtype_mk _)
        (continuous_subtype_val.comp continuous_subtype_val) (hj.isEmbedding.comp .subtypeVal)
    have hr : range f = {u : U | ∃ x ∈ M.regionSet r, j x = u} := by
      ext u
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2.1, rfl⟩
      · rintro ⟨x, hx, hxu⟩
        exact ⟨⟨x, hx, fun h => (hU _).1 u.2 ⟨⟨x, hxu⟩, hxu ▸ h⟩⟩, Subtype.ext (Subtype.ext hxu)⟩
    obtain ⟨⟨n, hn⟩, h1⟩ := eulerCharacteristic_regionSet_diff r hZ
    rw [← hr]
    exact ⟨⟨n, hn.of_homeomorph hf.toHomeomorph⟩,
      (eulerCharacteristic_eq_of_homeomorph hf.toHomeomorph).symm.trans h1⟩
  · have : IsEmpty {u : U | ∃ x ∈ M.regionSet r, j x = u} := ⟨fun ⟨u, x, ⟨hx, hr⟩, hxu⟩ => by
      obtain ⟨hu, hu'⟩ := u.1.2
      subst hr
      refine h ((hφ x hx ((hs x).not.2 hx)).trans (Eq.trans ?_ hu'))
      exact congrArg ConnectedComponents.mk (Subtype.ext hxu)⟩
    exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, eulerCharacteristic_of_isEmpty⟩

/-- The part of a region in the copy of another is open off the boundary. -/
private theorem isOpen_copy (hj : IsClosedEmbedding j) {Z : Set N.carrier} (hZ : IsClosed Z)
    (hcov : ∀ y, y ∈ range j ∨ y ∈ Z) {R : N.Region} {U : Set (N.regionSet R)}
    (hU : ∀ u : N.regionSet R, u ∈ U ↔ ¬((u : N.carrier) ∈ range j ∧ (u : N.carrier) ∈ Z))
    (r : M.Region) : IsOpen {u : U | ∃ x ∈ M.regionSet r, j x = u} := by
  have h := (((hj.isClosedMap _ (M.isOpen_regionSet r).isClosed_compl).union hZ).preimage
    (continuous_subtype_val.comp (continuous_subtype_val : Continuous fun u : U => _))).isOpen_compl
  refine (?_ : {u : U | ∃ x ∈ M.regionSet r, j x = u} = _) ▸ h
  ext u
  constructor
  · rintro ⟨x, hx, hxu⟩ (⟨x', hx', hxu'⟩ | hu)
    · exact hx' (hj.injective (hxu'.trans hxu.symm) ▸ hx)
    · exact (hU u).1 u.2 ⟨⟨x, hxu⟩, hu⟩
  · intro hu
    obtain ⟨x, hx⟩ := (hcov u).resolve_right fun h => hu (.inr h)
    exact ⟨x, not_not.1 fun h => hu (.inl ⟨x, h, hx⟩), hx⟩

end Copy

namespace Gluing

variable {S T U : DisorientedSmoothing} {M : SmoothCobordism S T} {M' : SmoothCobordism T U}
  {N : SmoothCobordism S U} (G : M.Gluing M' N)

/-- The region of the surface glued along a middle interval. -/
def middleRegion (i : T.Source × Bool) : N.Region :=
  G.lowerRegion (M.region (M.interval (inr i) 2⁻¹) (M.interval_notMem_seam _ (by norm_num)))

/-- **The Euler characteristics of the regions of a glued surface.** -/
theorem eulerCharacteristic_regionSet_add (R : N.Region) :
    eulerCharacteristic (N.regionSet R) + fiberSum (fun _ => (1 : ℤ)) G.middleRegion R =
      fiberSum (fun r => eulerCharacteristic (M.regionSet r)) G.lowerRegion R +
        fiberSum (fun r => eulerCharacteristic (M'.regionSet r)) G.upperRegion R := by
  classical
  have hl := G.isClosedEmbedding_lower
  have hu := G.isClosedEmbedding_upper
  let X := N.regionSet R
  let α : Type := {i // G.middleRegion i = R}
  let β : Type := {c : T.Circle //
    G.lowerRegion (M.region (M.circle (inr c) 1) (M.circle_notMem_seam _ _)) = R}
  obtain ⟨κ, hκ, hκs, hκi, hκc⟩ := M.exists_isOpenEmbedding_collar (α := α) (β := β)
    (a := fun i => inr i.1) (b := fun c => inr c.1) (inr_injective.comp Subtype.val_injective)
    (inr_injective.comp Subtype.val_injective)
  obtain ⟨κ', hκ', hκs', hκi', hκc'⟩ := M'.exists_isOpenEmbedding_collar (α := α) (β := β)
    (a := fun i => inl i.1) (b := fun c => inl c.1) (inl_injective.comp Subtype.val_injective)
    (inl_injective.comp Subtype.val_injective)
  have h0 : ∀ y, G.lower (κ (halfLineMk 0, y)) = G.upper (κ' (halfLineMk 0, y)) := by
    rintro (⟨i, s⟩ | ⟨c, z⟩)
    · rw [hκi, hκi']
      exact (G.lower_eq_upper_iff _ _).2 (.inr ⟨i.1, s, Ioo_subset_Icc_self s.2, rfl, rfl⟩)
    · rw [hκc, hκc']
      exact (G.lower_eq_upper_iff _ _).2 (.inl ⟨c.1, z, rfl, rfl⟩)
  have hls (p) : G.lower (κ p) ∉ N.seam := (G.lower_mem_seam_iff _).not.2 (hκs p)
  have hus (p) : G.upper (κ' p) ∉ N.seam := (G.upper_mem_seam_iff _).not.2 (hκs' p)
  have hlc : Continuous fun p => G.lower (κ p) := hl.continuous.comp hκ.continuous
  have huc : Continuous fun p => G.upper (κ' p) := hu.continuous.comp hκ'.continuous
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hX0 : ∀ y, G.lower (κ (halfLineMk 0, y)) ∈ X := by
    rintro (⟨i, s⟩ | ⟨c, z⟩)
    · refine mem_regionSet_of_preconnectedSpace (f := fun s : Ioo (0 : ℝ) 1 =>
        G.lower (κ (halfLineMk 0, inl ⟨i, s⟩))) ?_ (fun _ => hls _) (z := ⟨2⁻¹, by norm_num⟩) ?_ s
      · exact hlc.comp (continuous_const.prodMk (continuous_inl.comp continuous_sigmaMk))
      · rw [hκi]
        exact ⟨_, i.2⟩
    · refine mem_regionSet_of_preconnectedSpace (f := fun z : Circle =>
        G.lower (κ (halfLineMk 0, inr ⟨c, z⟩))) ?_ (fun _ => hls _) (z := 1) ?_ z
      · exact hlc.comp (continuous_const.prodMk (continuous_inr.comp continuous_sigmaMk))
      · rw [hκc]
        exact ⟨_, c.2⟩
  have hXl : ∀ p, G.lower (κ p) ∈ X := fun p =>
    mem_regionSet_of_preconnectedSpace (f := fun t => G.lower (κ (t, p.2)))
      (hlc.comp (continuous_id.prodMk continuous_const)) (fun _ => hls _) (hX0 p.2) p.1
  have hXu : ∀ p, G.upper (κ' p) ∈ X := fun p =>
    mem_regionSet_of_preconnectedSpace (f := fun t => G.upper (κ' (t, p.2)))
      (huc.comp (continuous_id.prodMk continuous_const)) (fun _ => hus _)
      (z := halfLineMk 0) (h0 p.2 ▸ hX0 p.2) p.1
  have hXo : IsOpen X := N.isOpen_regionSet R
  let c : Bool → EuclideanHalfSpace 1 × OpenCurve α β → ↥(G.lower ⁻¹' X) ⊕ ↥(G.upper ⁻¹' X) :=
    fun b p => if b then inr ⟨κ' p, hXu p⟩ else inl ⟨κ p, hXl p⟩
  let g : ↥(G.lower ⁻¹' X) ⊕ ↥(G.upper ⁻¹' X) → X :=
    Sum.elim (fun x => ⟨G.lower x, x.2⟩) fun x => ⟨G.upper x, x.2⟩
  have hc : ∀ b, IsOpenEmbedding (c b) := by
    rintro (_ | _)
    · exact IsOpenEmbedding.inl.comp (.of_comp _
        (hXo.preimage hl.continuous).isOpenEmbedding_subtypeVal hκ)
    · exact IsOpenEmbedding.inr.comp (.of_comp _
        (hXo.preimage hu.continuous).isOpenEmbedding_subtypeVal hκ')
  have hg1 := isClosedEmbedding_restrict hl (t := X) fun _ => Iff.rfl
  have hg2 := isClosedEmbedding_restrict hu (t := X) fun _ => Iff.rfl
  have hg : IsQuotientMap g := (hg1.isClosedMap.sumElim hg2.isClosedMap).isQuotientMap
    (hg1.continuous.sumElim hg2.continuous) fun ⟨x, hx⟩ => by
      rcases G.cover x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨inl ⟨x, hx⟩, rfl⟩, ⟨inr ⟨x, hx⟩, rfl⟩]
  have hpt : ∀ x x', G.lower x = G.upper x' → G.lower x ∈ X →
      ∃ y, x = κ (halfLineMk 0, y) ∧ x' = κ' (halfLineMk 0, y) := by
    intro x x' h hx
    rcases (G.lower_eq_upper_iff x x').1 h with ⟨c, z, rfl, rfl⟩ | ⟨i, t, ht, rfl, rfl⟩
    · have h1 := mem_regionSet_of_preconnectedSpace (f := fun z => G.lower (M.circle (inr c) z))
        (hl.continuous.comp (M.contMDiff_circle _).continuous)
        (fun z => (G.lower_mem_seam_iff _).not.2 (M.circle_notMem_seam _ z)) hx 1
      exact ⟨inr ⟨⟨c, h1.2⟩, z⟩, (hκc ⟨c, h1.2⟩ z).symm, (hκc' ⟨c, h1.2⟩ z).symm⟩
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        have h1 := (G.lower_mem_seam_iff _).not.1 hx.1
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact (h1 (by rw [M.interval_zero]; exact M.mark_mem_seam _)).elim
        · exact (h1 (by rw [M.interval_one]; exact M.mark_mem_seam _)).elim
        · exact ht'
      have h1 := mem_regionSet_of_preconnectedSpace
        (f := fun t : Ioo (0 : ℝ) 1 => G.lower (M.interval (inr i) t))
        (hl.continuous.comp ((M.contMDiffOn_interval _).continuousOn.comp_continuous
          continuous_subtype_val fun t => Ioo_subset_Icc_self t.2))
        (fun t => (G.lower_mem_seam_iff _).not.2 (M.interval_notMem_seam _ t.2)) (z := ⟨t, ht'⟩) hx
        ⟨2⁻¹, by norm_num⟩
      exact ⟨inl ⟨⟨i, h1.2⟩, ⟨t, ht'⟩⟩, (hκi ⟨i, h1.2⟩ ⟨t, ht'⟩).symm,
        (hκi' ⟨i, h1.2⟩ ⟨t, ht'⟩).symm⟩
  have hcore : (range fun y => g (c true (halfLineMk 0, y))) =
      {u : X | (u : N.carrier) ∈ range G.lower ∧ (u : N.carrier) ∈ range G.upper} := by
    ext u
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨_, h0 y⟩, _, rfl⟩
    · rintro ⟨⟨x, hx⟩, x', hx'⟩
      obtain ⟨y, rfl, rfl⟩ := hpt x x' (hx.trans hx'.symm) (hx ▸ u.2)
      exact ⟨y, Subtype.ext hx'⟩
  have hcl : IsClosed {u : X | (u : N.carrier) ∈ range G.lower ∧ (u : N.carrier) ∈ range G.upper} :=
    (hl.isClosed_range.inter hu.isClosed_range).preimage continuous_subtype_val
  have hU (u : X) : u ∈ (range fun y => g (c true (halfLineMk 0, y)))ᶜ ↔
      ¬((u : N.carrier) ∈ range G.lower ∧ (u : N.carrier) ∈ range G.upper) := by
    rw [hcore]
    rfl
  set V := (range fun y => g (c true (halfLineMk 0, y)))ᶜ with hV
  have hlow := exists_isHomologyFinite_copy hl G.lower_mem_seam_iff (Z := range G.upper)
    (by
      rintro x ⟨x', hx⟩
      rcases (G.lower_eq_upper_iff x x').1 hx.symm with ⟨c, z, rfl, -⟩ | ⟨i, t, ht, rfl, -⟩
      exacts [M.isBoundaryPoint_circle _ _, M.isBoundaryPoint_interval _ ht]) R hU
    (φ := G.lowerRegion) fun _ _ _ => rfl
  have hupp := exists_isHomologyFinite_copy hu G.upper_mem_seam_iff (Z := range G.lower)
    (by
      rintro x' ⟨x, hx⟩
      rcases (G.lower_eq_upper_iff x x').1 hx with ⟨c, z, -, rfl⟩ | ⟨i, t, ht, -, rfl⟩
      exacts [M'.isBoundaryPoint_circle _ _, M'.isBoundaryPoint_interval _ ht]) R
    (fun u => (hU u).trans and_comm.not) (φ := G.upperRegion) fun _ _ _ => rfl
  have := Fintype.ofFinite M.Region
  have := Fintype.ofFinite M'.Region
  obtain ⟨⟨n, hn⟩, hχ⟩ := exists_isHomologyFinite_sum_of_partition (Sum.elim
    (fun r => {u : V | ∃ x ∈ M.regionSet r, G.lower x = u})
    fun r => {u : V | ∃ x ∈ M'.regionSet r, G.upper x = u})
    (by
      rintro (r | r)
      · exact isOpen_copy hl hu.isClosed_range G.cover hU r
      · exact isOpen_copy hu hl.isClosed_range (fun y => (G.cover y).symm)
          (fun u => (hU u).trans and_comm.not) r)
    (by
      rintro (r | r) (r' | r') h <;> refine disjoint_left.2 ?_ <;>
        rintro u ⟨x, hx, hxu⟩ ⟨x', hx', hxu'⟩
      · obtain rfl := hl.injective (hxu.trans hxu'.symm)
        exact h (congrArg inl (hx.2.symm.trans hx'.2))
      · exact (hU u).1 u.2 ⟨⟨x, hxu⟩, x', hxu'⟩
      · exact (hU u).1 u.2 ⟨⟨x', hxu'⟩, x, hxu⟩
      · obtain rfl := hu.injective (hxu.trans hxu'.symm)
        exact h (congrArg inr (hx.2.symm.trans hx'.2)))
    (eq_univ_of_forall fun u => mem_iUnion.2 (by
      obtain ⟨hs, -⟩ := u.1.2
      rcases G.cover u with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨inl (M.region x fun h => hs (hx ▸ (G.lower_mem_seam_iff x).2 h)), x, ⟨_, rfl⟩, hx⟩
      · exact ⟨inr (M'.region x fun h => hs (hx ▸ (G.upper_mem_seam_iff x).2 h)), x, ⟨_, rfl⟩, hx⟩))
    (by
      rintro (r | r)
      exacts [(hlow r).1, (hupp r).1])
  obtain ⟨⟨m, hm⟩, hE⟩ := eulerCharacteristic_openCurve α β
  have key := eulerCharacteristic_add_of_sides hc
    (disjoint_left.2 (by rintro _ ⟨p, rfl⟩ ⟨p', h⟩; exact inr_ne_inl h)) hg (hcore ▸ hcl)
    (fun y => Subtype.ext (h0 y))
    (by
      rintro (x | x) (x' | x') h
      · exact .inl (congrArg inl (hg1.injective h))
      · obtain ⟨y, h1, h2⟩ := hpt x x' (congrArg Subtype.val h) x.2
        exact .inr ⟨false, y, congrArg inl (Subtype.ext h1), congrArg inr (Subtype.ext h2)⟩
      · obtain ⟨y, h1, h2⟩ := hpt x' x (congrArg Subtype.val h).symm x'.2
        exact .inr ⟨true, y, congrArg inr (Subtype.ext h2), congrArg inl (Subtype.ext h1)⟩
      · exact .inl (congrArg inr (hg2.injective h))) hm hn
  have := Fintype.ofFinite (T.Source × Bool)
  rw [hE, hχ, Fintype.sum_sum_type] at key
  simp only [fiberSum, finsum_eq_sum_of_fintype]
  refine .trans (congrArg _ ?_) (key.trans (congrArg₂ _ (Finset.sum_congr rfl fun r _ => (hlow r).2)
    (Finset.sum_congr rfl fun r _ => (hupp r).2)))
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Gluing

end ClarkMorrisonWalker.SmoothCobordism
