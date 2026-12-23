/-
The coned straight simplices cover hyperbolic space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CoveringRadius
import Canon.Diagram.MoveBound.Proofs.Tower.VerticalLift
import Canon.Lemmas.SingularHomology.ClassConstancy
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.Covering

/-!
# The coned straight simplices cover

Let a chain of `X ≃ H³/Γ` have its boundary in the horoballs above height `T ≥ 1` of a cusp system
and nonzero classes off their images, and let `φ` commute with `Γ`.  Then every point of hyperbolic
space is, up to `Γ`, in a straight simplex of the chain moved by `φ` or, in the coordinate of some
cusp, vertically above the moved straight triangle of a boundary simplex, that is in the cone on
the triangle and the centre of the cusp.

Route: for one point a prism pushes the boundary above a height `H` that exceeds those of the
point, the vertices and their images; the classes stay nonzero below `H`, as a vertical segment
leads from there to a point off the horoballs, and the straightened simplices of the longer chain
cover.

## Main results

* `LowDimensionalTopology.Tower.exists_mem_coned`: the covering.
-/

open Finsupp Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Manifold3.Straighten Set
open Manifold3.GromovThurston Topology
open scoped MatrixGroups

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- A point on the horosphere of height `T ≥ 1` of a cusp is not over the open horoballs. -/
theorem notMem_cuspRegion_of_t_eq (C : CuspSystem S k) {T : ℝ} (hT : 1 ≤ T) (i : Fin k)
    {w : UpperHalfSpace} (hw : w.t = T) : S.proj (C.g i • w) ∉ cuspRegion S C.g T := by
  intro h
  rw [← mem_preimage, C.preimage_cuspRegion, mem_iUnion] at h
  obtain ⟨u, hu⟩ := h
  have hcont : Continuous fun s : ℝ => C.g i • mk w.z (T + |s|) (by positivity) :=
    (moebius (C.g i)).continuous.comp (Continuous.subtype_mk
      (continuous_const.prodMk (continuous_const.add continuous_abs)) _)
  have h0 : C.g i • mk w.z (T + |(0 : ℝ)|) (by positivity) = C.g i • w :=
    congrArg (C.g i • ·) (UpperHalfSpace.ext rfl (by simp [hw]))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((u.2.1.toHomeomorph.isOpenMap _ (isOpen_highPart (C.g u.1) T)).preimage hcont) 0
      (show C.g i • mk w.z (T + |(0 : ℝ)|) _ ∈ _ by rw [h0]; exact hu)
  have hhalf := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  rcases C.eq_or_disjoint hT (i, 1) u with he | hd
  · rw [← he] at hu
    obtain ⟨_, ⟨w', hw', rfl⟩, he'⟩ := hu
    have e : w' = w := smul_left_cancel (C.g i) he'
    have hlt : T < w'.t := hw'
    rw [e, hw] at hlt
    exact lt_irrefl T hlt
  · refine disjoint_left.1 hd ⟨_, ⟨_, ?_, rfl⟩, rfl⟩ hhalf
    show T < T + |ε / 2|
    have := abs_pos.2 (half_pos hε).ne'
    linarith

/-- A point of a cusp between two heights is not over the higher horoballs. -/
theorem notMem_cuspRegion_of_t_mem (C : CuspSystem S k) {T T' : ℝ} (hT : 1 ≤ T) (hTT' : T ≤ T')
    (i : Fin k) {w : UpperHalfSpace} (hw : T ≤ w.t) (hw' : w.t ≤ T') :
    S.proj (C.g i • w) ∉ cuspRegion S C.g T' := by
  intro h
  rcases hw.eq_or_lt with he | hlt
  · exact notMem_cuspRegion_of_t_eq C hT i he.symm
      (iUnion_mono (fun j => image_mono (highPart_anti _ hTT')) h)
  rw [← mem_preimage, C.preimage_cuspRegion, mem_iUnion] at h
  obtain ⟨⟨j, δ, hδ⟩, _, ⟨p, hp, rfl⟩, he⟩ := h
  obtain ⟨hji, him⟩ := C.eq_and_image_highPart hδ (hT.trans hTT') hT
    ⟨_, ⟨_, ⟨p, hp, rfl⟩, he⟩, ⟨w, hlt, rfl⟩⟩
  subst hji
  have hmem : δ (C.g j • p) ∈ δ '' highPart (C.g j) T' := ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rw [him T', show δ (C.g j • p) = C.g j • w from he] at hmem
  obtain ⟨p', hp', he'⟩ := hmem
  exact (hw'.trans_lt hp').ne (congrArg UpperHalfSpace.t (smul_left_cancel _ he')).symm

/-- The prism over the boundary of a chain that moves it by `ψ`. -/
theorem exists_prism {ψ : UpperHalfSpace → UpperHalfSpace}
    (hψ : ∀ g ∈ S.Γ, ∀ p, ψ (g p) = g (ψ p)) (c : SChain X 3)
    (F : ∀ τ ∈ (sbdry X 2 c).support, C(Splx 2, UpperHalfSpace))
    (hFτ : ∀ τ (hτ : τ ∈ (sbdry X 2 c).support), (projMap S).comp (F τ hτ) = τ)
    (K : ∀ τ ∈ (sbdry X 2 c).support, Set UpperHalfSpace)
    (hK : ∀ τ hτ, IsStraightConvex (K τ hτ)) (hF : ∀ τ hτ, range (F τ hτ) ⊆ K τ hτ)
    (hψK : ∀ τ hτ j, ψ (F τ hτ (stdSimplex.vertex j)) ∈ K τ hτ) :
    ∃ e : SChain X 3,
      (∀ ρ ∈ e.support, ∃ τ, ∃ hτ : τ ∈ (sbdry X 2 c).support, ∃ G : C(Splx 3, UpperHalfSpace),
        (projMap S).comp G = ρ ∧ range G ⊆ K τ hτ ∧
          ∀ j, ∃ l, G (stdSimplex.vertex j) = F τ hτ (stdSimplex.vertex l) ∨
            G (stdSimplex.vertex j) = ψ (F τ hτ (stdSimplex.vertex l))) ∧
      ∀ ν ∈ (sbdry X 2 (c + e)).support, ∃ τ, ∃ hτ : τ ∈ (sbdry X 2 c).support,
        (projMap S).comp (straightenTo ψ (F τ hτ)) = ν := by
  classical
  refine ⟨descend S (homotopyTo ψ 2) (sbdry X 2 c), fun ρ hρ => ?_, fun ν hν => ?_⟩
  · rw [← (sbdry X 2 c).sum_single, Finsupp.sum, map_sum] at hρ
    obtain ⟨τ, hτ, hρτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hρ)
    rw [← smul_single_one, map_zsmul, show single τ (1 : ℤ) =
      push (projMap S) 2 (single (F τ hτ) 1) by rw [push_single, hFτ τ hτ],
      descend_push S (fun g h => push_homotopyTo ψ (hψ g h))] at hρτ
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finsupp.support_smul hρτ))
    have hV := vertex_mem_of_mem_support_homotopyTo ψ (σ := F τ hτ)
      (V := {x | ∃ l, x = F τ hτ (stdSimplex.vertex l) ∨ x = ψ (F τ hτ (stdSimplex.vertex l))})
      (fun l => ⟨l, Or.inl rfl⟩) fun l => ⟨l, Or.inr rfl⟩
    exact ⟨τ, hτ, G, rfl, (Finsupp.mem_supported ℤ _).1
      (homotopyTo_single_mem ψ (hK τ hτ) (hF τ hτ) (hψK τ hτ)) hG,
      (Finsupp.mem_supported ℤ _).1 hV hG⟩
  · have hsum : sbdry X 2 (c + descend S (homotopyTo ψ 2) (sbdry X 2 c)) =
        descend S (straightenToChain ψ 2) (sbdry X 2 c) := by
      obtain ⟨d, rfl⟩ := exists_push_projMap_eq S c
      rw [map_add, ← push_sbdry, descend_push S (fun g h => push_homotopyTo ψ (hψ g h)),
        ← push_sbdry, descend_push S (fun g h => push_straightenToChain ψ (hψ g h)), ← map_add]
      congr 1
      have h := sbdry_homotopyTo ψ (sbdry UpperHalfSpace 2 d)
      rw [sbdry_sbdry, map_zero, add_zero] at h
      rw [h]
      abel
    rw [hsum, ← (sbdry X 2 c).sum_single, Finsupp.sum, map_sum] at hν
    obtain ⟨τ, hτ, hντ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hν)
    rw [← smul_single_one, map_zsmul, show single τ (1 : ℤ) =
      push (projMap S) 2 (single (F τ hτ) 1) by rw [push_single, hFτ τ hτ],
      descend_push S (fun g h => push_straightenToChain ψ (hψ g h)), straightenToChain_single,
      push_single] at hντ
    exact ⟨τ, hτ, (Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul hντ))).symm⟩

/-- A chain pushed up the cusps keeps nonzero classes below the new height. -/
theorem relativeClass_add_ne_zero (C : CuspSystem S k) {T H : ℝ} (hT : 1 ≤ T) (hTH : T ≤ H)
    (c e : SChain X 3) (hcbd : ∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ cuspRegion S C.g T)
    (he : ∀ ρ ∈ e.support, range ρ ⊆ cuspRegion S C.g T)
    (hbd' : ∀ ν ∈ (sbdry X 2 (c + e)).support, range ν ⊆ cuspRegion S C.g H)
    (hne : ∀ p ∉ cuspRegion S C.g T, relativeClass ({p}ᶜ : Set X) c ≠ 0) {q : UpperHalfSpace}
    (hq : S.proj q ∉ cuspRegion S C.g H) :
    relativeClass ({S.proj q}ᶜ : Set X) (c + e) ≠ 0 := by
  classical
  have hsame : ∀ p ∉ cuspRegion S C.g T, relativeClass ({p}ᶜ : Set X) (c + e) ≠ 0 := by
    intro p hp
    have hmiss : cuspRegion S C.g T ⊆ ({p}ᶜ : Set X) := fun x hx h => hp (h ▸ hx)
    have hebd : ∀ ν ∈ (sbdry X 2 e).support, range ν ⊆ ({p}ᶜ : Set X) := fun ν hν => by
      have hsub : sbdry X 2 e = sbdry X 2 (c + e) - sbdry X 2 c := by
        rw [map_add, add_sub_cancel_left]
      rw [hsub] at hν
      rcases Finset.mem_union.1 (Finsupp.support_sub hν) with h | h
      · exact (hbd' ν h).trans fun x hx =>
          hmiss (iUnion_mono (fun j => image_mono (highPart_anti _ hTH)) hx)
      · exact (hcbd ν h).trans hmiss
    rw [relativeClass_add c e (fun τ hτ => (hcbd τ hτ).trans hmiss) hebd,
      (relativeClass_eq_zero_iff e hebd).2
        ⟨0, e, by rw [map_zero, zero_add], fun ρ hρ => (he ρ hρ).trans hmiss⟩, add_zero]
    exact hne p hp
  by_cases hqT : S.proj q ∈ cuspRegion S C.g T
  swap
  · exact hsame _ hqT
  obtain ⟨i, _, ⟨w, hw, rfl⟩, hwq⟩ := mem_iUnion.1 hqT
  rw [← hwq]
  intro h0
  have := S.t2Space_and_secondCountableTopology.1
  have hwH : w.t ≤ H := not_lt.1 fun hlt => hq
    (mem_iUnion.2 ⟨i, _, ⟨w, hlt, rfl⟩, hwq⟩)
  let f : Icc T w.t → X := fun s =>
    S.proj (C.g i • mk w.z s.1 ((zero_lt_one.trans_le hT).trans_le s.2.1))
  have hf : Continuous f := S.proj_continuous.comp ((moebius (C.g i)).continuous.comp
    (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _))
  have hchart : ∀ y ∈ range f,
      ∃ ch : OpenPartialHomeomorph X (ULift.{u} (Fin 3 → ℝ)), y ∈ ch.source := by
    intro y _
    obtain ⟨r, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
    obtain ⟨ch, hrch, hch⟩ := isLocalHomeomorph_proj S r
    have : Nonempty UpperHalfSpace := ⟨r⟩
    refine ⟨ch.symm.trans ((isOpenEmbedding_kleinMap.toOpenPartialHomeomorph kleinMap).trans
      Homeomorph.ulift.symm.toOpenPartialHomeomorph), ?_, ?_⟩
    · change S.proj r ∈ ch.target
      rw [hch]
      exact ch.map_source hrch
    · simp
  have : PreconnectedSpace (Icc T w.t) := Subtype.preconnectedSpace isPreconnected_Icc
  have hfw : f ⟨w.t, (le_of_lt hw), le_rfl⟩ = S.proj (C.g i • w) :=
    congrArg (fun p => S.proj (C.g i • p)) (UpperHalfSpace.ext rfl rfl)
  refine hsame (f ⟨T, le_rfl, le_of_lt hw⟩) (notMem_cuspRegion_of_t_eq C hT i (mk_t ..)) ?_
  refine relativeClass_eq_of_isPreconnected (isPreconnected_range hf) hchart (c + e)
    (fun ν hν => ?_) (μ := fun _ => 0)
    (fun y _ => ⟨univ, isOpen_univ, mem_univ y, 0, fun _ _ => map_zero _⟩)
    ⟨⟨w.t, (le_of_lt hw), le_rfl⟩, hfw⟩ h0 (mem_range_self _)
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ hsν
  exact notMem_cuspRegion_of_t_mem C hT hTH i (w := mk w.z s.1 _) s.2.1 (s.2.2.trans hwH)
    (hbd' ν hν hsν)

/-- **The coned straight simplices cover.**  Every point is, up to the group, in a simplex of the
chain moved by `φ` or vertically above the moved triangle of a boundary simplex in a cusp. -/
theorem exists_mem_coned (C : CuspSystem S k) {T : ℝ} (hT : 1 ≤ T)
    {φ : UpperHalfSpace → UpperHalfSpace} (hφ : ∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p))
    (c : SChain X 3)
    (hbd : ∀ τ ∈ (sbdry X 2 c).support, ∃ i, ∃ F : C(Splx 2, UpperHalfSpace),
      range F ⊆ highPart (C.g i) T ∧ (projMap S).comp F = τ)
    (hne : ∀ p ∉ cuspRegion S C.g T, relativeClass ({p}ᶜ : Set X) c ≠ 0) (q : UpperHalfSpace) :
    (∃ σ ∈ c.support, ∃ t, ∃ γ ∈ S.Γ, γ q = straightenTo φ (simplexLift S σ) t) ∨
      ∃ i, ∃ γ ∈ S.Γ, ∃ τ ∈ (sbdry X 2 c).support, ∃ F : C(Splx 2, UpperHalfSpace),
        range F ⊆ highPart (C.g i) T ∧ (projMap S).comp F = τ ∧
          IsAboveSimplex (fun j => (C.g i)⁻¹ • φ (F (stdSimplex.vertex j)))
            ((C.g i)⁻¹ • γ q) := by
  classical
  choose idx F hF hFτ using hbd
  -- a height above the point, the vertices and their images
  let D := (sbdry X 2 c).support
  let K : Set X := {S.proj q} ∪ (⋃ σ ∈ c.support, range fun j : Fin 4 => σ (stdSimplex.vertex j)) ∪
    ⋃ τ : ↥D, range (fun j : Fin 3 => S.proj (φ (F τ.1 τ.2 (stdSimplex.vertex j)))) ∪
      range (fun j : Fin 3 => S.proj (F τ.1 τ.2 (stdSimplex.vertex j)))
  have hK : K.Finite :=
    ((finite_singleton _).union
      (c.support.finite_toSet.biUnion fun σ _ => Set.finite_range _)).union
      (finite_iUnion fun τ => (Set.finite_range _).union (Set.finite_range _))
  obtain ⟨H₀, hH₀⟩ := C.exists_disjoint_cuspRegion hK.isCompact
  set H := max T H₀
  have hTH : T ≤ H := le_max_left _ _
  have hnot : ∀ {x}, x ∈ K → x ∉ cuspRegion S C.g H := fun {x} hx h => disjoint_left.1 hH₀ hx
    (iUnion_mono (fun j => image_mono (highPart_anti _ (le_max_right T H₀))) h)
  have hH1 : (0 : ℝ) < H + 1 := by linarith
  obtain ⟨ψ, hψ, hψdef⟩ := exists_verticalLift C (H := H + 1) hT hH1 hφ
  set φ' : UpperHalfSpace → UpperHalfSpace :=
    fun x => if S.proj x ∈ cuspRegion S C.g H then x else φ x with hφ'def
  have hφ' : ∀ g ∈ S.Γ, ∀ p, φ' (g p) = g (φ' p) := fun g hg p => by
    simp only [hφ'def, S.proj_apply_of_mem hg]
    split_ifs
    · rfl
    · exact hφ g hg p
  have hFv : ∀ τ (hτ : τ ∈ D) j, ψ (F τ hτ (stdSimplex.vertex j)) = C.g (idx τ hτ) •
      mk ((C.g (idx τ hτ))⁻¹ • φ (F τ hτ (stdSimplex.vertex j))).z (H + 1) hH1 := fun τ hτ j => by
    obtain ⟨w, hw, hwe⟩ := hF τ hτ (mem_range_self (stdSimplex.vertex j))
    have h := hψdef (idx τ hτ) 1 S.Γ.one_mem w hw
    simp only [show C.g (idx τ hτ) • w = F τ hτ (stdSimplex.vertex j) from hwe] at h
    exact h
  have hhigh : ∀ τ (hτ : τ ∈ D) j,
      ψ (F τ hτ (stdSimplex.vertex j)) ∈ highPart (C.g (idx τ hτ)) H := fun τ hτ j => by
    rw [hFv]
    exact ⟨_, show H < H + 1 by linarith, rfl⟩
  have hhigh' : ∀ τ (hτ : τ ∈ D) t, straightenTo ψ (F τ hτ) t ∈ highPart (C.g (idx τ hτ)) H :=
    fun τ hτ t => isStraightConvex_highPart _ H _ (hhigh τ hτ) t
  have hφlow : ∀ x, S.proj x ∈ K → φ' x = φ x := fun x hx => if_neg (hnot hx)
  have hφhigh : ∀ {i : Fin k} {x : UpperHalfSpace}, x ∈ highPart (C.g i) H → φ' x = x :=
    fun {i x} hx =>
      if_pos (show S.proj x ∈ cuspRegion S C.g H from mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  -- the longer chain
  obtain ⟨e, hesupp, hLsupp⟩ := exists_prism hψ c F hFτ
    (fun τ hτ => highPart (C.g (idx τ hτ)) T) (fun _ _ => isStraightConvex_highPart _ T) hF
    fun τ hτ j => highPart_anti _ hTH (hhigh τ hτ j)
  have hclass : relativeClass ({S.proj q}ᶜ : Set X) (c + e) ≠ 0 := by
    refine relativeClass_add_ne_zero C hT hTH c e (fun τ hτ => ?_) (fun ρ hρ => ?_)
      (fun ν hν => ?_) hne (hnot (Or.inl (Or.inl rfl)))
    · rw [← hFτ τ hτ]
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨_, _, hF τ hτ (mem_range_self t), rfl⟩
    · obtain ⟨τ, hτ, G, rfl, hG, -⟩ := hesupp ρ hρ
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨_, _, hG (mem_range_self t), rfl⟩
    · obtain ⟨τ, hτ, rfl⟩ := hLsupp ν hν
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨_, _, hhigh' τ hτ t, rfl⟩
  -- its straightened simplices cover
  obtain ⟨σ, hσ, t, ht⟩ := exists_mem_straightened S φ' (U := cuspRegion S C.g H) hφ' (c + e)
    (fun ν hν => by
      obtain ⟨τ, hτ, rfl⟩ := hLsupp ν hν
      refine ⟨highPart (C.g (idx τ hτ)) H, isStraightConvex_highPart _ H,
        fun x hx => mem_iUnion.2 ⟨_, x, hx, rfl⟩, straightenTo ψ (F τ hτ),
        range_subset_iff.2 (hhigh' τ hτ), fun j => ?_, rfl⟩
      rw [hφhigh (hhigh' τ hτ _)]
      exact hhigh' τ hτ _)
    (hnot (Or.inl (Or.inl rfl))) hclass
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 ht.symm
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with hσc | hσe
  · refine Or.inl ⟨σ, hσc, t, γ, hγ, hγq.trans ?_⟩
    refine congrArg (straightPoint · t) (funext fun j => ?_)
    refine hφlow _ (Or.inl (Or.inr (mem_biUnion hσc ⟨j, ?_⟩)))
    exact (ContinuousMap.congr_fun (projMap_comp_simplexLift S σ) _).symm
  obtain ⟨τ, hτ, G, hG, -, hGv⟩ := hesupp σ hσe
  obtain ⟨⟨a, ha⟩, haG⟩ := S.proj_isQuotientCoveringMap.exists_smul_eq_of_stdSimplex_lifts
    (F := G) (F' := simplexLift S σ) fun x =>
      (ContinuousMap.congr_fun (projMap_comp_simplexLift S σ) x).trans
        (ContinuousMap.congr_fun hG x).symm
  have hlift : simplexLift S σ = (isometryMap a).comp G := ContinuousMap.ext haG
  rw [hlift, ← comp_straightenTo φ' (hφ' a ha)] at hγq
  refine Or.inr ⟨idx τ hτ, a⁻¹ * γ, S.Γ.mul_mem (S.Γ.inv_mem ha) hγ, τ, hτ, F τ hτ, hF τ hτ,
    hFτ τ hτ, ?_⟩
  have hcoord : (C.g (idx τ hτ))⁻¹ • (a⁻¹ * γ) q =
      straightPoint (fun j => (C.g (idx τ hτ))⁻¹ • φ' (G (stdSimplex.vertex j))) t := by
    rw [IsometryEquiv.mul_apply, hγq]
    exact (congrArg ((C.g (idx τ hτ))⁻¹ • ·) (a.symm_apply_apply _)).trans
      (straightPoint_isometryEquiv (moebius (C.g (idx τ hτ))⁻¹) _ t).symm
  rw [hcoord]
  choose f hf using hGv
  have hlow : ∀ l, φ' (F τ hτ (stdSimplex.vertex l)) = φ (F τ hτ (stdSimplex.vertex l)) := fun l =>
    hφlow _ (Or.inr (mem_iUnion.2 ⟨⟨τ, hτ⟩, Or.inr ⟨l, rfl⟩⟩))
  refine isAboveSimplex_straightPoint f (fun j => ?_) (fun j => ?_) t <;> rcases hf j with h | h
  · rw [h, hlow]
  · rw [h, hφhigh (hhigh τ hτ _), hFv, inv_smul_smul, mk_z]
  · rw [h, hlow]
  · rw [h, hφhigh (hhigh τ hτ _), hFv, inv_smul_smul, mk_t]
    refine le_of_not_gt fun hlt =>
      hnot (Or.inr (mem_iUnion.2 ⟨⟨τ, hτ⟩, Or.inl ⟨f j, rfl⟩⟩))
        (mem_iUnion.2 ⟨idx τ hτ, _, ⟨_, ?_, rfl⟩,
          congrArg S.proj (smul_inv_smul (C.g (idx τ hτ)) _)⟩)
    exact (lt_add_one H).trans hlt

end LowDimensionalTopology.Tower

end
