/-
A homeomorphism of compact manifolds in space that matches the tori of their decompositions.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Lemmas.Manifold3.GeometricPieces
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.GeometricDecomposition.Proofs.Uniqueness
import Canon.Manifold3.TorusDecomposition.Proofs.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing

/-!
# Matching the tori of two decompositions

Minimal geometric families of tori in a compact irreducible manifold are ambient isotopic.  For
manifolds in space the end of such an isotopy is corrected in a collar of the boundary, so a
homeomorphism of two of them may be changed off the boundary into one that carries the tori of
one to those of the other.

Route: in space no piece of a torus decomposition is closed, so the torus theorem and
hyperbolisation make the pieces geometric; the general assembly would need geometrisation.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_matched_tori`.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily minimal_image)

/-- A preconnected subset of a finite union of disjoint closed sets lies in one of them. -/
theorem exists_subset_of_subset_sUnion {X : Type*} [TopologicalSpace X] {ℬ : Set (Set X)}
    (hfin : ℬ.Finite) (hd : ℬ.PairwiseDisjoint id) (hcl : ∀ B ∈ ℬ, IsClosed B) {s : Set X}
    (hs : IsPreconnected s) (hne : s.Nonempty) (hsub : s ⊆ ⋃₀ ℬ) : ∃ B ∈ ℬ, s ⊆ B := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨B, hB, hxB⟩ := hsub hx
  refine ⟨B, hB, fun y hy => ?_⟩
  by_contra hyB
  obtain ⟨C, hC, hyC⟩ := hsub hy
  have hR : IsClosed (⋃₀ (ℬ \ {B})) := by
    rw [sUnion_eq_biUnion]
    exact hfin.sdiff.isClosed_biUnion fun D hD => hcl D hD.1
  obtain ⟨z, -, hzB, D, ⟨hD, hDB⟩, hzD⟩ := isPreconnected_closed_iff.1 hs B _ (hcl B hB) hR
    (fun w hw => by
      obtain ⟨D, hD, hwD⟩ := hsub hw
      by_cases h : D = B
      · exact Or.inl (h ▸ hwD)
      · exact Or.inr ⟨D, ⟨hD, h⟩, hwD⟩)
    ⟨x, hx, hxB⟩ ⟨y, hy, C, ⟨hC, fun h => hyB (h ▸ hyC)⟩, hyC⟩
  exact (hd hB hD fun h => hDB h.symm).ne_of_mem hzB hzD rfl

/-- A homeomorphism which carries a union of connected sets into a finite union of disjoint closed
sets carries each of them into one. -/
theorem exists_image_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} (hf : ℬ.Finite) (hd : ℬ.PairwiseDisjoint id)
    (hc : ∀ A ∈ 𝒜, IsConnected A) (hcl : ∀ B ∈ ℬ, IsClosed B) (h : e '' ⋃₀ 𝒜 = ⋃₀ ℬ) :
    ∀ A ∈ 𝒜, ∃ B ∈ ℬ, e '' A ⊆ B := fun A hA =>
  exists_subset_of_subset_sUnion hf hd hcl
    ((hc A hA).isPreconnected.image e e.continuous.continuousOn) ((hc A hA).nonempty.image e)
    (h ▸ image_mono (subset_sUnion_of_mem hA))

/-- A homeomorphism which carries one union of disjoint connected closed sets onto another carries
the members to the members. -/
theorem image_image_eq_of_image_sUnion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} (hfA : 𝒜.Finite) (hfB : ℬ.Finite)
    (hdA : 𝒜.PairwiseDisjoint id) (hdB : ℬ.PairwiseDisjoint id)
    (hA : ∀ A ∈ 𝒜, IsClosed A ∧ IsConnected A) (hB : ∀ B ∈ ℬ, IsClosed B ∧ IsConnected B)
    (h : e '' ⋃₀ 𝒜 = ⋃₀ ℬ) : Set.image e '' 𝒜 = ℬ := by
  have hfw := exists_image_subset e hfB hdB (fun A hA' => (hA A hA').2)
    (fun B hB' => (hB B hB').1) h
  have hh : e.symm '' ⋃₀ ℬ = ⋃₀ 𝒜 := by rw [← h, ← image_comp, e.symm_comp_self, image_id]
  have hbw := exists_image_subset e.symm hfA hdA (fun B hB' => (hB B hB').2)
    (fun A hA' => (hA A hA').1) hh
  have heq : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, e '' A ⊆ B → e '' A = B := fun A hA' B hB' hAB => by
    refine hAB.antisymm fun y hy => ?_
    obtain ⟨A', hA'', hBA'⟩ := hbw B hB'
    obtain ⟨a, ha⟩ := (hA A hA').2.nonempty
    have haA' : a ∈ A' := hBA' ⟨e a, hAB ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩
    obtain rfl : A' = A := by
      by_contra hne
      exact (hdA hA'' hA' hne).ne_of_mem haA' ha rfl
    exact ⟨e.symm y, hBA' ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  ext B
  constructor
  · rintro ⟨A, hA', rfl⟩
    obtain ⟨B, hB', hAB⟩ := hfw A hA'
    rwa [heq A hA' B hB' hAB]
  · intro hB'
    obtain ⟨A, hA', hBA⟩ := hbw B hB'
    obtain ⟨B', hB'', hAB'⟩ := hfw A hA'
    obtain ⟨b, hb⟩ := (hB B hB').2.nonempty
    have hbB' : b ∈ B' := hAB' ⟨e.symm b, hBA ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩
    obtain rfl : B' = B := by
      by_contra hne
      exact (hdB hB'' hB' hne).ne_of_mem hbB' hb rfl
    exact ⟨A, hA', heq A hA' B' hB' hAB'⟩

/-- **Ambient isotopy without moving the boundary.**  When a closed set off the boundary of a
compact manifold is ambient isotopic to another set, a homeomorphism which fixes the boundary
carries the one onto the other: the end of the isotopy is undone in a thin collar. -/
theorem exists_homeomorph_fixing_boundary {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) {K K' : Set X} (h : Knot.AmbientIsotopic K K')
    (hK' : IsClosed K') (hd : Disjoint K' (boundary 3 X)) :
    ∃ k : X ≃ₜ X, k '' K = K' ∧ ∀ x ∈ boundary 3 X, k x = x := by
  have := hX.t2Space
  obtain ⟨g, hg, hg0, hg1⟩ := h
  obtain ⟨c, hc, hc0, -, hco⟩ := exists_boundaryCollar hX
  have : CompactSpace (boundary 3 X) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isCompact
  obtain ⟨u, v, -, hv, huniv, h0v, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := boundary 3 X)) (isCompact_singleton (x := (0 : I)))
    (hK'.isOpen_compl.preimage c.continuous) (by
      rintro ⟨y, t⟩ ⟨-, rfl⟩ hy
      exact disjoint_left.1 hd (hc0 y ▸ hy) y.2)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  set a := min ε 1 with ha
  have ha0 : 0 < a := lt_min hε one_pos
  let ρ : I → I := fun τ => projIcc 0 1 zero_le_one (1 - (τ : ℝ) / a)
  have hρ0 : ρ 0 = 1 := by simp [ρ, projIcc_right]
  have hρ : ∀ τ : I, a ≤ τ → ρ τ = 0 := fun τ hτ =>
    projIcc_of_le_left _ (by linarith [(one_le_div ha0).2 hτ])
  let gB : I → boundary 3 X ≃ₜ boundary 3 X := fun s => (g s).subtype fun x =>
    (Set.ext_iff.1 (preimage_boundary (g s)) x).symm
  let E : boundary 3 X × I ≃ boundary 3 X × I :=
    { toFun := fun p => (gB (ρ p.2) p.1, p.2)
      invFun := fun p => ((gB (ρ p.2)).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hEc : Continuous E := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    have hρc : Continuous ρ := continuous_projIcc.comp
      (continuous_const.sub (continuous_subtype_val.div_const a))
    exact hg.comp ((hρc.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  let Θ : boundary 3 X × I ≃ₜ boundary 3 X × I := hEc.homeoOfEquivCompactToT2.symm
  have hΘ : ∀ p : boundary 3 X × I, a ≤ (p.2 : ℝ) → Θ p = p := fun p hp => by
    refine (Homeomorph.symm_apply_eq _).2 (Prod.ext (Subtype.ext ?_) rfl)
    show (p.1 : X) = g (ρ p.2) p.1
    rw [hρ _ hp, hg0]
    rfl
  obtain ⟨T, hT, hTout⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing hc hco Θ
    fun p hp => hΘ p ((min_le_right ε 1).trans (not_lt.1 hp))
  have hTK : EqOn T id K' := by
    intro x hx
    by_cases hxc : x ∈ range c
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hxc
      refine (hT _).trans (congrArg c (hΘ _ (le_of_not_gt fun hlt =>
        huv ⟨huniv trivial, hεv ?_⟩ hx)))
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
        abs_of_nonneg τ.2.1]
      exact hlt.trans_le (min_le_left _ _)
    · exact hTout x hxc
  refine ⟨(g 1).trans T, ?_, fun x hx => ?_⟩
  · show (fun x => T (g 1 x)) '' K = K'
    rw [← image_image, hg1, hTK.image_eq, image_id]
  · let y : boundary 3 X := gB 1 ⟨x, hx⟩
    have hy : Θ (y, 0) = (⟨x, hx⟩, 0) := by
      refine (Homeomorph.symm_apply_eq _).2 (Prod.ext ?_ rfl)
      show y = gB (ρ 0) ⟨x, hx⟩
      rw [hρ0]
    show T (g 1 x) = x
    rw [show g 1 x = c (y, 0) from (hc0 y).symm, hT, hy, hc0]

/-- **A torus decomposition in space is a geometric family.**  A piece of a compact connected
manifold in space is not closed, so if its boundary consists of tori it is Seifert fibred or
hyperbolic by the torus theorem and hyperbolisation. -/
theorem isGeometricFamily_of_isTorusDecomposition {M : Set (EuclideanSpace ℝ (Fin 3))}
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]
    (hc : IsCompact M) (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) : IsGeometricFamily 𝒯 := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hce, h0, hpiece⟩ := NormalSurfaces.TorusFamily.exists_collar h
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  have hint := Manifold3.GeometricDecompositionUniqueness.range_subset_interior hfin hd hinc hce
  obtain ⟨htori, hcomp⟩ := Manifold3.GeometricDecompositionTransfer.torusFamily_of_pieces hfin hd
    hinc hce h0 hint (fun _ => True) fun x hx => by
      obtain ⟨hKc, hKconn, hKor, hKirr⟩ := Manifold3.GeometricDecompositionUniqueness.piece_manifold
        hM hirr hfin hd hinc hce h0 hint hx
      rcases hpiece x hx with hS | hA
      · exact .inl hS
      set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x
      let e : ↥(Subtype.val '' K) ≃ₜ K := (IsEmbedding.subtypeVal.homeomorphImage K).symm
      have hPc : IsCompact (Subtype.val '' K) := isCompact_iff_compactSpace.2 e.symm.compactSpace
      obtain ⟨z, hz⟩ := nonempty_frontier_iff.2
        ⟨⟨_, mem_image_of_mem _ (mem_connectedComponentIn hx)⟩,
          fun hu => noncompact_univ (EuclideanSpace ℝ (Fin 3)) (hu ▸ hPc)⟩
      have hPman := (IsTopologicalManifold.ofOther hKor.1).of_homeomorph e.symm
      have hne : (Canon.manifoldBoundary 3 K).Nonempty := by
        refine ⟨e ⟨z, hPc.isClosed.frontier_subset hz⟩, ?_⟩
        rw [← Canon.image_manifoldBoundary (n := 3) e, ← hPman.boundary_eq_other]
        exact mem_image_of_mem e ((mem_boundary_iff_mem_frontier hPc.isClosed hPman _).2 hz)
      exact (seifert_or_finiteVolume_of_tori hKor hKirr
        (fun z hz => nonempty_torus_component_piece hfin hd hinc hce h0 hint hc htor hx hz) hne
        (Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal hKor hKirr
          hA)).imp id fun ⟨H, _⟩ => ⟨H, trivial⟩
  exact ⟨hfin, hd, htori, fun x hx => (hcomp x hx).imp id fun ⟨H, _⟩ => ⟨H⟩⟩

/-- **Minimal geometric families in space are ambient isotopic**: smoothed, they are torus
decompositions without superfluous tori. -/
theorem ambientIsotopic_of_minimal {M : Set (EuclideanSpace ℝ (Fin 3))}
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]
    (hc : IsCompact M) (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {𝒯 𝒯' : Set (Set M)} (h : Minimal IsGeometricFamily 𝒯)
    (h' : Minimal IsGeometricFamily 𝒯') : Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have smooth : ∀ {𝒰 : Set (Set M)}, Minimal IsGeometricFamily 𝒰 →
      ∃ S : NormalSurfaces.TorusUniqueness.BandFamily M,
        Knot.AmbientIsotopic (⋃₀ 𝒰) (⋃₀ S.tori) ∧
        Manifold3.IsTorusDecomposition (𝓡∂ 3) S.tori ∧
        ∀ 𝒮 ⊂ S.tori, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮 := fun {𝒰} h𝒰 => by
    obtain ⟨g, S, hg, hS⟩ := Manifold3.GeometricDecompositionSmoothing.exists_bandFamily
      h𝒰.1.1 h𝒰.1.2.1 h𝒰.1.2.2.1
    have hmin : Minimal IsGeometricFamily S.tori := hS ▸ minimal_image h𝒰 g
    exact ⟨S, by rw [hS, ← image_sUnion]
                 exact Manifold3.GeometricDecompositionSmoothing.ambientIsotopic_image hg _,
      Manifold3.GeometricDecompositionUniqueness.isTorusDecomposition_tori hM hirr S hmin.1,
      fun 𝒮 h𝒮 hdec => hmin.not_ssubset
        (isGeometricFamily_of_isTorusDecomposition hc hM hirr htor hdec) h𝒮⟩
  obtain ⟨S, hi, hd, hl⟩ := smooth h
  obtain ⟨S', hi', hd', hl'⟩ := smooth h'
  obtain ⟨g, hg, hgr⟩ := NormalSurfaces.TorusUniqueness.carried_of_minimal hM hirr hd hd' hl hl'
  have hmid := hg.ambientIsotopic_range
  rw [hgr, Subtype.range_coe] at hmid
  exact (hi.trans hmid).trans hi'.symm

/-- **The tori are matched.**  A homeomorphism of two compact sets of space, manifolds and
irreducible, the first connected with tori as frontier, may be changed off the frontier into one
carrying a minimal geometric family of tori of the first to one of the second. -/
theorem exists_homeomorph_matched_tori {M M' : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact M)
    (hconn : IsConnected M) (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    (φ : M ≃ₜ M')
    {𝒯 : Set (Set M)} {𝒯' : Set (Set M')} (h : Minimal IsGeometricFamily 𝒯)
    (h' : Minimal IsGeometricFamily 𝒯') :
    ∃ φ₁ : M ≃ₜ M', (∀ x : M, x.1 ∈ frontier M → φ₁ x = φ x) ∧ Set.image φ₁ '' 𝒯 = 𝒯' := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have hfr : ∀ x : M, x.1 ∈ frontier M → x ∈ boundary 3 M := fun x =>
    (mem_boundary_iff_mem_frontier hc.isClosed hman x).2
  -- a smooth structure and an orientation
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (isOrientableManifold_of_isClosed hc.isClosed hman)
  -- the minimal families are isotopic
  set 𝒮 : Set (Set M) := Set.image φ.symm '' 𝒯'
  have h'' : Minimal IsGeometricFamily 𝒮 := minimal_image h' φ.symm
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  have hiso : Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒮) :=
    ambientIsotopic_of_minimal hc hor hirr htor h h''
  have htori : ∀ {ℱ : Set (Set M)}, IsGeometricFamily ℱ → ∀ T ∈ ℱ,
      IsCompact T ∧ IsConnected T ∧ Disjoint T (boundary 3 M) := fun {ℱ} hℱ T hT => by
    obtain ⟨⟨τ⟩, htwo, -⟩ := hℱ.2.2.1 T hT
    have hT' : IsCompact T := isCompact_iff_compactSpace.2 τ.symm.compactSpace
    have : ConnectedSpace T := τ.symm.surjective.connectedSpace τ.symm.continuous
    refine ⟨hT', isConnected_iff_connectedSpace.2 this, htwo.disjoint_boundary hT' fun x => ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_chart_circle_prod_circle (τ x)
    exact ⟨τ.transOpenPartialHomeomorph ψ, hψ⟩
  obtain ⟨k, hk, hkb⟩ := exists_homeomorph_fixing_boundary hman hiso
    (h''.1.1.isCompact_sUnion fun T hT => (htori h''.1 T hT).1).isClosed
    (disjoint_sUnion_left.2 fun T hT => (htori h''.1 T hT).2.2)
  refine ⟨k.trans φ, fun x hx => congrArg φ (hkb x (hfr x hx)), ?_⟩
  have hkk := image_image_eq_of_image_sUnion k h.1.1 h''.1.1 h.1.2.1 h''.1.2.1
    (fun T hT => ⟨(htori h.1 T hT).1.isClosed, (htori h.1 T hT).2.1⟩)
    (fun T hT => ⟨(htori h''.1 T hT).1.isClosed, (htori h''.1 T hT).2.1⟩) hk
  calc Set.image (k.trans φ) '' 𝒯 = Set.image φ '' (Set.image k '' 𝒯) := by
        rw [image_image]
        exact image_congr fun T _ => (image_image φ k T).symm
    _ = 𝒯' := by
        rw [hkk, image_image]
        simp only [← image_comp, φ.self_comp_symm, image_id, image_id']

end LowDimensionalTopology.Tower
