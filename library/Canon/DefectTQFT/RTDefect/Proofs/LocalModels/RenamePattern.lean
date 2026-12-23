/-
The walls of a renaming cylinder.
-/
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RoomPattern
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.FrontPropagation
import Canon.DefectTQFT.RTDefect.Proofs.Value.Rename
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RenamingSpace

/-!
# The walls of a renaming cylinder

A renaming of the vertices of a surface that a diffeomorphism realises carries the circles to
the circles, and the walls of a renaming cylinder are, by a homeomorphism relative to the ends,
the walls on the cylinder of that diffeomorphism.

## Main results

* `FieldTheoryResults.RTDefect.isCarried_surfacePattern`: the diffeomorphism carries the circles.
* `FieldTheoryResults.RTDefect.exists_renameHomeomorph`: the manifold of a renaming cylinder is the cylinder
  of the diffeomorphism.
* `FieldTheoryResults.RTDefect.isCarried_renamePattern`: so are its walls, whichever labels are drawn.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect BordismB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{w} 3} {col : D.Label 2 → Option (WallAlgebra θ)}

/-- A homeomorphism that realises a renaming of the vertices carries circles to circles. -/
theorem isCarried_surfacePattern {S S' : DefectSurface D} (hD : HasTwoSidedWalls D)
    (hS : HasNoLowerStrata S.shape.complex) {f : ℕ → ℕ}
    (hf : Set.InjOn f S.shape.complex.vertices) (hN : S'.shape.complex = S.shape.complex.map f)
    (g : S.toExtendedSurface.surface.carrier ≃ₜ S'.toExtendedSurface.surface.carrier)
    (hg : ∀ (z : S.shape.complex.Space) (z' : S'.shape.complex.Space),
      z'.1 = markPoint f S.shape.complex.vertexFinset z.1 →
        g (surfaceSpace S z) = surfaceSpace S' z') :
    (surfacePattern S col).IsCarried g (surfacePattern S' col) := by
  obtain ⟨e, he⟩ : ∃ e : Iso S.shape.complex S'.shape.complex,
      ∀ x, (e.toHomeomorph x).1 = markPoint f S.shape.complex.vertexFinset x.1 := by
    rw [hN]
    exact exists_iso_map S.shape.complex hf
  have hS' : HasNoLowerStrata S'.shape.complex := fun s x h => by
    obtain ⟨a, ha⟩ := exists_support_eq (mem_faces.2 (by rw [h]; rfl) :
      s ∈ S'.shape.complex.faces)
    have hl := e.labelAt_eq (e.toHomeomorph.symm a)
    rw [e.toHomeomorph.apply_symm_apply, labelAt, labelAt, ha, h] at hl
    exact hS _ _ hl.symm
  exact isCarried_complexPattern le_rfl e g (fun p => hg p _ (he p))
    (fun _ ⟨_, _, hy, _⟩ => exists_isWallVertex_surface hS hD hy)
    fun _ ⟨_, _, hy, _⟩ => exists_isWallVertex_surface hS' hD hy

/-- Where two walls are near the ends products of the same circles and a map carries collar to
collar up to depth one, it respects their front sides. -/
theorem exists_depth_eventually_front {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] {c : EuclideanHalfSpace 1 × Y → X}
    {c' : EuclideanHalfSpace 1 × Y → X'} (hc : IsOpenEmbedding c) {W : WallPattern θ X}
    {W' : WallPattern θ X'} {Wc : WallPattern θ Y} (hW : WallPattern.IsProductNearEnd c W Wc)
    (hW' : WallPattern.IsProductNearEnd c' W' Wc) {e : X → X'}
    (he : ∀ q, q.1.1 0 ≤ 1 → e (c q) = c' q) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 < δ →
      ∀ᶠ y in 𝓝 (c q), e y ∈ W'.front ↔ y ∈ W.front := by
  obtain ⟨ε, hε, h⟩ := hW.exists_depth
  obtain ⟨ε', hε', h'⟩ := hW'.exists_depth
  have hδ : 0 < min 1 (min ε ε') := lt_min one_pos (lt_min hε hε')
  refine ⟨_, hδ, min_le_left _ _, fun q hq => ?_⟩
  have hU : IsOpen {p : EuclideanHalfSpace 1 × Y | p.1.1 0 < min 1 (min ε ε')} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [(hc.isOpenMap _ hU).mem_nhds (mem_image_of_mem c hq)] with y hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (show p.1.1 0 < min 1 (min ε ε') from hp)
  rw [he p h1.le]
  exact (h' p.1 (lt_of_lt_of_le h2 (min_le_right _ _)) p.2).2.1.trans
    (h p.1 (lt_of_lt_of_le h2 (min_le_left _ _)) p.2).2.1.symm

/-- No point of the walls on the cylinder of an isomorphism is on their front side when none of
the circles is. -/
theorem CircleIso.notMem_front_pattern {X Y : CircleSurface θ} (g : CircleIso X Y)
    (hX : ∀ p ∈ X.pattern.support, p ∉ X.pattern.front)
    (hY : ∀ p ∈ Y.pattern.support, p ∉ Y.pattern.front)
    {x : g.cylinder.toBordismB.carrier} (hx : x ∈ g.pattern.support) : x ∉ g.pattern.front := by
  have hx' : g.toDiffeomorph.symm (cylinderProjection Y.surface.surface x) ∈ X.pattern.support := by
    rw [← g.isCarried.mem_support_iff, g.toDiffeomorph.apply_symm_apply]
    exact hx
  simp only [CircleIso.pattern, mem_ofPred_eq]
  split_ifs
  exacts [hX _ hx', hY _ hx]

/-- **The manifold of a renaming cylinder.**  When a diffeomorphism of the surfaces realises the
renaming, a homeomorphism onto its cylinder fixes the rooms at the ends, preserves orientation and
over every point keeps the label of the collapsed point. -/
theorem exists_renameHomeomorph {S S' : DefectSurface D} {X : DefectCobordism S S'} {f : ℕ → ℕ}
    (hf : Set.InjOn f S.shape.complex.vertices) (hN : S'.shape.complex = S.shape.complex.map f)
    (hX : X.IsRenaming f)
    (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.toExtendedSurface.surface.carrier)
    (hp : S.toExtendedSurface.surface.orientation.Preserves S'.toExtendedSurface.surface.orientation
      g)
    (hg : ∀ (z : S.shape.complex.Space) (z' : S'.shape.complex.Space),
      z'.1 = markPoint f S.shape.complex.vertexFinset z.1 →
        g (surfaceSpace S z) = surfaceSpace S' z') :
    ∃ e : X.toExtendedBordismB.toBordismB.carrier ≃ₜ
        ((BordismB.cylinder S'.toExtendedSurface.surface).relabelIn g hp).carrier,
      IsOrientedRelEnds (V := X.toExtendedBordismB.toBordismB)
          (V' := (BordismB.cylinder S'.toExtendedSurface.surface).relabelIn g hp) e ∧
        (∀ q, q.1.1 0 ≤ 1 → e (X.toExtendedBordismB.toBordismB.inCollar q) =
          ((BordismB.cylinder S'.toExtendedSurface.surface).relabelIn g hp).inCollar q) ∧
        (∀ q, q.1.1 0 ≤ 1 → e (X.toExtendedBordismB.toBordismB.outCollar q) =
          ((BordismB.cylinder S'.toExtendedSurface.surface).relabelIn g hp).outCollar q) ∧
        ∀ x, X.shape.complex.labelAt
            ((bordismSpace X).symm (endCollapse X.toExtendedBordismB.toBordismB x)) =
          S.shape.complex.labelAt ((surfaceSpace S).symm
            (g.symm (cylinderProjection S'.toExtendedSurface.surface (e x)))) := by
  obtain ⟨φ, hφi, hφo, hφl⟩ := exists_renaming_homeomorph hf hN hX
  let P := S'.toExtendedSurface.surface
  let V := X.toExtendedBordismB.toBordismB
  let V' := (BordismB.cylinder P).relabelIn g hp
  let coord : V'.carrier ≃ₜ Icc (0 : ℝ) 1 × P.carrier := (cylinderDiffeomorph P).toHomeomorph
  let e₀ : V.carrier ≃ₜ V'.carrier := (φ.trans (Homeomorph.prodComm _ _)).trans
    (((Homeomorph.refl _).prodCongr g.toHomeomorph).trans coord.symm)
  have he₀ : ∀ x, coord (e₀ x) = ((φ x).2, g (φ x).1) :=
    fun x => coord.apply_symm_apply _
  have hin' : ∀ q, coord (V'.inCollar q) =
      cylinderInCollar P.carrier (q.1, g q.2) := fun q => rfl
  have hout' : ∀ q, coord (V'.outCollar q) =
      cylinderOutCollar P.carrier q := fun q => rfl
  have hprofile : collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk (0 : ℝ))) = 0 := by
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
  have hin : ∀ p, e₀ (V.inEnd p) = V'.inEnd p := fun p => by
    refine coord.injective ?_
    rw [he₀, hφi]
    refine Prod.ext (Subtype.ext ?_) rfl
    show (0 : ℝ) = ((coord (V'.inCollar (Manifold.halfLineMk 0, p))).1 : ℝ)
    rw [hin', cylinderInCollar_fst, hprofile]
  have hout : ∀ p, e₀ (V.outEnd p) = V'.outEnd p := fun p => by
    refine coord.injective ?_
    obtain ⟨z', rfl⟩ := (surfaceSpace S').surjective p
    obtain ⟨z, hz⟩ : ∃ z : S.shape.complex.Space,
        z'.1 = markPoint f S.shape.complex.vertexFinset z.1 := by
      obtain ⟨z, hz⟩ := pushPoint_surjective hf
        ⟨z'.1, by have h := z'.2; simp only [hN] at h; exact h⟩
      exact ⟨z, (congrArg Subtype.val hz).symm⟩
    rw [he₀, hφo z z' hz, hg z z' hz]
    refine Prod.ext (Subtype.ext ?_) rfl
    show (1 : ℝ) =
      ((coord (V'.outCollar (Manifold.halfLineMk 0, surfaceSpace S' z'))).1 : ℝ)
    rw [hout', cylinderOutCollar_fst, hprofile, sub_zero]
  obtain ⟨e, hei, heo, -, hec⟩ := exists_homeomorph_rooms e₀ hin hout
  have hproj : ∀ w, (coord (endCollapse V' w)).2 = (coord w).2 := by
    have hi : ∀ w, (coord (Manifold.collarTwist V'.inCollar collapseProfile w)).2 =
        (coord w).2 := fun w => by
      by_cases h : w ∈ range V'.inCollar
      · obtain ⟨q, rfl⟩ := h
        exact (congrArg (fun w => (coord w).2)
          (Manifold.collarTwist_apply V'.injective_inCollar collapseProfile q)).trans rfl
      · rw [Manifold.collarTwist_of_notMem_range h]
    have ho : ∀ w, (coord (Manifold.collarTwist V'.outCollar collapseProfile w)).2 =
        (coord w).2 := fun w => by
      by_cases h : w ∈ range V'.outCollar
      · obtain ⟨q, rfl⟩ := h
        exact (congrArg (fun w => (coord w).2)
          (Manifold.collarTwist_apply V'.injective_outCollar collapseProfile q)).trans rfl
      · rw [Manifold.collarTwist_of_notMem_range h]
    exact fun w => (hi _).trans (ho w)
  have hpe : ∀ x, (coord (e x)).2 = g (φ (endCollapse V x)).1 :=
    fun x => by
    rw [← hproj, hec]
    exact congrArg Prod.snd (he₀ _)
  -- the segment over a point, and the collars
  let γ : P.carrier → ℝ → V.carrier := fun y τ =>
    e.symm (coord.symm (projIcc 0 1 zero_le_one τ, y))
  have hγ : ∀ y, Continuous (γ y) := fun y => e.symm.continuous.comp
    (coord.symm.continuous.comp (continuous_projIcc.prodMk continuous_const))
  have heγ : ∀ y τ, coord (e (γ y τ)) = (projIcc 0 1 zero_le_one τ, y) :=
    fun y τ => by
    simp only [γ, Homeomorph.apply_symm_apply]
  have hγin : ∀ (t : EuclideanHalfSpace 1) y, Manifold.halfLineCoord t ≤ 1 →
      γ y (collarProfile (Manifold.halfLineCoord t)) =
        V.inCollar (t, g.symm y) := fun t y ht => by
    refine e.injective (coord.injective ?_)
    rw [heγ, hei _ ht, hin', g.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact Subtype.ext ((by
      rw [projIcc_of_mem _ ⟨collarProfile_nonneg (Manifold.halfLineCoord_nonneg t),
        by linarith [collarProfile_lt_half (Manifold.halfLineCoord_nonneg t)]⟩]
        : (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (Manifold.halfLineCoord t)) : ℝ) =
          collarProfile (Manifold.halfLineCoord t)).trans (cylinderInCollar_fst (t, y)).symm)
  have hboundary : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary V.carrier →
      ((coord (e x)).1 : ℝ) = 0 ∨ ((coord (e x)).1 : ℝ) = 1 := by
    intro x hx
    rw [V.boundary_eq] at hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> have hq0 : q.1.1 0 = 0 := hq
    · rw [hei q (hq0.le.trans zero_le_one), hin', cylinderInCollar_fst_eq_zero_iff]
      exact Or.inl hq0
    · rw [heo q (hq0.le.trans zero_le_one), hout', cylinderOutCollar_fst_eq_one_iff]
      exact Or.inr hq0
  refine ⟨e, ⟨fun p => ?_, fun p => ?_, fun x => ?_⟩, hei, heo, fun x => ?_⟩
  · exact hei (Manifold.halfLineMk 0, p)
      ((Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).le.trans zero_le_one)
  · exact heo (Manifold.halfLineMk 0, p)
      ((Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).le.trans zero_le_one)
  · -- every component reaches the incoming end
    have hx0 : x = γ ((coord (e x)).2) ((coord (e x)).1 : ℝ) :=
      e.injective (coord.injective (by rw [heγ, projIcc_val]))
    set p := g.symm (coord (e x)).2
    have hmem : V.inCollar (Manifold.halfLineMk 0, p) ∈ connectedComponent x := by
      refine (isPreconnected_range (hγ ((coord (e x)).2))).subset_connectedComponent
        ⟨_, hx0.symm⟩ ⟨collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk 0)), ?_⟩
      exact hγin _ _ ((Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).le.trans zero_le_one)
    have hc := V.isOpenEmbedding_inCollar
    have hhalf : (Manifold.halfLineMk (1 / 2 : ℝ)).1 0 = 1 / 2 :=
      Manifold.halfLineCoord_mk_of_nonneg (by norm_num)
    obtain ⟨hd, ho⟩ := isLocalDiffeomorphAt_inRoom e hei
      (q := (Manifold.halfLineMk (1 / 2), p)) (by rw [hhalf]; norm_num)
    refine ⟨_, exists_half_mem_connectedComponent hc.continuous hmem, ?_,
      hd.mdifferentiableAt (by simp), ho⟩
    by_contra hb
    have hb' : V.inCollar (Manifold.halfLineMk (1 / 2), p) ∈ (𝓡∂ (2 + 1)).boundary V.carrier :=
      (ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1)) (M := V.carrier)).subset hb
    have h01 := hboundary _ hb'
    rw [hei _ (hhalf.le.trans (by norm_num)), hin', cylinderInCollar_fst,
      show Manifold.halfLineCoord (Manifold.halfLineMk (1 / 2 : ℝ)) = 1 / 2 from hhalf,
      collarProfile] at h01
    norm_num at h01
  · refine (hφl _).trans (congrArg (fun p => S.shape.complex.labelAt ((surfaceSpace S).symm p)) ?_)
    exact ((congrArg g.symm (hpe x)).trans (g.symm_apply_apply _)).symm

/-- **The walls of a renaming cylinder**, in every colouring, are those on the cylinder of an
isomorphism of the circles by a diffeomorphism that realises the renaming. -/
theorem isCarried_renamePattern {S S' : DefectSurface D} {X : DefectCobordism S S'}
    (hD : HasTwoSidedWalls D) (hM : HasNoLowerStrata X.shape.complex)
    {hS : (surfacePattern S col).IsTameOn 2 univ} {hS' : (surfacePattern S' col).IsTameOn 2 univ}
    (g : CircleIso (⟨S.toExtendedSurface, surfacePattern S col, hS⟩ : CircleSurface θ)
      ⟨S'.toExtendedSurface, surfacePattern S' col, hS'⟩)
    (e : X.toExtendedBordismB.toBordismB.carrier ≃ₜ g.cylinder.toBordismB.carrier)
    (hei : ∀ q, q.1.1 0 ≤ 1 →
      e (X.toExtendedBordismB.toBordismB.inCollar q) = g.cylinder.toBordismB.inCollar q)
    (heo : ∀ q, q.1.1 0 ≤ 1 →
      e (X.toExtendedBordismB.toBordismB.outCollar q) = g.cylinder.toBordismB.outCollar q)
    (hl : ∀ x, X.shape.complex.labelAt
        ((bordismSpace X).symm (endCollapse X.toExtendedBordismB.toBordismB x)) =
      S.shape.complex.labelAt ((surfaceSpace S).symm
        (g.toDiffeomorph.symm (cylinderProjection S'.toExtendedSurface.surface (e x))))) :
    (roomPattern X col).IsCarried e g.pattern := by
  let P := S'.toExtendedSurface.surface
  let V := X.toExtendedBordismB.toBordismB
  let V' := g.cylinder.toBordismB
  let coord : V'.carrier ≃ₜ Icc (0 : ℝ) 1 × P.carrier := (cylinderDiffeomorph P).toHomeomorph
  have hin' : ∀ q, coord (V'.inCollar q) =
      cylinderInCollar P.carrier (q.1, g.toDiffeomorph q.2) := fun q => rfl
  have hout' : ∀ q, coord (V'.outCollar q) =
      cylinderOutCollar P.carrier q := fun q => rfl
  have hprofile : collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk (0 : ℝ))) = 0 := by
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
  have hlab : ∀ x, X.shape.collaredBordism.complex.labelAt
      ((collaredSpace X).symm (endCollapse V x)) =
        S.shape.complex.labelAt ((surfaceSpace S).symm (g.toDiffeomorph.symm (coord (e x)).2)) :=
    fun x => (labelAt_collaredSpace X _).trans (hl x)
  have hsupp : ∀ x, e x ∈ g.pattern.support ↔ x ∈ (roomPattern X col).support := fun x => by
    show (coord (e x)).2 ∈ (surfacePattern S' col).support ↔ _
    rw [← g.toDiffeomorph.apply_symm_apply (coord (e x)).2]
    refine (g.isCarried.mem_support_iff _).trans ?_
    exact exists_congr fun y => exists_congr fun A => by rw [hlab]
  -- the segment over a point, and the collars where the front sides agree
  let γ : P.carrier → ℝ → V.carrier := fun y τ =>
    e.symm (coord.symm (projIcc 0 1 zero_le_one τ, y))
  have hγ : ∀ y, Continuous (γ y) := fun y => e.symm.continuous.comp
    (coord.symm.continuous.comp (continuous_projIcc.prodMk continuous_const))
  have heγ : ∀ y τ, coord (e (γ y τ)) = (projIcc 0 1 zero_le_one τ, y) :=
    fun y τ => by
    simp only [γ, Homeomorph.apply_symm_apply]
  have hγin : ∀ (t : EuclideanHalfSpace 1) y, Manifold.halfLineCoord t ≤ 1 →
      γ y (collarProfile (Manifold.halfLineCoord t)) =
        V.inCollar (t, g.toDiffeomorph.symm y) := fun t y ht => by
    refine e.injective (coord.injective ?_)
    rw [heγ, hei _ ht, hin', g.toDiffeomorph.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact Subtype.ext ((by
      rw [projIcc_of_mem _ ⟨collarProfile_nonneg (Manifold.halfLineCoord_nonneg t),
        by linarith [collarProfile_lt_half (Manifold.halfLineCoord_nonneg t)]⟩]
        : (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (Manifold.halfLineCoord t)) : ℝ) =
          collarProfile (Manifold.halfLineCoord t)).trans (cylinderInCollar_fst (t, y)).symm)
  have hboundary : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary V.carrier →
      ((coord (e x)).1 : ℝ) = 0 ∨ ((coord (e x)).1 : ℝ) = 1 := by
    intro x hx
    rw [V.boundary_eq] at hx
    rcases hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> have hq0 : q.1.1 0 = 0 := hq
    · rw [hei q (hq0.le.trans zero_le_one), hin', cylinderInCollar_fst_eq_zero_iff]
      exact Or.inl hq0
    · rw [heo q (hq0.le.trans zero_le_one), hout', cylinderOutCollar_fst_eq_one_iff]
      exact Or.inr hq0
  have hboundary' : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary V'.carrier →
      ((coord w).1 : ℝ) = 0 ∨ ((coord w).1 : ℝ) = 1 := by
    intro w hw
    rw [V'.boundary_eq] at hw
    rcases hw with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> have hq0 : q.1.1 0 = 0 := hq
    · rw [hin', cylinderInCollar_fst_eq_zero_iff]
      exact Or.inl hq0
    · rw [hout', cylinderOutCollar_fst_eq_one_iff]
      exact Or.inr hq0
  refine ⟨hsupp, fun x hx => ?_, fun x => ?_⟩
  · -- the front sides agree near the ends, so along the segment over every point
    have hXW := isWallBordism_roomPattern (col := col) hD hM
    have hgW := g.isWallBordism_pattern
    obtain ⟨δ, hδ, hδ1, hagi⟩ := exists_depth_eventually_front V.isOpenEmbedding_inCollar
      hXW.inEnd hgW.inEnd (e := e) hei
    obtain ⟨δ', hδ', -, hago⟩ := exists_depth_eventually_front V.isOpenEmbedding_outCollar
      hXW.outEnd hgW.outEnd (e := e) heo
    set y := (coord (e x)).2
    set τ := ((coord (e x)).1 : ℝ)
    have hτ : τ ∈ Icc (0 : ℝ) 1 := (coord (e x)).1.2
    have hxγ : γ y τ = x :=
      e.injective (coord.injective (by rw [heγ, projIcc_val]))
    have hγsupp : ∀ s, γ y s ∈ (roomPattern X col).support := fun s => by
      rw [← hsupp]
      show (coord (e (γ y s))).2 ∈ (surfacePattern S' col).support
      rw [show (coord (e (γ y s))).2 = y from (congrArg Prod.snd (heγ y s) :)]
      exact (hsupp x).2 hx
    rcases hτ.2.lt_or_eq with h1 | h1
    · set t₀ := min (δ / 2) τ
      have ht₀ : 0 ≤ t₀ := le_min (by positivity) hτ.1
      have ht : Manifold.halfLineCoord (Manifold.halfLineMk t₀) = t₀ :=
        Manifold.halfLineCoord_mk_of_nonneg ht₀
      have hstart : ∀ᶠ w in 𝓝 (γ y (collarProfile t₀)),
          e w ∈ g.pattern.front ↔ w ∈ (roomPattern X col).front := by
        have hlt : t₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
        rw [← ht, hγin _ _ (by rw [ht]; linarith)]
        exact hagi _ (by change Manifold.halfLineCoord _ < δ; rw [ht]; exact hlt)
      rcases hτ.1.lt_or_eq with h0 | h0
      · have hpos : 0 < collarProfile t₀ := by
          refine lt_of_le_of_ne (collarProfile_nonneg ht₀) fun h => ?_
          have := (collarProfile_eq_zero_iff ht₀).1 h.symm
          exact absurd this (lt_min (half_pos hδ) h0).ne'
        have hle : collarProfile t₀ ≤ τ := by
          refine le_trans ?_ (min_le_right (δ / 2) τ)
          rw [collarProfile, div_le_iff₀ (by positivity)]
          nlinarith
        rw [← hxγ]
        refine eventually_mem_front_of_segment hXW.isTameOn hgW.isTameOn e.continuous hsupp
          (fun _ h => notMem_front_roomPattern h)
          (fun _ h => g.notMem_front_pattern (fun _ ⟨_, _, hy, _⟩ => notMem_frontSet hy)
            (fun _ ⟨_, _, hy, _⟩ => notMem_frontSet hy) h)
          (hγ y) (fun s hs => ⟨⟨hγsupp s, ?_⟩, ?_⟩) hstart τ ⟨hle, le_rfl⟩
        all_goals
          have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hpos.trans_le hs.1, hs.2.trans_lt h1⟩
          have hfst : ((coord (e (γ y s))).1 : ℝ) = s := by
            rw [heγ, projIcc_of_mem _ (Ioo_subset_Icc_self hs01)]
          by_contra hb
        · have := hboundary _ ((ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1))
            (M := V.carrier)).subset hb)
          rw [hfst] at this
          rcases this with h | h <;> linarith [hs01.1, hs01.2]
        · have := hboundary' _ ((ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1))
            (M := V'.carrier)).subset hb)
          rw [hfst] at this
          rcases this with h | h <;> linarith [hs01.1, hs01.2]
      · have : t₀ = 0 := by simp only [t₀, ← h0]; exact min_eq_right (by positivity)
        rw [this, collarProfile_zero, h0, hxγ] at hstart
        exact hstart
    · have hxo : V.outCollar (Manifold.halfLineMk 0, y) = x := by
        refine e.injective (coord.injective ?_)
        rw [heo _ ((Manifold.halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).le.trans zero_le_one),
          hout']
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [cylinderOutCollar_fst, hprofile, sub_zero]
        exact h1.symm
      rw [← hxo]
      exact hago _ (by
        change Manifold.halfLineCoord _ < δ'
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact hδ')
  · have hp : g.toDiffeomorph.symm (coord (e x.1)).2 ∈ (surfacePattern S col).support :=
      (g.isCarried.mem_support_iff _).1 (by
        rw [g.toDiffeomorph.apply_symm_apply]; exact (hsupp x.1).2 x.2)
    refine ((congrArg (surfacePattern S' col).colour
      (Subtype.ext (g.toDiffeomorph.apply_symm_apply _).symm)).trans
        (g.isCarried.colour_eq ⟨_, hp⟩)).trans ?_
    obtain ⟨y, A, hy, -⟩ := id hp
    exact Option.some_inj.1 <| (colour_complexPattern (h := surfaceSpace S) ⟨_, hp⟩ hy).symm.trans
      (colour_complexPattern (h := collaredSpace X) ⟨endCollapse V x.1, x.2⟩
        ((hlab x.1).trans hy))

end FieldTheoryResults.RTDefect

end
