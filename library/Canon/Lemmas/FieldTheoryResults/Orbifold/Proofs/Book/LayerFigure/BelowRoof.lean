/-
The part under the roofs of the layers made regular.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Collar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerCells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.PartRegular.Part

/-!
# Regular below the roofs

Under the two roofs of a straight collar system lie the tetrahedra of the flags.  A motion of the
cylinder that keeps the top, carried under the roofs, moves the flags and nothing above.  When a
homeomorphism that keeps the boundary and the part under the roofs makes the layers smooth, and
continues them smoothly under the roofs at the old tops, the system is made regular without a
further change off that part.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.exists_motion_belowRoof`: a motion carried under the roofs.
* `FieldTheoryResults.Orbifold.SurfacePattern.exists_regular_belowRoof`: the regular system.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.TetraSystem (inward)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) (above below : S.carrier)

/-- The tetrahedra of the flags are the part under the roofs. -/
theorem cellPart_coreIndex :
    cellPart (P.straightCollar above below) (range (P.coreIndex above below)) =
      range (P.shrink above ∘ P.shrink below) := by
  rw [P.range_shrink_comp, cellPart, biUnion_range]

/-- Height and place under the two roofs. -/
theorem cylinderDiffeomorph_shrink_comp (z : (BordismB.cylinder S).carrier) :
    ((BordismB.cylinderDiffeomorph S (P.shrink above (P.shrink below z))).1 : ℝ) =
        (BordismB.cylinderDiffeomorph S z).1 * P.roof below (BordismB.cylinderDiffeomorph S z).2 *
          P.roof above (BordismB.cylinderDiffeomorph S z).2 ∧
      (BordismB.cylinderDiffeomorph S (P.shrink above (P.shrink below z))).2 =
        (BordismB.cylinderDiffeomorph S z).2 := by
  obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink below z
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_shrink above (P.shrink below z)
  exact ⟨by rw [h₁, g₁, g₂], h₂.trans g₂⟩

/-- The part under the roofs meets the top only in images of the top. -/
theorem height_eq_one_of_shrink_comp {z : (BordismB.cylinder S).carrier}
    (h : ((BordismB.cylinderDiffeomorph S (P.shrink above (P.shrink below z))).1 : ℝ) = 1) :
    ((BordismB.cylinderDiffeomorph S z).1 : ℝ) = 1 := by
  rw [(P.cylinderDiffeomorph_shrink_comp above below z).1] at h
  have hb := P.roof_mem below (BordismB.cylinderDiffeomorph S z).2
  have ha := P.roof_mem above (BordismB.cylinderDiffeomorph S z).2
  have hz := (BordismB.cylinderDiffeomorph S z).1.2
  nlinarith [hz.2, mul_le_of_le_one_right hz.1 (mul_le_one₀ hb.2 (by linarith [ha.1]) ha.2)]

/-- The roofs keep the bottom. -/
theorem shrink_comp_inEnd (x : S.carrier) :
    P.shrink above (P.shrink below ((BordismB.cylinder S).inEnd x)) =
      (BordismB.cylinder S).inEnd x := by
  refine (BordismB.cylinderDiffeomorph S).injective ?_
  show BordismB.cylinderDiffeomorph S _ = BordismB.cylinderDiffeomorph S _
  obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink_comp above below ((BordismB.cylinder S).inEnd x)
  refine Prod.ext (Subtype.ext (g₁.trans ?_)) g₂
  rw [← cylinderLevel_zero, cylinderDiffeomorph_level]
  simp

/-- **The layers meet the part under the roofs only in images of the top.** -/
theorem height_eq_one_of_layer {z : (BordismB.cylinder S).carrier}
    (h : P.shrink above (P.shrink below z) ∈
      cellPart (P.straightCollar above below) (range (P.coreIndex above below))ᶜ) :
    ((BordismB.cylinderDiffeomorph S z).1 : ℝ) = 1 := by
  obtain ⟨t, ht, y, hy⟩ := mem_iUnion₂.1 h
  obtain ⟨u, rfl⟩ := (P.layerIndex above (T := P.innerLayer below)).surjective t
  rcases u with t | c
  · obtain ⟨u, rfl⟩ := (P.layerIndex below (T := P.flagCylinder)).surjective t
    rcases u with b | c
    · exact absurd ⟨b, rfl⟩ ht
    · have e := P.shrink_injective above
        ((P.cell_straightCollar_inner above below c y).symm.trans hy)
      obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq _ y
        (P.old_eq_zero_of_shrink_eq (after := true) c y e)
      have e' : P.shrink below z =
          P.shrink below (cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri c.1.1 q)) := by
        rw [← P.isTop_flagCylinder.cell_apply c.1.1 q, ← e, ← hq]
        have h' := P.layerCellSum_face P.isTop_flagCylinder
          (P.layerMateSum_old (x := below) (face := P.flagTopFace) (after := true) c) q
        simpa [layerCell] using h'
      rw [P.shrink_injective below e', cylinderDiffeomorph_level]
  · have e := (P.cell_straightCollar_outer above below c y).symm.trans hy
    obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq _ y
      (P.old_eq_zero_of_shrink_eq (after := false) c y e)
    have e' : P.shrink above (P.shrink below z) =
        P.shrink above (cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri c.1.1 q)) := by
      rw [← (P.isTop_innerLayer below).cell_apply c.1.1 q, ← e, ← hq]
      have h' := P.layerCellSum_face (P.isTop_innerLayer below)
        (P.layerMateSum_old (x := above) (face := P.innerTop below) (after := false) c) q
      simpa [layerCell] using h'
    have h1 := congrArg (fun w => ((BordismB.cylinderDiffeomorph S w).1 : ℝ))
      (P.shrink_injective above e')
    simp only [cylinderDiffeomorph_level, (P.cylinderDiffeomorph_shrink below z).1] at h1
    have hb := P.roof_mem below (BordismB.cylinderDiffeomorph S z).2
    nlinarith [(BordismB.cylinderDiffeomorph S z).1.2.1, (BordismB.cylinderDiffeomorph S z).1.2.2,
      hb.1, hb.2]

/-- **A motion carried under the roofs.**  A motion of the cylinder that keeps the top becomes
one that moves only the part under the roofs, conjugated by them. -/
theorem exists_motion_belowRoof
    (F : C(I × (BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier))
    (hF : ∀ t z, ((BordismB.cylinderDiffeomorph S z).1 : ℝ) = 1 → F (t, z) = z) :
    ∃ G : C(I × (BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier),
      (∀ t z, G (t, P.shrink above (P.shrink below z)) =
        P.shrink above (P.shrink below (F (t, z)))) ∧
      (∀ t, ∀ w ∈ cellPart (P.straightCollar above below) (range (P.coreIndex above below))ᶜ,
        G (t, w) = w) ∧
      ∀ t, Bijective (fun z => F (t, z)) → Bijective fun z => G (t, z) := by
  classical
  set sh : (BordismB.cylinder S).carrier → (BordismB.cylinder S).carrier :=
    P.shrink above ∘ P.shrink below
  have hshc : Continuous sh := (P.shrink above).continuous.comp (P.shrink below).continuous
  have hshi : Injective sh := (P.shrink_injective above).comp (P.shrink_injective below)
  let φ := (hshc.isClosedEmbedding hshi).isEmbedding.toHomeomorph
  set C := cellPart (P.straightCollar above below) (range (P.coreIndex above below))ᶜ
  have hcover : range sh ∪ C = univ := by
    rw [← P.cellPart_coreIndex above below]
    simpa using cellPart_union_compl (P.straightCollar above below)
      (range (P.coreIndex above below))ᶜ
  let g : I × (BordismB.cylinder S).carrier → (BordismB.cylinder S).carrier := fun x =>
    if h : x.2 ∈ range sh then sh (F (x.1, φ.symm ⟨x.2, h⟩)) else x.2
  have hgsh : ∀ t z, g (t, sh z) = sh (F (t, z)) := fun t z => by
    have e : φ.symm ⟨sh z, z, rfl⟩ = z := φ.symm_apply_eq.2 (Subtype.ext rfl)
    exact (dif_pos (mem_range_self z)).trans (by rw [e])
  have hgC : ∀ t, ∀ w ∈ C, g (t, w) = w := fun t w hw => by
    by_cases h : w ∈ range sh
    · obtain ⟨z, rfl⟩ := h
      rw [hgsh, hF t z (P.height_eq_one_of_layer above below hw)]
    · exact dif_neg h
  have hgc : Continuous g := by
    rw [← continuousOn_univ, show (univ : Set (I × (BordismB.cylinder S).carrier)) =
      univ ×ˢ range sh ∪ univ ×ˢ C by rw [← prod_union, hcover, univ_prod_univ]]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr fun x hx =>
      hgC x.1 x.2 hx.2) (isClosed_univ.prod (isCompact_range hshc).isClosed)
      (isClosed_univ.prod (isClosed_cellPart _ _))
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (univ ×ˢ range sh : Set (I × (BordismB.cylinder S).carrier)) → I × range sh := fun x =>
      (x.1.1, ⟨x.1.2, x.2.2⟩)
    have hq : Continuous q := by fun_prop
    exact (hshc.comp (F.continuous.comp ((continuous_fst.comp hq).prodMk
      (φ.symm.continuous.comp (continuous_snd.comp hq))))).congr fun x =>
        (show g x.1 = sh (F (x.1.1, φ.symm ⟨x.1.2, x.2.2⟩)) from dif_pos x.2.2).symm
  refine ⟨⟨g, hgc⟩, hgsh, hgC, fun t hb => ⟨fun a b hab => ?_, fun w => ?_⟩⟩
  · change g (t, a) = g (t, b) at hab
    have hmix : ∀ z, ∀ w ∈ C, g (t, sh z) = g (t, w) → sh z = w := fun z w hw h => by
      rw [hgsh, hgC t w hw] at h
      subst h
      rw [hb.injective (hF t _ (P.height_eq_one_of_layer above below hw) :
        F (t, F (t, z)) = F (t, z))]
    rcases hcover.ge (mem_univ a) with ha | ha <;> rcases hcover.ge (mem_univ b) with hb' | hb'
    · obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb'
      rw [hgsh, hgsh] at hab
      exact congrArg sh (hb.injective (hshi hab))
    · obtain ⟨a, rfl⟩ := ha
      exact hmix a b hb' hab
    · obtain ⟨b, rfl⟩ := hb'
      exact (hmix b a ha hab.symm).symm
    · rwa [hgC t a ha, hgC t b hb'] at hab
  · rcases hcover.ge (mem_univ w) with ⟨z, rfl⟩ | hw
    · obtain ⟨z', hz'⟩ := hb.surjective z
      exact ⟨sh z', (hgsh t z').trans (congrArg sh hz')⟩
    · exact ⟨w, hgC t w hw⟩

/-- A motion carried under the roofs keeps the top, and the bottom when the motion does. -/
theorem motion_belowRoof_ends
    {F G : C(I × (BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier)}
    (hF : ∀ t z, ((BordismB.cylinderDiffeomorph S z).1 : ℝ) = 1 → F (t, z) = z)
    (hFB : ∀ t, ∀ z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
      F (t, z) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
    (hF0 : ∀ z, F (0, z) = z)
    (hσ : ∀ t z, G (t, P.shrink above (P.shrink below z)) =
      P.shrink above (P.shrink below (F (t, z))))
    (hC : ∀ t, ∀ w ∈ cellPart (P.straightCollar above below) (range (P.coreIndex above below))ᶜ,
      G (t, w) = w) :
    (∀ t x, G (t, (BordismB.cylinder S).outEnd x) = (BordismB.cylinder S).outEnd x) ∧
      ∀ t x, ∃ x', F (t, (BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd x' ∧
        G (t, (BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd x' := by
  refine ⟨fun t x => ?_, fun t x => ?_⟩
  · rcases (cellPart_union_compl (P.straightCollar above below)
      (range (P.coreIndex above below))ᶜ).ge (mem_univ ((BordismB.cylinder S).outEnd x))
      with h | h
    · rw [compl_compl, P.cellPart_coreIndex] at h
      obtain ⟨z, hz : P.shrink above (P.shrink below z) = _⟩ := h
      rw [← hz, hσ, hF t z (P.height_eq_one_of_shrink_comp above below (by
        rw [hz, ← cylinderLevel_one, cylinderDiffeomorph_level]))]
    · exact hC t _ h
  · obtain ⟨⟨s, x'⟩, hsx⟩ := bijective_cylinderLevel.surjective
      (F (t, (BordismB.cylinder S).inEnd x))
    have h0 : (s : ℝ) = 0 := by
      by_contra hne
      set φ : I → ℝ := fun τ =>
        (BordismB.cylinderDiffeomorph S (F (τ, (BordismB.cylinder S).inEnd x))).1
      have hφ : Continuous φ := continuous_subtype_val.comp (continuous_fst.comp
        ((BordismB.cylinderDiffeomorph S).continuous.comp (by fun_prop)))
      have hval : ∀ τ, φ τ = 0 ∨ φ τ = 1 := fun τ => by
        obtain ⟨⟨r, y⟩, hry⟩ := bijective_cylinderLevel.surjective
          (F (τ, (BordismB.cylinder S).inEnd x))
        have hb := hFB τ ((BordismB.cylinder S).inEnd x) ((cylinderLevel_zero x) ▸
          (cylinderLevel_mem_boundary_iff _ _).2 (.inl rfl))
        rw [← hry, cylinderLevel_mem_boundary_iff] at hb
        simpa [φ, ← hry, cylinderDiffeomorph_level] using hb
      have hφ0 : φ 0 = 0 := by
        simp [φ, hF0, ← cylinderLevel_zero, cylinderDiffeomorph_level]
      have hφt : φ t = 1 := (hval t).resolve_left (by
        simpa [φ, ← hsx, cylinderDiffeomorph_level] using hne)
      obtain ⟨τ, hτ⟩ := intermediate_value_univ (0 : I) t hφ
        (show (1 / 2 : ℝ) ∈ Icc (φ 0) (φ t) by rw [hφ0, hφt]; norm_num)
      rcases hval τ with h | h <;> linarith
    have hF' : F (t, (BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd x' := by
      rw [← hsx, ← cylinderLevel_zero]
      exact congrArg (cylinderLevel S) (Prod.ext (Subtype.ext h0) rfl)
    refine ⟨x', hF', ?_⟩
    rw [← P.shrink_comp_inEnd above below x, hσ, hF', P.shrink_comp_inEnd]

/-- **The system regular below the roofs.**  Let `k` keep the boundary and the part under the
roofs and make the layers smooth inside, at the faces between them and at their free faces, and
continue them smoothly under the roofs at the old tops; let `p`, the end of a motion that keeps
the top, move the bottom by `h` to smooth flags.  One homeomorphism that is `k` off the part under
the roofs, keeps the top and is `h` at the bottom makes the straight collar system regular. -/
theorem exists_regular_belowRoof (hs : P.IsSmooth)
    (k : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
    (hkB : k '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
    (hkb : ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, k x = x)
    (hkσ : ∀ z, k (P.shrink above (P.shrink below z)) = P.shrink above (P.shrink below z))
    (hor : ((P.straightCollar above below).map k hkB).IsOriented
      (BordismB.cylinder S).orientation)
    (hopen : ∀ t ∉ range (P.coreIndex above below), ∀ p ∈ DualModel.openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
        (k ∘ (P.straightCollar above below).chart t) p)
    (hsew : ∀ a b, (P.straightCollar above below).mate a = some b →
      a.1 ∉ range (P.coreIndex above below) → b.1 ∉ range (P.coreIndex above below) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
        (k ∘ (P.straightCollar above below).sew a b) 0)
    (hfree : ∀ a, (P.straightCollar above below).mate a = none →
      a.1 ∉ range (P.coreIndex above below) → ∃ δ > 0, ∃ g : ℝ × ℝ → S.carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          k ((P.straightCollar above below).chart a.1 (inward a.2 u v s)) =
            (BordismB.cylinder S).outCollar (Manifold.halfLineMk s, g (u, v)))
    (hold : ∀ a b, (P.straightCollar above below).mate a = some b →
      a.1 ∈ range (P.coreIndex above below) → b.1 ∉ range (P.coreIndex above below) →
      ∃ G : ℝ × ℝ × ℝ → (BordismB.cylinder S).carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ),
          (0 ≤ w.2.2 → k ((P.straightCollar above below).faceMap b w) = G w) ∧
            (w.2.2 ≤ 0 → G w ∈ range (P.shrink above ∘ P.shrink below)))
    (p : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
    (Kp : (ContinuousMap.id (BordismB.cylinder S).carrier).Homotopy
      (p : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier)))
    (hKB : ∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
      Kp (t, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
    (hKout : ∀ t z, Kp (t, (BordismB.cylinder S).outEnd z) = (BordismB.cylinder S).outEnd z)
    (h : S.carrier ≃ₜ S.carrier)
    (hin : ∀ x, p ((BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd (h x))
    (hK : (P.flagComplex.map h).HasSmoothTriangles) :
    ∃ (e : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier),
      (∀ z ∉ range (P.shrink above ∘ P.shrink below), e z = k z) ∧
      (∀ x, e ((BordismB.cylinder S).outEnd x) = (BordismB.cylinder S).outEnd x) ∧
      (∀ x, e ((BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd (h x)) ∧
      ((P.straightCollar above below).map e he).IsOriented (BordismB.cylinder S).orientation ∧
      ((P.straightCollar above below).map e he).IsRegular := by
  classical
  set T := P.straightCollar above below
  set core := range (P.coreIndex above below)
  have htop : ∀ t z, ((BordismB.cylinderDiffeomorph S z).1 : ℝ) = 1 → Kp (t, z) = z :=
    fun t z hz => by
    obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective z
    rw [cylinderDiffeomorph_level] at hz
    rw [show ((s, x) : Icc (0 : ℝ) 1 × S.carrier) = (⟨1, right_mem_Icc.2 zero_le_one⟩, x) from
      Prod.ext (Subtype.ext hz) rfl, cylinderLevel_one]
    exact hKout t x
  obtain ⟨G, hGσ, hGC, hGb⟩ := P.exists_motion_belowRoof above below Kp.toContinuousMap htop
  obtain ⟨hGout, hGin⟩ := P.motion_belowRoof_ends above below (F := Kp.toContinuousMap) htop hKB
    (fun z => Kp.apply_zero z) hGσ hGC
  have hG1 : Bijective fun z => G (1, z) := hGb 1 (by
    rw [show (fun z => Kp.toContinuousMap (1, z)) = p from funext Kp.apply_one]
    exact p.bijective)
  let r : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hG1)
      (G.continuous.comp (continuous_const.prodMk continuous_id))
  have hr : ∀ z, r z = G (1, z) := fun z => rfl
  -- the ends
  have hrout : ∀ x, r ((BordismB.cylinder S).outEnd x) = (BordismB.cylinder S).outEnd x :=
    fun x => hGout 1 x
  have hrin : ∀ x, r ((BordismB.cylinder S).inEnd x) = (BordismB.cylinder S).inEnd (h x) :=
    fun x => by
    obtain ⟨x', h₁, h₂⟩ := hGin 1 x
    rw [hr, h₂, ← h₁]
    exact (Kp.apply_one _).trans (hin x)
  have hend : ∀ w ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
      (∃ x, w = (BordismB.cylinder S).outEnd x) ∨ ∃ x, w = (BordismB.cylinder S).inEnd x :=
    fun w hw => by
    obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    rcases (cylinderLevel_mem_boundary_iff s x).1 hw with hs0 | hs1
    · exact Or.inr ⟨x, by
        rw [← cylinderLevel_zero, show s = ⟨0, left_mem_Icc.2 zero_le_one⟩ from Subtype.ext hs0]⟩
    · exact Or.inl ⟨x, by
        rw [← cylinderLevel_one, show s = ⟨1, right_mem_Icc.2 zero_le_one⟩ from Subtype.ext hs1]⟩
  have hinB : ∀ x, (BordismB.cylinder S).inEnd x ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := fun x =>
    cylinderLevel_zero x ▸ (cylinderLevel_mem_boundary_iff _ _).2 (.inl rfl)
  have houtB : ∀ x, (BordismB.cylinder S).outEnd x ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := fun x =>
    cylinderLevel_one x ▸ (cylinderLevel_mem_boundary_iff _ _).2 (.inr rfl)
  have hGB : ∀ t, ∀ w ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
      G (t, w) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := fun t w hw => by
    rcases hend w hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hGout]
      exact houtB x
    · obtain ⟨x', -, e⟩ := hGin t x
      rw [e]
      exact hinB x'
  have hrB : r '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => hGB 1 w hw) fun w hw => ?_
    rcases hend w hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨_, houtB x, hrout x⟩
    · exact ⟨_, hinB (h.symm x), (hrin _).trans (by rw [h.apply_symm_apply])⟩
  let K₀ : (ContinuousMap.id (BordismB.cylinder S).carrier).Homotopy
      (r : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier)) :=
    ⟨G, fun w => by
      rcases (cellPart_union_compl T coreᶜ).ge (mem_univ w) with hw | hw
      · rw [compl_compl, P.cellPart_coreIndex] at hw
        obtain ⟨z, rfl⟩ := hw
        show G (0, P.shrink above (P.shrink below z)) = _
        rw [hGσ]
        exact congrArg (fun y => P.shrink above (P.shrink below y)) (Kp.apply_zero z)
      · exact hGC 0 w hw, fun w => rfl⟩
  let k₁ := k.trans r
  have hk₁B : k₁ '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier :=
    (image_comp r k _).trans (by rw [hkB, hrB])
  have hor₁ : (T.map k₁ hk₁B).IsOriented (BordismB.cylinder S).orientation :=
    hor.map_of_homotopy r hrB K₀ hGB
  -- the layers are not moved
  have hkC : ∀ z ∈ cellPart T coreᶜ, k z ∈ cellPart T coreᶜ := fun z hz => by
    rcases (cellPart_union_compl T coreᶜ).ge (mem_univ (k z)) with hkz | hkz
    · rw [compl_compl, P.cellPart_coreIndex] at hkz
      obtain ⟨y, hy : P.shrink above (P.shrink below y) = k z⟩ := hkz
      rwa [← hy, k.injective ((hkσ y).trans hy)]
    · exact hkz
  have hk₁C : ∀ z ∈ cellPart T coreᶜ, k₁ z = k z := fun z hz => hGC 1 _ (hkC z hz)
  have hk₁σ : ∀ z, k₁ (P.shrink above (P.shrink below z)) =
      P.shrink above (P.shrink below (p z)) := fun z => by
    show r (k _) = _
    rw [hkσ, hr, hGσ]
    exact congrArg (fun y => P.shrink above (P.shrink below y)) (Kp.apply_one z)
  -- the part under the roofs of the moved system
  have hR : cellPart (T.map k₁ hk₁B) coreᶜᶜ = range (P.shrink above ∘ P.shrink below) := by
    refine (congrArg (cellPart (T.map k₁ hk₁B))
      (compl_compl (core : Set (Fin (T.map k₁ hk₁B).card)))).trans ?_
    rw [← P.cellPart_coreIndex above below]
    refine Subset.antisymm (iUnion₂_subset fun t ht => ?_) (iUnion₂_subset fun t ht => ?_)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := ht
      rw [P.cellPart_coreIndex]
      exact ⟨p (P.flagCell b y), ((congrArg k₁ (P.cell_straightCollar_core above below b y)).trans
        (hk₁σ _)).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := ht
      obtain ⟨b', y', hy⟩ := P.flagCell_surjective (p.symm (P.flagCell b y))
      refine mem_iUnion₂.2 ⟨_, mem_range_self b', y', ?_⟩
      show k₁ (T.cell _ _) = T.cell _ _
      rw [show T.cell (P.coreIndex above below b') y' = _ from
          P.cell_straightCollar_core above below b' y',
        show T.cell (P.coreIndex above below b) y = _ from
          P.cell_straightCollar_core above below b y, hk₁σ, hy, p.apply_symm_apply]
  have hchart : ∀ t ∉ core, (T.map k₁ hk₁B).chart t = k ∘ T.chart t := fun t ht =>
    funext fun q => (T.chart_map k₁ hk₁B t q).trans (hk₁C _ (chart_mem_cellPart T ht q))
  obtain ⟨f, hfB, hf, hreg⟩ := exists_regular_part (T := T.map k₁ hk₁B) hor₁ coreᶜ
    (fun t ht q hq => by rw [hchart t ht]; exact hopen t ht q hq)
    (fun a b hab ha hb => by
      rw [show (T.map k₁ hk₁B).sew a b = k ∘ T.sew a b from funext fun w =>
        (T.sew_map k₁ hk₁B a b w).trans (hk₁C _ (sew_mem_cellPart T ha hb w))]
      exact hsew a b hab ha hb)
    (fun a ha hka => by
      obtain ⟨δ, hδ, g, hg, he⟩ := hfree a ha hka
      exact ⟨δ, hδ, Or.inr ⟨g, hg, by rw [hchart _ hka]; exact he⟩⟩)
    (fun a ha _ => by
      rcases (P.isTop_straightCollar above below).eq_face_or a ha with ⟨i, rfl⟩ | h0
      · refine Or.inr ⟨P.centreGerm i, hs.isLocalDiffeomorphAt i, ?_⟩
        filter_upwards [(P.isTop_straightCollar above below).eventually_chart_eq_outEnd i]
          with z hz
        refine (T.chart_map k₁ hk₁B _ _).trans ?_
        show r (k _) = _
        rw [hz, hkb _ (houtB _)]
        exact hrout _
      · obtain ⟨f, rfl⟩ := (P.isBottom_straightCollar above below).exists_of_height a ha h0
        refine Or.inl (exists_germ_inEnd (f := f) hK fun q => ?_)
        show r (k (T.cell _ _)) = _
        rw [(P.isBottom_straightCollar above below).cell_apply, cylinderLevel_zero,
          hkb _ (hinB _)]
        exact hrin _)
    (fun a b hab ha hb => by
      obtain ⟨G', hG', hev⟩ := hold a b hab (Classical.not_not.1 ha) hb
      refine ⟨G', hG', hev.mono fun w hw => ⟨fun h0 => ?_, fun h0 => hR.symm ▸ hw.2 h0⟩⟩
      exact (congrFun (hchart b.1 hb) _).trans (hw.1 h0))
  obtain ⟨Kf, -, hKf⟩ := hf.exists_homotopy
  have hffix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier ∪
      cellPart (T.map k₁ hk₁B) coreᶜ, f x = x := fun x hx =>
    (Kf.apply_one x).symm.trans (hKf 1 x hx)
  have he : k₁.trans f '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier :=
    (image_comp f k₁ _).trans (by rw [hk₁B, hfB])
  refine ⟨k₁.trans f, he, fun z hz => ?_, fun x => ?_, fun x => ?_,
    hor₁.map_of_homotopy f hfB Kf fun t x hx => (hKf t x (Or.inl hx)).symm ▸ hx, hreg⟩
  · have hzC : z ∈ cellPart T coreᶜ :=
      ((cellPart_union_compl T coreᶜ).ge (mem_univ z)).resolve_left fun h => hz (by
        rwa [compl_compl, P.cellPart_coreIndex] at h)
    obtain ⟨t, ht, y, hy⟩ := mem_iUnion₂.1 hzC
    show f (k₁ z) = k z
    rw [hffix _ (Or.inr (mem_iUnion₂.2 ⟨t, ht, y, congrArg k₁ hy⟩)), hk₁C z hzC]
  · show f (r (k _)) = _
    rw [hkb _ (houtB x), hrout, hffix _ (Or.inl (houtB x))]
  · show f (r (k _)) = _
    rw [hkb _ (hinB x), hrin, hffix _ (Or.inl (hinB _))]

end SurfacePattern

end FieldTheoryResults.Orbifold
