/-
The standard handlebody glued to its outside.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDomain
import Canon.DGGPR.Proofs.StateSpace.Model.SphereGluing

/-!
# The standard handlebody glued to its outside

The origin is inside the rounded handlebody and the middle level of its collar is its boundary,
so a cofilling realised as the inverted outside glues with it to the 3-sphere.

## Main results

* `DGGPR.StateSpace.SphereGluing.zero_mem_openSolid`: the origin is inside;
* `DGGPR.StateSpace.SphereGluing.isGluing_handlebody`: the gluing.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon.HandlebodyProfile (rounded edge profile)

noncomputable section

namespace DGGPR.StateSpace.SphereGluing

variable (g : ℕ)

/-- The bicollar of the boundary of the handlebody in coordinates, running inwards for negative
times. -/
def modelBicollar (p : ℝ × (Handlebody.surface g).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (p.2, -p.1))

/-- Along the bicollar the rounded profile is the level of the collar. -/
theorem rounded_modelBicollar (p : ℝ × (Handlebody.surface g).carrier) :
    rounded (g + 1) (Skein.ofCoords3 (modelBicollar g p)) =
      Canon.DoubleModel.collarLevel (g + 1) (-p.1) := by
  rw [modelBicollar, Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar]

/-- At time zero the bicollar is outside the open solid. -/
theorem modelBicollar_zero_notMem (y : (Handlebody.surface g).carrier) :
    modelBicollar g (0, y) ∉ Handlebody.openSolid g := by
  intro h
  change _ < rounded (g + 1) _ at h
  rw [rounded_modelBicollar, neg_zero, Canon.DoubleModel.collarLevel_zero] at h
  exact lt_irrefl _ h

/-- The boundary of the solid is the bicollar at time zero. -/
theorem solid_diff_openSolid_subset :
    Handlebody.solid g \ Handlebody.openSolid g ⊆ range fun y => modelBicollar g (0, y) := by
  rintro q ⟨h, hn⟩
  have hq : rounded (g + 1) (Skein.ofCoords3 q) = Canon.StandardCollar.level (g + 1) / 2 :=
    le_antisymm (not_lt.1 hn) h
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  obtain ⟨⟨x, s⟩, hs⟩ := Canon.DoubleModel.exists_spaceCollar_eq (g + 1)
    (q := Skein.ofCoords3 q) (by linarith) (by linarith)
  rw [← hs, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hq
  obtain rfl : s = 0 := (Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective hq
  exact ⟨x, by simp [modelBicollar, hs]⟩

/-- The origin is inside the handlebody. -/
theorem zero_mem_openSolid : (0 : ℝ × ℝ × ℝ) ∈ Handlebody.openSolid g := by
  show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) (Skein.ofCoords3 0)
  have he : rounded (g + 1) (Skein.ofCoords3 0) = edge := by
    rw [map_zero, rounded, Canon.HandlebodyProfile.profile_eq_edge fun k => ?_]
    · simp
    · cases k with
      | none => simp [Canon.HandlebodyProfile.factor]; nlinarith [Nat.cast_nonneg (α := ℝ) g]
      | some i =>
        simp [Canon.HandlebodyProfile.factor]
        nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  rw [he]
  by_contra hle
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  obtain ⟨⟨x, s⟩, hs⟩ := Canon.DoubleModel.exists_spaceCollar_eq (g + 1)
    (q := Skein.ofCoords3 (0 : ℝ × ℝ × ℝ)) (by rw [he]; exact Canon.HandlebodyProfile.edge_pos)
    (by rw [he]; linarith [not_lt.1 hle])
  have h0 : Canon.DoubleModel.collarLevel (g + 1) s = edge :=
    (Canon.DoubleModel.rounded_spaceCollar (g + 1) (x, s)).symm.trans ((congrArg _ hs).trans he)
  have h1 := Canon.DoubleModel.rounded_spaceCollar (g + 1) (x, s + 1)
  have h2 := Canon.DoubleModel.strictMono_collarLevel (g + 1) (lt_add_one s)
  have h3 : rounded (g + 1) (Canon.DoubleModel.spaceCollar (g + 1) (x, s + 1)) ≤ edge := by
    rw [rounded]
    linarith [Canon.HandlebodyProfile.profile_le_edge (g + 1)
      (Canon.DoubleModel.spaceCollar (g + 1) (x, s + 1)),
      sq_nonneg (Canon.DoubleModel.spaceCollar (g + 1) (x, s + 1) 2)]
  simp only at h1
  linarith

/-- The bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_modelBicollar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (modelBicollar g) := fun p => by
  have hflip : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.swap ∘ Prod.map (fun s : ℝ => -s) (id : (Handlebody.surface g).carrier → _)) p :=
    (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡 2) (Handlebody.surface g).carrier ∞).isLocalDiffeomorph p.2)).comp _ _
      ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (Handlebody.surface g).carrier ∞).isLocalDiffeomorph _)
  exact (hflip.comp _ _ (Canon.DoubleModel.isLocalDiffeomorph_spaceCollar (g + 1) _)).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)

/-- **The standard handlebody and its inverted outside glue to the 3-sphere.** -/
theorem isGluing_handlebody
    {W : BordismB (Handlebody.surface g) (ClosedOrientedManifold.empty 2)}
    {ι : W.carrier → ℝ × ℝ × ℝ} (hc : Continuous ι) (hi : Injective ι)
    (hr : range ι = {q | q = 0 ∨ turnInv q ∉ Handlebody.openSolid g})
    (hl : ∀ w, w ∉ W.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι w ∧
        W.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι w)
    (hcollar : ∃ ε : ℝ, 0 < ε ∧ ∀ t x, 0 ≤ t → t < ε →
      ι (W.inCollar (Manifold.halfLineMk t, x)) =
        turnInv (Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (x, -t)))) :
    IsGluing (Handlebody.bordism g) W (BordismB.sphere 2)
      (near ∘ Handlebody.toSpace g) (far ∘ ι) := by
  obtain ⟨ε, hε, hcol⟩ := hcollar
  have hout : ∀ t x, 0 ≤ t →
      Handlebody.toSpace g ((Handlebody.bordism g).outCollar (Manifold.halfLineMk t, x)) =
        modelBicollar g (-t, x) := fun t x ht => by
    rw [Handlebody.toSpace_outCollar, modelBicollar, neg_neg]
    exact congrArg (fun s => Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (x, s)))
      (Manifold.halfLineCoord_mk_of_nonneg ht)
  refine isGluing_sphere (c := modelBicollar g) (Handlebody.openSolid_subset_solid g)
    (zero_mem_openSolid g) (solid_diff_openSolid_subset g)
    (Handlebody.contMDiff_toSpace g).continuous (Handlebody.injective_toSpace g)
    (Handlebody.range_toSpace g) (fun w hw => ⟨?_, Handlebody.preserves_toSpace g w⟩) hc hi hr hl
    (fun y => ⟨isLocalDiffeomorph_modelBicollar g _, modelBicollar_zero_notMem g y⟩)
    ⟨ε, hε, fun t x ht htε => ⟨hout t x ht, by simpa [modelBicollar] using hcol t x ht htε⟩⟩
  have hmem : Handlebody.toSpace g w ∈ Handlebody.openSolid g := by
    by_contra hn
    obtain ⟨y, hy⟩ := solid_diff_openSolid_subset g
      ⟨Handlebody.range_toSpace g ▸ mem_range_self w, hn⟩
    refine hw ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
    refine Handlebody.injective_toSpace g ((hout 0 y le_rfl).trans ?_)
    rw [neg_zero]
    exact hy
  have h := Handlebody.isLocalDiffeomorphAt_toSpace g hmem
  rwa [Handlebody.ofSpace_toSpace] at h

end DGGPR.StateSpace.SphereGluing

end
