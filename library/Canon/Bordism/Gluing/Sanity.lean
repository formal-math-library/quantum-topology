/-
Tests for the recognition principle of gluings of collared bordisms.
-/
import Canon.Bordism.Gluing
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Topology.GluedSpace

/-!
# Tests for `Canon.Bordism.Gluing`

The bicollar: its two halves are the out-collar of the first piece read backwards and the
in-collar of the second piece.

Gluings exist: any two composable bordisms have one; a cylinder glued onto either end of a
bordism gives the bordism back, and two cylinders glue to a cylinder; the bordisms attached to
two composable diffeomorphisms glue to the bordism attached to the composite, and the bordism
attached to a diffeomorphism followed by that of its inverse glues to the cylinder; a cylinder
is a gluing of a bent cylinder next to a cylinder with a cylinder next to a bent cylinder (the
zigzag).  A nonempty bordism is not a gluing of two copies of itself by identity maps, and a
gluing stops being one when the second piece is reparametrised by a diffeomorphism which
stretches its collar at the common boundary.  Two spheres glued along the empty manifold do not
give a sphere.

What a gluing determines: its space is the quotient of the disjoint union of the two pieces in
which the common boundary is identified; the pieces meet exactly along the common boundary,
which lies in the interior and has a product neighbourhood, the image of the bicollar; the
boundary of the gluing consists of the free ends of the pieces, near which its collars are theirs;
two gluings of the same pieces are equivalent, by a diffeomorphism which respects the pieces, and
gluings of equivalent pieces are equivalent; the orientation of a gluing is forced by the pieces.

Operations: gluing is associative, commutes with disjoint unions, and reversing the orientation
exchanges the two pieces.
-/

namespace BordismB.GluingSanity

open scoped Manifold ContDiff Topology
open Set Function

/-! ### The bicollar -/

/-- On the side `s ≤ 0` the bicollar is the out-collar of the first piece, read backwards. -/
theorem bicollar_of_nonpos {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) {X : Type} (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) {s : ℝ}
    (hs : s ≤ 0) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) = j₁ (W₁.outCollar (Manifold.halfLineMk (-s), y)) :=
  if_pos hs

/-- On the side `0 < s` the bicollar is the in-collar of the second piece. -/
theorem bicollar_of_pos {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) {X : Type} (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) {s : ℝ}
    (hs : 0 < s) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) = j₂ (W₂.inCollar (Manifold.halfLineMk s, y)) :=
  if_neg (not_le.2 hs)

/-! ### Examples and a non-example -/

/-- Any two composable bordisms have a gluing. -/
theorem exists_isGluing_of_composable {m : ℕ} {M N P : ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ (X : BordismB M P) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsGluing W₁ W₂ X j₁ j₂ :=
  BordismB.exists_isGluing W₁ W₂

/-- Gluing the cylinder over the outgoing end onto a bordism gives the bordism back. -/
theorem exists_isGluing_cylinder_right {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      IsGluing W (cylinder N) W j₁ j₂ :=
  BordismB.exists_isGluing_cylinder_right W (cylinder N) (cylinderDiffeomorph N) (fun _ => rfl)
    (fun _ => rfl)

/-- Gluing the cylinder over the incoming end onto a bordism gives the bordism back. -/
theorem exists_isGluing_cylinder_left {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder M) W W j₁ j₂ :=
  BordismB.exists_isGluing_cylinder_left W (cylinder M) (cylinderDiffeomorph M) (fun _ => rfl)
    (fun _ => rfl)

/-- Two cylinders over the same manifold glue to a cylinder.  Over a point: two segments glued
end to end make a segment. -/
theorem exists_isGluing_cylinder_cylinder {m : ℕ} (M : ClosedOrientedManifold m) :
    ∃ (j₁ j₂ : (cylinder M).carrier → (cylinder M).carrier),
      IsGluing (cylinder M) (cylinder M) (cylinder M) j₁ j₂ :=
  exists_isGluing_cylinder_right (cylinder M)

/-- The bordisms attached to two composable orientation-preserving diffeomorphisms glue to the
bordism attached to their composite. -/
theorem exists_isGluing_ofDiffeo_trans {m : ℕ} {M N P : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g)
    (hfg : M.orientation.Preserves P.orientation (f.trans g)) :
    ∃ (j₁ : (ofDiffeo f hf).carrier → (ofDiffeo (f.trans g) hfg).carrier)
      (j₂ : (ofDiffeo g hg).carrier → (ofDiffeo (f.trans g) hfg).carrier),
      IsGluing (ofDiffeo f hf) (ofDiffeo g hg) (ofDiffeo (f.trans g) hfg) j₁ j₂ :=
  BordismB.exists_isGluing_ofDiffeo f hf g hg hfg

/-- The bordism attached to an orientation-preserving diffeomorphism, followed by the bordism
attached to its inverse, glues to the cylinder. -/
theorem exists_isGluing_ofDiffeo_symm {m : ℕ} {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (hf' : N.orientation.Preserves M.orientation f.symm) :
    ∃ (j₁ : (ofDiffeo f hf).carrier → (cylinder M).carrier)
      (j₂ : (ofDiffeo f.symm hf').carrier → (cylinder M).carrier),
      IsGluing (ofDiffeo f hf) (ofDiffeo f.symm hf') (cylinder M) j₁ j₂ :=
  BordismB.exists_isGluing_ofDiffeo_symm f hf hf'

open ClosedOrientedManifold in
/-- The zigzag: the cylinder over `M`, read as a bordism from `∅ ⊔ M` to `M ⊔ ∅`, is a gluing
of a bent cylinder next to a cylinder with a cylinder next to a bent cylinder, along
`M ⊔ (M̄ ⊔ M)`.  Over a point: a segment bent into the shape of the letter S is a segment. -/
theorem exists_isGluing_zigzag_cylinder {m : ℕ} (M : ClosedOrientedManifold m) :
    ∃ (j₁ : (cylinder M).carrier ⊕ (cylinder M).carrier → (cylinder M).carrier)
      (j₂ : (cylinder M).carrier ⊕ (cylinder M).carrier → (cylinder M).carrier),
      IsGluing
        (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
          (preserves_sumAssoc M M.reverse M))
        ((cylinder M).sum (cylinder M).bendOut)
        (((cylinder M).relabelIn (emptySum M) (preserves_emptySum M)).relabelOut (sumEmpty M).symm
          (preserves_symm (sumEmpty M) (preserves_sumEmpty M))) j₁ j₂ :=
  BordismB.exists_isGluing_zigzag_cylinder M

/-- A nonempty bordism from `M` to itself is not a gluing of two copies of itself by the
identity maps: the two pieces of a gluing overlap only in the common boundary. -/
theorem not_isGluing_id_id {m : ℕ} {M : ClosedOrientedManifold m} (W : BordismB M M)
    [Nonempty W.carrier] : ¬ IsGluing W W W id id := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  obtain ⟨y, h₁, h₂⟩ := (h.eq_iff w w).1 rfl
  exact Set.disjoint_left.1 W.disjoint_range ⟨_, h₂.symm⟩ ⟨_, h₁.symm⟩

/-- The smooth structure of a gluing along the common boundary is pinned by the collars of the
two pieces: there is an orientation-preserving diffeomorphism `T` of the second piece, fixing
the common boundary pointwise and the outgoing collar, such that `j₂ ∘ T` no longer exhibits `X`
as a gluing.  The map `j₂ ∘ T` still embeds the second piece onto the same part of `X`, but the
two collars of the common boundary then meet with a kink. -/
theorem exists_diffeomorph_not_isGluing_comp {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) [Nonempty N.carrier] :
    ∃ T : W₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₂.carrier,
      W₂.orientation.Preserves W₂.orientation T ∧
      (∀ y, T (W₂.inCollar (Manifold.halfLineMk 0, y)) =
        W₂.inCollar (Manifold.halfLineMk 0, y)) ∧
      (∀ p, T (W₂.outCollar p) = W₂.outCollar p) ∧ ¬ IsGluing W₁ W₂ X j₁ (j₂ ∘ T) := by
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  obtain ⟨Φ, hmono, -, hΦ0, hΦ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 1)
    (b := 3) (α₀ := 2) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hΦ2 : ∀ t, t ≤ 1 → Φ t = 2 * t := fun t ht => by rw [hΦ0 t ht, add_zero]
  have h0 : Φ 0 = 0 := by rw [hΦ2 0 zero_le_one, mul_zero]
  have hR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hΦ1 t ht, one_mul, add_zero]
  have hT : ∀ (s : ℝ) (y' : N.carrier), 0 ≤ s →
      Manifold.collarTwist W₂.inCollar Φ (W₂.inCollar (Manifold.halfLineMk s, y')) =
        W₂.inCollar (Manifold.halfLineMk (Φ s), y') := by
    intro s y' hs
    rw [Manifold.collarTwist_apply W₂.injective_inCollar, Manifold.halfLineMap_mk Φ hs]
  refine ⟨Manifold.collarTwistOfDiffeomorph W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar
    Φ hmono h0 hR, W₂.orientation.preserves_collarTwistOfDiffeomorph
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar Φ hmono h0 hR, fun y' => ?_, fun p => ?_,
    fun h' => ?_⟩
  · rw [Manifold.collarTwistOfDiffeomorph_apply, hT 0 y' le_rfl, h0]
  · rw [Manifold.collarTwistOfDiffeomorph_apply]
    exact Manifold.collarTwist_of_notMem_range
      (fun ⟨q, hq⟩ => Set.disjoint_left.1 W₂.disjoint_range ⟨q, hq⟩ ⟨p, rfl⟩) Φ
  · set T := Manifold.collarTwistOfDiffeomorph W₂.isLocalDiffeomorph_inCollar
      W₂.injective_inCollar Φ hmono h0 hR with hTdef
    -- the change of parameter between the two bicollars
    let κ : ℝ → ℝ := fun s => if s ≤ 0 then s else Φ s
    have hκ₁ : ∀ s, s ≤ 0 → κ s = s := fun s hs => if_pos hs
    have hκ₂ : ∀ s, 0 < s → κ s = Φ s := fun s hs => if_neg (not_le.2 hs)
    have hκc : Continuous κ :=
      continuous_id.if_le Φ.continuous continuous_id continuous_const
        (fun s hs => by rw [hs, h0]; rfl)
    let g : ℝ × N.carrier → ℝ × N.carrier := fun p => (κ p.1, p.2)
    have hB : ∀ p : ℝ × N.carrier,
        bicollar W₁ W₂ j₁ (j₂ ∘ T) p = bicollar W₁ W₂ j₁ j₂ (g p) := by
      rintro ⟨s, y'⟩
      rcases le_or_gt s 0 with hs | hs
      · change _ = bicollar W₁ W₂ j₁ j₂ (κ s, y')
        rw [hκ₁ s hs, bicollar_of_nonpos W₁ W₂ j₁ _ hs, bicollar_of_nonpos W₁ W₂ j₁ _ hs]
      · have hΦs : 0 < Φ s := h0 ▸ hmono hs
        change _ = bicollar W₁ W₂ j₁ j₂ (κ s, y')
        rw [hκ₂ s hs, bicollar_of_pos W₁ W₂ j₁ _ hs, bicollar_of_pos W₁ W₂ j₁ _ hΦs,
          comp_apply, hTdef, Manifold.collarTwistOfDiffeomorph_apply, hT s y' hs.le]
    have hg0 : g (0, y) = (0, y) := Prod.ext (hκ₁ 0 le_rfl) rfl
    have hgc : ContinuousAt g (0, y) :=
      ((hκc.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hloc := h.isLocalDiffeomorphAt_bicollar y
    have hloc' := h'.isLocalDiffeomorphAt_bicollar y
    have hL := hloc.localInverse_isLocalDiffeomorphAt
    have hLB := hloc.localInverse_eventuallyEq_left
    have hev : g =ᶠ[𝓝 (0, y)] hloc.localInverse ∘ bicollar W₁ W₂ j₁ (j₂ ∘ T) := by
      have h1 : ∀ᶠ p in 𝓝 (0, y), (hloc.localInverse ∘ bicollar W₁ W₂ j₁ j₂) (g p) = id (g p) :=
        hgc.eventually (by rw [hg0]; exact hLB)
      filter_upwards [h1] with p hp
      rw [comp_apply, hB p]
      exact hp.symm
    have hBB : bicollar W₁ W₂ j₁ (j₂ ∘ T) (0, y) = bicollar W₁ W₂ j₁ j₂ (0, y) := by
      rw [hB, hg0]
    have hgd : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ g (0, y) :=
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hloc'.comp _ _ (by rw [hBB]; exact hL)) hev.symm
    have hgm := hgd.mdifferentiableAt (by simp)
    have hκm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) κ 0 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m))
          (fun s : ℝ => ((s, y) : ℝ × N.carrier)) 0 :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m))
          (g ∘ fun s : ℝ => ((s, y) : ℝ × N.carrier)) 0 := hgm.comp (0 : ℝ) h1
      have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ)
          (Prod.fst : ℝ × N.carrier → ℝ) ((g ∘ fun s : ℝ => ((s, y) : ℝ × N.carrier)) 0) :=
        mdifferentiableAt_fst
      exact h2.comp (0 : ℝ) h3
    -- but `κ` has slope `1` on the left of `0` and slope `2` on the right
    have hκ₃ : ∀ s, 0 ≤ s → s ≤ 1 → κ s = 2 * s := fun s hs hs1 => by
      rcases hs.eq_or_lt with rfl | hs'
      · rw [hκ₁ 0 le_rfl, mul_zero]
      · rw [hκ₂ s hs', hΦ2 s hs1]
    have hd := (mdifferentiableAt_iff_differentiableAt.1 hκm).hasDerivAt
    have e1 : deriv κ 0 = 1 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt
        ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).congr (fun s hs => hκ₁ s hs) (hκ₁ 0 le_rfl))
    have e2 : deriv κ 0 = 2 := by
      have h3 : HasDerivWithinAt (fun s : ℝ => 2 * s) 2 (Icc 0 1) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_mul (2 : ℝ))
      exact (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
        hd.hasDerivWithinAt (h3.congr (fun s hs => hκ₃ s hs.1 hs.2) (hκ₃ 0 le_rfl zero_le_one))
    linarith

/-! ### What a gluing determines -/

/-- The space of a gluing is the quotient of the disjoint union of the two pieces in which
each point of the outgoing boundary of the first is identified with the corresponding point of
the incoming boundary of the second. -/
theorem nonempty_homeomorph_gluedSpace {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∃ e : GluedSpace (fun y : N.carrier => W₁.outCollar (Manifold.halfLineMk 0, y))
        (fun y : N.carrier => W₂.inCollar (Manifold.halfLineMk 0, y)) ≃ₜ X.carrier,
      (∀ w, e (GluedSpace.inl _ _ w) = j₁ w) ∧ ∀ w, e (GluedSpace.inr _ _ w) = j₂ w :=
  ⟨GluedSpace.homeomorphOfCover (fun y => h.seam y) h.continuous_left h.continuous_right
    h.injective_left h.injective_right (fun w₁ w₂ hw => (h.eq_iff w₁ w₂).1 hw) h.range_union,
    fun _ => rfl, fun _ => rfl⟩

/-- The two pieces of a gluing meet exactly along the common boundary. -/
theorem range_inter_range {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    range j₁ ∩ range j₂ =
      range fun y : N.carrier => j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := by
  ext x
  constructor
  · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, hw⟩⟩
    obtain ⟨y, rfl, -⟩ := (h.eq_iff w₁ w₂).1 hw.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, (h.seam y).symm⟩⟩

/-- When the common boundary is empty the two pieces of a gluing are disjoint. -/
theorem disjoint_range_of_isEmpty {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (hN : IsEmpty N.carrier) :
    Disjoint (range j₁) (range j₂) := by
  rw [Set.disjoint_iff_inter_eq_empty, range_inter_range h]
  exact Set.range_eq_empty _

/-- When the common boundary is empty a gluing is the disjoint union of the two pieces: each
piece is open and closed in it, and the second is the complement of the first. -/
theorem isClopen_range_of_isEmpty {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (hN : IsEmpty N.carrier) :
    IsClopen (range j₁) ∧ IsClopen (range j₂) ∧ range j₂ = (range j₁)ᶜ :=
  ⟨h.isClopen_range_left, h.isClopen_range_right, h.range_right_eq_compl⟩

/-- A gluing of two bordisms with points along the empty manifold is not connected. -/
theorem not_connectedSpace_of_isEmpty {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (hN : IsEmpty N.carrier)
    (h₁ : Nonempty W₁.carrier) (h₂ : Nonempty W₂.carrier) : ¬ ConnectedSpace X.carrier :=
  h.not_connectedSpace

/-- Two spheres glued along the empty manifold do not give a sphere, whatever the maps: a gluing
of them is not connected, and the sphere of dimension `m + 1` is. -/
theorem not_isGluing_sphere_sphere_sphere (m : ℕ)
    (j₁ j₂ : (sphere m).carrier → (sphere m).carrier) :
    ¬ IsGluing (sphere m) (sphere m) (sphere m) j₁ j₂ :=
  not_isGluing_sphere m j₁ j₂

/-- A gluing of two empty bordisms is empty. -/
theorem isEmpty_carrier_of_isEmpty {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : IsEmpty W₁.carrier)
    (h₂ : IsEmpty W₂.carrier) : IsEmpty X.carrier := by
  refine ⟨fun x => ?_⟩
  rcases h.exists_eq x with ⟨w, -⟩ | ⟨w, -⟩
  · exact h₁.false w
  · exact h₂.false w

/-- The common boundary lies in the interior of a gluing. -/
theorem isInteriorPoint_seam {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (y : N.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) :=
  isInteriorPoint_seam_of_bicollar (j₁ := j₁) (j₂ := j₂) (h.isLocalDiffeomorphAt_bicollar y)

/-- The bicollar of a gluing is injective. -/
theorem injective_bicollar {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Injective (bicollar W₁ W₂ j₁ j₂) := by
  have key : ∀ {s s' : ℝ} {y y' : N.carrier}, s ≤ 0 → 0 < s' →
      j₁ (W₁.outCollar (Manifold.halfLineMk (-s), y)) ≠
        j₂ (W₂.inCollar (Manifold.halfLineMk s', y')) := by
    intro s s' y y' _ hs' heq
    obtain ⟨y₀, -, h₂⟩ := (h.eq_iff _ _).1 heq
    have h3 := congrArg (fun p => Manifold.halfLineCoord p.1) (W₂.injective_inCollar h₂)
    simp only [Manifold.halfLineCoord_mk] at h3
    rw [max_eq_left hs'.le, max_self] at h3
    exact hs'.ne' h3
  rintro ⟨s, y⟩ ⟨s', y'⟩ heq
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt s' 0 with hs' | hs'
  · rw [bicollar_of_nonpos W₁ W₂ j₁ j₂ hs, bicollar_of_nonpos W₁ W₂ j₁ j₂ hs'] at heq
    have h1 := W₁.injective_outCollar (h.injective_left heq)
    have h2 := congrArg (fun p => Manifold.halfLineCoord p.1) h1
    simp only [Manifold.halfLineCoord_mk] at h2
    rw [max_eq_left (neg_nonneg.2 hs), max_eq_left (neg_nonneg.2 hs')] at h2
    rw [neg_inj.1 h2, (Prod.mk.inj h1).2]
  · rw [bicollar_of_nonpos W₁ W₂ j₁ j₂ hs, bicollar_of_pos W₁ W₂ j₁ j₂ hs'] at heq
    exact (key hs hs' heq).elim
  · rw [bicollar_of_pos W₁ W₂ j₁ j₂ hs, bicollar_of_nonpos W₁ W₂ j₁ j₂ hs'] at heq
    exact (key hs' hs heq.symm).elim
  · rw [bicollar_of_pos W₁ W₂ j₁ j₂ hs, bicollar_of_pos W₁ W₂ j₁ j₂ hs'] at heq
    have h1 := W₂.injective_inCollar (h.injective_right heq)
    have h2 := congrArg (fun p => Manifold.halfLineCoord p.1) h1
    simp only [Manifold.halfLineCoord_mk] at h2
    rw [max_eq_left hs.le, max_eq_left hs'.le] at h2
    rw [h2, (Prod.mk.inj h1).2]

/-- The bicollar of a gluing is a local diffeomorphism of `ℝ × N` into the gluing: with
`injective_bicollar`, the common boundary has a neighbourhood in the gluing which is a product
of the line and the common boundary. -/
theorem isLocalDiffeomorph_bicollar {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨s, y⟩
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (fun p : ℝ × N.carrier => (Manifold.halfLineMk (0 - p.1), p.2)) (s, y) :=
      Manifold.isLocalDiffeomorphAt_prod_halfLineMk_sub (p := (s, y)) hs
    have h2 := W₁.isLocalDiffeomorph_outCollar (Manifold.halfLineMk (0 - s), y)
    have h3 : W₁.outCollar (Manifold.halfLineMk (0 - s), y) ∉
        W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨q, hq, hq'⟩
      have h4 := congrArg (fun p => Manifold.halfLineCoord p.1) (W₁.injective_outCollar hq')
      simp only [Manifold.halfLineCoord_mk] at h4
      rw [max_eq_left (by linarith)] at h4
      have h5 : Manifold.halfLineCoord q.1 = 0 := hq
      linarith
    have h6 := (h1.comp _ _ h2).comp _ _ (h.isLocalDiffeomorphAt_left _ h3)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h6 ?_
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show (s, y).1 ∈ Iio 0 from hs)]
      with p hp
    have hp' : p.1 ≤ 0 := le_of_lt hp
    simp only [comp_apply, zero_sub]
    exact (bicollar_of_nonpos W₁ W₂ j₁ j₂ hp' p.2).symm
  · exact h.isLocalDiffeomorphAt_bicollar y
  · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (fun p : ℝ × N.carrier => (Manifold.halfLineMk (0 + p.1), p.2)) (s, y) :=
      Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (p := (s, y)) (by simpa using hs)
    have h2 := W₂.isLocalDiffeomorph_inCollar (Manifold.halfLineMk (0 + s), y)
    have h3 : W₂.inCollar (Manifold.halfLineMk (0 + s), y) ∉
        W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨q, hq, hq'⟩
      have h4 := congrArg (fun p => Manifold.halfLineCoord p.1) (W₂.injective_inCollar hq')
      simp only [Manifold.halfLineCoord_mk] at h4
      rw [max_eq_left (by linarith)] at h4
      have h5 : Manifold.halfLineCoord q.1 = 0 := hq
      linarith
    have h6 := (h1.comp _ _ h2).comp _ _ (h.isLocalDiffeomorphAt_right _ h3)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h6 ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show (s, y).1 ∈ Ioi 0 from hs)]
      with p hp
    simp only [comp_apply, zero_add]
    exact (bicollar_of_pos W₁ W₂ j₁ j₂ hp p.2).symm

/-- The boundary of a gluing consists of the free ends of the two pieces: the incoming boundary
of the first and the outgoing boundary of the second. -/
theorem boundary_eq {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    (𝓡∂ (m + 1)).boundary X.carrier =
      j₁ '' (W₁.inCollar '' {p | p.1.1 0 = 0}) ∪ j₂ '' (W₂.outCollar '' {p | p.1.1 0 = 0}) := by
  rw [X.boundary_eq]
  congr 1
  · ext x
    rw [mem_image_collar_zero_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, (mem_image_collar_zero_iff _ _).2 ⟨a, rfl⟩, h.inCollar_zero a⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hw
      exact ⟨a, h.inCollar_zero a⟩
  · ext x
    rw [mem_image_collar_zero_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, (mem_image_collar_zero_iff _ _).2 ⟨a, rfl⟩, h.outCollar_zero a⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hw
      exact ⟨a, h.outCollar_zero a⟩

/-- The incoming boundary of a gluing is the incoming boundary of the first piece. -/
theorem inCollar_zero {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (x : M.carrier) :
    j₁ (W₁.inCollar (Manifold.halfLineMk 0, x)) = X.inCollar (Manifold.halfLineMk 0, x) :=
  h.inCollar_zero x

/-- The outgoing boundary of a gluing is the outgoing boundary of the second piece. -/
theorem outCollar_zero {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (z : P.carrier) :
    j₂ (W₂.outCollar (Manifold.halfLineMk 0, z)) = X.outCollar (Manifold.halfLineMk 0, z) :=
  h.outCollar_zero z

/-- **The collars of a gluing** are the collars of the pieces on a neighbourhood of each boundary
point: the depth up to which they agree does not tend to zero along the boundary. -/
theorem eventually_collar_eq {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    (∀ x, ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, x), j₁ (W₁.inCollar p) = X.inCollar p) ∧
      ∀ z, ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, z), j₂ (W₂.outCollar p) = X.outCollar p := by
  have hlt {A : Type} [TopologicalSpace A] (x : A) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, x), Manifold.halfLineCoord p.1 < ε :=
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt_const
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
  obtain ⟨ε₁, h₁, hin⟩ := h.exists_inCollar
  obtain ⟨ε₂, h₂, hout⟩ := h.exists_outCollar
  exact ⟨fun x => (hlt x h₁).mono hin, fun z => (hlt z h₂).mono hout⟩

/-- Two gluings of the same pair of bordisms are equivalent bordisms. -/
theorem equiv_of_isGluing {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {j₁' : W₁.carrier → X'.carrier}
    {j₂' : W₂.carrier → X'.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂ X' j₁' j₂') : X.Equiv X' :=
  h.equiv h'

/-- Gluings of equivalent pairs of bordisms are equivalent: up to equivalence, the gluing
depends only on the classes of the two pieces. -/
theorem equiv_of_isGluing_of_equiv {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P} {X X' : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁')
    (e₂ : W₂.Equiv W₂') : X.Equiv X' :=
  h.equiv_of_equiv h' e₁ e₂

/-- Two gluings of the same pair of bordisms are identified by an orientation-preserving
diffeomorphism which carries each piece of the first to the same piece of the second: the smooth
structure and the orientation of a gluing are determined by the two pieces. -/
theorem exists_diffeomorph_comparison {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {j₁' : W₁.carrier → X'.carrier}
    {j₂' : W₂.carrier → X'.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂ X' j₁' j₂') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      (∀ w, ψ (j₁ w) = j₁' w) ∧ (∀ w, ψ (j₂ w) = j₂' w) ∧
        X.orientation.Preserves X'.orientation ψ := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  exact ⟨(h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂).diffeomorphOfBijective
    (h.bijective_comparison h' hψ₁ hψ₂), hψ₁, hψ₂, h.preserves_comparison h' hψ₁ hψ₂⟩

/-- Gluing the empty bordism onto a bordism changes nothing: the inclusion of the first piece
is then an orientation-preserving diffeomorphism onto the gluing. -/
theorem exists_diffeomorph_of_isEmpty_right {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (h₂ : IsEmpty W₂.carrier) :
    ∃ ψ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier,
      (∀ w, ψ w = j₁ w) ∧ W₁.orientation.Preserves X.orientation ψ := by
  have hseam : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨p, -, -⟩
    exact h₂.false (W₂.inCollar (Manifold.halfLineMk 0, p.2))
  have hbij : Bijective j₁ := by
    refine ⟨h.injective_left, fun x => ?_⟩
    rcases h.exists_eq x with hx | ⟨w, -⟩
    · exact hx
    · exact (h₂.false w).elim
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ := fun w =>
    h.isLocalDiffeomorphAt_left w (hseam w)
  exact ⟨hloc.diffeomorphOfBijective hbij, fun _ => rfl, fun w => h.preservesAt_left w (hseam w)⟩

/-- The orientation of a gluing is determined by the two pieces: it is the only orientation of
the underlying manifold for which both inclusions preserve orientation off the common
boundary. -/
theorem orientation_eq_of_preservesAt {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X.carrier}
    (ho₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} → W₁.orientation.PreservesAt o j₁ w)
    (ho₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} → W₂.orientation.PreservesAt o j₂ w) :
    o = X.orientation :=
  h.orientation_eq ho₁ ho₂

/-! ### Operations -/

/-- Gluing is associative: a gluing of a gluing of `W₁` and `W₂` with `W₃` is also a gluing of
`W₁` with any gluing of `W₂` and `W₃`. -/
theorem exists_isGluing_assoc {m : ℕ} {M N P Q : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {W₃ : BordismB P Q} {X₁₂ : BordismB M P} {X₂₃ : BordismB N Q}
    {Z : BordismB M Q} {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
    {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
    {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
    (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) :
    ∃ k₂₃ : X₂₃.carrier → Z.carrier, IsGluing W₁ X₂₃ Z (k₁₂ ∘ i₁) k₂₃ ∧
      (∀ w, k₂₃ (l₂ w) = k₁₂ (i₂ w)) ∧ ∀ w, k₂₃ (l₃ w) = k₃ w :=
  ⟨_, IsGluing.assoc h₁₂ h₂₃ h, IsGluing.assocMap_left h₁₂ h₂₃ h, IsGluing.assocMap_right h₁₂ h₂₃ h⟩

/-- Gluing commutes with disjoint unions: the disjoint union of two gluings is a gluing of the
disjoint unions of the pieces. -/
theorem isGluing_sum {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {W₁' : BordismB M' N'} {W₂' : BordismB N' P'}
    {X' : BordismB M' P'} {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' j₁' j₂') :
    IsGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') :=
  h.sum h'

/-- Reversing the orientation of a gluing gives a gluing of the reversed pieces in the opposite
order, by the same two maps. -/
theorem isGluing_reverse {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.reverse W₁.reverse X.reverse j₂ j₁ :=
  h.reverse

end BordismB.GluingSanity
