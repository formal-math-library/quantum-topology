/-
Pieces joined along the segments of a decomposition.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece
import Canon.Lemmas.DefectTQFT.FRS.Net.Cuts

/-!
# Layouts

A layout places a piece at finitely many points of a set with plane faces, all branch points and
all marks among them, and orients the segments between them from the slots going out to those
coming in.  Its network is assembled as the prescription asks, and its shadow beyond the collar
has the faces of the set.

## Main definitions

* `DefectTQFT.FRS.Layout c`: layouts.
* `DefectTQFT.FRS.PlacedPiece c`, `DefectTQFT.FRS.Layout.placed`: pieces with their places.
* `DefectTQFT.FRS.Layout.gluing`, `Layout.network`: the network of a layout, before the ribbons
  at insertions are turned.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- The velocity of a moved segment at an end is that of the slot there. -/
theorem exists_velocity_slot {c : BoundaryCollar X.carrier} {G P : Set X.carrier} {ι : Type}
    {n : ι → ℕ} {W : ι → Net.Disc X.carrier} {θ : ∀ i, Fin (n i) → ℝ → ℝ}
    {U : ι → Set X.carrier} {B : ι → Set X.Bulk} {q : ι → X.carrier}
    (F : ∀ i, Piece c G (U i) (B i) (q i) (W i) (θ i)) (hstar : ∀ i, Net.IsStar G (W i) (θ i))
    {S : Type} {γ : S → ℝ → X.carrier} {ray : S × Bool → Σ i, Fin (n i)}
    (hcuts : Net.IsCuts G P W θ (fun i => (F i).a) γ ray) (σ : S) (e : Bool) :
    ∃ t > (0 : ℝ), -outward e • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ σ) (Icc 0 1)
      (level e) 1 : EuclideanSpace ℝ (Fin 2)) = t • (F (ray (σ, e)).1).vec (ray (σ, e)).2 := by
  set i := (ray (σ, e)).1
  set j := (ray (σ, e)).2
  obtain ⟨t, ht, hvec⟩ := (F i).vec_eq j
  obtain ⟨t', ht', hv⟩ := hcuts.velocity σ e
  refine ⟨t' * t, mul_pos ht' ht, ?_⟩
  have hpush : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) c.push
      ((W i).rayCurve (θ i) j ((F i).a j)) :=
    c.contMDiff_push.mdifferentiableAt (by simp)
  have hlev : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have haI : (F i).a j ∈ Icc 0 (W i).radius := Ioo_subset_Icc_self ((F i).a_mem j)
  have hray : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ((W i).rayCurve (θ i) j)
      (Icc 0 (W i).radius) ((F i).a j) :=
    (((W i).contMDiffOn_coord_symm_comp (Net.contDiffOn_polar ((hstar i).smooth j) _)
      ((hstar i).mapsTo_polar j)) _ haI).mdifferentiableWithinAt (by simp)
  have hu : ∀ {a b x : ℝ}, a < b → x ∈ Icc a b →
      UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) x := fun hab hx =>
    (uniqueDiffOn_Icc hab _ hx).uniqueMDiffWithinAt
  have h1 := (hcuts.smooth σ _ hlev).mdifferentiableWithinAt (by simp)
  have hpoint : γ σ (level e) = (W i).rayCurve (θ i) j ((F i).a j) := hcuts.point σ e
  rw [← hpoint] at hpush
  rw [(hpush.hasMFDerivAt.comp_hasMFDerivWithinAt _ h1.hasMFDerivWithinAt).mfderivWithin
    (hu zero_lt_one hlev)]
  show -outward e •
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.push _ (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) _ _ _ (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [hpoint] at hpush ⊢
  rw [(hpush.hasMFDerivAt.comp_hasMFDerivWithinAt _ hray.hasMFDerivWithinAt).mfderivWithin
    (hu (W i).radius_pos haI)] at hvec
  rw [mul_smul, ← hvec]
  exact (map_smul _ _ _).symm.trans ((congrArg _ hv).trans (map_smul _ _ _))

/-- Pieces at points of a set, joined by its cut segments. -/
structure Layout (c : BoundaryCollar X.carrier) where
  /-- The set. -/
  carrier : Set X.carrier
  boundary_subset : (𝓡∂ 2).boundary X.carrier ⊆ carrier
  faces : ∀ x ∉ carrier, Nonempty (connectedComponentIn carrierᶜ x ≃ₜ ℝ × ℝ)
  /-- The places of the pieces. -/
  Site : Type
  [fintypeSite : Fintype Site]
  /-- Their numbers of rays. -/
  size : Site → ℕ
  /-- Their points. -/
  point : Site → X.carrier
  /-- Their discs. -/
  disc : Site → Net.Disc X.carrier
  /-- The rays. -/
  angle : ∀ i, Fin (size i) → ℝ → ℝ
  /-- The regions of the pieces. -/
  region : Site → Set X.carrier
  /-- The bulk insertions of the pieces. -/
  marks : Site → Set X.Bulk
  centre : ∀ i, (disc i).centrePt = point i
  injective_point : Function.Injective point
  star : ∀ i, Net.IsStar carrier (disc i) (angle i)
  region_apart : ∀ i i', i ≠ i' → Disjoint (region i) (region i')
  bulk : ∀ b, ∃! i, b ∈ marks i
  bdry : ∀ b, ∃ i, point i = X.bdryPt b
  /-- The pieces. -/
  piece : ∀ i, Piece c carrier (region i) (marks i) (point i) (disc i) (angle i)
  /-- The segments. -/
  Seg : Type
  [fintypeSeg : Fintype Seg]
  /-- Their curves. -/
  curve : Seg → ℝ → X.carrier
  /-- The rays of their ends. -/
  ray : Seg × Bool → Σ i, Fin (size i)
  cuts : Net.IsCuts carrier (range point) disc angle (fun i => (piece i).a) curve ray
  directed : ∀ σ e, (piece (ray (σ, e)).1).out (ray (σ, e)).2 = !e
  sides : ∀ σ, (∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt) ∨
    ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∉ (𝓡∂ 2).boundary X.carrier
  colour : ∀ σ, (piece (ray (σ, false)).1).col (ray (σ, false)).2 =
    (piece (ray (σ, true)).1).col (ray (σ, true)).2

/-- A piece along a collar with the set, point, region, insertions, disc and rays it is built on. -/
abbrev PlacedPiece (c : BoundaryCollar X.carrier) :=
  Σ (G : Set X.carrier) (q : X.carrier) (U : Set X.carrier) (B : Set X.Bulk) (n : ℕ)
    (W : Net.Disc X.carrier) (θ : Fin n → ℝ → ℝ), Piece c G U B q W θ

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c)

instance instFintypeSite : Fintype L.Site := L.fintypeSite

instance instFintypeSeg : Fintype L.Seg := L.fintypeSeg

/-- The piece of a site with its place. -/
def placed (i : L.Site) : PlacedPiece c :=
  ⟨L.carrier, L.point i, L.region i, L.marks i, L.size i, L.disc i, L.angle i, L.piece i⟩

/-- The end on a ray. -/
def rayEnd (i : L.Site) (j : Fin (L.size i)) : L.Seg × Bool :=
  (Equiv.ofBijective L.ray L.cuts.bijective).symm ⟨i, j⟩

omit [RightRigidCategory C] in
theorem ray_rayEnd (i : L.Site) (j : Fin (L.size i)) : L.ray (L.rayEnd i j) = ⟨i, j⟩ :=
  Equiv.ofBijective_apply_symm_apply _ _ _

omit [RightRigidCategory C] in
theorem rayEnd_ray (z : L.Seg × Bool) : L.rayEnd (L.ray z).1 (L.ray z).2 = z :=
  Equiv.ofBijective_symm_apply_apply _ _ z

omit [RightRigidCategory C] in
theorem out_eq (i : L.Site) (j : Fin (L.size i)) : (L.piece i).out j = !(L.rayEnd i j).2 := by
  have h := L.directed (L.rayEnd i j).1 (L.rayEnd i j).2
  rwa [Prod.mk.eta, L.ray_rayEnd] at h

theorem level_mem (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]

omit [RightRigidCategory C] in
theorem curve_rayEnd (i : L.Site) (j : Fin (L.size i)) :
    L.curve (L.rayEnd i j).1 (level (L.rayEnd i j).2) =
      (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) := by
  have h := L.cuts.point (L.rayEnd i j).1 (L.rayEnd i j).2
  rwa [Prod.mk.eta, L.ray_rayEnd] at h

omit [RightRigidCategory C] in
theorem curve_mem (σ : L.Seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    L.curve σ s ∈ L.carrier \ range L.point :=
  connectedComponentIn_subset _ _ (L.cuts.subset σ s hs)

omit [RightRigidCategory C] in
theorem rayCurve_mem_boundary_iff (i : L.Site) (j : Fin (L.size i)) :
    (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) ∈ (𝓡∂ 2).boundary X.carrier ↔
      ∀ s ∈ Icc (0 : ℝ) 1, L.curve (L.rayEnd i j).1 s ∈ (𝓡∂ 2).boundary X.carrier := by
  rw [← L.curve_rayEnd]
  refine ⟨fun h s hs => ?_, fun h => h _ (level_mem _)⟩
  exact (((L.sides _).resolve_right fun h' => h' _ (level_mem _) h) s hs).1

omit [RightRigidCategory C] in
theorem apart {i i' : L.Site} (h : i ≠ i') :
    Disjoint (L.piece i).part.image (L.piece i').part.image := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have hr := disjoint_left.1 (L.region_apart i i' h)
  have hdepth : ∀ y, ¬ c.depth (c.push y) < 1 := fun y =>
    not_lt.2 (c.range_push.le (mem_range_self y))
  rcases (L.piece i).image_subset hx with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩ <;>
    rcases (L.piece i').image_subset hx' with ⟨y', hy', e⟩ | ⟨h1', h2'⟩
  · exact hr hy (c.injective_push e ▸ hy')
  · exact hdepth y h1'
  · exact hdepth y' (e ▸ h1)
  · exact hr h2 h2'

omit [RightRigidCategory C] in
theorem seg_part (i : L.Site) (σ : L.Seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : c.push (L.curve σ s) ∈ (L.piece i).part.image) :
    ∃ j, (L.rayEnd i j).1 = σ ∧ s = level (!(L.piece i).out j) := by
  obtain ⟨hmem, hP⟩ := L.curve_mem σ hs
  rcases (L.piece i).meet _ hmem h with he | ⟨j, ρ, hρ, he⟩
  · exact absurd ⟨i, he.symm⟩ hP
  have hρR : ρ ∈ Ioc 0 (L.disc i).radius :=
    ⟨hρ.1, hρ.2.trans ((L.piece i).a_mem j).2.le⟩
  obtain ⟨e, j', hslot, ρ', hρ', he', hall⟩ := L.cuts.tail i σ s hs
    (he ▸ ((L.star i).rayCurve_mem (Ioc_subset_Icc_self hρR)).2)
  obtain ⟨rfl, rfl⟩ := (L.star i).rayCurve_injective hρR
    ⟨((L.piece i).a_mem j').1.le.trans hρ'.1, hρ'.2⟩ (he.symm.trans he')
  obtain rfl : ρ = (L.piece i).a j := le_antisymm hρ.2 hρ'.1
  have hend : L.rayEnd i j = (σ, e) := by
    have := L.rayEnd_ray (σ, e)
    rwa [hslot] at this
  refine ⟨j, by rw [hend], ?_⟩
  obtain ⟨-, hs'⟩ := L.cuts.injective σ σ s hs (level e) (level_mem e) (by
    have h2 := L.curve_rayEnd i j
    rw [hend] at h2
    rw [h2]
    exact he)
  rw [hs', L.out_eq, hend, Bool.not_not]

/-- The parts with the moved segments between them. -/
abbrev gluing : Gluing X where
  Place := L.Site
  size := L.size
  pt i := (L.piece i).pt
  vec i := (L.piece i).vec
  out i := (L.piece i).out
  col i := (L.piece i).col
  part i := (L.piece i).part
  Seg := L.Seg
  seg σ := c.push ∘ L.curve σ
  segColour σ := (L.piece (L.ray (σ, false)).1).col (L.ray (σ, false)).2
  slot i j := (L.rayEnd i j).1
  slot_unique i i' j j' h ho := by
    have e : L.rayEnd i j = L.rayEnd i' j' := Prod.ext h (by
      rw [L.out_eq, L.out_eq] at ho
      simpa using ho)
    have := congrArg L.ray e
    rwa [L.ray_rayEnd, L.ray_rayEnd] at this
  slot_point i j := by
    rw [Function.comp_apply, L.out_eq, Bool.not_not, L.curve_rayEnd, (L.piece i).pt_eq]
  slot_velocity i j := by
    obtain ⟨t, ht, hv⟩ := exists_velocity_slot L.piece L.star L.cuts (L.rayEnd i j).1
      (L.rayEnd i j).2
    have key : ∀ z : Σ i, Fin (L.size i), z = ⟨i, j⟩ →
        (L.piece z.1).vec z.2 = (L.piece i).vec j := by
      rintro z rfl
      rfl
    rw [key _ (by rw [Prod.mk.eta, L.ray_rayEnd])] at hv
    exact ⟨t, ht, by rw [L.out_eq, Bool.not_not]; exact hv⟩
  slot_colour i j := by
    have h : ∀ e, (L.piece (L.ray ((L.rayEnd i j).1, e)).1).col
        (L.ray ((L.rayEnd i j).1, e)).2 = (L.piece (L.ray ((L.rayEnd i j).1, false)).1).col
        (L.ray ((L.rayEnd i j).1, false)).2 := fun e => by
      cases e
      exacts [rfl, (L.colour _).symm]
    rw [← h (L.rayEnd i j).2, Prod.mk.eta, L.ray_rayEnd]
  seg_smooth σ := c.contMDiff_push.comp_contMDiffOn (L.cuts.smooth σ)
  seg_regular σ s hs := by
    have hpush : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) c.push (L.curve σ s) :=
      c.contMDiff_push.mdifferentiableAt (by simp)
    rw [(hpush.hasMFDerivAt.comp_hasMFDerivWithinAt s
      ((L.cuts.smooth σ s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
    exact fun h => L.cuts.regular σ s hs (c.injective_mfderiv_push _ (h.trans (map_zero _).symm))
  seg_injective σ σ' s hs s' hs' h := L.cuts.injective σ σ' s hs s' hs' (c.injective_push h)
  apart i i' h := L.apart h
  seg_part i σ s hs h := L.seg_part i σ hs h

/-- The glued network. -/
abbrev network : Network X := L.gluing.network

end Layout

end DefectTQFT.FRS

end
