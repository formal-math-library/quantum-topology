/-
Pieces carried by identifications of parts of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArrowReassoc
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartCollar
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Pieces of parts

An identification of parts of two world sheets carries the kinds of coupons, the parts of networks
in it and the pieces at points of a set to those of the other sheet, with the same slots, colours
and legs; the squares which fill a set go to squares which fill its image.  The pieces of one
collar become pieces of a collar which follows it over the parts.

## Main definitions

* `DefectTQFT.FRS.CouponKind.carry`, `DefectTQFT.FRS.LocalPart.carry`,
  `DefectTQFT.FRS.Piece.carry`.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB Module
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- A square which fills a set goes to one which fills its image. -/
theorem Net.Fills.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G K : Set X}
    {G' : Set Y} (h : Net.Fills G K) (φ : OpenPartialHomeomorph X Y) (hK : K ⊆ φ.source)
    (hG : ∀ x ∈ K, φ x ∈ G' ↔ x ∈ G) : Net.Fills G' (φ '' K) := by
  obtain ⟨g, hg, hinj, hopen, rfl, hor⟩ := h
  have hIoo : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ unitSquare :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hs : Metric.sphere Net.squareCentre (1 / 2) ⊆ unitSquare :=
    Net.closedBall_squareCentre ▸ Metric.sphere_subset_closedBall
  refine ⟨φ ∘ g, φ.continuousOn.comp hg fun p hp => hK (mem_image_of_mem g hp),
    fun p hp p' hp' e => hinj hp hp'
      (φ.injOn (hK (mem_image_of_mem g hp)) (hK (mem_image_of_mem g hp')) e), ?_,
    image_comp φ g unitSquare, ?_⟩
  · rw [image_comp]
    exact φ.isOpen_image_of_subset_source hopen ((image_mono hIoo).trans hK)
  have hcap : G' ∩ (φ ∘ g) '' Metric.sphere Net.squareCentre (1 / 2) =
      φ '' (G ∩ g '' Metric.sphere Net.squareCentre (1 / 2)) := by
    rw [image_comp]
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨(hG x (image_mono hs hx)).1 hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxG, hx⟩, rfl⟩
      exact ⟨(hG x (image_mono hs hx)).2 hxG, mem_image_of_mem φ hx⟩
  rcases hor with ⟨hfin, hne⟩ | ⟨hside, hfin⟩
  · exact .inl ⟨hcap ▸ hfin.image φ, hcap ▸ hne.image φ⟩
  · refine .inr ⟨fun y hy => (hG _ (mem_image_of_mem g ⟨⟨le_rfl, zero_le_one⟩, hy⟩)).2 (hside y hy),
      hfin.subset fun t ht => ⟨ht.1, (hG _ (mem_image_of_mem g ?_)).1 ht.2⟩⟩
    exact hs (Net.threeSides_mem (Ioo_subset_Icc_self ht.1))

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C}

section Deriv

variable [MonObj A] {X Y : WorldSheet k A} (P : SheetPatch X Y)

namespace SheetPatch

/-- The differential of a part. -/
def deriv (x : X.carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡∂ 2) (𝓡∂ 2) P.toPart x

/-- A part is differentiable. -/
theorem hasMFDerivAt {x : X.carrier} (hx : x ∈ P.toPart.source) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) P.toPart x (P.deriv x) :=
  ((P.isLocalDiffeomorphAt hx).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of a part is bijective. -/
theorem bijective_deriv {x : X.carrier} (hx : x ∈ P.toPart.source) :
    Function.Bijective (P.deriv x) := by
  obtain ⟨L, hL, -⟩ := P.preserves x hx
  rw [show ⇑(P.deriv x) = L from funext fun v => (hL v).symm]
  exact L.bijective

/-- Positive pairs go to positive pairs. -/
theorem isPositivePair {x : X.carrier} (hx : x ∈ P.toPart.source)
    {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair X.orientation x u v) :
    IsPositivePair Y.orientation (P.toPart x) (P.deriv x u) (P.deriv x v) := by
  obtain ⟨L, hL, hLo⟩ := P.preserves x hx
  obtain ⟨b, hb, hbo⟩ := h
  refine ⟨b.map L, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hb, hL]
    generalize Fin.cast _ i = l
    fin_cases l <;> rfl
  · rw [Basis.orientation_map, hbo]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hLo

/-- The velocity of the image of a curve. -/
theorem mfderivWithin_comp {f : ℝ → X.carrier} {S : Set ℝ} {s : ℝ}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f S s)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) S s) (hm : f s ∈ P.toPart.source) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.toPart ∘ f) S s 1 : EuclideanSpace ℝ (Fin 2)) =
      P.deriv (f s) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f S s 1) := by
  rw [((P.hasMFDerivAt hm).comp_hasMFDerivWithinAt _ hf.hasMFDerivWithinAt).mfderivWithin hs]
  rfl

/-- The derivative of the image of a square. -/
theorem squareDeriv_comp {g : ℝ × ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hm : g q ∈ P.toPart.source) (v : ℝ × ℝ) :
    squareDeriv (P.toPart ∘ g) q v = P.deriv (g q) (squareDeriv g q v) := by
  unfold squareDeriv
  rw [((P.hasMFDerivAt hm).comp_hasMFDerivWithinAt _
    ((hg q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt]
  rfl

/-- A velocity which leaves a square goes to one which leaves the image. -/
theorem leavesAt {g : ℝ × ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare) {top : Bool} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hm : g (x, level top) ∈ P.toPart.source)
    {v : EuclideanSpace ℝ (Fin 2)} (h : LeavesAt g top x v) :
    LeavesAt (P.toPart ∘ g) top x (P.deriv (g (x, level top)) v) := by
  have hq : (x, level top) ∈ unitSquare := ⟨hx, by cases top <;> simp [level]⟩
  obtain ⟨a, β, hβ, rfl⟩ := h
  refine ⟨a, β, hβ, ?_⟩
  rw [map_add, map_smul, map_smul, P.squareDeriv_comp hg hq hm, P.squareDeriv_comp hg hq hm]

/-- An end attached in the slice goes to an attached end. -/
theorem isAttachedAt {f : ℝ → X.carrier} (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1))
    {g : ℝ × ℝ → X.carrier} (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare) {e top : Bool}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hm : g (x, level top) ∈ P.toPart.source)
    (h : IsAttachedAt (fun s => (f s, (0 : ℝ))) (fun _ => (0, 1)) g e top x) :
    IsAttachedAt (fun s => (P.toPart (f s), (0 : ℝ))) (fun _ => (0, 1)) (P.toPart ∘ g) e top x := by
  have hq : (x, level top) ∈ unitSquare := ⟨hx, by cases top <;> simp [level]⟩
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  obtain ⟨hp, ⟨a, β, hβ, hv⟩, -⟩ := h
  have he : f (level e) = g (x, level top) := congrArg Prod.fst hp
  have hd := (hf _ hl).mdifferentiableWithinAt (by simp)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (level e) :=
    (uniqueDiffOn_Icc zero_lt_one _ hl).uniqueMDiffWithinAt
  rw [curveVelocity_slice hl hd] at hv
  have hv1 := congrArg Prod.fst hv
  refine ⟨by simp [he], ⟨a, β, hβ, ?_⟩, rfl⟩
  show -outward e • curveVelocity (fun s => ((P.toPart ∘ f) s, (0 : ℝ))) (level e) = _
  rw [curveVelocity_slice (f := P.toPart ∘ f) hl
    (((P.hasMFDerivAt (he ▸ hm)).comp_hasMFDerivWithinAt _
      hd.hasMFDerivWithinAt).mdifferentiableWithinAt)]
  refine Prod.ext ?_ (smul_zero _)
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => -outward e • w)
    (P.mfderivWithin_comp hd hu (he ▸ hm))).trans
    ((ContinuousLinearMap.map_smul _ _ _).symm.trans ((congrArg (P.deriv _) hv1).trans ?_))
  rw [he]
  refine (ContinuousLinearMap.map_add _ _ _).trans ?_
  rw [map_smul, map_smul, P.squareDeriv_comp hg hq hm, P.squareDeriv_comp hg hq hm]

end SheetPatch

end Deriv

variable [RightRigidCategory C] [FrobeniusObj A] {X Y : WorldSheet k A}

namespace CouponKind

/-- The point on the boundary named by a kind lies in `O`. -/
def IsIn (O : Set X.carrier) : CouponKind X → Prop
  | .boundaryVertex x => x.1 ∈ O
  | .boundaryField b => X.bdryPt b ∈ O
  | _ => True

open scoped Classical in
/-- The kind of a coupon on the other sheet; a kind that names a point of the boundary off the
part becomes that of a vertex. -/
def carry (P : SheetPatch X Y) : CouponKind X → CouponKind Y
  | .vertex => .vertex
  | .edge => .edge
  | .pair b => .pair (P.bulk b)
  | .bulkField b => .bulkField (P.bulk b)
  | .boundaryVertex x =>
      if h : x.1 ∈ P.toPart.source then .boundaryVertex ⟨P.toPart x.1,
        (P.boundary_iff _ h).2 x.2.1, fun ⟨b, hb⟩ => by
          have hbt : Y.bdryPt b ∈ P.toPart.target := hb ▸ P.toPart.map_source h
          obtain ⟨⟨a, ha⟩, e⟩ := P.bdry.surjective ⟨b, hbt⟩
          refine x.2.2 ⟨a, P.toPart.injOn ha h ((P.bdry_pt ⟨a, ha⟩).symm.trans ?_)⟩
          rw [e]
          exact hb⟩
      else .vertex
  | .boundaryField b =>
      if h : X.bdryPt b ∈ P.toPart.source then .boundaryField (P.bdry ⟨b, h⟩).1 else .vertex

variable (P : SheetPatch X Y) (κ : CouponKind X)

omit [RightRigidCategory C] in
theorem bottom_carry (hκ : κ.IsIn P.toPart.source) : (κ.carry P).bottom = κ.bottom := by
  cases κ with
  | bulkField b => simp only [carry, bottom, P.bulk_left, P.bulk_right]
  | boundaryVertex x =>
    rw [carry, dif_pos (show x.1 ∈ P.toPart.source from hκ)]
    simp only [bottom]
    rw [P.segment x _ hκ rfl]
  | boundaryField b =>
    rw [carry, dif_pos (show X.bdryPt b ∈ P.toPart.source from hκ)]
    simp only [bottom, P.bdry_source, P.bdry_colour]
  | _ => rfl

omit [RightRigidCategory C] in
theorem top_carry (hκ : κ.IsIn P.toPart.source) : (κ.carry P).top = κ.top := by
  cases κ with
  | boundaryVertex x =>
    rw [carry, dif_pos (show x.1 ∈ P.toPart.source from hκ)]
    simp only [top]
    rw [P.segment x _ hκ rfl]
  | boundaryField b =>
    rw [carry, dif_pos (show X.bdryPt b ∈ P.toPart.source from hκ)]
    simp only [top, P.bdry_target]
  | _ => rfl

omit [RightRigidCategory C] in
theorem morphism_carry (hκ : κ.IsIn P.toPart.source) : (κ.carry P).morphism = κ.morphism := by
  cases κ with
  | bulkField b => exact arrow_reassoc (P.bulk_left b) (P.bulk_right b) (P.bulk_field b)
  | boundaryVertex x =>
    rw [carry, dif_pos (show x.1 ∈ P.toPart.source from hκ)]
    simp only [morphism]
    rw [P.segment x _ hκ rfl]
  | boundaryField b =>
    rw [carry, dif_pos (show X.bdryPt b ∈ P.toPart.source from hκ)]
    exact P.bdry_field ⟨b, hκ⟩
  | _ => rfl

omit [RightRigidCategory C] in
theorem carry_eq_bulkField {b' : Y.Bulk} :
    κ.carry P = .bulkField b' ↔ ∃ b, κ = .bulkField b ∧ P.bulk b = b' := by
  cases κ <;> simp only [carry] <;> (try split_ifs) <;> simp

omit [RightRigidCategory C] in
theorem carry_eq_pair {b' : Y.Bulk} :
    κ.carry P = .pair b' ↔ ∃ b, κ = .pair b ∧ P.bulk b = b' := by
  cases κ <;> simp only [carry] <;> (try split_ifs) <;> simp

omit [RightRigidCategory C] in
theorem carry_eq_boundaryField {b' : Y.Bdry} :
    κ.carry P = .boundaryField b' ↔
      ∃ b h, κ = .boundaryField b ∧ (P.bdry ⟨b, h⟩).1 = b' := by
  cases κ <;> simp only [carry] <;> (try split_ifs) <;> aesop

omit [RightRigidCategory C] in
theorem isOnLine_carry (hκ : κ.IsIn P.toPart.source) : (κ.carry P).IsOnLine ↔ κ.IsOnLine := by
  cases κ <;> simp_all [carry, IsOnLine, IsIn]

omit [RightRigidCategory C] in
theorem runsToEdge_carry (hκ : κ.IsIn P.toPart.source) (i : ℕ) :
    (κ.carry P).RunsToEdge i ↔ κ.RunsToEdge i := by
  cases κ <;> rcases i with _ | _ | i <;> simp_all [carry, RunsToEdge, IsIn]

end CouponKind

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col) (P : SheetPatch X Y)
  (hL : L.image ⊆ P.toPart.source)

/-- The part on the other sheet. -/
def carry : LocalPart Y n (P.toPart ∘ pt) (fun j => P.deriv (pt j) (vec j)) out col where
  Coupon := L.Coupon
  Inner := L.Inner
  colour := L.colour
  kind c := (L.kind c).carry P
  plaque c := P.toPart ∘ L.plaque c
  core r := P.toPart ∘ L.core r
  legs := L.legs
  morph := L.morph
  morph_left := L.morph_left
  morph_right := L.morph_right
  plaque_smooth c := P.isSmoothPart.smooth.comp (L.plaque_smooth c) fun _ hq =>
    hL (L.plaque_mem_image c hq)
  plaque_interior c q hq := by
    have h := L.plaque_interior c q hq
    rw [← (𝓡∂ 2).compl_boundary] at h ⊢
    exact fun hb => h ((P.boundary_iff _ (hL (L.plaque_mem_image c hq))).1 hb)
  plaque_positive c q hq := by
    rw [P.squareDeriv_comp (L.plaque_smooth c) hq (hL (L.plaque_mem_image c hq)),
      P.squareDeriv_comp (L.plaque_smooth c) hq (hL (L.plaque_mem_image c hq))]
    exact P.isPositivePair (hL (L.plaque_mem_image c hq)) (L.plaque_positive c q hq)
  plaque_injective c c' q hq q' hq' h := L.plaque_injective c c' q hq q' hq'
    (P.toPart.injOn (hL (L.plaque_mem_image c hq)) (hL (L.plaque_mem_image c' hq')) h)
  core_smooth r := P.isSmoothPart.smooth.comp (L.core_smooth r) fun _ hs =>
    hL (L.core_mem_image r hs)
  core_regular r s hs h := by
    have hm := hL (L.core_mem_image r hs)
    have e := (P.mfderivWithin_comp ((L.core_smooth r s hs).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt hm).symm.trans h
    exact L.core_regular r s hs ((P.bijective_deriv hm).1 (e.trans (map_zero _).symm))
  core_injective r r' s hs s' hs' h := L.core_injective r r' s hs s' hs'
    (P.toPart.injOn (hL (L.core_mem_image r hs)) (hL (L.core_mem_image r' hs')) h)
  core_plaque r c s hs q hq h := L.core_plaque r c s hs q hq
    (P.toPart.injOn (hL (L.core_mem_image r hs)) (hL (L.plaque_mem_image c hq)) h)
  core_slot r j s hs h := L.core_slot r j s hs
    (P.toPart.injOn (hL (L.core_mem_image r hs)) (hL (L.pt_mem_image j)) h)
  legs_nodup := L.legs_nodup
  legs_unique := L.legs_unique
  legs_out := L.legs_out
  slot_leg := L.slot_leg
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := L.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {l x} hlx => ?_⟩
    have hx := Ioo_subset_Icc_self (h2 x (List.of_mem_zip hlx).2)
    have hm := hL (L.plaque_mem_image c (show (x, level top) ∈ unitSquare from
      ⟨hx, by cases top <;> simp [level]⟩))
    have h := h3.2 hlx
    cases l with
    | inl r => exact P.isAttachedAt (L.core_smooth r) (L.plaque_smooth c) hx hm h
    | inr j =>
      refine ⟨congrArg P.toPart h.1, ?_⟩
      show LeavesAt _ _ _ (P.deriv (pt j) (vec j))
      rw [h.1]
      exact P.leavesAt (L.plaque_smooth c) hx hm h.2

/-- The points of the part on the other sheet. -/
theorem image_carry : (L.carry P hL).image = P.toPart '' L.image := by
  unfold image
  rw [image_union, image_iUnion, image_iUnion]
  simp only [← image_comp]
  rfl

theorem isVertical_carry {p' : Y.Bulk} {above : Bool} {r : L.Inner} :
    (L.carry P hL).IsVertical p' above r ↔ ∃ p, L.IsVertical p above r ∧ P.bulk p = p' := by
  constructor
  · rintro ⟨d, hd, hr⟩
    obtain ⟨p, hp, hpp⟩ := ((L.kind d).carry_eq_bulkField P).1 hd
    exact ⟨p, ⟨d, hp, hr⟩, hpp⟩
  · rintro ⟨p, ⟨d, hd, hr⟩, rfl⟩
    exact ⟨d, ((L.kind d).carry_eq_bulkField P).2 ⟨p, hd, rfl⟩, hr⟩

theorem isLeg_carry {b' : Y.Bdry} {r : L.Inner} :
    (L.carry P hL).IsLeg b' r ↔ ∃ b h, L.IsLeg b r ∧ (P.bdry ⟨b, h⟩).1 = b' := by
  constructor
  · rintro ⟨d, hd, hr⟩
    obtain ⟨b, h, hb, hbb⟩ := ((L.kind d).carry_eq_boundaryField P).1 hd
    exact ⟨b, h, ⟨d, hb, hr⟩, hbb⟩
  · rintro ⟨b, h, ⟨d, hd, hr⟩, rfl⟩
    exact ⟨d, ((L.kind d).carry_eq_boundaryField P).2 ⟨b, h, hd, rfl⟩, hr⟩

end LocalPart

namespace Piece

variable {c : BoundaryCollar X.carrier} {c' : BoundaryCollar Y.carrier} {G U : Set X.carrier}
  {B : Set X.Bulk} {q : X.carrier} {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
  (F : Piece c G U B q W θ) (P : SheetPatch X Y) (hc : P.Follows c c')
  (hW : W.carrier ⊆ P.toPart.source) (hU : U ⊆ P.toPart.source)

omit [RightRigidCategory C] in
include hc hU in
/-- A piece over a region in the part lies in the part. -/
theorem image_subset_source : F.part.image ⊆ P.toPart.source := by
  intro x hx
  rcases F.image_subset hx with ⟨u, hu, rfl⟩ | ⟨hd, hp⟩
  · exact (hc.push_mem_iff u).2 (hU hu)
  · exact hc.mem_of_proj x (hd.trans one_lt_two) (hU hp)

include hc hU in
/-- The points of the boundary named in a piece at a point of the part lie in the part. -/
theorem kind_isIn (hq : q ∈ P.toPart.source) (d : F.part.Coupon) :
    (F.part.kind d).IsIn P.toPart.source := by
  rcases hκ : F.part.kind d with _ | _ | _ | _ | y | b
  case boundaryVertex =>
    obtain ⟨x₀, hx₀, hX, hy⟩ := F.crosses d (.inl ⟨y, hκ⟩)
    obtain ⟨t, ht, e⟩ := hy y hκ
    have hz : (x₀, t) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
    have hlt : c.depth (F.part.plaque d (x₀, t)) < 2 := by
      rw [(hX _ hz).1.2 rfl]
      exact one_lt_two
    show y.1 ∈ P.toPart.source
    exact e ▸ (hc.proj_eq _ (F.image_subset_source P hc hU (F.part.plaque_mem_image d hz)) hlt).1
  case boundaryField =>
    show X.bdryPt b ∈ P.toPart.source
    rwa [F.boundaryField_at b d hκ]
  all_goals trivial

variable {G' : Set Y.carrier} (hstar : Net.IsStar G W θ) (hq : q ∈ P.toPart.source)
  (hG : ∀ x ∈ P.toPart.source, P.toPart x ∈ G' ↔ x ∈ G)

/-- The piece on the other sheet. -/
def carry : Piece c' G' (P.toPart '' U) (P.bulk '' B) (P.toPart q)
    (W.map P.isSmoothPart hW) θ :=
  have hL : F.part.image ⊆ P.toPart.source := F.image_subset_source P hc hU
  have hk := F.kind_isIn P hc hU hq
  have hray : ∀ j, ∀ ρ ∈ Icc 0 (F.a j), W.rayCurve θ j ρ ∈ P.toPart.source := fun j ρ hρ =>
    hW (hstar.rayCurve_mem ⟨hρ.1, hρ.2.trans (F.a_mem j).2.le⟩).2
  have hpt : ∀ j, W.rayCurve θ j (F.a j) ∈ P.toPart.source := fun j =>
    hray j _ ⟨(F.a_mem j).1.le, le_rfl⟩
  have hcore : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.part.core r s ∈ P.toPart.source := fun r s hs =>
    hL (F.part.core_mem_image r hs)
  have hplaque : ∀ d, ∀ z ∈ unitSquare, F.part.plaque d z ∈ P.toPart.source := fun d z hz =>
    hL (F.part.plaque_mem_image d hz)
  { a := F.a
    pt := P.toPart ∘ F.pt
    vec := fun j => P.deriv (F.pt j) (F.vec j)
    out := F.out
    col := F.col
    part := F.part.carry P hL
    a_mem := F.a_mem
    pt_eq := fun j => by
      show P.toPart (F.pt j) = _
      rw [F.pt_eq j]
      exact (hc.push_eq _ (hpt j)).symm
    vec_eq := fun j => by
      obtain ⟨t, ht, hv⟩ := F.vec_eq j
      refine ⟨t, ht, ?_⟩
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 W.radius) (F.a j) :=
        (uniqueDiffOn_Icc W.radius_pos _ (Ioo_subset_Icc_self (F.a_mem j))).uniqueMDiffWithinAt
      have hcongr : ∀ ρ ∈ Icc 0 W.radius,
          (c'.push ∘ (W.map P.isSmoothPart hW).rayCurve θ j) ρ =
            (P.toPart ∘ c.push ∘ W.rayCurve θ j) ρ := fun ρ hρ =>
        hc.push_eq _ (hW (hstar.rayCurve_mem hρ).2)
      have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ W.rayCurve θ j)
          (Icc 0 W.radius) (F.a j) :=
        (c.contMDiff_push.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt _
          (((W.contMDiffOn_coord_symm_comp (Net.contDiffOn_polar (hstar.smooth j) _)
            (hstar.mapsTo_polar j)) _ (Ioo_subset_Icc_self (F.a_mem j))).mdifferentiableWithinAt
            (by simp))
      show (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) _ (Icc 0 W.radius) (F.a j) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [mfderivWithin_congr_of_mem hcongr (Ioo_subset_Icc_self (F.a_mem j))]
      refine (P.mfderivWithin_comp hd hu ((hc.push_mem_iff _).2 (hpt j))).trans ?_
      show P.deriv (c.push (W.rayCurve θ j (F.a j))) _ = t • P.deriv (F.pt j) (F.vec j)
      rw [← F.pt_eq j]
      exact (congrArg (P.deriv (F.pt j)) hv).trans (map_smul _ _ _)
    col_interior := fun j hj => F.col_interior j fun hb =>
      hj ((P.boundary_iff _ (hpt j)).2 hb)
    col_boundary := fun j y hy => by
      have e : P.toPart (W.rayCurve θ j (F.a j)) = y.1 := hy.symm
      have hb : W.rayCurve θ j (F.a j) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
        ⟨(P.boundary_iff _ (hpt j)).1 (e.symm ▸ y.2.1), fun ⟨b, hb⟩ => y.2.2
          ⟨(P.bdry ⟨b, hb ▸ hpt j⟩).1, by rw [P.bdry_pt, hb, e]⟩⟩
      rw [P.segment ⟨_, hb⟩ y (hpt j) e]
      exact F.col_boundary j ⟨_, hb⟩ rfl
    out_boundary := fun j hj v hv => by
      have hm : F.pt j ∈ P.toPart.source := hL (F.part.pt_mem_image j)
      obtain ⟨v₀, hv₀⟩ := (P.bijective_deriv hm).2 v
      subst hv₀
      have hev : c'.depth ∘ P.toPart =ᶠ[𝓝 (F.pt j)] c.depth :=
        Filter.eventuallyEq_of_mem (P.toPart.open_source.mem_nhds hm) fun x hx =>
          hc.depth_eq x hx
      have he := (((c'.contMDiff_depth.mdifferentiableAt (by simp)).hasMFDerivAt
        ).comp _ (P.hasMFDerivAt hm)).congr_of_eventuallyEq hev.symm
      have hv' : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (F.pt j) v₀) < 0 := by
        rw [he.mfderiv]
        exact hv
      have h := P.isPositivePair hm (F.out_boundary j ((P.boundary_iff _ (hpt j)).1 hj) v₀ hv')
      rw [map_smul] at h
      exact h
    image_subset := by
      rw [LocalPart.image_carry]
      rintro _ ⟨x, hx, rfl⟩
      rcases F.image_subset hx with ⟨u, hu, rfl⟩ | ⟨hd, hp⟩
      · exact .inl ⟨P.toPart u, mem_image_of_mem _ hu, hc.push_eq u (hU hu)⟩
      · exact .inr ⟨(hc.depth_eq x (hL hx)).trans_lt hd,
          (hc.proj_eq x (hL hx) (hd.trans one_lt_two)).2.symm ▸ mem_image_of_mem _ hp⟩
    meet := fun x hx hm => by
      rw [LocalPart.image_carry] at hm
      obtain ⟨x₀, hx₀, rfl⟩ := ((P.preimage_push_image hc hL).subset hm :)
      have hs : x₀ ∈ P.toPart.source := (hc.push_mem_iff _).1 (hL hx₀)
      rcases F.meet x₀ ((hG x₀ hs).1 hx) hx₀ with rfl | ⟨j, ρ, hρ, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j, ρ, hρ, rfl⟩
    covered := fun j ρ hρ => by
      show (∃ d, c'.push (P.toPart (W.rayCurve θ j ρ)) ∈ _) ∨ ∃ r, _ ∧
        c'.push (P.toPart (W.rayCurve θ j ρ)) ∈ _
      rw [hc.push_eq _ (hray j ρ hρ)]
      rcases F.covered j ρ hρ with ⟨d, z, hz, e⟩ | ⟨r, hr, s, hs, e⟩
      · exact .inl ⟨d, z, hz, congrArg P.toPart e⟩
      · refine .inr ⟨r, fun p' above h => ?_, s, hs, congrArg P.toPart e⟩
        obtain ⟨p, hp, -⟩ := (LocalPart.isVertical_carry F.part P hL).1 h
        exact hr p above hp
    shapes := fun d => ⟨(F.shapes d).1.trans ((F.part.kind d).bottom_carry P (hk d)).symm,
      (F.shapes d).2.1.trans ((F.part.kind d).top_carry P (hk d)).symm,
      (F.shapes d).2.2.trans ((F.part.kind d).morphism_carry P (hk d)).symm⟩
    top_slot := fun d i j h => by
      refine ⟨((F.part.kind d).runsToEdge_carry P (hk d) i).trans ((F.top_slot d i j h).1.trans
        (not_congr (P.boundary_iff _ (hpt j)).symm)), fun b' ⟨hb', hi⟩ => ?_⟩
      obtain ⟨b, hb, -⟩ := ((F.part.kind d).carry_eq_pair P).1 hb'
      exact (F.top_slot d i j h).2 b ⟨hb, hi⟩
    top_inner := fun d i r h => by
      obtain ⟨b, hb, hi, d', hd', hl⟩ := F.top_inner d i r h
      exact ⟨P.bulk b, ((F.part.kind d).carry_eq_pair P).2 ⟨b, hb, rfl⟩, hi, d',
        ((F.part.kind d').carry_eq_bulkField P).2 ⟨b, hd', rfl⟩, hl⟩
    bottom_slot := fun j hj => by
      obtain ⟨d, hb, hi⟩ := F.bottom_slot j hj
      refine ⟨d, fun h => ?_, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := hb ((P.boundary_iff _ (hpt j)).1 h)
        exact ⟨((F.part.kind d).isOnLine_carry P (hk d)).2 h1, h2⟩
      · obtain ⟨h1, h2⟩ := hi fun h' => h ((P.boundary_iff _ (hpt j)).2 h')
        exact ⟨congrArg (CouponKind.carry P) h1, h2⟩
    line_bottom := fun d hd => by
      obtain ⟨j, h1, h2⟩ := F.line_bottom d (((F.part.kind d).isOnLine_carry P (hk d)).1 hd)
      exact ⟨j, h1, (P.boundary_iff _ (hpt j)).2 h2⟩
    free := fun r e => by
      refine (F.free r e).trans (and_congr_right fun _ => or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
      · rintro ⟨p, above, h⟩
        exact ⟨P.bulk p, above, (LocalPart.isVertical_carry F.part P hL).2 ⟨p, h, rfl⟩⟩
      · rintro ⟨p', above, h⟩
        obtain ⟨p, hp, -⟩ := (LocalPart.isVertical_carry F.part P hL).1 h
        exact ⟨p, above, hp⟩
      · rintro ⟨b, h⟩
        obtain ⟨d, hd, -⟩ := id h
        have hbs : X.bdryPt b ∈ P.toPart.source := (F.boundaryField_at b d hd).symm ▸ hq
        exact ⟨(P.bdry ⟨b, hbs⟩).1, (LocalPart.isLeg_carry F.part P hL).2 ⟨b, hbs, h, rfl⟩⟩
      · rintro ⟨b', h⟩
        obtain ⟨b, -, hb, -⟩ := (LocalPart.isLeg_carry F.part P hL).1 h
        exact ⟨b, hb⟩
    inner := fun r => by
      have hd : ∀ s ∈ Icc (0 : ℝ) 1, c'.depth (P.toPart (F.part.core r s)) =
          c.depth (F.part.core r s) := fun s hs => hc.depth_eq _ (hcore r s hs)
      rcases F.inner r with ⟨⟨p, above, h⟩, h1⟩ | ⟨b, hb, h0, h1⟩ | ⟨hv, hl, h1⟩
      · exact .inl ⟨⟨P.bulk p, above, (LocalPart.isVertical_carry F.part P hL).2 ⟨p, h, rfl⟩⟩,
          fun s hs => (h1 s hs).trans_eq (hd s hs).symm⟩
      · have hbs : X.bdryPt b ∈ P.toPart.source := h0 ▸ hcore r 0 (left_mem_Icc.2 zero_le_one)
        refine .inr (.inl ⟨(P.bdry ⟨b, hbs⟩).1,
          (LocalPart.isLeg_carry F.part P hL).2 ⟨b, hbs, hb, rfl⟩,
          (congrArg P.toPart h0).trans (P.bdry_pt ⟨b, hbs⟩).symm,
          fun s hs => ⟨?_, ?_, fun hs0 => ?_⟩⟩)
        · exact (hd s hs).trans_lt (h1 s hs).1
        · exact (hc.proj_eq _ (hcore r s hs) ((h1 s hs).1.trans one_lt_two)).2.trans
            ((congrArg P.toPart (h1 s hs).2.1).trans (P.bdry_pt ⟨b, hbs⟩).symm)
        · have h := (h1 s hs).2.2 hs0
          rw [← (𝓡∂ 2).compl_boundary] at h ⊢
          exact fun h' => h ((P.boundary_iff _ (hcore r s hs)).1 h')
      · refine .inr (.inr ⟨fun p' above h => ?_, fun b' h => ?_, fun s hs => ⟨?_, ?_⟩⟩)
        · obtain ⟨p, hp, -⟩ := (LocalPart.isVertical_carry F.part P hL).1 h
          exact hv p above hp
        · obtain ⟨b, -, hb, -⟩ := (LocalPart.isLeg_carry F.part P hL).1 h
          exact hl b hb
        · obtain ⟨⟨x, hx, e⟩, -⟩ := h1 s hs
          have hxs : x ∈ P.toPart.source := (hc.push_mem_iff x).1 (e ▸ hcore r s hs)
          exact ⟨P.toPart x, (hG x hxs).2 hx, (hc.push_eq x hxs).trans (congrArg P.toPart e)⟩
        · exact (h1 s hs).2.trans_eq (hd s hs).symm
    crosses := fun d hd => by
      obtain ⟨x₀, hx₀, hX, hy⟩ := F.crosses d (((F.part.kind d).isOnLine_carry P (hk d)).1 hd)
      refine ⟨x₀, hx₀, fun z hz => ?_, fun y hy' => ?_⟩
      · show (c'.depth (P.toPart (F.part.plaque d z)) = 1 ↔ _) ∧
          (c'.depth (P.toPart (F.part.plaque d z)) < 1 ↔ _)
        rw [hc.depth_eq _ (hplaque d z hz)]
        exact hX z hz
      · rcases hκ : F.part.kind d with _ | _ | _ | _ | y₀ | b
        all_goals simp only [LocalPart.carry, hκ, CouponKind.carry] at hy'
        all_goals (try split_ifs at hy')
        all_goals simp only [reduceCtorEq, CouponKind.boundaryVertex.injEq] at hy'
        subst hy'
        obtain ⟨t, ht, e⟩ := hy y₀ hκ
        have hz : (x₀, t) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
        have hlt : c.depth (F.part.plaque d (x₀, t)) < 2 := by
          rw [(hX _ hz).1.2 rfl]
          exact one_lt_two
        exact ⟨t, ht, (hc.proj_eq _ (hplaque d _ hz) hlt).2.trans (congrArg P.toPart e)⟩
    deeper := fun d hd z hz =>
      (F.deeper d (fun h => hd (((F.part.kind d).isOnLine_carry P (hk d)).2 h)) z hz).trans_eq
        (hc.depth_eq _ (hplaque d z hz)).symm
    collar := fun b' hb' y hy => by
      obtain ⟨⟨b, hbs⟩, e⟩ :=
        P.bdry.surjective ⟨b', hb'.symm ▸ P.toPart.map_source hq⟩
      obtain rfl : (P.bdry ⟨b, hbs⟩).1 = b' := congrArg Subtype.val e
      rw [P.bdry_pt] at hb'
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ P.toPart.source, P.toPart x = y := by
        have hyt := hc.mem_target_of_proj y (hy.1.trans_lt one_lt_two) (hy.2.symm ▸ by
          rw [P.bdry_pt]
          exact P.toPart.map_source hbs)
        exact ⟨_, P.toPart.map_target hyt, P.toPart.right_inv hyt⟩
      have hd : c.depth x ≤ 1 := (hc.depth_eq x hx).symm.trans_le hy.1
      obtain ⟨hpm, hpe⟩ := hc.proj_eq x hx (hd.trans_lt one_lt_two)
      have hline : x ∈ collarLine c.depth c.proj (X.bdryPt b) :=
        ⟨hd, P.toPart.injOn hpm hbs (hpe.symm.trans (hy.2.trans (P.bdry_pt ⟨b, hbs⟩)))⟩
      rcases F.collar b (P.toPart.injOn hbs hq hb') x hline with
        ⟨r, hr, s, hs, e'⟩ | ⟨d, hd, z, hz, e'⟩
      · exact .inl ⟨r, (LocalPart.isLeg_carry F.part P hL).2 ⟨b, hbs, hr, rfl⟩, s, hs,
          congrArg P.toPart e'⟩
      · exact .inr ⟨d, ((F.part.kind d).carry_eq_boundaryField P).2 ⟨b, hbs, hd, rfl⟩, z, hz,
          congrArg P.toPart e'⟩
    bulk_at := fun b' d h => by
      rcases h with h | h
      · obtain ⟨b, hb, rfl⟩ := ((F.part.kind d).carry_eq_bulkField P).1 h
        exact mem_image_of_mem _ (F.bulk_at b d (.inl hb))
      · obtain ⟨b, hb, rfl⟩ := ((F.part.kind d).carry_eq_pair P).1 h
        exact mem_image_of_mem _ (F.bulk_at b d (.inr hb))
    bulkField := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨d, hd, hu⟩ := F.bulkField b hb
      refine ⟨d, ((F.part.kind d).carry_eq_bulkField P).2 ⟨b, hd, rfl⟩, fun d' hd' => hu d' ?_⟩
      obtain ⟨b₁, h₁, e⟩ := ((F.part.kind d').carry_eq_bulkField P).1 hd'
      exact h₁.trans (congrArg _ (P.bulk_injective e))
    pair := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨d, hd, hu⟩ := F.pair b hb
      refine ⟨d, ((F.part.kind d).carry_eq_pair P).2 ⟨b, hd, rfl⟩, fun d' hd' => hu d' ?_⟩
      obtain ⟨b₁, h₁, e⟩ := ((F.part.kind d').carry_eq_pair P).1 hd'
      exact h₁.trans (congrArg _ (P.bulk_injective e))
    boundaryField_at := fun b' d h => by
      obtain ⟨b, hbs, hb, rfl⟩ := ((F.part.kind d).carry_eq_boundaryField P).1 h
      rw [P.bdry_pt]
      exact congrArg P.toPart (F.boundaryField_at b d hb)
    boundaryField := fun b' hb' => by
      obtain ⟨⟨b, hbs⟩, e⟩ :=
        P.bdry.surjective ⟨b', hb'.symm ▸ P.toPart.map_source hq⟩
      obtain rfl : (P.bdry ⟨b, hbs⟩).1 = b' := congrArg Subtype.val e
      obtain ⟨d, hd, hu⟩ := F.boundaryField b
        (P.toPart.injOn hbs hq ((P.bdry_pt ⟨b, hbs⟩).symm.trans hb'))
      refine ⟨d, ((F.part.kind d).carry_eq_boundaryField P).2 ⟨b, hbs, hd, rfl⟩,
        fun d' hd' => hu d' ?_⟩
      obtain ⟨b₁, h₁, hb₁, e₁⟩ := ((F.part.kind d').carry_eq_boundaryField P).1 hd'
      obtain rfl : b₁ = b := congrArg Subtype.val (P.bdry.injective (Subtype.ext e₁))
      exact hb₁
    fills := fun d => by
      show Net.Fills G' (c'.push ⁻¹' ((P.toPart ∘ F.part.plaque d) '' unitSquare))
      have hs : F.part.plaque d '' unitSquare ⊆ P.toPart.source := image_subset_iff.2 (hplaque d)
      rw [image_comp, P.preimage_push_image hc hs]
      exact (F.fills d).image P.toPart (fun x hx => (hc.push_mem_iff x).1 (hs hx))
        fun x hx => hG x ((hc.push_mem_iff x).1 (hs hx)) }

end Piece

end FRS

end DefectTQFT

end
