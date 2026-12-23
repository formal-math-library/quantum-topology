/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.CollarOuter
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.CouponHomExists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelModel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimDouble
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarTransfer

/-!
# The kernel of the collar at the rim as a weight of the rim

When the splittings at the arcs of a coupon are direct sums of all colours of slits, what the
collar of its double makes of any functional of the outer values is the weight of the rim of the
filling with some morphism at the coupon.

## Main results

* `FieldTheoryResults.RimSystem.collarKernel_congr`: a kernel sees the values at the middles only.
* `FieldTheoryResults.PinchCollar.Segment.exists_eq_topLayer`: a functional of the outer values as one
  of the layer at the top.
* `FieldTheoryResults.CouponWeights.collarKernel_eq_collarSum`: the kernel of the collar of a segment.
* `FieldTheoryResults.CouponWeights.exists_collarKernel_eq_segPairing`: the kernel of the collar of a
  segment as the weight of one morphism at a coupon.
* `FurtherProofs.HQFTComparison.exists_collarKernel_reps_eq_segPairing`: the same for the
  representatives.
* `FurtherProofs.HQFTComparison.rimWeight_eq_of_unique`: the weight of the rim with one choice.
* `FurtherProofs.HQFTComparison.exists_hom_collarKernel_eq_rimWeight`: the morphism.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction Pivotal
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.RimSystem

open _root_.StateSum TetraSystem

/-- A point of a set sees the values there. -/
theorem piecewise_apply_congr {α β : Type*} (E : Finset α) [∀ a, Decidable (a ∈ E)]
    (d : α → β) {g g' : α → β} {x : α} (h : x ∈ E → g x = g' x) :
    E.piecewise g d x = E.piecewise g' d x := by
  unfold Finset.piecewise
  split_ifs with hx
  exacts [h hx, rfl]

variable {V : Type} [TopologicalSpace V] {B : Set V} {G : Type*} [Group G] {k : Type*} [Field k]
  {J I₀ : Type*} (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (q : k)

/-- A kernel sees of the values that it freezes only those at the middles in the frozen set. -/
theorem collarKernel_congr {f : (V → J) → (V → I₀) → k}
    (hf : ∀ ⦃μ μ' r r'⦄, EqOn μ μ' ↑T.edgeCentres → EqOn r r' ↑T.faceCentres → f μ r = f μ' r')
    {κ κ' : V → J} (hκ : ∀ v ∈ T.edgeCentres, v ∈ inner → κ v = κ' v) {τ τ' : V → I₀}
    (hτ : ∀ v ∈ T.faceCentres, v ∈ inner → τ v = τ' v) :
    collarKernel T inner ρ gp gn col st d q f κ τ =
      collarKernel T inner ρ gp gn col st d q f κ' τ' := by
  unfold collarKernel
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl fun p hp => by simp only [dif_pos hp]
  · set μ := fun v => if hv : v ∈ T.edgeCentres.filter (fun v => v ∉ inner) then g v hv else κ v
    set μ' := fun v => if hv : v ∈ T.edgeCentres.filter (fun v => v ∉ inner) then g v hv else κ' v
    have hμ : EqOn μ μ' ↑T.edgeCentres := fun v hv => by
      simp only [μ, μ']
      split_ifs with h
      exacts [rfl, hκ v hv (by_contra fun hn => h (Finset.mem_filter.2 ⟨hv, hn⟩))]
    refine (assignSum_congr_col (fun v hv => stateSet_congr_edgeCentres st hμ
      (Finset.mem_of_mem_filter v hv)) _ _).trans (Finset.sum_congr rfl fun g' _ => ?_)
    have hs : EqOn
        (fun v => if hv : v ∈ T.faceCentres.filter (fun v => v ∉ inner) then g' v hv else τ v)
        (fun v => if hv : v ∈ T.faceCentres.filter (fun v => v ∉ inner) then g' v hv else τ' v)
        ↑T.faceCentres := fun v hv => by
      simp only
      split_ifs with h
      exacts [rfl, hτ v hv (by_contra fun hn => h (Finset.mem_filter.2 ⟨hv, hn⟩))]
    refine congrArg₂ (· * ·) (hf hμ hs) (Finset.prod_congr rfl fun t _ => ?_)
    have he : ∀ a b, a < b → μ (T.edgeCentre t a b) = μ' (T.edgeCentre t a b) := fun a b h =>
      hμ (T.mem_edgeCentres.2 ⟨t, a, b, h, rfl⟩)
    simp only [cellWeight, he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
      he 2 3 (by decide), he 1 3 (by decide), he 0 3 (by decide),
      hs (T.mem_faceCentres.2 ⟨t, _, rfl⟩)]

/-- A factor passes through a kernel. -/
theorem collarKernel_mul (c : k) (f : (V → J) → (V → I₀) → k) (κ : V → J) (τ : V → I₀) :
    collarKernel T inner ρ gp gn col st d q (fun μ r => c * f μ r) κ τ =
      c * collarKernel T inner ρ gp gn col st d q f κ τ := by
  simp only [collarKernel, mul_assignSum]
  refine assignSum_congr fun μ _ _ => ?_
  refine assignSum_congr fun r _ _ => ?_
  ring

end FieldTheoryResults.RimSystem

namespace FieldTheoryResults.PinchCollar.Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n) {J I₀ : Type*}

/-- **The cells of the layer at the top and the slits say all values on the outer end.** -/
theorem eq_of_eq_topLayer {μ μ' : (s.doublePattern w).Space → J}
    {r r' : (s.doublePattern w).Space → I₀}
    (hfirst : (s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)).first =
      (s.topLayer (μ' ∘ s.edgePoint w) (r' ∘ s.facePoint w)).first)
    (hcell : ∀ e, (s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)).list e =
      (s.topLayer (μ' ∘ s.edgePoint w) (r' ∘ s.facePoint w)).list e)
    (hslit : ∀ j b e, μ (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0)) =
      μ' (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0))) (y : s.DoublePoint) :
    ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).edgeCentres →
        μ ((s.doublePattern w).outer y) = μ' ((s.doublePattern w).outer y)) ∧
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).faceCentres →
        r ((s.doublePattern w).outer y) = r' ((s.doublePattern w).outer y)) := by
  have hc : ∀ e j, s.outerCells (μ ∘ s.edgePoint w) (r ∘ s.facePoint w) e j =
      s.outerCells (μ' ∘ s.edgePoint w) (r' ∘ s.facePoint w) e j := fun e =>
    congrFun (List.ofFn_injective (hcell e))
  refine s.eq_of_eq_outerNames w (fun h u => ?_) (fun g => ?_) hslit (fun j b e => ?_)
    (fun h => ?_) y
  · obtain ⟨j, b, e⟩ := h
    cases b <;> cases u
    exacts [congrArg CouponRows.Cell.downLeft (hc e j), congrArg CouponRows.Cell.upLeft (hc e j),
      congrArg CouponRows.Cell.cut (hc e j), congrArg CouponRows.Cell.upRight (hc e j)]
  · have key : ∀ e i, μ (s.edgePoint w (.inr (.inr (s.gapAt e i, true)))) =
        μ' (s.edgePoint w (.inr (.inr (s.gapAt e i, true)))) := fun e i => by
      cases i using Fin.cases with
      | zero =>
        rw [s.gapAt_end e true (by simp)]
        exact hfirst
      | succ j => exact congrArg CouponRows.Cell.side (hc e j)
    simpa only [s.gapAt_self] using key g.1.2 g.1.1
  · cases b
    · exact congrFun (congrArg CouponRows.Cell.state (hc e j)) 2
    · exact congrFun (congrArg CouponRows.Cell.state (hc e j)) 1
  · obtain ⟨j, b, e⟩ := h
    cases b
    · exact congrFun (congrArg CouponRows.Cell.state (hc e j)) 0
    · exact congrFun (congrArg CouponRows.Cell.state (hc e j)) 3

/-- **A functional of the outer values is one of the layer at the top**, for given slits. -/
theorem exists_eq_topLayer {M : Type*} [Zero M] (slit : Fin s.size → Bool → Bool → J)
    (f : ((s.doublePattern w).Space → J) → ((s.doublePattern w).Space → I₀) → M)
    (hf : ∀ μ μ' r r', (∀ y,
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).edgeCentres →
        μ ((s.doublePattern w).outer y) = μ' ((s.doublePattern w).outer y)) ∧
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).faceCentres →
        r ((s.doublePattern w).outer y) = r' ((s.doublePattern w).outer y))) →
      f μ r = f μ' r') :
    ∃ W : J → List (CouponRows.Cell J I₀) → List (CouponRows.Cell J I₀) → M, ∀ μ r,
      (∀ j b e, μ (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0)) = slit j b e) →
        let L := s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)
        f μ r = W L.first (L.list false) (L.list true) := by
  let top := fun (μ : (s.doublePattern w).Space → J) (r : (s.doublePattern w).Space → I₀) =>
    s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)
  let HasSlits := fun (μ : (s.doublePattern w).Space → J) => ∀ j b e,
    μ (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0)) = slit j b e
  refine ⟨fun i l y => if h : ∃ μ r, HasSlits μ ∧ (top μ r).first = i ∧ (top μ r).list false = l ∧
      (top μ r).list true = y then f h.choose h.choose_spec.choose else 0, fun μ r hμ => ?_⟩
  have hex : ∃ μ' r', HasSlits μ' ∧ (top μ' r').first = (top μ r).first ∧
      (top μ' r').list false = (top μ r).list false ∧
      (top μ' r').list true = (top μ r).list true := ⟨μ, r, hμ, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := hex.choose_spec.choose_spec
  refine ((dif_pos hex).trans (hf _ _ _ _ fun y => ?_)).symm
  exact s.eq_of_eq_topLayer w g2 (Bool.forall_bool.2 ⟨g3, g4⟩)
    (fun j b e => (g1 j b e).trans (hμ j b e).symm) y

end FieldTheoryResults.PinchCollar.Segment

namespace FieldTheoryResults.CouponWeights

open _root_.StateSum TensorNetwork FieldTheoryResults.CouponRows FieldTheoryResults.PinchCollar DefectTQFT.TetraSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w'} [Group G] [DecidableEq G]
  {J : Type*} [Fintype J] [DecidableEq J] {S : J → C} {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (deg : J → G) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (st : J → J → J → Finset I₀) {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq J] in
/-- A sum over the labels of a degree runs over representatives of it. -/
theorem sum_filter_deg_eq_sum_rep {γ : Grading G C} (hS : ∀ j, γ.component (deg j) (S j))
    (hL : _root_.StateSum.Graded.IsLabelFamily k γ deg S) {g₀ : G} {m : ℕ} (e : Fin m → J)
    (he : γ.IsRepresentativeSimples k g₀ fun p => S (e p)) (he₁ : ∀ p, deg (e p) = g₀)
    (g : J → k) : ∑ z ∈ Finset.univ.filter (fun z => deg z = g₀), g z = ∑ p, g (e p) := by
  refine (Finset.sum_bij (fun p _ => e p) (fun p _ => by simp [he₁])
    (fun p _ p' _ hp => ?_) (fun z hz => ?_) fun p _ => rfl).symm
  · by_contra hne
    refine id_ne_zero_of_end_bijective (he.end_scalar p) ?_
    have := he.eq_zero p p' hne (eqToHom (congrArg S hp))
    calc 𝟙 (S (e p)) = eqToHom (congrArg S hp) ≫ eqToHom (congrArg S hp).symm := by simp
      _ = 0 := by rw [this, zero_comp]
  · obtain ⟨n', b, hb, ⟨hb'⟩, ⟨iso⟩⟩ := he.exists_decomposition (S z)
      ((Finset.mem_filter.1 hz).2 ▸ hS z)
    by_contra hne
    refine id_ne_zero_of_end_bijective (hL.isSimpleObject z) ?_
    have hzero : ∀ i, iso.hom ≫ hb.π i = 0 := fun i =>
      hL.eq_zero z (e (b i)) (fun h' => hne ⟨b i, Finset.mem_univ _, h'.symm⟩) _
    calc 𝟙 (S z) = iso.hom ≫ (∑ i, hb.π i ≫ hb.ι i) ≫ iso.inv := by
          rw [IsBilimit.total hb']
          simp
      _ = 0 := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% hzero]

omit [RightRigidCategory C] [PivotalCategoryB C] [DecidableEq J] [DecidableEq I₀] in
/-- **The kernel of the collar of a segment**: the sum over its middles, divided by the two
private vertices. -/
theorem collarKernel_eq_collarSum (ρ : PathDegree (s.doublePattern w).Space G) (q : k)
    {f : ((s.doublePattern w).Space → J) → ((s.doublePattern w).Space → I₀) → k}
    (W : J → J → List (CouponRows.Cell J I₀) → List (CouponRows.Cell J I₀) → k)
    {χ : (s.doublePattern w).Space → J} {σ : (s.doublePattern w).Space → I₀}
    (hf : ∀ μ r, (∀ d p, μ (s.innerSide w d p) = χ (s.innerSide w d p)) →
      let L := s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)
      f μ r = W L.first (L.sides false (Fin.last s.size)) (L.list false) (L.list true)) :
    collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ
        (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
        (fun a => Finset.univ.filter fun j => deg j = a) st (fun j => tr (S j) (𝟙 (S j))) q f χ σ =
      q⁻¹ ^ 2 * collarSum deg B B' hB st w s ρ W χ σ := by
  have hr : Set.range (s.doublePattern w).inner = {v : (s.doublePattern w).Space | v.1.2 = 0} := by
    ext v
    exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hv => ⟨v.1.1, Subtype.ext (Prod.ext rfl hv.symm)⟩⟩
  have hfilter : ∀ A : Finset (s.doublePattern w).Space,
      A.filter (fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0}) =
        A.filter fun v => v ∉ Set.range (s.doublePattern w).inner := fun A =>
    Finset.filter_congr fun v _ => by rw [hr]
  have hcard : ((((s.doublePattern w).collarSystem id).vertexPoints.filter
      fun v => v ∉ Set.range (s.doublePattern w).inner)).card = 2 := by
    rw [← s.card_vertexPoints_notMem_inner w, ← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  simp only [collarKernel, hfilter, hcard]
  refine congrArg (q⁻¹ ^ 2 * ·) ?_
  rw [collarSum]
  refine assignSum_congr fun μ _ hμ => congrArg _ (assignSum_congr fun r _ _ => ?_)
  rw [hf μ r fun d p => hμ _ fun hp => (Finset.mem_filter.1 hp).2 ⟨_, rfl⟩]

section Coupon

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [IsSpherical C] [IsIdempotentComplete C] {γ : Grading G C} {n₀ : G → ℕ}
  {R : ∀ g, Fin (n₀ g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S' : J → C}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : ∀ j, γ.component (deg j) (S j))
  (hcyc : ∀ (A A' : C) (f : A ⟶ A') (g : A' ⟶ A), tr A (f ≫ g) = tr A' (g ≫ f))
  (hsep : ∀ {A A' : C} (y y' : A' ⟶ A),
    (∀ g : A ⟶ A', tr A (g ≫ y) = tr A (g ≫ y')) → y = y')
  (hL : _root_.StateSum.Graded.IsLabelFamily k γ deg S)
  (hinv : ∀ g, _root_.StateSum.Graded.Covers γ deg S (deg g)⁻¹)
  (hJ : ∀ j, _root_.StateSum.Graded.Covers γ deg S (deg j))
  {st} (hst : IsStateBases S B B' tr st)
  (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
  (an : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {ι : Type} (hi lo : ι → J) {wt : ∀ g, Fin (n₀ g) → k}
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = wt g i • 𝟙 _) (hw0 : ∀ g i, wt g i ≠ 0)
  (hγ : γ.IsGFusion k) (hdimEq : ∀ j, PivotalCategoryB.scalarDim k (S j) = tr (S j) (𝟙 (S j)))
  (htrace : ∀ (z : J) (V : C) (g : S z ⊗ V ⟶ S z ⊗ V),
    tr V (leftPartialTrace (S z) ((S z)ᘁ : C) g) = tr (S z ⊗ V) g)
  (htr : tr (𝟙_ C) (𝟙 _) = 1) (hone : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, c • 𝟙 (𝟙_ C) = f)
  {m : ℕ} (e : Fin m → J) (he : γ.IsRepresentativeSimples k 1 fun p => S (e p))
  (he₁ : ∀ p, deg (e p) = 1) (hu : ∃ p, Nonempty (S (e p) ≅ 𝟙_ C))

include hcyc hsep hL hinv hJ hst hvan hdim hw hγ hdimEq htrace htr hone he he₁ hu

/-- **The kernel of the collar of a segment at a coupon**: when the private sides have degree one,
what the collar makes of a functional of the outer values is, for labels on the inner end with
the given slits, the weight of one morphism at the coupon over the dimensions of the cuts. -/
theorem exists_collarKernel_eq_segPairing (ρ : PathDegree (s.doublePattern w).Space G)
    (hρ : ∀ v, colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl v)) = 1)
    (q : k) {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G) (a : Fin M → G)
    (hrep : ∀ c, ∃ (mA : ℕ) (eA : Fin mA → J),
      γ.IsRepresentativeSimples k (a c) (fun i => S (eA i)) ∧
        ∀ j, deg j = a c → ∃ i, eA i = j)
    (hout : ∀ c, ∀ t ∈ dualRow hi lo ((outputs c).map (moveLabel (shift c))),
      _root_.StateSum.Graded.Covers γ deg S t.1)
    (hin : ∀ c, ∀ t ∈ dualRow hi lo ((inputs c).map (moveLabel (shift c))),
      _root_.StateSum.Graded.Covers γ deg S t.1)
    (arc : Bool → Fin s.size → ι)
    (f : ((s.doublePattern w).Space → J) → ((s.doublePattern w).Space → I₀) → k)
    (hf : ∀ μ μ' r r', (∀ y,
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).edgeCentres →
        μ ((s.doublePattern w).outer y) = μ' ((s.doublePattern w).outer y)) ∧
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).faceCentres →
        r ((s.doublePattern w).outer y) = r' ((s.doublePattern w).outer y))) →
      f μ r = f μ' r') :
    ∃ h : ∀ c, rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (inputs c) ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (outputs c),
      ∀ (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
          slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C)),
      (∀ c,
        letI := rowPairing hR an cr D hi lo hw0 ((inputs c).map (moveLabel (shift c)))
        letI := rowPairing hR an cr D hi lo hw0 ((outputs c).map (moveLabel (shift c)))
        mc c = rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((inputs c).map (moveLabel (shift c)))).1 _
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((outputs c).map (moveLabel (shift c)))).1 _
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
                (inputs c)).hom ≫
            ((Crossing.structure' an cr).action.F (shift c)).map (h c) ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
              (outputs c)).inv).f) →
      ∀ c (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀),
        (∀ d p, deg (χ (s.innerSide w d p)) =
          colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p)) →
        (∀ d, σ (s.innerMiddle w d) ∈ st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
          (χ (s.innerSide w d 2))) →
        (∀ j b e', χ (s.innerSide w ((j, .inl b), e') (bif b then 2 else 0)) =
          bif b then hi (arc e' j) else lo (arc e' j)) →
        dualRow hi lo ((outputs c).map (moveLabel (shift c))) =
          List.ofFn (s.innerRow w deg χ false) →
        dualRow hi lo ((inputs c).map (moveLabel (shift c))) =
          List.ofFn (s.innerRow w deg χ true) →
        deg (χ (s.innerGap w false (Fin.last s.size))) = a c →
        collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ
            (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun g => Finset.univ.filter fun j => deg j = g) st (fun j => tr (S j) (𝟙 (S j))) q f
            χ σ =
          q⁻¹ ^ 2 * (segPairing S S' D B B' hR hS hi lo inputs outputs shift mc c
              (s.innerFirst w χ) (χ (s.innerGap w false (Fin.last s.size)))
              (List.ofFn (s.innerCells w χ σ false)) (List.ofFn (s.innerCells w χ σ true)) *
            ((List.ofFn (s.innerCells w χ σ true)).map
              fun y => tr (S y.cut) (𝟙 (S y.cut))).prod⁻¹) := by
  obtain ⟨W, hW⟩ := s.exists_eq_topLayer w
    (fun j b e' => bif b then hi (arc e' j) else lo (arc e' j)) f hf
  obtain ⟨h, hh⟩ := exists_collars_eq_segMatrix hR D hS hcyc hsep hL hB hinv hJ hst hvan hdim an cr
    hi lo hw hw0 hγ hdimEq htrace htr hone e he he₁ hu inputs outputs shift a hrep hout hin
    fun _ i _ l y => entryDims tr S i y * W i l y
  refine ⟨h, fun mc hmc c χ σ hχ hσ hslit ho hi' ha => ?_⟩
  rw [collarKernel_eq_collarSum deg B B' hB st w s ρ q (fun i _ => W i) fun μ r hμ =>
    hW μ r fun j b e' => (hμ _ _).trans (hslit j b e')]
  refine congrArg (q⁻¹ ^ 2 * ·) ?_
  have hstate : ∀ e', IsStateCells deg st (χ (s.innerGap w false (Fin.last s.size)))
      (List.ofFn (s.innerRow w deg χ e')) (s.innerFirst w χ)
      (List.ofFn (s.innerCells w χ σ e')) := fun e' => by
    refine (isStateCells_ofFn _ _ _ _ _ _).2 ⟨fun j => ?_, ?_⟩
    · rw [s.leftSide_innerCells]
      exact isStateCell_innerCells w s χ σ hσ e' j
    · rw [s.leftSide_innerCells, s.innerGap_last w e' false]
  have hseg := hh mc hmc c _ _ ha _ (mem_stateLists.2 (ho ▸ hstate false)) _
    (mem_stateLists.2 (hi' ▸ hstate true))
  have hcol := collarSum_eq_collars hB w s hS hst hdim ρ χ σ hvan 1 1 (hρ false) (hρ true) hχ hσ
    fun i _ => W i
  have hmoved : ∀ e', List.ofFn (movedRow 1 (s.innerRow w deg χ) e') =
      List.ofFn (s.innerRow w deg χ e') := fun e' =>
    congrArg List.ofFn (funext fun j => Prod.ext (mul_one _) rfl)
  simp only [sum_filter_deg_eq_sum_rep deg hS hL e he he₁, hmoved, mul_one, one_mul, ha] at hcol
  rw [ho, hi'] at hseg
  rw [← hseg, segMatrix, entryDims] at hcol
  have hne : cellsDims tr S (s.innerFirst w χ) (List.ofFn (s.innerCells w χ σ true)) *
      (tr (S (s.innerFirst w χ)) (𝟙 _))⁻¹ ≠ 0 :=
    mul_ne_zero (cellsDims_ne_zero S hdim _ _) (inv_ne_zero (hdim _))
  have hcut : ((List.ofFn (s.innerCells w χ σ true)).map
      fun y => tr (S y.cut) (𝟙 (S y.cut))).prod ≠ 0 := by
    simp [List.prod_eq_zero_iff, hdim]
  rw [mul_assoc _ _ (collarSum deg B B' hB st w s ρ (fun i _ => W i) χ σ)] at hcol
  rw [eq_mul_inv_iff_mul_eq₀ hcut, mul_comm]
  exact mul_left_cancel₀ hne hcol

end Coupon

end FieldTheoryResults.CouponWeights

namespace FieldTheoryResults.CutExterior

open FieldTheoryResults.PinchCollar (Segment)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)

/-- The sides on the inner end of the double go to those of the cells. -/
theorem rimDouble_innerSide (j : Fin (Γ.size c)) (m : Fin 4) (e : Bool) (l : Fin 3) :
    (rimDouble Γ c (((wholeSegment (Γ.size_pos c)).innerSide []
        (cellPlace (Γ.size_pos c) j m, e) l).1.1) : W.W) =
      cellSide Γ c (!e) j m (l.succAbove 0) (l.succAbove 1) := by
  refine (rimDouble_doubleTri Γ c j m e _).trans ?_
  rw [cellSide, ← TetraSystem.map_edgeMiddle]
  refine congrArg (fun q => rimSheet Γ c (!e) (stdFace (Γ.size_pos c) (cellTriangle j m) q))
    (congrArg (stdSimplex.map l.succAbove) ?_)
  exact ((congrArg (fun g => stdSimplex.map g stdSimplex.barycenter)
    (funext fun a => by fin_cases a <;> rfl)).trans (stdSimplex.map_id_apply _)).symm

/-- The middles on the inner end of the double go to those of the cells. -/
theorem rimDouble_innerMiddle (j : Fin (Γ.size c)) (m : Fin 4) (e : Bool) :
    (rimDouble Γ c (((wholeSegment (Γ.size_pos c)).innerMiddle []
        (cellPlace (Γ.size_pos c) j m, e)).1.1) : W.W) = cellMiddle Γ c (!e) j m :=
  rimDouble_doubleTri Γ c j m e _

/-- **The slit of a slot on either copy is that of its arc at its start.** -/
theorem rimDouble_slit (j : Fin (Γ.size c)) (κ e : Bool) :
    (rimDouble Γ c (((wholeSegment (Γ.size_pos c)).innerSide [] ((j, .inl κ), e)
        (bif κ then 2 else 0)).1.1) : W.W) = slitSide Γ (sideArc Γ c (!e) j) κ := by
  have start : ∀ (a : Γ.Arc),
      (rimDouble Γ a.1 (((wholeSegment (Γ.size_pos a.1)).innerSide [] ((a.2, .inl κ), true)
        (bif κ then 2 else 0)).1.1) : W.W) = slitSide Γ a κ := fun a => by
    cases κ
    · exact rimDouble_innerSide Γ a.1 a.2 2 true 0
    · exact rimDouble_innerSide Γ a.1 a.2 1 true 2
  cases e
  · refine Eq.trans ?_ (start (sideArc Γ c true j))
    have hx : ∀ (c : Fin Γ.coupons) (j : Fin (Γ.size c)) (e : Bool),
        (rimDouble Γ c (((wholeSegment (Γ.size_pos c)).innerSide [] ((j, .inl κ), e)
          (bif κ then 2 else 0)).1.1) : W.W) = sheetPoint Γ ⟨c, (j, .inl κ), !e⟩
            (stdSimplex.map (slitCorner κ).succAbove stdSimplex.barycenter) := fun c j e => by
      cases κ
      · refine (rimDouble_doubleTri Γ c j 2 e _).trans ?_
        rw [← cellStd_cellKind]
        rfl
      · refine (rimDouble_doubleTri Γ c j 1 e _).trans ?_
        rw [← cellStd_cellKind]
        rfl
    rw [hx, hx]
    have := sheetPoint_edge Γ (⟨c, (j, .inl κ), true⟩, slitCorner κ) stdSimplex.barycenter
    rw [sheetMate_of_none Γ ((glueEdge_eq_none_iff _ _ _).2 ⟨κ, rfl, rfl⟩)] at this
    exact this
  · exact start ⟨c, j⟩

/-- The cells on a copy are those on the inner end of a sheet of the double. -/
theorem sheetCells_eq_innerCells {J I₀ : Type*} (χ : W.W → J) (σ : W.W → I₀) (e : Bool) :
    sheetCells Γ c (!e) χ σ = List.ofFn ((wholeSegment (Γ.size_pos c)).innerCells []
      (fun z => χ (rimDouble Γ c z.1.1)) (fun z => σ (rimDouble Γ c z.1.1)) e) := by
  refine congrArg List.ofFn (funext fun j => ?_)
  have hs := fun m l => congrArg χ (rimDouble_innerSide Γ c j m e l).symm
  simp only [Segment.innerCells, CouponRows.Cell.mk.injEq]
  refine ⟨hs 0 0, hs 0 2, hs 3 0, hs 3 2, hs 3 1, funext fun m => congrArg σ ?_⟩
  rw [show (wholeSegment (Γ.size_pos c)).slotCell j e m =
    (cellPlace (Γ.size_pos c) j m, e) by fin_cases m <;> rfl]
  exact (rimDouble_innerMiddle Γ c j m e).symm

/-- The sides before the first slot and after the last on the inner end. -/
theorem firstSide_lastSide_eq {J : Type*} (χ : W.W → J) :
    χ (firstSide Γ c false) =
        (wholeSegment (Γ.size_pos c)).innerFirst [] (fun z => χ (rimDouble Γ c z.1.1)) ∧
      χ (lastSide Γ c false) = χ (rimDouble Γ c ((wholeSegment (Γ.size_pos c)).innerGap [] false
        (Fin.last (wholeSegment (Γ.size_pos c)).size)).1.1) := by
  refine ⟨congrArg χ (rimDouble_innerSide Γ c ⟨0, Γ.size_pos c⟩ 0 true 1).symm, congrArg χ ?_⟩
  rw [(wholeSegment (Γ.size_pos c)).innerGap_last [] false true,
    show Fin.last (wholeSegment (Γ.size_pos c)).size =
      (⟨Γ.size c - 1, Nat.sub_lt (Γ.size_pos c) one_pos⟩ : Fin (Γ.size c)).succ from
        Fin.ext (Nat.succ_pred_eq_of_pos (Γ.size_pos c)).symm]
  exact (rimDouble_innerSide Γ c _ 3 true 1).symm

end FieldTheoryResults.CutExterior


namespace FurtherProofs.HQFTComparison

open _root_.StateSum (scalarTraceForm scalarTraceForm_id)
open FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ)

open FieldTheoryResults.PinchCollar in
/-- **The kernel of the collar of a segment for the representatives**: with the private sides of
degree one, a multiple of what the collar makes of a functional of the outer values is the weight
of one morphism at a coupon over the dimensions of the cuts. -/
theorem exists_collarKernel_reps_eq_segPairing [Nonempty R.Label] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (s : Segment n) (F : Finset G) (h1 : (1 : G) ∈ F)
    (hinv : ∀ g ∈ F, g⁻¹ ∈ F) (ρ : PathDegree (s.doublePattern w).Space G)
    (hρ : ∀ v, colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl v)) = 1)
    (hTF : ∀ p ∈ ((s.doublePattern w).collarSystem id).edgeCentres,
      colourDeg ρ ((s.doublePattern w).collarSystem id) p ∈ F)
    (q r : k) {ι : Type} (hi lo : ι → R.FinLabel F) {M : ℕ}
    (inputs outputs : Fin M → List (G × ι)) (hout : ∀ c, ∀ p ∈ outputs c, p.1⁻¹ ∈ F)
    (hin : ∀ c, ∀ p ∈ inputs c, p.1⁻¹ ∈ F) (a : G) (ha : a ∈ F) (arc : Bool → Fin s.size → ι)
    (f : (s.DoublePoint → R.Label) → (s.DoublePoint → ℕ) → k) :
    ∃ h : ∀ c, rowObj (Crossing.structure' hγ.anchor cr) (slitColour R.isRepresentative
            (_root_.StateSum.Graded.label R.S F)
            (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) hi lo) (inputs c) ⟶
        rowObj (Crossing.structure' hγ.anchor cr) (slitColour R.isRepresentative
            (_root_.StateSum.Graded.label R.S F)
            (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) hi lo) (outputs c),
      ∀ (mc : ∀ c, _root_.StateSum.slotsObj (_root_.StateSum.Graded.label R.S F)
            (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
            (dualRow hi lo ((outputs c).map (moveLabel 1))) (𝟙_ C) ⟶
          _root_.StateSum.slotsObj (_root_.StateSum.Graded.label R.S F)
            (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
            (dualRow hi lo ((inputs c).map (moveLabel 1))) (𝟙_ C)),
      (∀ c,
        letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
          (scalarDim_reps_ne_zero hγ R) ((inputs c).map (moveLabel 1))
        letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
          (scalarDim_reps_ne_zero hγ R) ((outputs c).map (moveLabel 1))
        mc c = rightMate
          (rowObj (Crossing.structure' hγ.anchor cr) (slitColour R.isRepresentative
              (_root_.StateSum.Graded.label R.S F)
              (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) hi lo)
            ((inputs c).map (moveLabel 1))).1 _
          (rowObj (Crossing.structure' hγ.anchor cr) (slitColour R.isRepresentative
              (_root_.StateSum.Graded.label R.S F)
              (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) hi lo)
            ((outputs c).map (moveLabel 1))).1 _
          ((rowMoveIso (Crossing.structure' hγ.anchor cr) _ 1 (inputs c)).hom ≫
            ((Crossing.structure' hγ.anchor cr).action.F 1).map (h c) ≫
            (rowMoveIso (Crossing.structure' hγ.anchor cr) _ 1 (outputs c)).inv).f) →
      ∀ c (κ : (s.doublePattern w).Space → R.FinLabel F) (χ : (s.doublePattern w).Space → R.Label)
        (σ : (s.doublePattern w).Space → ℕ),
        (∀ d p, R.incl F (κ (s.innerSide w d p)) = χ (s.innerSide w d p)) →
        (∀ d p, (χ (s.innerSide w d p)).1 =
          colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p)) →
        (∀ d, σ (s.innerMiddle w d) < R.rank (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
          (χ (s.innerSide w d 2))) →
        (∀ j b e', κ (s.innerSide w ((j, .inl b), e') (bif b then 2 else 0)) =
          bif b then hi (arc e' j) else lo (arc e' j)) →
        dualRow hi lo ((outputs c).map (moveLabel 1)) =
          List.ofFn (s.innerRow w (_root_.StateSum.Graded.labelDeg F) κ false) →
        dualRow hi lo ((inputs c).map (moveLabel 1)) =
          List.ofFn (s.innerRow w (_root_.StateSum.Graded.labelDeg F) κ true) →
        colourDeg ρ ((s.doublePattern w).collarSystem id)
          (s.innerGap w false (Fin.last s.size)) = a →
        r * collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
            R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight q
            (fun μ ν => f
              (fun y => ((s.doublePattern w).collarSystem id).edgeCentres.piecewise μ
                (fun _ => Classical.arbitrary R.Label) ((s.doublePattern w).outer y))
              fun y => ((s.doublePattern w).collarSystem id).faceCentres.piecewise ν
                (fun _ => Classical.arbitrary ℕ) ((s.doublePattern w).outer y)) χ σ =
          q⁻¹ ^ 2 * (segPairing (_root_.StateSum.Graded.label R.S F)
              (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
              (fun a b e => R.B (R.incl F a) (R.incl F b) (R.incl F e))
              (fun a b e => R.B' (R.incl F a) (R.incl F b) (R.incl F e)) R.isRepresentative
              (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem hi lo inputs
              outputs (fun _ => 1) mc c (s.innerFirst w κ)
              (κ (s.innerGap w false (Fin.last s.size)))
              (List.ofFn (s.innerCells w κ σ false)) (List.ofFn (s.innerCells w κ σ true)) *
            ((List.ofFn (s.innerCells w κ σ true)).map
              fun y => R.weight (R.incl F y.cut)).prod⁻¹) := by
  obtain ⟨N, hN'⟩ := R.exists_rank_le F
  have hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N + 1 :=
    fun a b c => (hN' a b c).trans (Nat.le_succ N)
  obtain ⟨p₀, hp₀⟩ := (R.isRepresentative 1).unit_mem rfl
  have hL := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F
  have hcov : ∀ {g : G}, g ∈ F → _root_.StateSum.Graded.Covers γ
      (_root_.StateSum.Graded.labelDeg F) (_root_.StateSum.Graded.label R.S F) g :=
    fun hg => _root_.StateSum.Graded.covers_label R.isRepresentative F hg
  have hvan : ∀ (a b c : R.FinLabel F) (i : Fin (N + 1)),
      i ∉ (Finset.univ.filter fun i : Fin (N + 1) =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c)) →
      R.B (R.incl F a) (R.incl F b) (R.incl F c) i = 0 ∧
        R.B' (R.incl F a) (R.incl F b) (R.incl F c) i = 0 := fun a b c i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact ⟨R.B_eq_zero _ _ _ _ hi, R.B'_eq_zero _ _ _ _ hi⟩
  have hone' : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ t : k, t • 𝟙 (𝟙_ C) = g := fun g => by
    obtain ⟨t, ht⟩ := hγ.unit_end.2 g
    exact ⟨t, by simpa [Algebra.algebraMap_eq_smul_one] using ht⟩
  have htr : scalarTraceForm k (𝟙_ C) (𝟙 _) = 1 := by
    rw [scalarTraceForm_id k hγ.unit_end]
    exact PivotalCategoryB.scalarDim_unit k hγ.unit_end
  let f' : ((s.doublePattern w).Space → R.Label) → ((s.doublePattern w).Space → ℕ) → k :=
    fun μ ν => f
      (fun y => ((s.doublePattern w).collarSystem id).edgeCentres.piecewise μ
        (fun _ => Classical.arbitrary R.Label) ((s.doublePattern w).outer y))
      fun y => ((s.doublePattern w).collarSystem id).faceCentres.piecewise ν
        (fun _ => Classical.arbitrary ℕ) ((s.doublePattern w).outer y)
  obtain ⟨h, hh⟩ := exists_collarKernel_eq_segPairing (tr := scalarTraceForm k) (γ := γ)
    (_root_.StateSum.Graded.labelDeg F) _ _ (fun a b c => R.isDualPair_cutoff (hN a b c)) w s
    R.isRepresentative (fun j => R.finTraceDual (F := F) j) hL.mem
    (fun _ _ g g' => _root_.StateSum.scalarTraceForm_comp_comm k g g')
    (fun y y' h => Reps.finLabel_separates hγ y y' h) hL (R.covers_inv hinv) (fun j => hcov j.1.2)
    (R.isStateBases_model hN) hvan (fun j => _root_.StateSum.Graded.tr_id_ne_zero hL hγ j)
    hγ.anchor cr hi lo (wt := fun g i => PivotalCategoryB.scalarDim k (R.S g i))
    (fun g i => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
    (scalarDim_reps_ne_zero hγ R) hγ (fun j => (scalarTraceForm_id k hγ.unit_end _).symm)
    (fun z V g => _root_.StateSum.scalarTraceForm_congr k
      (PivotalCategoryB.leftTrace_leftPartialTrace_of_matesAgree
        (PivotalCategoryB.matesAgree (𝟙 _)) g))
    htr hone' (fun p => ⟨⟨1, h1⟩, p⟩) (R.isRepresentative 1) (fun _ => rfl)
    ⟨p₀, ⟨eqToIso hp₀⟩⟩ ρ hρ q inputs outputs (fun _ => 1) (fun _ => a)
    (fun _ => ⟨R.n a, fun i => ⟨⟨a, ha⟩, i⟩, R.isRepresentative a, by
      rintro ⟨⟨g, hg⟩, i⟩ rfl
      exact ⟨i, rfl⟩⟩)
    (fun c t ht => by
      obtain ⟨_, ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht'
      exact hcov (by simpa [moveLabel] using hout c p hp))
    (fun c t ht => by
      obtain ⟨_, ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht'
      exact hcov (by simpa [moveLabel] using hin c p hp))
    arc (fun μ ν => r * f' (fun v => R.incl F (μ v)) fun v => (ν v : ℕ))
    (fun μ μ' ν ν' he => congrArg (r * ·) (congrArg₂ f
      (funext fun y => piecewise_apply_congr _ _ fun hy => congrArg (R.incl F) ((he y).1 hy))
      (funext fun y => piecewise_apply_congr _ _ fun hy => congrArg Fin.val ((he y).2 hy))))
  refine ⟨h, fun mc hmc c κ χ σ hκ hχ hσ hslit ho hi' hlast => ?_⟩
  let τ : (s.doublePattern w).Space → Fin (N + 1) := fun z =>
    if hz : σ z < N + 1 then ⟨σ z, hz⟩ else 0
  have hdeg : ∀ d p, _root_.StateSum.Graded.labelDeg F (κ (s.innerSide w d p)) =
      colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p) := fun d p =>
    (congrArg Sigma.fst (hκ d p)).trans (hχ d p)
  have hτ : ∀ d, (τ (s.innerMiddle w d) : ℕ) = σ (s.innerMiddle w d) := fun d => by
    have hr := hσ d
    rw [← hκ d 0, ← hκ d 1, ← hκ d 2] at hr
    simp only [τ, dif_pos (hr.trans_le (hN _ _ _))]
  have hlast' : _root_.StateSum.Graded.labelDeg F (κ (s.innerGap w false (Fin.last s.size))) =
      a := by
    obtain ⟨d, l, hd⟩ : ∃ d l, s.innerSide w d l = s.innerGap w false (Fin.last s.size) := by
      cases (Fin.last s.size) using Fin.cases with
      | zero => exact ⟨_, _, rfl⟩
      | succ j => exact ⟨_, _, rfl⟩
    rw [← hd] at hlast ⊢
    exact (hdeg d l).trans hlast
  have key := hh mc hmc c κ τ hdeg (fun d => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hκ, hτ]
    exact hσ d) hslit ho hi' hlast'
  have hinner : ∀ z : (s.doublePattern w).Space, z ∈ {z | z.1.2 = 0} →
      z ∈ Set.range (s.doublePattern w).inner := fun z hz =>
    ⟨z.1.1, Subtype.ext (Prod.ext rfl hz.symm)⟩
  rw [collarKernel_congr _ _ ρ _ _ _ _ _ _ (f := f') (κ' := fun z => R.incl F (κ z))
      (τ' := fun z => (τ z : ℕ)) (fun μ μ' ν ν' hμ hν => congrArg₂ f
        (funext fun y => piecewise_apply_congr _ _ fun hy => hμ hy)
        (funext fun y => piecewise_apply_congr _ _ fun hy => hν hy))
      (fun v hv hv' => ?_) (fun v hv hv' => ?_),
    collarKernel_reps_eq_model R hN _ _ ρ hTF]
  rotate_left
  · rcases (s.mem_edgeCentres_iff w v).1 hv with ⟨y, rfl⟩ | ⟨d, l, rfl⟩
    exacts [absurd (hinner _ hv') (s.edgePoint_notMem_inner w y), (hκ d l).symm]
  · rcases (s.mem_faceCentres_iff w v).1 hv with ⟨y, rfl⟩ | ⟨d, rfl⟩
    exacts [absurd (hinner _ hv') (s.facePoint_notMem_inner w y), (hτ d).symm]
  refine ((collarKernel_mul _ _ ρ _ _ _ _ _ q r _ κ τ).symm.trans key).trans ?_
  have hcells : ∀ e', (List.ofFn (s.innerCells w κ τ e')).map (Cell.mapState Fin.val) =
      List.ofFn (s.innerCells w κ σ e') := fun e' => by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [Function.comp_apply, Cell.mapState, Segment.innerCells, hτ]
  refine congrArg (q⁻¹ ^ 2 * ·) (congrArg₂ (· * ·) ?_ (congrArg (·⁻¹) ?_))
  · rw [← hcells, ← hcells]
    exact segPairing_states (_root_.StateSum.Graded.label R.S F) _ _
      (fun a b e => R.B (R.incl F a) (R.incl F b) (R.incl F e))
      (fun a b e => R.B' (R.incl F a) (R.incl F b) (R.incl F e)) _ _ _ _ _ _ _ mc Fin.val c _ _ _ _
  · rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      (R.weight_eq_scalarTraceForm _).symm))

/-- A finite set of elements is in one with the unit and closed under inverses. -/
theorem exists_subset_inv_mem (E : Finset G) :
    ∃ F : Finset G, E ⊆ F ∧ (1 : G) ∈ F ∧ ∀ g ∈ F, g⁻¹ ∈ F :=
  ⟨insert 1 (E ∪ E.image (·⁻¹)), fun g hg => by simp [hg], Finset.mem_insert_self _ _,
    fun g hg => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg ⊢
      rcases hg with rfl | h | ⟨a, ha, rfl⟩
      · exact Or.inl inv_one
      · exact Or.inr (Or.inr ⟨g, h, rfl⟩)
      · exact Or.inr (Or.inl (by rwa [inv_inv]))⟩

/-- **The weight of the rim with one choice**: when only one choice has the labels at the slits,
its term is the weight. -/
theorem rimWeight_eq_of_unique [Subsingleton (Fin P.graph.coupons)] (c : Fin P.graph.coupons)
    (κ : Choices hγ R dec P) (F : Finset G)
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F) (χ : P.bare.W → R.Label) (σ : P.bare.W → ℕ)
    (hχ : ∀ b j m, ∀ l l' : Fin 3, l < l' → (χ (cellSide P.graph c b j m l l')).1 ∈ F)
    (hκ : ∀ a, χ (slitSide P.graph a true) = upperAt hγ R dec P κ a ∧
      χ (slitSide P.graph a false) = lowerAt hγ R dec P κ a)
    (hu : ∀ κ' : Choices hγ R dec P, (∀ a, χ (slitSide P.graph a true) =
      upperAt hγ R dec P κ' a ∧ χ (slitSide P.graph a false) = lowerAt hγ R dec P κ' a) → κ' = κ)
    (j₀ : R.FinLabel F) :
    rimWeight hγ R dec P χ σ =
      (∏ a, PivotalCategoryB.categoryDim k (R.S 1) ^ 2 *
          (R.weight (upperAt hγ R dec P κ a) * R.weight (lowerAt hγ R dec P κ a))⁻¹) *
        (couponPairing hγ R dec P κ F hF (fun p => finLabel R F j₀ (χ p)) σ c *
          ((sheetCells P.graph c false χ σ).map fun y => R.weight y.cut).prod⁻¹) := by
  refine (Finset.sum_eq_single κ (fun κ' _ hne => ?_) (by simp)).trans
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => if_pos (hκ a))
      ((Fintype.prod_subsingleton _ c).trans
        (couponFactor_eq hγ R dec κ F hF c hin χ σ hχ j₀)))
  obtain ⟨a, ha⟩ : ∃ a, ¬(χ (slitSide P.graph a true) = upperAt hγ R dec P κ' a ∧
      χ (slitSide P.graph a false) = lowerAt hγ R dec P κ' a) :=
    not_forall.1 fun h => hne (hu κ' h)
  rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha), zero_mul]

/-- The weight at a coupon from the values on the inner end of the double. -/
theorem couponPairing_eq_segPairing (κ : Choices hγ R dec P) (F : Finset G)
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (c : Fin P.graph.coupons) (χ : P.bare.W → R.FinLabel F) (σ : P.bare.W → ℕ) :
    let s := wholeSegment (P.graph.size_pos c)
    let χ₀ : (s.doublePattern []).Space → R.FinLabel F :=
      fun z => χ (rimDouble P.graph c z.1.1)
    couponPairing hγ R dec P κ F hF χ σ c =
      segPairing (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
        (fun a b e => R.B (R.incl F a) (R.incl F b) (R.incl F e))
        (fun a b e => R.B' (R.incl F a) (R.incl F b) (R.incl F e)) R.isRepresentative
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
        (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs
        P.colouring.outputs (fun _ => 1) (couponMate hγ R dec P κ F hF) c
        (s.innerFirst [] χ₀) (χ₀ (s.innerGap [] false (Fin.last s.size)))
        (List.ofFn (s.innerCells [] χ₀ (fun z => σ (rimDouble P.graph c z.1.1)) false))
        (List.ofFn (s.innerCells [] χ₀ (fun z => σ (rimDouble P.graph c z.1.1)) true)) := by
  intro s χ₀
  have h₀ : sheetCells P.graph c true χ σ = _ := sheetCells_eq_innerCells P.graph c χ σ false
  have h₁ : sheetCells P.graph c false χ σ = _ := sheetCells_eq_innerCells P.graph c χ σ true
  obtain ⟨hfirst, hlast⟩ := firstSide_lastSide_eq P.graph c χ
  rw [couponPairing, hfirst, hlast, h₀, h₁]

/-- **The kernel as a weight of the rim.** -/
theorem exists_hom_collarKernel_eq_rimWeight [Nonempty R.Label]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (htot : ∀ a, (∀ hi lo : R.Label, hi.1 = (P.colouring.degree a)⁻¹ → lo.1 = 1 →
        ∃! l, (arcSplit hγ R dec P a).hi l = hi ∧ (arcSplit hγ R dec P a).lo l = lo) ∧
      (∀ l, (arcSplit hγ R dec P a).q l ≫ (arcSplit hγ R dec P a).p l = 𝟙 _) ∧
      ∀ l l', l ≠ l' → (arcSplit hγ R dec P a).q l ≫ (arcSplit hγ R dec P a).p l' = 0)
    (c : Fin P.graph.coupons) [Subsingleton (Fin P.graph.coupons)]
    (ρ : PathDegree (((wholeSegment (P.graph.size_pos c)).doublePattern []).Space) G) :
    let s := wholeSegment (P.graph.size_pos c)
    let T := (s.doublePattern []).collarSystem id
    let at₀ : s.DoublePoint → P.bare.W := fun y => rimDouble P.graph c y
    (∀ v, colourDeg ρ T (s.edgePoint [] (.inl v)) = 1) →
    (∀ e j, colourDeg ρ T (s.innerSide [] ((j, .inr true), e) 2) =
      (bif e then P.colouring.inElem c j else P.colouring.outElem c j)⁻¹) →
    (∀ e j b, colourDeg ρ T (s.innerSide [] ((j, .inl b), e) (bif b then 2 else 0)) =
      bif b then (P.colouring.degree (sideArc P.graph c (!e) j))⁻¹ else 1) →
    ∀ f : (s.DoublePoint → R.Label) → (s.DoublePoint → ℕ) → k,
      ∃ h : ∀ c, rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
            (P.colouring.inputs c) ⟶
          rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.outputs c),
        ∀ (χ : P.bare.W → R.Label) (σ : P.bare.W → ℕ),
          (∀ d l, (χ (at₀ (s.innerSide [] d l).1.1)).1 = colourDeg ρ T (s.innerSide [] d l)) →
          (∀ d, σ (at₀ (s.innerMiddle [] d).1.1) < R.rank (χ (at₀ (s.innerSide [] d 0).1.1))
            (χ (at₀ (s.innerSide [] d 1).1.1)) (χ (at₀ (s.innerSide [] d 2).1.1))) →
          collarKernel T {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
              (fun a b e => Finset.range (R.rank a b e)) R.weight
              (PivotalCategoryB.categoryDim k (R.S 1))
              (fun μ ν => f
                (fun y => T.edgeCentres.piecewise μ (fun _ => Classical.arbitrary R.Label)
                  ((s.doublePattern []).outer y))
                fun y => T.faceCentres.piecewise ν (fun _ => Classical.arbitrary ℕ)
                  ((s.doublePattern []).outer y))
              (fun z => χ (at₀ z.1.1)) (fun z => σ (at₀ z.1.1)) =
            rimWeight hγ R dec { P with colouring := { P.colouring with hom := h } } χ σ := by
  intro s T at₀ hone hio hslit f
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = ((s.doublePattern []).collarSystem id).edgeCentres := ⟨_, rfl⟩
  have hside : ∀ d l, s.innerSide [] d l ∈ E₀ := fun d l => by
    rw [hE₀, s.mem_edgeCentres_iff []]
    exact Or.inr ⟨d, l, rfl⟩
  obtain ⟨F, hsub, h1, hinv⟩ := exists_subset_inv_mem
    (E₀.image (fun p => colourDeg ρ T p) ∪ Finset.univ.image fun a => (P.colouring.degree a)⁻¹)
  have hTF : ∀ p ∈ E₀, colourDeg ρ T p ∈ F := fun p hp =>
    hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have hFa : ∀ a, (P.colouring.degree a)⁻¹ ∈ F := fun a =>
    hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hF : ∀ κ : Choices hγ R dec P, ∀ a,
      (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F := fun κ a => by
    rw [(arcSplit hγ R dec P a).deg_hi, (arcSplit hγ R dec P a).deg_lo]
    exact ⟨hFa a, h1⟩
  obtain ⟨p₀, -⟩ := (R.isRepresentative 1).unit_mem rfl
  obtain ⟨a₀, ha₀, hlast⟩ :
      ∃ a₀ ∈ F, colourDeg ρ T (s.innerGap [] false (Fin.last s.size)) = a₀ := by
    refine ⟨_, ?_, rfl⟩
    cases (Fin.last s.size) using Fin.cases with
    | zero => exact hTF _ (hside _ _)
    | succ j => exact hTF _ (hside _ _)
  have helem : ∀ e j,
      (bif e then P.colouring.inElem c j else P.colouring.outElem c j)⁻¹ ∈ F := fun e j =>
    (congrArg (· ∈ F) (hio e j)).mp (hTF _ (hside _ _))
  have hrow : ∀ c', (∀ p ∈ P.colouring.outputs c', p.1⁻¹ ∈ F) ∧
      ∀ p ∈ P.colouring.inputs c', p.1⁻¹ ∈ F := fun c' => by
    obtain rfl := Subsingleton.elim c' c
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    · exact helem false j
    · exact helem true j
  let val := fun (κ : Choices hγ R dec P) (a : P.graph.Arc) =>
    PivotalCategoryB.categoryDim k (R.S 1) ^ 2 *
      (R.weight (upperAt hγ R dec P κ a) * R.weight (lowerAt hγ R dec P κ a))⁻¹
  choose fκ hfκ using fun κ : Choices hγ R dec P => exists_collarKernel_reps_eq_segPairing hγ R
    (cr := cr) [] s F h1 hinv ρ hone (hE₀ ▸ hTF) (PivotalCategoryB.categoryDim k (R.S 1))
    (PivotalCategoryB.categoryDim k (R.S 1) ^ 2 * ∏ a, val κ a)⁻¹
    (upperIn hγ R dec P κ F (hF κ)) (lowerIn hγ R dec P κ F (hF κ)) P.colouring.inputs
    P.colouring.outputs (fun c' => (hrow c').1) (fun c' => (hrow c').2) a₀ ha₀
    (fun e' j => sideArc P.graph c (!e') j) f
  obtain ⟨h, hh⟩ := exists_hom_couponHom_eq hγ R dec P (fun a => (htot a).2.1)
    (fun a => (htot a).2.2) F hF fκ
  refine ⟨h, fun χ σ hχ hσ => ?_⟩
  have hdslit : ∀ a b, (χ (slitSide P.graph a b)).1 =
      bif b then (P.colouring.degree a)⁻¹ else 1 := fun a b => by
    obtain ⟨c', j⟩ := a
    obtain rfl := Subsingleton.elim c' c
    exact (congrArg (fun p => (χ p).1) (rimDouble_slit P.graph c' j b true).symm).trans
      ((hχ _ _).trans (hslit true j b))
  choose κ hκ hκu using fun a => (htot a).1 _ _ (hdslit a true) (hdslit a false)
  let j₀ : R.FinLabel F := ⟨⟨1, h1⟩, p₀⟩
  let κ₀ : (s.doublePattern []).Space → R.FinLabel F := fun z => finLabel R F j₀ (χ (at₀ z.1.1))
  have hincl : ∀ d l, R.incl F (κ₀ (s.innerSide [] d l)) = χ (at₀ (s.innerSide [] d l).1.1) :=
    fun d l => by
      simp only [κ₀, finLabel, dif_pos (show (χ (at₀ (s.innerSide [] d l).1.1)).1 ∈ F from
        hχ d l ▸ hTF _ (hside d l))]
      rfl
  have hdeg : ∀ d l, _root_.StateSum.Graded.labelDeg F (κ₀ (s.innerSide [] d l)) =
      colourDeg ρ T (s.innerSide [] d l) := fun d l =>
    (congrArg Sigma.fst (hincl d l)).trans (hχ d l)
  have hupper : ∀ j b e', κ₀ (s.innerSide [] ((j, .inl b), e') (bif b then 2 else 0)) =
      bif b then upperIn hγ R dec P κ F (hF κ) (sideArc P.graph c (!e') j)
      else lowerIn hγ R dec P κ F (hF κ) (sideArc P.graph c (!e') j) := fun j b e' => by
    refine R.incl_injective F ((hincl _ _).trans ?_)
    refine (congrArg χ (rimDouble_slit P.graph c j b e')).trans ?_
    cases b
    exacts [(hκ _).2.symm, (hκ _).1.symm]
  have hout : dualRow (upperIn hγ R dec P κ F (hF κ)) (lowerIn hγ R dec P κ F (hF κ))
      ((P.colouring.outputs c).map (moveLabel 1)) =
        List.ofFn (s.innerRow [] (_root_.StateSum.Graded.labelDeg F) κ₀ false) := by
    simp only [FieldTheoryResults.SurgeryHQFT.Colouring.outputs, dualRow, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    refine Prod.ext ?_ (Prod.ext (hupper j true false).symm (hupper j false false).symm)
    exact (congrArg (·⁻¹) (one_mul _)).trans ((hio false j).symm.trans (hdeg _ _).symm)
  have hinp : dualRow (upperIn hγ R dec P κ F (hF κ)) (lowerIn hγ R dec P κ F (hF κ))
      ((P.colouring.inputs c).map (moveLabel 1)) =
        List.ofFn (s.innerRow [] (_root_.StateSum.Graded.labelDeg F) κ₀ true) := by
    simp only [FieldTheoryResults.SurgeryHQFT.Colouring.inputs, dualRow, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    refine Prod.ext ?_ (Prod.ext (hupper j true true).symm (hupper j false true).symm)
    exact (congrArg (·⁻¹) (one_mul _)).trans ((hio true j).symm.trans (hdeg _ _).symm)
  have hker := hfκ κ (couponMate hγ R dec { P with colouring := { P.colouring with hom := h } } κ
    F (hF κ)) (fun c' => by rw [← hh κ c']; rfl) c κ₀ (fun z => χ (at₀ z.1.1))
    (fun z => σ (at₀ z.1.1)) hincl hχ hσ hupper hout hinp hlast
  have hrim := rimWeight_eq_of_unique hγ R dec { P with colouring := { P.colouring with hom := h } }
    c κ F (hF κ) (fun j => helem true j) χ σ
    (fun b j m l l' hl => by
      have key : ∀ l l' : Fin 3, l < l' → ∃ o : Fin 3, o.succAbove 0 = l ∧ o.succAbove 1 = l' := by
        decide
      obtain ⟨o, rfl, rfl⟩ := key l l' hl
      have hs := rimDouble_innerSide P.graph c j m (!b) o
      rw [Bool.not_not] at hs
      exact hs ▸ (hχ _ o).symm ▸ hTF _ (hside _ o))
    (fun a => ⟨(hκ a).1.symm, (hκ a).2.symm⟩)
    (fun κ' h' => funext fun a => hκu a _ ⟨(h' a).1.symm, (h' a).2.symm⟩) j₀
  have hcuts : ((sheetCells P.graph c false χ σ).map fun y => R.weight y.cut).prod =
      ((List.ofFn (s.innerCells [] κ₀ (fun z => σ (at₀ z.1.1)) true)).map fun y =>
        R.weight (R.incl F y.cut)).prod := by
    refine (congrArg (fun l => (List.map (fun y : Cell R.Label ℕ => R.weight y.cut) l).prod)
      (sheetCells_eq_innerCells P.graph c χ σ true)).trans ?_
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      congrArg R.weight (hincl _ _).symm))
  have hpair := couponPairing_eq_segPairing hγ R dec
    { P with colouring := { P.colouring with hom := h } } κ F (hF κ) c
    (fun p => finLabel R F j₀ (χ p)) σ
  have hprod : ∏ a, val κ a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => mul_ne_zero
    (pow_ne_zero 2 hdim) (inv_ne_zero (mul_ne_zero
      (weight_ne_zero R hγ _) (weight_ne_zero R hγ _)))
  have halg : ∀ a p x y : k, a ≠ 0 → p ≠ 0 → (a ^ 2 * p)⁻¹ * x = a⁻¹ ^ 2 * y → x = p * y :=
    fun a p x y ha hp h => by
      field_simp at h
      linear_combination h
  exact (halg _ _ _ _ hdim hprod hker).trans ((congrArg (_ * ·)
    (congrArg₂ (· * ·) hpair.symm (congrArg (·⁻¹) hcuts.symm))).trans hrim.symm)

end FurtherProofs.HQFTComparison

end
