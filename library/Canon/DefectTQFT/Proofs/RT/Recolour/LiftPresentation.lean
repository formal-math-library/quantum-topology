/-
Surgery presentations lifted along a fully faithful functor strict on objects.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftColours
import Canon.Lemmas.CGP.SurgeryChart
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.StandardForms.SkeinBaseChange.LegColours

/-!
# Surgery presentations lifted along an equivalence strict on objects

Let `G : B ⥤ C` be fully faithful, strict on objects and surjective on them, and `T` a graph
coloured by `B`.  A surgery presentation of the graph with the colours carried to `C` is carried
from one of `T`: a ribbon takes the colour that `T` has at its image, which is one colour along
the ribbon, and a coupon then has the bases of the coupon of `T` at its image, so its morphism.

## Main results

* `DefectTQFT.RT.Recolour.exists_liftPresentation`: presentations lift.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Metric
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsStrictOnObjects mapFigure mapPt shapePoints shapeFigure
  shapeFigure_shape isSpaceChart_drawing strand_mem_shapePoints plaque_mem_shapePoints)
open StandardForms.SkeinBaseChange (hasLegs_shape baseColour_eq_of_signedLeg
  map_signedLeg_eq_of_image_on)

noncomputable section

universe v u v' u'

namespace DefectTQFT.RT.Recolour

variable {B : Type u} [Category.{v} B] {C : Type u'} [Category.{v'} C] {G : B ⥤ C}

/-- Arrows with the same objects and the same image along a faithful functor are equal. -/
theorem arrow_eq_of_mapArrow [G.Faithful] {a b : Arrow B} (hl : a.left = b.left)
    (hr : a.right = b.right) (h : G.mapArrow.obj a = G.mapArrow.obj b) : a = b := by
  obtain ⟨X, Y, f⟩ := a
  obtain ⟨X', Y', f'⟩ := b
  obtain rfl : X = X' := hl
  obtain rfl : Y = Y' := hr
  exact congrArg Arrow.mk (G.map_injective ((Arrow.mk_inj _ _).1 h))

variable [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory B] [RightRigidCategory B] in
/-- A ribbon does not meet the full curve of another ribbon which is an annulus. -/
theorem strand_ne_strand {A A' : Boundary C} (Λ : Diagram A A') {r ρ : Fin Λ.graph.ribbons}
    (hann : Λ.graph.annular ρ = true) (hne : r ≠ ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Λ.strand r s ≠ Λ.strand ρ t := by
  intro h
  have hfr : Λ.strand ρ (Int.fract t) = Λ.strand ρ t := by
    have h1 := (Λ.annular_periodic ρ hann).1.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  exact hne (Λ.strand_injective r ρ s _ hs ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    (h.trans hfr.symm)).1

omit [MonoidalCategory B] [RightRigidCategory B] in
/-- A coupon does not meet the full curve of an annulus. -/
theorem plaque_ne_strand {A A' : Boundary C} (Λ : Diagram A A') {c : Fin Λ.graph.coupons}
    {ρ : Fin Λ.graph.ribbons} (hann : Λ.graph.annular ρ = true) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (t : ℝ) : Λ.plaque c q ≠ Λ.strand ρ t := by
  intro h
  have hfr : Λ.strand ρ (Int.fract t) = Λ.strand ρ t := by
    have h1 := (Λ.annular_periodic ρ hann).1.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  obtain ⟨e, top, hb, -, -⟩ := Λ.strand_plaque ρ c _ q
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hq (hfr.trans h.symm)
  exact Λ.graph.annular_not_leg ρ e c top hann hb

/-- In a connected space a set of a finite disjoint closed cover which has a point has all
points. -/
theorem mem_of_isClosed_disjoint_cover {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Finite ι] {K : ι → Set X} (hK : ∀ i, IsClosed (K i))
    (hcov : ∀ x, ∃ i, x ∈ K i) (hdis : ∀ x i j, x ∈ K i → x ∈ K j → i = j) {x : X} {i : ι}
    (hx : x ∈ K i) (y : X) : y ∈ K i := by
  have hopen : IsOpen (K i) := by
    have h : K i = (⋃ j ∈ ({i}ᶜ : Set ι), K j)ᶜ := Set.ext fun z => by
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop, not_exists, not_and]
      refine ⟨fun hz j hj hzj => hj (hdis z j i hzj hz), fun hz => ?_⟩
      obtain ⟨j, hj⟩ := hcov z
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (hz j hji)
    rw [h]
    exact ((Set.toFinite _).isClosed_biUnion fun j _ => hK j).isOpen_compl
  exact (IsClopen.eq_univ ⟨hK i, hopen⟩ ⟨x, hx⟩).symm ▸ mem_univ y

variable [G.Full] [G.Faithful]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}

/-- **Surgery presentations lift.** -/
theorem exists_liftPresentation (hG : IsStrictOnObjects G) (hσ : Function.Surjective G.obj)
    (T : InManifold B o) {T' : InManifold C o} (hT' : T'.figure = mapFigure G T.figure)
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T') :
    ∃ (col : Fin Λ.graph.ribbons → B) (hcol : ∀ r, G.obj (col r) = Λ.colouring.ribbon r)
      (hfree : ∀ b, Λ.graph.IsFree b → ∀ top,
        ∀ a ∈ (if top then (Boundary.empty : Boundary B) else Boundary.empty).pts,
        (a.1.1, a.1.2, level top) = Λ.strand b.1 (level b.2) → col b.1 = a.2.2.1),
      CGP.IsSurgeryPresentation Tb φ
        (liftDiagram hG Λ col hcol (empty_pts_eq_image (F := G)) (empty_pts_eq_image (F := G))
          hfree) κ T := by
  classical
  obtain ⟨hφ, hκ, hann, hfig⟩ := h
  rw [hT'] at hfig
  let ψ : ℝ × ℝ × ℝ → M := φ ∘ CGP.sphereChart
  let A : Set (ℝ × ℝ × ℝ) := {p | ∀ i t, p ≠ Λ.strand (κ i) t}
  have hcompl : ∀ p ∈ A, CGP.sphereChart p ∈ L.complement := fun p hp =>
    CGP.sphereChart_mem_complement_of_forall_ne (fun i => (hann i).2.2) hp
  have hψA : ∀ p ∈ A, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p := fun p hp =>
    (CGP.contMDiffAt_comp_sphereChart hφ (hcompl p hp)).1.mdifferentiableAt (by simp)
  have hψi : InjOn ψ A := fun p hp q hq e =>
    CGP.sphereChart_injective (hφ.injOn (hcompl p hp) (hcompl q hq) e)
  have hsA : ∀ r, (∀ i, κ i ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand r s ∈ A :=
    fun r hr s hs i t => strand_ne_strand Λ (hann i).1 (hr i).symm hs t
  have hfree : ∀ (col : Fin Λ.graph.ribbons → B) b, Λ.graph.IsFree b → ∀ top,
      ∀ a ∈ (if top then (Boundary.empty : Boundary B) else Boundary.empty).pts,
      (a.1.1, a.1.2, level top) = Λ.strand b.1 (level b.2) → col b.1 = a.2.2.1 := by
    intro col b _ top a ha
    cases top <;> exact ha.elim
  -- the graph has a drawing as soon as it is not empty
  have hP : T.strands.Nonempty ∨ T.coupons.Nonempty → ∃ P : InManifold.Drawing B o, P.graph = T := by
    intro hne
    refine T.eq_void_or_exists_graph_eq.resolve_left fun hv => ?_
    rw [hv] at hne
    simp [InManifold.void] at hne
  -- over a point of a ribbon off the link there is a point of the graph
  have hover : ∀ r, (∀ i, κ i ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), ∀ c : ℝ,
      ∃ X, G.obj X = Λ.colouring.ribbon r ∧
        (⟨ψ (Λ.strand r s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (Λ.strand r s)
            ((a * outward (Λ.graph.dir r)) • deriv (Λ.strand r) s),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (Λ.strand r s)
            (b • Λ.framing r s + c • deriv (Λ.strand r) s), X⟩ :
          Σ x : M, TangentSpace I x × TangentSpace I x × B) ∈ T.strands := by
    intro r hr s hs a ha b hb c
    obtain ⟨⟨x, τ, ν, X⟩, hz, e⟩ := (congrArg Prod.fst hfig).ge (mem_image_of_mem _
      (show (Λ.strand r s, (a * outward (Λ.graph.dir r)) • deriv (Λ.strand r) s,
        b • Λ.framing r s + c • deriv (Λ.strand r) s, Λ.colouring.ribbon r) ∈
          {z ∈ Λ.figure.1 | ∀ i t, z.1 ≠ Λ.strand (κ i) t} from
        ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hsA r hr s hs⟩))
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    simp only [heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, hX⟩ := e
    exact ⟨X, hX, hz⟩
  -- a point of the graph has one colour, and it is one along a ribbon
  have hconst : ∀ r, (∀ i, κ i ≠ r) → ∀ z ∈ T.strands, ∀ z' ∈ T.strands, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, z.1 = ψ (Λ.strand r s) → z'.1 = ψ (Λ.strand r s') →
      z.2.2.2 = z'.2.2.2 := by
    intro r hr z hz z' hz' s hs s' hs' e e'
    obtain ⟨P, rfl⟩ := hP (Or.inl ⟨z, hz⟩)
    let K : Fin P.diagram.graph.ribbons → Set (Icc (0 : ℝ) 1) := fun i =>
      (fun x : Icc (0 : ℝ) 1 => ψ (Λ.strand r x)) ⁻¹' (P.chart '' (P.diagram.strand i '' Icc 0 1))
    have hcont : Continuous fun x : Icc (0 : ℝ) 1 => ψ (Λ.strand r x) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      exact ContinuousAt.comp (f := fun y : Icc (0 : ℝ) 1 => Λ.strand r y)
        (hψA _ (hsA r hr x x.2)).continuousAt
        ((Λ.strand_contDiff r).continuous.comp continuous_subtype_val).continuousAt
    have hmemN : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, P.diagram.strand i x ∈ P.nhd := fun i x hx =>
      P.support_subset_nhd (strand_mem_shapePoints (S := P.diagram.shape) i hx)
    have hclosed : ∀ i, IsClosed (K i) := fun i => IsClosed.preimage hcont <|
      ((isCompact_Icc.image (P.diagram.strand_contDiff i).continuous).image_of_continuousOn
        (P.contMDiffOn_chart.continuousOn.mono (image_subset_iff.2 (hmemN i)))).isClosed
    have hdis : ∀ x i j, x ∈ K i → x ∈ K j → i = j := by
      rintro x i j ⟨_, ⟨a, ha, rfl⟩, h1⟩ ⟨_, ⟨b, hb, rfl⟩, h2⟩
      exact (P.diagram.strand_injective i j a b ha hb
        (P.injOn_chart (hmemN i a ha) (hmemN j b hb) (h1.trans h2.symm))).1
    have hcov : ∀ x, ∃ i, x ∈ K i := by
      intro x
      obtain ⟨X, -, hX⟩ := hover r hr x x.2 1 one_pos 1 one_pos 0
      obtain ⟨_, ⟨i, t, ht, α, -, β, -, γ, rfl⟩, he⟩ := hX
      exact ⟨i, _, mem_image_of_mem _ ht, congrArg Sigma.fst he⟩
    obtain ⟨_, ⟨i, t, ht, α, -, β, -, γ, rfl⟩, rfl⟩ := hz
    obtain ⟨_, ⟨j, t', ht', α', -, β', -, γ', rfl⟩, rfl⟩ := hz'
    obtain rfl : i = j := hdis ⟨s', hs'⟩ i j
      (mem_of_isClosed_disjoint_cover hclosed hcov hdis (x := ⟨s, hs⟩)
        ⟨_, mem_image_of_mem _ ht, e⟩ _) ⟨_, mem_image_of_mem _ ht', e'⟩
    rfl
  -- the colours
  choose X hXG hXT using fun r (hr : ∀ i, κ i ≠ r) =>
    hover r hr 0 (left_mem_Icc.2 zero_le_one) 1 one_pos 1 one_pos 0
  let col : Fin Λ.graph.ribbons → B := fun r =>
    if hr : ∀ i, κ i ≠ r then X r hr else (hσ (Λ.colouring.ribbon r)).choose
  have hcol : ∀ r, G.obj (col r) = Λ.colouring.ribbon r := fun r => by
    by_cases hr : ∀ i, κ i ≠ r
    · rw [show col r = X r hr from dif_pos hr]
      exact hXG r hr
    · rw [show col r = (hσ (Λ.colouring.ribbon r)).choose from dif_neg hr]
      exact (hσ (Λ.colouring.ribbon r)).choose_spec
  let Λ' := liftDiagram hG Λ col hcol (empty_pts_eq_image (F := G)) (empty_pts_eq_image (F := G))
    (hfree col)
  have hcolT : ∀ r, (∀ i, κ i ≠ r) → ∀ z ∈ T.strands, ∀ s ∈ Icc (0 : ℝ) 1,
      z.1 = ψ (Λ.strand r s) → z.2.2.2 = col r := fun r hr z hz s hs e => by
    rw [show col r = X r hr from dif_pos hr]
    exact hconst r hr z hz _ (hXT r hr) s hs 0 (left_mem_Icc.2 zero_le_one) e rfl
  have hstrands : T.strands =
      (Figure.image I ψ ({w ∈ Λ'.figure.1 | w.1 ∈ A}, Λ'.figure.2)).1 := by
    refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hA⟩, e⟩ :=
        (congrArg Prod.fst hfig).le (mem_image_of_mem _ hz)
      have hr : ∀ i, κ i ≠ r := by
        rintro i rfl
        exact hA i s rfl
      obtain ⟨x, τ, ν, Y⟩ := z
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      simp only [heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      refine ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hsA r hr s hs⟩, ?_⟩
      obtain rfl : Y = col r := hcolT r hr _ hz s hs rfl
      rfl
    · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hA⟩, rfl⟩
      have hr : ∀ i, κ i ≠ r := by
        rintro i rfl
        exact hA i s rfl
      obtain ⟨Y, -, hz⟩ := hover r hr s hs a ha b hb c
      obtain rfl : Y = col r := hcolT r hr _ hz s hs rfl
      exact hz
  have hlift : ∀ c : Fin Λ.graph.coupons,
      G.mapArrow.obj (Arrow.mk (Λ'.colouring.coupon c)) = Arrow.mk (Λ.colouring.coupon c) := by
    intro c
    show Arrow.mk (G.map (G.preimage _)) = _
    refine (congrArg Arrow.mk (G.map_preimage _)).trans (Arrow.ext ?_ ?_ rfl)
    · exact (hG.obj_baseColour Λ.graph col c false).trans
        (congrArg (Λ.graph.baseColour · c false) (funext hcol))
    · exact (hG.obj_baseColour Λ.graph col c true).trans
        (congrArg (Λ.graph.baseColour · c true) (funext hcol))
  -- a coupon of the graph over a coupon has its bases
  have harrow : ∀ (c : Fin Λ.graph.coupons), ∀ w ∈ T.coupons,
      IsSameCoupon (ψ ∘ unitSquare.domRestrict (Λ.plaque c)) w.1 →
      G.mapArrow.obj w.2 = Arrow.mk (Λ.colouring.coupon c) →
      w.2 = Arrow.mk (Λ'.colouring.coupon c) := by
    intro c w hw hsame hG'
    obtain ⟨P, rfl⟩ := hP (Or.inr ⟨w, hw⟩)
    obtain ⟨_, ⟨c', rfl⟩, h2, hs'⟩ := hw
    have hchart := isSpaceChart_drawing P
    have hlegs := fun top => map_signedLeg_eq_of_image_on (I := I) (ψ := ψ) (ψ' := P.chart)
      (hasLegs_shape Λ') (hasLegs_shape P.diagram) (c := c) (c' := c')
      (hsame.trans hs'.symm) (A := A)
      (fun q hq i t => plaque_ne_strand Λ (hann i).1 hq t)
      (fun top b hb s hs => hsA b.1
        (fun i e => Λ.graph.annular_not_leg b.1 b.2 c top (e ▸ (hann i).1) hb) s hs)
      hψi (P.injOn_chart.mono P.support_subset_nhd)
      (P.contMDiffOn_chart.continuousOn.mono P.support_subset_nhd)
      (fun q hq => hψA _ fun i t => plaque_ne_strand Λ (hann i).1 hq t)
      (fun q hq => ⟨hchart.mdifferentiableAt (P.support_subset_nhd
          (plaque_mem_shapePoints (S := P.diagram.shape) c' hq)),
        (hchart.bijective_mfderiv (P.support_subset_nhd
          (plaque_mem_shapePoints (S := P.diagram.shape) c' hq))).injective⟩)
      (U := univ) (fun _ _ => Filter.Eventually.of_forall fun _ => trivial)
      (fun z hz _ => hstrands.ge hz) (fun z hz _ => hstrands.le hz) top
    refine arrow_eq_of_mapArrow ?_ ?_ (hG'.trans (hlift c).symm)
    · rw [h2]
      exact baseColour_eq_of_signedLeg (hlegs false)
    · rw [h2]
      exact baseColour_eq_of_signedLeg (hlegs true)
  refine ⟨col, hcol, hfree col, hφ, hκ, hann, Prod.ext hstrands (Set.ext fun w => ⟨?_, ?_⟩)⟩
  · intro hw
    obtain ⟨_, ⟨c, rfl⟩, h2, hs⟩ := (congrArg Prod.snd hfig).le (mem_image_of_mem _ hw)
    exact ⟨_, ⟨c, rfl⟩, harrow c w hw hs h2, hs⟩
  · rintro ⟨_, ⟨c, rfl⟩, h2, hs⟩
    obtain ⟨v, hv, e⟩ := (congrArg Prod.snd hfig).ge
      (show (w.1, Arrow.mk (Λ.colouring.coupon c)) ∈
        (Figure.image I ψ ({z ∈ Λ.figure.1 | ∀ i t, z.1 ≠ Λ.strand (κ i) t}, Λ.figure.2)).2 from
        ⟨_, ⟨c, rfl⟩, rfl, hs⟩)
    obtain ⟨h1, h3⟩ := Prod.mk.inj e
    obtain rfl : w = v :=
      Prod.ext h1.symm (h2.trans (harrow c v hv (h1.symm ▸ hs) h3).symm)
    exact hv

end DefectTQFT.RT.Recolour

end
