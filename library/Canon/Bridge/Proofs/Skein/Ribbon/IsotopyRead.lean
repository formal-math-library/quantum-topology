import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Bridge.Proofs.Skein.Ribbon.IsotopyMember
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.RibbonGraph.Family

/-!
# A step of isotopy read in space

During an interval of time in which the graphs of a step of isotopy are upright in one chart of
space, they are drawn by one smooth family of diagrams.  The arcs are read in space and extended
beyond their ends by Seeley's theorem, with the time as a parameter; the squares are cut off.

## Main results

* `RibbonSkein.OtherBridge.StepFamily.exists_family`: the family of diagrams.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonGraphB (det3 unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivative in the last variable of a map smooth on a strip. -/
theorem hasDerivAt_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set ℝ}
    {γ : ℝ × ℝ → X} (hγ : ContDiffOn ℝ ∞ γ (S ×ˢ univ)) {s : ℝ} (hs : s ∈ S) (x : ℝ) :
    HasDerivAt (fun y => γ (s, y)) (fderivWithin ℝ γ (S ×ˢ univ) (s, x) (0, 1)) x := by
  have h : HasFDerivWithinAt γ (fderivWithin ℝ γ (S ×ˢ univ) (s, x)) (S ×ˢ univ) (s, x) :=
    ((hγ (s, x) ⟨hs, mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact hasDerivWithinAt_univ.1
    (h.comp_hasDerivWithinAt x
        ((hasDerivWithinAt_const x univ s).prodMk (hasDerivWithinAt_id x univ))
      fun y _ => ⟨hs, mem_univ _⟩)

namespace StepFamily

variable {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (F : StepFamily T)

/-- The framed points of a strand, as a family. -/
def band : T.1.Strand → ℝ × ℝ → TangentBundle (𝓡 3) M := Sum.elim F.loop F.edge

/-- The framed points of a strand of a member are those of the family. -/
theorem band_member (s : ℝ) (e : T.1.Strand) (t : ℝ) :
    (F.member s).1.band e t = F.band e (s, t) := by
  cases e <;> rfl

variable {φ : SpaceChart o} {a b : ℝ}

/-- The strands and band vectors read in space, as families on an interval of time. -/
theorem exists_read_family (hab : a < b) (h : ∀ s ∈ Icc a b, IsUprightIn φ (F.member s))
    (e : T.1.Strand) :
    ∃ γ β : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ γ (Icc a b ×ˢ univ) ∧
      ContDiffOn ℝ ∞ β (Icc a b ×ˢ univ) ∧
      (e.isLeft = true → ∀ s ∈ Icc a b, Function.Periodic (fun x => γ (s, x)) 1 ∧
        Function.Periodic (fun x => β (s, x)) 1) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ T.1.domain e, γ (s, t) = φ.inv (F.band e (s, t)).proj ∧
        β (s, t) = φ.pull (F.band e (s, t)).proj (F.band e (s, t)).2 := by
  rcases e with i | i
  · have hr : ContDiffOn ℝ ∞ (φ.read ∘ F.loop i) (Icc a b ×ˢ univ) :=
      contMDiffOn_iff_contDiffOn.1 (φ.contMDiffOn_read.comp (F.smooth_loop i).contMDiffOn
        fun p hp => (h p.1 hp.1).subset_image
          (curve_mem_image (T := F.member p.1) (Sum.inl i) (mem_univ p.2)))
    refine ⟨fun p => (φ.read (F.loop i p)).1, fun p => (φ.read (F.loop i p)).2, hr.fst, hr.snd,
      fun _ s _ => ?_, fun s _ t _ => ⟨rfl, rfl⟩⟩
    have hper : ∀ x, F.loop i (s, x + 1) = F.loop i (s, x) :=
      (F.member s).1.isFramedLinkBand.periodic i
    exact ⟨fun x => by simp only [hper], fun x => by simp only [hper]⟩
  · have hr : ContDiffOn ℝ ∞ (φ.read ∘ F.edge i) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      contMDiffOn_iff_contDiffOn.1 (φ.contMDiffOn_read.comp
        ((F.smooth_edge i).mono (prod_mono (subset_univ _) subset_rfl))
        fun p hp => (h p.1 hp.1).subset_image
          (curve_mem_image (T := F.member p.1) (Sum.inr i) hp.2))
    obtain ⟨g, hg, hge⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (convex_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.2 hab) isClosed_Icc zero_lt_one hr
    refine ⟨fun p => (g p).1, fun p => (g p).2, hg.fst, hg.snd, fun hl => by simp at hl,
      fun s hs t ht => ?_⟩
    exact ⟨congrArg Prod.fst (hge s hs t ht), congrArg Prod.snd (hge s hs t ht)⟩

/-- The squares read in space and cut off, as a family on an interval of time. -/
theorem exists_plaque_family (h : ∀ s ∈ Icc a b, IsUprightIn φ (F.member s))
    (c : Fin T.1.numCoupons) :
    ∃ K : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
      ∀ s ∈ Icc a b, ∀ q ∈ unitSquare, K (s, q) = φ.inv (F.coupon c (s, q)) := by
  set O : Set (ℝ × (ℝ × ℝ)) := F.coupon c ⁻¹' φ.image with hOdef
  have hO : IsOpen O := φ.isOpen_image.preimage (F.smooth_coupon c).continuous
  have hK : IsCompact (Icc a b ×ˢ unitSquare) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨W, hW, hKW, hWO⟩ := exists_open_between_and_isCompact_closure hK hO
    fun p hp => (h p.1 hp.1).subset_image (coupon_mem_image (T := F.member p.1) c hp.2)
  obtain ⟨χ, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × (ℝ × ℝ))
    (isClosed_compl_iff.2 hW) hK.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  refine ⟨fun p => χ p • (φ.inv ∘ F.coupon c) p, contDiff_iff_contDiffAt.2 fun p => ?_,
    fun s hs q hq => ?_⟩
  · by_cases hp : p ∈ O
    · exact χ.contMDiff.contDiff.contDiffAt.smul (F.contDiffAt_inv_coupon φ c hp)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      have hp' : p ∈ (closure W)ᶜ := fun h' => hp (hWO.1 h')
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'] with p' hp''
      have h0 : χ p' = 0 := hχ.1 fun h' => hp'' (subset_closure h')
      simp [h0]
  · have h1 : χ (s, q) = 1 := hχ.2.1 ⟨hs, hq⟩
    simp [h1]

/-- **One family of diagrams draws the graphs of an interval of time in a chart.** -/
theorem exists_family (hab : a < b) (h : ∀ s ∈ Icc a b, IsUprightIn φ (F.member s)) :
    ∃ G : RibbonGraphB.Diagram.Family (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
        RibbonGraphB.Boundary.empty (Icc (0 : ℝ) 1),
      ∀ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hs : a + r * (b - a) ∈ Icc a b),
        ∃ L : Lift φ (F.member (a + r * (b - a))), L.diagram (h _ hs) = G.diagram r hr := by
  choose γ β hγ hβ hper heq using F.exists_read_family hab h
  choose K hK hKeq using F.exists_plaque_family h
  have heq' : ∀ s ∈ Icc a b, ∀ (e : T.1.Strand), ∀ t ∈ T.1.domain e,
      γ e (s, t) = φ.inv ((F.member s).1.curve e t) ∧
        β e (s, t) = φ.pull ((F.member s).1.curve e t) ((F.member s).1.band e t).2 := by
    intro s hs e t ht
    show γ e (s, t) = φ.inv ((F.member s).1.band e t).proj ∧
      β e (s, t) = φ.pull ((F.member s).1.band e t).proj ((F.member s).1.band e t).2
    rw [F.band_member]
    exact heq e s hs t ht
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  set ν : T.1.Strand → ℝ × ℝ → ℝ × ℝ × ℝ := fun e p =>
    RibbonGraphB.cross3 (fderivWithin ℝ (γ e) S p (0, 1)) (β e p) with hν
  have hνs : ∀ e, ContDiffOn ℝ ∞ (ν e) S := fun e =>
    (RibbonGraphB.ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn
      ((((hγ e).fderivWithin hu le_rfl).clm_apply contDiffOn_const).prodMk (hβ e))
  have hderiv : ∀ e, ∀ s ∈ Icc a b, ∀ x,
      deriv (fun y => γ e (s, y)) x = fderivWithin ℝ (γ e) S (s, x) (0, 1) :=
    fun e s hs x => (hasDerivAt_slice (hγ e) hs x).deriv
  have hlift : ∀ s ∈ Icc a b, ∃ L : Lift φ (F.member s),
      L.strand = (fun e x => γ e (s, x)) ∧ L.framing = (fun e x => ν e (s, x)) ∧
        L.plaque = fun c q => K c (s, q) := by
    intro s hs
    have hin : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiffOn ℝ ∞ f S → ContDiff ℝ ∞ fun x => f (s, x) :=
      fun hf => hf.comp_contDiff (contDiff_prodMk_right s) fun x => ⟨hs, mem_univ _⟩
    have hframe : ∀ (i : Fin T.1.numLoops) (x : ℝ),
        ν (Sum.inl i) (s, x + 1) = ν (Sum.inl i) (s, x) := by
      intro i x
      simp only [hν]
      rw [← hderiv (Sum.inl i) s hs (x + 1), ← hderiv (Sum.inl i) s hs x,
        ← deriv_comp_add_const (fun y => γ (Sum.inl i) (s, y)) 1 x,
        show β (Sum.inl i) (s, x + 1) = β (Sum.inl i) (s, x) from
          (hper (Sum.inl i) rfl s hs).2 x]
      exact congrArg (RibbonGraphB.cross3 · _)
        (congrArg (deriv · x) (funext (hper (Sum.inl i) rfl s hs).1))
    refine ⟨{
      strand := fun e x => γ e (s, x)
      framing := fun e x => ν e (s, x)
      plaque := fun c q => K c (s, q)
      strand_contDiff := fun e => hin (hγ e)
      framing_contDiff := fun e => hin (hνs e)
      plaque_contDiff := fun c => (hK c).comp (contDiff_prodMk_right s)
      periodic := fun i => ⟨(hper (Sum.inl i) rfl s hs).1, fun x => ?_⟩
      strand_eq := fun e t ht => (heq' s hs e t ht).1
      positive := fun e t ht => ?_
      plaque_eq := fun c q hq => hKeq c s hs q hq }, rfl, rfl, rfl⟩
    · exact hframe i x
    · obtain ⟨L₀⟩ := exists_lift (φ := φ) (h s hs).subset_image
      have hd : deriv (fun y => γ e (s, y)) t = deriv (L₀.strand e) t := by
        rw [← ((hasDerivAt_slice (hγ e) hs t).differentiableAt).derivWithin
            (uniqueDiffOn_domain (T := F.member s) e t ht),
          ← ((L₀.strand_contDiff e).differentiable (by simp) t).derivWithin
            (uniqueDiffOn_domain (T := F.member s) e t ht)]
        exact derivWithin_congr
          (fun y hy => (heq' s hs e y hy).1.trans (L₀.strand_eq e y hy).symm)
          ((heq' s hs e t ht).1.trans (L₀.strand_eq e t ht).symm)
      have hp := L₀.positive e t ht
      show 0 < det3 (deriv (fun y => γ e (s, y)) t) _
        (RibbonGraphB.cross3 (fderivWithin ℝ (γ e) S (s, t) (0, 1)) (β e (s, t)))
      rw [← hderiv e s hs t, (heq' s hs e t ht).2]
      refine RibbonGraphB.det3_cross3_pos ?_
      rw [hd]
      refine linearIndependent_of_det3_ne_zero (b := L₀.framing e t) fun h0 => hp.ne' ?_
      simp only [det3] at h0 ⊢
      linarith
  have hA : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → a + r * (b - a) ∈ Icc a b := fun {r} hr =>
    ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have hτ : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W],
      ContDiff ℝ ∞ fun p : ℝ × W => (a + p.1 * (b - a), p.2) := fun {W} _ _ =>
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ => (a + p.1 * (b - a), p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) S :=
    fun p hp => ⟨hA hp.1, mem_univ _⟩
  let G : RibbonGraphB.Diagram.Family (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
      RibbonGraphB.Boundary.empty (Icc (0 : ℝ) 1) :=
    { graph := graphOf T
      colouring := colouringOf T
      strand := fun r p => γ ((ribbonIndex T).symm r) (a + p.1 * (b - a), p.2)
      framing := fun r p => ν ((ribbonIndex T).symm r) (a + p.1 * (b - a), p.2)
      plaque := fun c p => K c (a + p.1 * (b - a), p.2)
      strand_contDiffOn := fun r => (hγ _).comp hτ.contDiffOn hmaps
      framing_contDiffOn := fun r => (hνs _).comp hτ.contDiffOn hmaps
      plaque_contDiffOn := fun c => ((hK c).comp hτ).contDiffOn
      exists_diagram := fun r hr => by
        obtain ⟨L, h1, h2, h3⟩ := hlift _ (hA hr)
        refine ⟨L.diagram (h _ (hA hr)), ?_⟩
        show RibbonGraphB.Shape.mk (graphOf T) (colouringOf T) (fun r => L.strand _)
          (fun r => L.framing _) L.plaque = _
        rw [h1, h2, h3]
        rfl }
  refine ⟨G, fun r hr hs => ?_⟩
  obtain ⟨L, h1, h2, h3⟩ := hlift _ hs
  refine ⟨L, G.eq_diagram hr ?_⟩
  show RibbonGraphB.Shape.mk (graphOf T) (colouringOf T) (fun r => L.strand _)
    (fun r => L.framing _) L.plaque = _
  rw [h1, h2, h3]
  rfl

end StepFamily

end RibbonSkein.OtherBridge
