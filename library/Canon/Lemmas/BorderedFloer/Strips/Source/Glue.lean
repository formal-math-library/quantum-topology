/-
The sources of nearby curves are the deformed source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Mathlib.Topology.Metrizable.Urysohn

/-!
# From pieces to a homeomorphism of sources

Given, for curves whose tautological maps converge, lifts of the deformed maps on a closed
neighbourhood of the points where single points are not decided by their values, the lift extends
by the single points to the whole source; for late curves it is a homeomorphism, and its values
converge to those of the limit curve.  Where the tuples converge only over part of the disc the
same holds
on closed parts of the source.

## Main results

* `BorderedFloer.Strips.IsApproximationOn.exists_transfer_on`.
* `BorderedFloer.Strips.IsApproximationOn.exists_transfer`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- For small parameters the completed deformed map is continuous and has as many points over all
but finitely many points of the strip as there are punctures at the lower end. -/
theorem DeformationData.eventually_continuous_completion_deform {X : Type*} [TopologicalSpace X]
    [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {P Q : Set X}
    (hv : IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), Continuous (completion (D.deform b) P Q) ∧ ∃ B : Set ℂ,
      B.Finite ∧ ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c ∉ B →
        {r | r ∉ P ∪ Q ∧ D.deform b r = c}.ncard = P.ncard := by
  filter_upwards [D.eventually_exists_adapted hv] with b hb
  obtain ⟨C, hC1, hC2⟩ := hb
  have hs : @BorderedRiemannSurface X _ C :=
    @BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC1
  obtain ⟨d, hd, -, -, -, B, hB, hBd⟩ := @IsStripMap.exists_degree X _ C _ _ _ hC2 hs _
  exact ⟨@IsStripMap.continuous_completion X _ C _ _ _ hC2 hs, B, hB,
    fun c hc hcB => (hBd c hc hcB).trans hd.symm⟩

namespace IsApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **The transfer on a part.**  Where tuples converge only over part of the disc, lifts on a
closed neighbourhood of the exceptional points extend by single points to closed sets of the
source, which may grow with the index, as long as single points are also decided near the
remaining points; exceptional points that stay away from these sets need no lifts. -/
theorem exists_transfer_on
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {S V : Set X} (hV : IsClosed V) {A : ℕ → Set X}
    (hSV : ∀ q ∈ S, V ∈ 𝓝 q ∨ ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, a.2 ∉ A a.1)
    (hsimple : ∀ q ∉ S, IsSimplePoint (completion v Pm Pp) q)
    (hsep : ∀ q ∉ S, ∀ r, completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    (hcentre : ∀ i, ∀ q ∈ (D.disc i).source, D.disc i q = 0 → q ∈ S)
    {Ψ : ∀ n, X → Xn n}
    (hΨ : ∀ᶠ n in atTop, ContinuousOn (Ψ n) V ∧ InjOn (Ψ n) V ∧ ∀ r ∈ V,
      completion (vn n) (Pmn n) (Ppn n) (Ψ n r) = completion (D.deform (b n)) Pm Pp r)
    (hlim : ∀ r ∈ V, Tendsto (fun a : ℕ × X => un a.1 (Ψ a.1 a.2)) (atTop ×ˢ 𝓝[V] r) (𝓝 (u r)))
    (hAc : ∀ᶠ n in atTop, IsClosed (A n))
    (hend : ∀ r₀, completion v Pm Pp r₀ ∉ O → ∀ N ∈ 𝓝 (u r₀), ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∃! q,
        completion (vn a.1) (Pmn a.1) (Ppn a.1) q = completion (D.deform (b a.1)) Pm Pp a.2 ∧
          un a.1 q ∈ N') :
    ∃ Φ : ∀ n, X → Xn n,
      (∀ᶠ n in atTop, ContinuousOn (Φ n) (A n) ∧ InjOn (Φ n) (A n) ∧ EqOn (Φ n) (Ψ n) V ∧
        ∀ r ∈ A n,
          completion (vn n) (Pmn n) (Ppn n) (Φ n r) = completion (D.deform (b n)) Pm Pp r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2))
        (atTop ×ˢ 𝓝 r ⊓ 𝓟 {a : ℕ × X | a.2 ∈ A a.1}) (𝓝 (u r)) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hv := hA.isStripMap
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hvn := fun n => (hA.curves n).isStripMap
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable H.Surface
  let : MetricSpace H.Surface := TopologicalSpace.metrizableSpaceMetric H.Surface
  set fn : ∀ n, Xn n → ℂ := fun n => completion (vn n) (Pmn n) (Ppn n)
  set f : X → ℂ := completion v Pm Pp
  set g : ℕ → X → ℂ := fun n => completion (D.deform (b n)) Pm Pp
  have hunif : ∀ {L : Set X} {P : ℕ → X → Prop}, IsCompact L →
      (∀ r ∈ L, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, P a.1 a.2) → ∀ᶠ n in atTop, ∀ r ∈ L, P n r := by
    intro L P hL h
    refine hL.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ r ∈ s, P n r)
      (.of_forall fun n r hr => hr.elim) (fun s t hst h' => h'.mono fun n hn r hr => hn r (hst hr))
      (fun s t hs ht => (hs.and ht).mono fun n hn r hr => hr.elim (hn.1 r) (hn.2 r)) fun r hr => ?_
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (h r hr)
    exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn a ha => hab hn ha⟩
  have hfc : ∀ n, Continuous (fn n) := fun n => (hvn n).continuous_completion
  have huc : ∀ n, Continuous (un n) := fun n => (hA.curves n).continuous.1
  have hsingle : ∀ r₀ ∉ S, ∀ N ∈ 𝓝 (u r₀), ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 →
        ∃! q, fn a.1 q = g a.1 a.2 ∧ un a.1 q ∈ N' := fun r₀ hr₀ N hN => by
    by_cases hO : completion v Pm Pp r₀ ∈ O
    · obtain ⟨N', hN', ho, hm, hev⟩ :=
        hA.exists_nhds_existsUnique D hb hO (hsimple r₀ hr₀) (hsep r₀ hr₀) hN
      exact ⟨N', hN', ho, hm, hev.mono fun a ha _ => ha⟩
    · exact hend r₀ hO N hN
  -- a radius at a point
  have hpoint : ∀ r₀ ∉ S, ∃ ε > 0, (∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∀ q q',
      fn a.1 q = g a.1 a.2 → dist (un a.1 q) (u a.2) < ε → fn a.1 q' = g a.1 a.2 →
      dist (un a.1 q') (u a.2) < ε → q = q') ∧
      ∀ δ > 0, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∃ q, fn a.1 q = g a.1 a.2 ∧
        dist (un a.1 q) (u a.2) < δ := by
    intro r₀ hr₀
    obtain ⟨N, -, hNo, hrN, hev⟩ := hsingle r₀ hr₀ univ (univ_mem (f := 𝓝 (u r₀)))
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hNo.mem_nhds hrN)
    have hclose : ∀ δ > 0, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, dist (u a.2) (u r₀) < δ := fun δ hδ =>
      tendsto_snd.eventually (hA.curve.continuous.1.continuousAt.eventually (ball_mem_nhds _ hδ))
    refine ⟨ε / 2, half_pos hε, ?_, fun δ hδ => ?_⟩
    · filter_upwards [hev, hclose _ (half_pos hε)] with a ha hd haA q q' h1 h2 h3 h4
      exact (ha haA).unique
        ⟨h1, hεN ((dist_triangle _ (u a.2) _).trans_lt ((add_lt_add h2 hd).trans_eq
          (add_halves ε)))⟩
        ⟨h3, hεN ((dist_triangle _ (u a.2) _).trans_lt ((add_lt_add h4 hd).trans_eq
          (add_halves ε)))⟩
    · obtain ⟨N', hN', -, -, hev'⟩ := hsingle r₀ hr₀ _ (ball_mem_nhds (u r₀) (half_pos hδ))
      filter_upwards [hev', hclose _ (half_pos hδ)] with a ha hd haA
      obtain ⟨q, ⟨h1, h2⟩, -⟩ := ha haA
      exact ⟨q, h1, (dist_triangle_right _ _ (u r₀)).trans_lt
        ((add_lt_add (hN' h2) hd).trans_eq (add_halves δ))⟩
  -- one radius off the given neighbourhood
  set K : Set X := (interior V)ᶜ
  have hKc : IsCompact K := isOpen_interior.isClosed_compl.isCompact
  have hKS : ∀ r ∈ K, r ∈ S → ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, a.2 ∉ A a.1 := fun r hr h =>
    (hSV r h).resolve_left fun h' => hr (mem_interior_iff_mem_nhds.2 h')
  obtain ⟨ε, hε, huniq⟩ : ∃ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ K, r ∈ A n → ∀ q q', fn n q = g n r →
      dist (un n q) (u r) < ε → fn n q' = g n r → dist (un n q') (u r) < ε → q = q' := by
    refine IsCompact.induction_on (p := fun s => ∃ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ s, r ∈ A n → ∀ q q',
      fn n q = g n r → dist (un n q) (u r) < ε → fn n q' = g n r → dist (un n q') (u r) < ε →
        q = q') hKc ⟨1, one_pos, .of_forall fun n r hr => hr.elim⟩
      (fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, h.mono fun n hn r hr => hn r (hst hr)⟩)
      (fun s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => ⟨min ε ε', lt_min hε hε',
        (h.and h').mono fun n hn r hr hrA q q' h1 h2 h3 h4 => hr.elim
          (fun hr => hn.1 r hr hrA q q' h1 (h2.trans_le (min_le_left _ _)) h3
            (h4.trans_le (min_le_left _ _)))
          fun hr => hn.2 r hr hrA q q' h1 (h2.trans_le (min_le_right _ _)) h3
            (h4.trans_le (min_le_right _ _))⟩) fun r hr => ?_
    by_cases hS : r ∈ S
    · obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hKS r hr hS)
      exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, 1, one_pos,
        hpa.mono fun n hn a ha haA => absurd haA (hab hn ha)⟩
    obtain ⟨ε, hε, h, -⟩ := hpoint r hS
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
    exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, ε, hε, hpa.mono fun n hn a ha => hab hn ha⟩
  have hexist : ∀ δ > 0, ∀ᶠ n in atTop, ∀ r ∈ K, r ∈ A n → ∃ q, fn n q = g n r ∧
      dist (un n q) (u r) < δ := by
    intro δ hδ
    refine hunif hKc fun r hr => ?_
    by_cases hS : r ∈ S
    · exact (hKS r hr hS).mono fun a ha haA => absurd haA ha
    obtain ⟨_, -, -, h⟩ := hpoint r hS
    exact h δ hδ
  -- the choice
  set Φ : ∀ n, X → Xn n := fun n r => if r ∈ V then Ψ n r else
    @Classical.epsilon _ (hA.nonempty_source n r) fun q =>
      fn n q = g n r ∧ dist (un n q) (u r) ≤ ε / 2
  have hΨlate : ∀ δ > 0, ∀ᶠ n in atTop, ∀ r ∈ V, dist (un n (Ψ n r)) (u r) < δ := by
    intro δ hδ
    suffices h : ∀ᶠ n in atTop, ∀ r ∈ V, r ∈ V → dist (un n (Ψ n r)) (u r) < δ from
      h.mono fun n hn r hr => hn r hr hr
    refine hunif hV.isCompact fun r hr => ?_
    have h1 := (hlim r hr).eventually (ball_mem_nhds _ (half_pos hδ))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
    filter_upwards [tendsto_fst.eventually hpa,
      tendsto_snd.eventually (eventually_nhdsWithin_iff.1 hpb), tendsto_snd.eventually
      (hA.curve.continuous.1.continuousAt.eventually (ball_mem_nhds (u r) (half_pos hδ)))]
      with a han hab' hd hav
    exact (dist_triangle_right _ _ (u r)).trans_lt ((add_lt_add (hab han (hab' hav)) hd).trans_eq
      (add_halves δ))
  -- what late maps satisfy on the two parts
  have hgood : ∀ᶠ n in atTop, EqOn (Φ n) (Ψ n) V ∧ (∀ r ∈ A n, fn n (Φ n r) = g n r) ∧
      ∀ r ∈ K, r ∈ A n → dist (un n (Φ n r)) (u r) ≤ ε / 2 := by
    filter_upwards [hexist _ (half_pos hε), hΨ, hΨlate _ (half_pos hε)] with n hn hΨn hl
    have hK' : ∀ r ∉ V, r ∈ A n →
        fn n (Φ n r) = g n r ∧ dist (un n (Φ n r)) (u r) ≤ ε / 2 := fun r hr hrA => by
      simp only [Φ, if_neg hr]
      exact @Classical.epsilon_spec _ (fun q => fn n q = g n r ∧ dist (un n q) (u r) ≤ ε / 2)
        (let ⟨q, h1, h2⟩ := hn r (fun h => hr (interior_subset h)) hrA; ⟨q, h1, h2.le⟩)
    refine ⟨fun r hr => if_pos hr, fun r hrA => ?_, fun r hr hrA => ?_⟩
    · by_cases hr : r ∈ V
      · simp only [Φ, if_pos hr]
        exact hΨn.2.2 r hr
      · exact (hK' r hr hrA).1
    · by_cases hrV : r ∈ V
      · simp only [Φ, if_pos hrV]
        exact (hl r hrV).le
      · exact (hK' r hrV hrA).2
  -- the values converge
  have htend : ∀ r₀, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2))
      (atTop ×ˢ 𝓝 r₀ ⊓ 𝓟 {a : ℕ × X | a.2 ∈ A a.1}) (𝓝 (u r₀)) := by
    intro r₀
    refine Metric.tendsto_nhds.2 fun δ hδ => eventually_inf_principal.2 ?_
    have hcl := tendsto_snd (f := (atTop : Filter ℕ)).eventually
      (hA.curve.continuous.1.continuousAt.eventually (ball_mem_nhds (u r₀) (half_pos hδ)))
    filter_upwards [hcl, tendsto_fst.eventually hgood,
      tendsto_fst.eventually (hΨlate _ (half_pos hδ)),
      tendsto_fst.eventually (hexist _ (lt_min (half_pos hδ) hε)), tendsto_fst.eventually huniq]
      with a hd hg hl hx hu haA
    by_cases hr : a.2 ∈ V
    · rw [hg.1 hr]
      exact (dist_triangle _ (u a.2) _).trans_lt ((add_lt_add (hl _ hr) hd).trans_eq (add_halves δ))
    · have hK : a.2 ∈ K := fun h => hr (interior_subset h)
      obtain ⟨q, h1, h2⟩ := hx _ hK haA
      have heq := hu _ hK haA _ _ h1 (h2.trans_le (min_le_right _ _)) (hg.2.1 a.2 haA)
        ((hg.2.2 _ hK haA).trans_lt (half_lt_self hε))
      rw [← heq]
      exact (dist_triangle _ (u a.2) _).trans_lt
        ((add_lt_add (h2.trans_le (min_le_left _ _)) hd).trans_eq (add_halves δ))
  -- the deformed maps
  have hdef : ∀ᶠ n in atTop, Continuous (g n) ∧ ∃ B : Set ℂ, B.Finite ∧
      ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c ∉ B →
        {r | r ∉ Pm ∪ Pp ∧ D.deform (b n) r = c}.ncard = Pm.ncard := by
    exact hb.eventually (D.eventually_continuous_completion_deform hv)
  -- continuity
  have hcont : ∀ᶠ n in atTop, ContinuousOn (Φ n) (A n) := by
    filter_upwards [hgood, huniq, hΨ, hdef, hAc] with n hg hu hΨn hdn hAn
    have hgc : Continuous (g n) := hdn.1
    have hcov : A n ⊆ V ∪ (K ∩ A n) := fun r hr => (em (r ∈ V)).imp id
      fun h => ⟨fun h' => h (interior_subset h'), hr⟩
    have hKA : IsClosed (K ∩ A n) := isOpen_interior.isClosed_compl.inter hAn
    refine (ContinuousOn.union_of_isClosed (hΨn.1.congr hg.1) ?_ hV hKA).mono hcov
    rw [continuousOn_iff_isClosed]
    intro C' hC'
    refine ⟨Prod.fst '' {a : X × Xn n | a.1 ∈ K ∩ A n ∧ a.2 ∈ C' ∧ fn n a.2 = g n a.1 ∧
      dist (un n a.2) (u a.1) ≤ ε / 2}, (IsCompact.image ?_ continuous_fst).isClosed, ?_⟩
    · refine (IsClosed.inter (hKA.preimage continuous_fst) <|
        (hC'.preimage continuous_snd).inter <| (isClosed_eq ((hfc n).comp continuous_snd)
          (hgc.comp continuous_fst)).inter ?_).isCompact
      exact isClosed_le (((huc n).comp continuous_snd).dist
        (hA.curve.continuous.1.comp continuous_fst)) continuous_const
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_image, Prod.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨hr, hK, hrA⟩ => ⟨⟨Φ n r, ⟨hK, hrA⟩, hr, hg.2.1 r hrA, hg.2.2 r hK hrA⟩, hK, hrA⟩,
      fun ⟨⟨q, hq⟩, hK, hrA⟩ => ?_⟩
    obtain ⟨-, hqC, h1, h2⟩ := hq
    rw [hu r hK hrA (Φ n r) q (hg.2.1 r hrA) ((hg.2.2 r hK hrA).trans_lt (half_lt_self hε)) h1
      (h2.trans_lt (half_lt_self hε))]
    exact ⟨hqC, hK, hrA⟩
  -- injectivity
  have hinj : ∀ᶠ n in atTop, InjOn (Φ n) (A n) := by
    by_contra hcon
    set bad : Set (ℕ × X × X) := {a | a.2.1 ∈ A a.1 ∧ a.2.2 ∈ A a.1 ∧ a.2.1 ≠ a.2.2 ∧
      Φ a.1 a.2.1 = Φ a.1 a.2.2}
    have : (comap Prod.fst atTop ⊓ 𝓟 bad).NeBot := by
      refine inf_principal_neBot_iff.2 fun T hT => ?_
      obtain ⟨T', hT', hsub⟩ := mem_comap.1 hT
      obtain ⟨n, hn, hnT⟩ := ((not_eventually.1 hcon).and_eventually hT').exists
      obtain ⟨r, hrA, r', hrA', hrr, hne⟩ := by simpa [InjOn] using hn
      exact ⟨(n, r, r'), hsub hnT, hrA, hrA', hne, hrr⟩
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (comap Prod.fst atTop ⊓ 𝓟 bad)
    have hn : Tendsto Prod.fst (U : Filter (ℕ × X × X)) atTop :=
      tendsto_comap.mono_left (hU.trans inf_le_left)
    have hbad : ∀ᶠ a in (U : Filter (ℕ × X × X)), a ∈ bad :=
      hU (mem_inf_of_right (mem_principal_self _))
    obtain ⟨⟨r₀, r₀'⟩, -, hconv⟩ := isCompact_univ.ultrafilter_le_nhds (U.map Prod.snd) (by simp)
    rw [Ultrafilter.coe_map] at hconv
    have hr : Tendsto (fun a : ℕ × X × X => a.2.1) U (𝓝 r₀) :=
      (continuous_fst.tendsto (r₀, r₀')).comp hconv
    have hr' : Tendsto (fun a : ℕ × X × X => a.2.2) U (𝓝 r₀') :=
      (continuous_snd.tendsto (r₀, r₀')).comp hconv
    have hub : ∀ {p : ℕ × X × X → X} {p₀ : X}, Tendsto p (U : Filter (ℕ × X × X)) (𝓝 p₀) →
        (∀ᶠ a in (U : Filter (ℕ × X × X)), p a ∈ A a.1) →
        Tendsto (fun a => un a.1 (Φ a.1 (p a))) U (𝓝 (u p₀)) ∧
        Tendsto (fun a => g a.1 (p a)) U (𝓝 (f p₀)) := fun {p p₀} hp hpA =>
      ⟨(htend p₀).comp (tendsto_inf.2 ⟨hn.prodMk hp, tendsto_principal.2 hpA⟩),
        (hA.tendsto_completion D hb p₀).1.comp (hn.prodMk hp)⟩
    have hrA : ∀ᶠ a in (U : Filter (ℕ × X × X)), a.2.1 ∈ A a.1 := hbad.mono fun a ha => ha.1
    have hrA' : ∀ᶠ a in (U : Filter (ℕ × X × X)), a.2.2 ∈ A a.1 := hbad.mono fun a ha => ha.2.1
    have hu0 : u r₀ = u r₀' := tendsto_nhds_unique ((hub hr hrA).1.congr'
      (hbad.mono fun a ha => congrArg (un a.1) ha.2.2.2)) (hub hr' hrA').1
    have hf0 : f r₀ = f r₀' := tendsto_nhds_unique ((hub hr hrA).2.congr'
      ((hn.eventually hgood).and hbad |>.mono fun a ha => by
        rw [← ha.1.2.1 _ ha.2.1, ← ha.1.2.1 _ ha.2.2.1, ha.2.2.2.2])) (hub hr' hrA').2
    have hinV : ∀ {p : ℕ × X × X → X} {p₀ : X}, p₀ ∈ S →
        Tendsto p (U : Filter (ℕ × X × X)) (𝓝 p₀) →
        (∀ᶠ a in (U : Filter (ℕ × X × X)), p a ∈ A a.1) →
        ∀ᶠ a in (U : Filter (ℕ × X × X)), p a ∈ V := fun {p p₀} hS hp hpA =>
      (hSV p₀ hS).elim (fun h => hp.eventually h) fun h =>
        (((hn.prodMk hp).eventually h).and hpA).mono fun a ha => absurd ha.2 ha.1
    by_cases h0 : r₀ = r₀'
    · subst h0
      by_cases hS : r₀ ∈ S
      · obtain ⟨a, ⟨-, -, hne, heq⟩, h1, h2, hΨa, hg⟩ := (hbad.and ((hinV hS hr hrA).and
          ((hinV hS hr' hrA').and ((hn.eventually hΨ).and (hn.eventually hgood))))).exists
        rw [hg.1 h1, hg.1 h2] at heq
        exact hne (hΨa.2.1 h1 h2 heq)
      · obtain ⟨O', hO, hOinj⟩ := D.exists_injOn_completion_deform hv (hsimple r₀ hS)
          (fun i hi h => hS (hcentre i r₀ hi h))
        obtain ⟨a, ⟨ha1, ha2, hne, heq⟩, h1, h2, hi, hg⟩ := (hbad.and ((hr.eventually hO).and
          ((hr'.eventually hO).and ((hn.eventually (hb.eventually hOinj)).and
            (hn.eventually hgood))))).exists
        exact hne (hi h1 h2 (by
          show g a.1 a.2.1 = g a.1 a.2.2
          rw [← hg.2.1 _ ha1, ← hg.2.1 _ ha2, heq]))
    · have hS : r₀ ∈ S := by_contra fun h => h0 (hsep r₀ h r₀' hf0.symm hu0.symm).symm
      have hS' : r₀' ∈ S := by_contra fun h => h0 (hsep r₀' h r₀ hf0 hu0)
      obtain ⟨a, ⟨-, -, hne, heq⟩, h1, h2, hΨa, hg⟩ := (hbad.and ((hinV hS hr hrA).and
        ((hinV hS' hr' hrA').and ((hn.eventually hΨ).and (hn.eventually hgood))))).exists
      rw [hg.1 h1, hg.1 h2] at heq
      exact hne (hΨa.2.1 h1 h2 heq)
  refine ⟨Φ, ?_, htend⟩
  filter_upwards [hgood, hcont, hinj] with n hg hc hi
  exact ⟨hc, hi, hg.1, hg.2.1⟩

end IsApproximationOn

namespace IsApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **The transfer.** Where the tuples converge on the whole disc, the late curves having the
generators of the limit and any sets of chords, lifts on a closed neighbourhood of the exceptional
points extend to homeomorphisms of the sources commuting with the projections, with convergent
values. -/
theorem exists_transfer
    (hA : IsApproximationOn H (closedBall 0 1) J Jn x y ρs x y ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {S V : Set X} (hV : IsClosed V) (hSV : ∀ q ∈ S, V ∈ 𝓝 q)
    (hsimple : ∀ q ∉ S, IsSimplePoint (completion v Pm Pp) q)
    (hsep : ∀ q ∉ S, ∀ r, completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    (hcentre : ∀ i, ∀ q ∈ (D.disc i).source, D.disc i q = 0 → q ∈ S)
    {Ψ : ∀ n, X → Xn n}
    (hΨ : ∀ᶠ n in atTop, ContinuousOn (Ψ n) V ∧ InjOn (Ψ n) V ∧ ∀ r ∈ V,
      completion (vn n) (Pmn n) (Ppn n) (Ψ n r) = completion (D.deform (b n)) Pm Pp r)
    (hlim : ∀ r ∈ V, Tendsto (fun a : ℕ × X => un a.1 (Ψ a.1 a.2)) (atTop ×ˢ 𝓝[V] r) (𝓝 (u r))) :
    ∃ Φ : ∀ n, X → Xn n,
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ EqOn (Φ n) (Ψ n) V ∧ ∀ r,
        completion (vn n) (Pmn n) (Ppn n) (Φ n r) = completion (D.deform (b n)) Pm Pp r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hv := hA.isStripMap
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hvn := fun n => (hA.curves n).isStripMap
  obtain ⟨Φ, hΦ, htend⟩ := hA.exists_transfer_on hb hV (A := fun _ => univ)
    (fun q hq => .inl (hSV q hq)) hsimple hsep hcentre hΨ hlim (Eventually.of_forall fun _ =>
      isClosed_univ) fun r₀ h =>
      absurd (mem_closedBall_zero_iff.2 (hv.isDiscMap.norm_le r₀)) h
  refine ⟨Φ, ?_, fun r => by simpa using htend r⟩
  set fn : ∀ n, Xn n → ℂ := fun n => completion (vn n) (Pmn n) (Ppn n)
  have hdef := hb.eventually (D.eventually_continuous_completion_deform hv)
  -- surjectivity
  filter_upwards [hΦ, hdef] with n ⟨hc, hi, heq, hcomm⟩ hdn
  rw [continuousOn_univ] at hc
  rw [injOn_univ] at hi
  refine ⟨?_, heq, fun r => hcomm r (mem_univ r)⟩
  refine isHomeomorph_iff_continuous_bijective.2 ⟨hc, hi, ?_⟩
  obtain ⟨-, B, hB, hBd⟩ := hdn
  obtain ⟨d', hd', -, hle', -, B', hB', hBd'⟩ := (hvn n).exists_degree
  have hdd : Pm.ncard = d' := by
    rw [← hd', ← hA.curve.asymptotic.1.1.ncard_image, hA.curve.asymptotic.1.2,
      ← (hA.curves n).asymptotic.1.1.ncard_image, (hA.curves n).asymptotic.1.2]
  have hfib : ∀ q, q ∉ Pmn n ∪ Ppn n → vn n q ∉ B ∪ B' → q ∈ range (Φ n) := by
    intro q hq hqB
    have hre := (hvn n).strip q hq
    have h1 := hBd (vn n q) hre fun h => hqB (.inl h)
    have h2 := hBd' (vn n q) hre fun h => hqB (.inr h)
    have hmaps : Φ n '' {r | r ∉ Pm ∪ Pp ∧ D.deform (b n) r = vn n q} =
        {p | p ∉ Pmn n ∪ Ppn n ∧ vn n p = vn n q} := by
      refine eq_of_subset_of_ncard_le ?_ (le_of_eq ?_) (hle' _ hre).1
      · rintro _ ⟨r, hr, rfl⟩
        refine ((hvn n).completion_fibre hre).subset ?_
        show fn n (Φ n r) = _
        rw [show fn n (Φ n r) = _ from hcomm r (mem_univ r), ← hr.2]
        exact IsStripMap.completion_of_notMem hr.1
      · rw [ncard_image_of_injective _ hi, h1, h2, hdd]
    obtain ⟨r, -, hr⟩ := hmaps.ge (show q ∈ {p | p ∉ Pmn n ∪ Ppn n ∧ vn n p =
      vn n q} from ⟨hq, rfl⟩)
    exact ⟨r, hr⟩
  have hex : (range (Φ n))ᶜ.Finite := by
    refine (((hvn n).finite).union
      (((hB.union hB').inter_of_left {c | c.re ∈ Icc (0 : ℝ) 1}).biUnion
      fun c hc => (hle' c hc.2).1)).subset fun q hq => ?_
    by_cases hqP : q ∈ Pmn n ∪ Ppn n
    · exact .inl hqP
    · refine .inr (mem_biUnion ⟨?_, (hvn n).strip q hqP⟩ ⟨hqP, rfl⟩)
      by_contra hqB
      exact hq (hfib q hqP hqB)
  intro q
  by_contra hq
  have h1 : ∀ᶠ p in 𝓝[≠] q, p ∈ (range (Φ n))ᶜ :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isCompact_range hc).isClosed.isOpen_compl.mem_nhds hq)
  have h2 : ∀ᶠ p in 𝓝[≠] q, p ∉ (range (Φ n))ᶜ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hex.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
      self_mem_nhdsWithin] with p hp hne h
    exact hp ⟨h, hne⟩
  have := IsStripMap.neBot_punctured q
  obtain ⟨p, hp1, hp2⟩ := (h1.and h2).exists
  exact hp2 hp1

end IsApproximationOn

end BorderedFloer.Strips
