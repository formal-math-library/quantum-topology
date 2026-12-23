/-
Stabilised diagrams with numbered pairs have equivalent minus complexes, given the models.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.Stab.MiddleAdmissible
import Canon.Lemmas.FloerAnalysis.Stab.MovePoint
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Crossing
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.RegionInduction
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness
import Canon.Lemmas.Manifold.MovePoints

/-!
# Stabilisations which keep the numbers of the pairs

Let every diagram of a class of valid numbered diagrams, kept by stabilisations and by admissible
handleslides, have in the region of each numbered basepoint one model with an
equivalent minus complex.  Stabilisations at two points of one region are diffeomorphic by a map
that matches the pairs, and the point of the connected sum crosses an upper circle by two
handleslides that fix the pairs.  So every stabilisation which keeps the numbers has an equivalent
minus complex, for any number of pairs and any distribution over components.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.carried`: the numbered pairs carried to another diagram.
* `FloerAnalysis.Link.LinkPointed.IsStabilisationAt`: a numbered stabilisation at a given point.
* `FloerAnalysis.Link.LinkPointed.HasModelInvariance`: what is used about the models.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsStabilisationAt.areDiffeomorphic_of_mem`: uniqueness.
* `FloerAnalysis.Link.LinkPointed.exists_movePoint`: the two handleslides.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_isStabilisation`: the invariance.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open PointedDiagram FloerAnalysis.Stab

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- The numbered pairs of `P` carried by `f` to a diagram whose basepoints are the images of those
of `P`. -/
@[simps]
def carried (P : LinkPointed k) (E : PointedDiagram) (f : P.D.Surface → E.Surface)
    (hinj : InjOn f (range P.D.w)) (hw : f '' range P.D.w = range E.w) : LinkPointed k where
  D := E
  w i := f (P.w i)
  z i := f (P.z i)
  w_injective _ _ h :=
    P.w_injective (hinj (P.range_w ▸ mem_range_self _) (P.range_w ▸ mem_range_self _) h)
  range_w := by rw [← hw, ← P.range_w, ← range_comp]; rfl

/-- A numbered stabilisation at the point `p`: the connected sum is formed there and the map of
the old surface matches the numbered pairs. -/
def IsStabilisationAt (P Q : LinkPointed k) (p : P.D.Surface) : Prop :=
  ∃ f, P.D.IsStabilisationMap Q.D p f ∧ p ∉ range P.z ∧ P.Matches Q f

/-- A numbered stabilisation is one at some point. -/
theorem isStabilisation_iff {P Q : LinkPointed k} :
    P.IsStabilisation Q ↔ ∃ p, P.IsStabilisationAt Q p := by
  constructor
  · rintro ⟨p, a, b, c, f, hp, hc, hs, ht, hf, hf', ho, hl, hu, hm⟩
    exact ⟨p, f, ⟨a, b, c, fun h => hp (Or.inl h), hc, hs, ht, hf, hf', ho, hl, hu⟩,
      fun h => hp (Or.inr h), hm⟩
  · rintro ⟨p, f, ⟨a, b, c, hp, hc, hs, ht, hf, hf', ho, hl, hu⟩, hpz, hm⟩
    exact ⟨p, a, b, c, f, fun h => h.elim hp hpz, hc, hs, ht, hf, hf', ho, hl, hu, hm⟩

/-- The numbered stabilisations at a point are moves. -/
theorem IsStabilisationAt.isMove {P Q : LinkPointed k} {p : P.D.Surface}
    (h : P.IsStabilisationAt Q p) : P.IsMove Q :=
  Or.inr (Or.inr (Or.inr (Or.inl (isStabilisation_iff.2 ⟨p, h⟩))))

/-- The points at which no numbered stabilisation is formed. -/
abbrev excluded (P : LinkPointed k) : Set P.D.Surface :=
  avoided P.D (finite_range P.z).toFinset

/-- A numbered stabilisation is formed off the circles and the pairs. -/
theorem IsStabilisationAt.notMem_excluded {P Q : LinkPointed k} {p : P.D.Surface}
    (h : P.IsStabilisationAt Q p) : p ∉ P.excluded := by
  obtain ⟨f, ⟨a, b, c, hp, -⟩, hpz, -⟩ := h
  simpa [avoided] using fun h : p ∈ _ ∪ range P.z => h.elim hp hpz

/-- **Uniqueness.**  Numbered stabilisations at two points of one region are diffeomorphic by a map
that matches the pairs. -/
theorem IsStabilisationAt.areDiffeomorphic_of_mem {P Q R : LinkPointed k} {p q : P.D.Surface}
    (h₁ : P.IsStabilisationAt Q p) (h₂ : P.IsStabilisationAt R q)
    (hq : q ∈ connectedComponentIn P.excludedᶜ p) : Q.AreDiffeomorphic R := by
  have hp := h₁.notMem_excluded
  simp only [excluded, avoided, Finite.coe_toFinset] at hp hq
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  obtain ⟨m, hmd, hmp, hmfix⟩ := exists_diffeomorph_moving
    (P.D.isClosed_union_points (finite_range P.z).isClosed).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) hq
  have hfix : ∀ x ∈ (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ∪ range P.D.w ∪
      range P.z, m x = x := fun x hx =>
    hmfix x fun h => connectedComponentIn_subset _ _ h hx
  obtain ⟨f₁, hf₁, hpz, hm₁⟩ := h₁
  obtain ⟨f₂, hf₂, -, hm₂⟩ := h₂
  obtain ⟨g, hg, hgf⟩ :=
    hf₂.of_diffeomorph m (fun x _ => hmd x) (fun x hx => hfix x (Or.inl hx)) hmp
  obtain ⟨Φ, hor, hl, hu, hΦ⟩ := hf₁.exists_diffeomorph (finite_range P.z).isClosed hpz hg
  have hw : ∀ i, Φ (Q.w i) = R.w i ∧ Φ (Q.z i) = R.z i := fun i => by
    have hwi : P.w i ∈ range P.D.w := P.range_w ▸ mem_range_self i
    constructor
    · rw [← (hm₁ i).1, hΦ _ (Or.inl (Or.inr hwi)), hgf, hfix _ (Or.inl (Or.inr hwi)), (hm₂ i).1]
    · rw [← (hm₁ i).2, hΦ _ (Or.inr (mem_range_self i)), hgf,
        hfix _ (Or.inr (mem_range_self i)), (hm₂ i).2]
  refine ⟨Φ, ⟨hor, hl, hu, ?_⟩, hw⟩
  exact Matches.image_range_w hw

/-- **Moving the point of a connected sum.**  At a point of an upper circle off the lower circles
there are two points, whose regions are the only ones nearby, with numbered stabilisations that
differ by two numbered handleslides through an admissible diagram. -/
theorem exists_movePoint {P : LinkPointed k}
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hadm : P.D.IsAdmissible) {j : Fin P.D.d}
    {x : P.D.Surface} (hx : x ∈ range (P.D.upper j)) (hxl : x ∉ ⋃ i, range (P.D.lower i)) :
    ∃ (p p' : P.D.Surface) (P₀ P₁ P₂ : LinkPointed k), P.IsStabilisationAt P₀ p ∧
      P.IsStabilisationAt P₂ p' ∧ P₁.D.IsAdmissible ∧ P₀.IsHandleslide P₁ ∧
      P₂.IsHandleslide P₁ ∧
      ∀ᶠ y in 𝓝 x, y ∉ P.excluded →
        y ∈ connectedComponentIn P.excludedᶜ p ∪ connectedComponentIn P.excludedᶜ p' := by
  have hzj : Disjoint (range (P.D.upper j)) (range P.z) := Set.disjoint_right.2 <| by
    rintro _ ⟨i, rfl⟩ h
    exact hz i (Or.inr (mem_iUnion.2 ⟨j, h⟩))
  obtain ⟨M, -, rfl⟩ := exists_moveData (finite_range P.z) j hzj hx hxl
  obtain ⟨-, -, hws, hzs⟩ := M.mem_oldMap_source
  have hinj : InjOn (oldMap M.neck.coords) (range P.D.w) :=
    (oldMap M.neck.coords).injOn.mono (range_subset_iff.2 hws)
  have hout : ∀ i, P.w i ∈ range P.D.w := fun i => P.range_w ▸ mem_range_self i
  set P₀ := P.carried (M.shifted (Or.inr rfl)) (oldMap M.neck.coords) hinj (range_comp _ _).symm
  set P₁ := P.carried M.middleDiagram (oldMap M.neck.coords) hinj (range_comp _ _).symm
  set P₂ := P.carried (M.shifted (Or.inl rfl)) (oldMap M.neck.coords) hinj (range_comp _ _).symm
  have hzeq : range P₁.z = oldMap M.neck.coords '' range P.z := (range_comp _ P.z).symm ▸ rfl
  have hslide : ∀ {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2))),
      (P.carried (M.shifted hc) (oldMap M.neck.coords) hinj (range_comp _ _).symm).IsHandleslide
        P₁ := fun hc =>
    ⟨Diffeomorph.refl 𝓘(ℂ) (ModelSurface M.neck.coords) ∞, fun i => ⟨rfl, rfl⟩,
      Or.inl ⟨rfl, by rw [hzeq]; exact M.isSmoothHandleslide_shifted hc⟩⟩
  have hstab : ∀ {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2))),
      P.IsStabilisationAt
        (P.carried (M.shifted hc) (oldMap M.neck.coords) hinj (range_comp _ _).symm)
        ((M.shift hc).symm (M.neck.chart.symm 0)) := fun hc => by
    obtain ⟨f, hf, hfw⟩ := M.exists_isStabilisationMap_shifted hc
    refine ⟨f, hf, ?_, fun i => ⟨hfw _ (Or.inl (hout i)), hfw _ (Or.inr (mem_range_self i))⟩⟩
    rintro ⟨i, hi⟩
    have h₁ := (M.shift_spec hc).2.2.2.1 _ (mem_range_self i)
    rw [hi, (M.shift hc).apply_symm_apply] at h₁
    exact M.notMem_coords_source.2.2.2 _ (mem_range_self i)
      (by rw [hi, ← h₁]; exact M.neck.coords.point_mem 0)
  refine ⟨_, _, P₀, P₁, P₂, hstab (Or.inr rfl), hstab (Or.inl rfl),
    M.isAdmissible_middleDiagram hadm, hslide (Or.inr rfl),
    hslide (Or.inl rfl), ?_⟩
  simpa [excluded, avoided] using M.eventually_mem_component

/-- Every diagram of a class has, in the region of each of its numbered basepoints, a model away
from the pairs with an equivalent minus complex. -/
def HasModelInvariance (comp : Fin k → Fin r) (V : LinkPointed k → Prop)
    (Good : ∀ P : LinkPointed k, AnalyticData P.D → P.Path → Prop) : Prop :=
  ∀ P : LinkPointed k, V P → ∀ i : Fin k,
    ∃ (p : P.D.Surface) (Q : LinkPointed k), P.IsStabilisationAt Q p ∧
      p ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i) ∧
      AreEquivalentForGoodPaths comp Good P Q

variable {Good : ∀ P : LinkPointed k, AnalyticData P.D → P.Path → Prop}

/-- **Stabilisation keeps the minus complex** of a class of valid numbered diagrams for good paths,
given one model in the region of each numbered basepoint and invariance under numbered
diffeomorphisms and handleslides, when stabilisations and handleslides with admissible ends keep
the class. -/
theorem areEquivalentForGoodPaths_of_isStabilisation {V : LinkPointed k → Prop}
    (hgood : ∀ P : LinkPointed k, V P → ∃ A J, Good P A J)
    (hvalid : ∀ P : LinkPointed k, V P → P.IsValid comp)
    (hstab : ∀ P Q : LinkPointed k, V P → P.IsStabilisation Q → V Q)
    (hkeep : ∀ P Q : LinkPointed k, V P → P.IsHandleslide Q → Q.D.IsAdmissible → V Q)
    (hdiffeo : ∀ P Q : LinkPointed k, V P → V Q → P.AreDiffeomorphic Q →
      AreEquivalentForGoodPaths comp Good P Q)
    (hslide : ∀ P Q : LinkPointed k, V P → V Q → P.IsHandleslide Q →
      AreEquivalentForGoodPaths comp Good P Q)
    (hmodel : HasModelInvariance comp V Good) (P Q : LinkPointed k) (hP : V P)
    (h : P.IsStabilisation Q) : AreEquivalentForGoodPaths comp Good P Q := by
  set I : P.D.Surface → Prop := fun p =>
    ∀ R, P.IsStabilisationAt R p → AreEquivalentForGoodPaths comp Good P R with hI
  -- one stabilisation settles a region
  have one : ∀ {R : LinkPointed k} {p q : P.D.Surface}, P.IsStabilisationAt R p →
      AreEquivalentForGoodPaths comp Good P R →
      q ∈ connectedComponentIn P.excludedᶜ p → I q := fun {R p q} hR he hq S hS => by
    have hvR := hstab P R hP (isStabilisation_iff.2 ⟨_, hR⟩)
    exact he.trans (hdiffeo R S hvR (hstab P S hP (isStabilisation_iff.2 ⟨_, hS⟩))
      (hR.areDiffeomorphic_of_mem hS hq)) (hgood R hvR) (hvalid R hvR)
  -- every point off the circles and pairs is the point of some stabilisation
  have some' : ∀ p ∉ P.excluded, ∃ R, P.IsStabilisationAt R p := fun p hp => by
    obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hp
    simp only [avoided, Finite.coe_toFinset] at hcO
    have hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w) :=
      Set.disjoint_left.2 fun y hy h => hcO hy (Or.inl h)
    have hzc : ∀ i, P.z i ∉ (c.coord 0).source := fun i h => hcO h (Or.inr (mem_range_self i))
    obtain ⟨-, -, hw⟩ := notMem_coord_source P.D c hdis
    obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram P.D c hc hdis
    have hsrc : ∀ y, y ∉ (c.coord 0).source → y ∈ (oldMap c).source := fun y hy => by
      rw [oldMap_source]; exact notMem_small_disc _ hy
    refine ⟨P.carried (modelDiagram P.D c hc hdis) (oldMap c)
      ((oldMap c).injOn.mono (range_subset_iff.2 fun m => hsrc _ (hw m))) (range_comp _ _).symm,
      f, hcp ▸ hf, fun ⟨i, hi⟩ => hzc i (by rw [hi, ← hcp]; exact c.point_mem 0),
      fun i => ⟨hold ?_, hold (hzc i)⟩⟩
    obtain ⟨m, hm⟩ : P.w i ∈ range P.D.w := P.range_w ▸ mem_range_self i
    exact hm ▸ hw m
  have region : ∀ a b, I a → b ∈ connectedComponentIn P.excludedᶜ a → I b := fun a b ha hb => by
    obtain ⟨R, hR⟩ := some' a (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
    exact one hR (ha R hR) hb
  obtain ⟨p, hp⟩ := isStabilisation_iff.1 h
  refine forall_of_crossing (I := I) region (fun m q hq hqm => ?_) (fun j x hx hxl => ?_)
    hp.notMem_excluded Q hp
  · obtain ⟨i, hi⟩ : P.D.w m ∈ range P.w := P.range_w.symm ▸ mem_range_self m
    obtain ⟨p₀, R, hR, hp₀, he⟩ := hmodel P hP i
    have hoff : offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) =
        (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ := by
      simp only [offCurves, curveUnion, iUnion_union_distrib, Function.comp_apply]
    rw [hoff, hi] at hp₀
    have := SmoothEmbedding.isManifold_real P.D.Surface
    have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
    have hopen : IsOpen (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ :=
      (isClosed_iUnion_of_finite fun j =>
        (P.D.isClosed_circles j).1.union (P.D.isClosed_circles j).2).isOpen_compl
    have hconn := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hopen.connectedComponentIn
      (isPreconnected_connectedComponentIn (x := P.D.w m))
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      ((finite_range P.D.w).union (finite_range P.z))
    refine one hR he (hconn.subset_connectedComponentIn ⟨hp₀, ?_⟩ ?_ ⟨hqm, ?_⟩)
    · exact fun hw => hR.notMem_excluded <| by
        simpa [avoided] using hw.elim (fun h => Or.inl (Or.inr h)) Or.inr
    · rintro y ⟨hyC, hy⟩ hyA
      simp only [avoided, Finite.coe_toFinset] at hyA
      rcases hyA with ((hy' | hy') | hy') | hy'
      · exact connectedComponentIn_subset _ _ hyC (by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
          exact mem_iUnion.2 ⟨i, Or.inl hi⟩)
      · exact connectedComponentIn_subset _ _ hyC (by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
          exact mem_iUnion.2 ⟨i, Or.inr hi⟩)
      exacts [hy (Or.inl hy'), hy (Or.inr hy')]
    · exact fun hw => hq <| by
        simpa [avoided] using hw.elim (fun h => Or.inl (Or.inr h)) Or.inr
  · obtain ⟨a, b, P₀, P₁, P₂, h₀, h₂, hadm₁, hs₀, hs₂, hnear⟩ :=
      exists_movePoint (hvalid P hP).z_mem_offCurves (hvalid P hP).isAdmissible hx hxl
    have hv₀ := hstab P P₀ hP (isStabilisation_iff.2 ⟨_, h₀⟩)
    have hv₂ := hstab P P₂ hP (isStabilisation_iff.2 ⟨_, h₂⟩)
    have hv₁ := hkeep P₀ P₁ hv₀ hs₀ hadm₁
    have h₀₂ : AreEquivalentForGoodPaths comp Good P₀ P₂ :=
      (hslide P₀ P₁ hv₀ hv₁ hs₀).trans (hslide P₂ P₁ hv₂ hv₁ hs₂).symm (hgood P₁ hv₁)
        (hvalid P₁ hv₁)
    exact exists_nhds_of_regions region
      (fun h => one h₂ ((h P₀ h₀).trans h₀₂ (hgood P₀ hv₀) (hvalid P₀ hv₀))
        (mem_connectedComponentIn h₂.notMem_excluded))
      (fun h => one h₀ ((h P₂ h₂).trans h₀₂.symm (hgood P₂ hv₂) (hvalid P₂ hv₂))
        (mem_connectedComponentIn h₀.notMem_excluded)) hnear

end FloerAnalysis.Link.LinkPointed

end
