/-
The end tori of a Seifert fibred complement of knots in the three-sphere.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusRegion
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent
import Canon.Manifold.Models.SphereFramesThree

/-!
# End tori of a Seifert fibred complement

Let the complement of the cores of disjoint tubes in the 3-sphere be Seifert fibred, and let a
compact region of the space of fibres, bounded by circles of regular points, contain the image of
the exterior of the unit tubes.  In each tube the region filled in around the core has one
saturated torus as frontier, the torus over one of the circles.

## Main results

* `Manifold3.SeifertFibration.exists_endTorus_of_region`
-/

noncomputable section

open Set Metric Topology Filter Function

namespace Manifold3

namespace SeifertFibration

variable {U : Set Canon.SphereThree} {S : SeifertFibration ↥U}

/-- A fibre of a fibration of a subset of the sphere is connected in the sphere. -/
theorem isPreconnected_setOf_sameFibre (S : SeifertFibration ↥U) (x : Canon.SphereThree) :
    IsPreconnected {y | S.SameFibre x y} := by
  by_cases hx : x ∈ U
  · have himg : {y | S.SameFibre x y} = Subtype.val '' {y : ↥U | S.fibres ⟨x, hx⟩ y} := by
      ext y
      exact ⟨fun ⟨_, hy, h⟩ => ⟨⟨y, hy⟩, h, rfl⟩, fun ⟨z, hz, hzy⟩ => hzy ▸ ⟨hx, z.2, hz⟩⟩
    rw [himg]
    obtain ⟨φ⟩ := S.isCircle {y | S.fibres y ⟨x, hx⟩} (Setoid.mem_classes _ _)
    have hset : {y : ↥U | S.fibres ⟨x, hx⟩ y} = {y | S.fibres y ⟨x, hx⟩} :=
      Set.ext fun y => ⟨S.fibres.symm, S.fibres.symm⟩
    rw [hset]
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have := φ.symm.surjective.connectedSpace φ.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance |>.image _
      continuous_subtype_val.continuousOn
  · convert isPreconnected_empty
    exact eq_empty_of_forall_notMem fun y hy => hx hy.1

variable {n : ℕ} {f : Fin n → Circle × ℂ → Canon.SphereThree}

/-- The complement of finitely many disjoint closed tubes in the sphere is connected. -/
private theorem isPreconnected_compl_closedTubes (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise (Disjoint on fun i => range (f i))) (t : Finset (Fin n)) :
    IsPreconnected (⋃ i ∈ t, f i '' (univ ×ˢ closedBall 0 1))ᶜ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    simpa using isPreconnected_univ (α := Canon.SphereThree)
  | insert j t hj ih =>
    rw [Finset.set_biUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq]
    refine Canon.isPreconnected_diff_tube ih (hf j) one_pos fun x hx hx' => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact Set.disjoint_left.1 (hdisj hij) (image_subset_range _ _ hxi) (image_subset_range _ _ hx)

/-- The exterior of finitely many disjoint open unit tubes in the sphere is connected. -/
private theorem isPreconnected_compl_openTubes (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise (Disjoint on fun i => range (f i))) :
    IsPreconnected (⋃ i, f i '' (univ ×ˢ ball 0 1))ᶜ := by
  refine (isPreconnected_compl_closedTubes hf hdisj Finset.univ).subset_closure
    (compl_subset_compl.2 fun x hx => ?_) fun x hx => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i,
      image_mono (prod_mono_right ball_subset_closedBall) hi⟩
  by_cases hcl : x ∈ ⋃ i ∈ Finset.univ, f i '' (univ ×ˢ closedBall 0 1)
  swap
  · exact subset_closure hcl
  obtain ⟨i, -, ⟨w, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion₂.1 hcl
  have hz1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).antisymm <| not_lt.1 fun h =>
    hx (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩)
  have htend : Tendsto (fun s : ℝ => f i (w, s • z)) (𝓝[>] 1) (𝓝 (f i (w, z))) := by
    have hc : ContinuousAt (fun s : ℝ => f i (w, s • z)) 1 :=
      ((hf i).continuous.comp (by fun_prop)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => ?_)
  intro hmem
  obtain ⟨k, -, q, ⟨-, hq⟩, hqx⟩ := mem_iUnion₂.1 hmem
  obtain rfl : k = i := by
    by_contra hki
    exact Set.disjoint_left.1 (hdisj hki) ⟨q, hqx⟩ (mem_range_self _)
  rw [(hf k).injective hqx, mem_closedBall_zero_iff] at hq
  simp only [norm_smul, Real.norm_eq_abs, hz1, mul_one, abs_of_pos (zero_lt_one.trans hs)] at hq
  linarith

/-- In each tube about a component of a link with Seifert fibred complement lies a torus of
fibres bounding a connected saturated neighbourhood of the core inside the unit tube, once a
compact region of the space of fibres bounded by fibred collars contains the exterior. -/
theorem exists_endTorus_of_region (hM : TopManifold.boundary 3 ↥U = ∅)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hdisj : Pairwise (Disjoint on fun i => range (f i)))
    (hU : U = (⋃ i, range fun w => f i (w, 0))ᶜ) {m : ℕ}
    {a : Fin m → Circle × ℝ → Quotient S.fibres} (ha : ∀ j, IsOpenEmbedding (a j))
    (hadisj : Pairwise (Disjoint on fun j => range (a j))) {B₀ : Set (Quotient S.fibres)}
    (hB₀ : IsCompact B₀)
    (hC : ∀ x : ↥U, (x : Canon.SphereThree) ∉ ⋃ i, f i '' (univ ×ˢ ball 0 1) →
      S.fibreMk x ∈ interior B₀)
    (hfr : frontier B₀ = ⋃ j, range fun u => a j (u, 0))
    (hside : ∀ j p, a j p ∈ B₀ ↔ 0 ≤ p.2)
    {e : Fin m → Canon.Torus × ℝ → Canon.SphereThree}
    (he : ∀ j, S.IsFibredCollar (e j))
    (hpre : ∀ j, Subtype.val ⁻¹' range (e j) = S.fibreMk ⁻¹' range (a j))
    (hproj : ∀ j p, ∃ h : e j p ∈ U, S.fibreMk ⟨e j p, h⟩ = a j (p.1.1, p.2)) (i : Fin n) :
    ∃ (e' : Canon.Torus × ℝ → Canon.SphereThree) (Ω : Set Canon.SphereThree),
      S.IsFibredCollar e' ∧ range e' ⊆ f i '' (univ ×ˢ ball 0 1) ∧
      Disjoint (range e') (range fun w => f i (w, 0)) ∧ IsOpen Ω ∧ IsConnected Ω ∧
      (range fun w => f i (w, 0)) ⊆ Ω ∧ closure Ω ⊆ f i '' (univ ×ˢ ball 0 1) ∧
      frontier Ω = range (fun x => e' (x, 0)) ∧ (∀ p, e' p ∈ closure Ω ↔ 0 ≤ p.2) ∧
      ∀ x ∈ Ω, ∀ y, S.SameFibre x y → y ∈ Ω := by
  classical
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyConnectedSpace Canon.SphereThree :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Canon.SphereThree
  have : LocallyPathConnectedSpace Canon.SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Canon.SphereThree
  have := S.t2Space_fibreSpace
  have hUo : IsOpen U := by
    rw [hU, isOpen_compl_iff]
    refine isClosed_iUnion_of_finite fun j => (isCompact_range ?_).isClosed
    exact (hf j).continuous.comp (by fun_prop)
  set W : Set Canon.SphereThree := Subtype.val '' (S.fibreMk ⁻¹' B₀) with hW
  have hWcl : IsClosed W :=
    ((S.isCompact_preimage_fibreMk hM hB₀).image continuous_subtype_val).isClosed
  set C : Set Canon.SphereThree := (⋃ i, f i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ with hCdef
  have hcore : ∀ {x}, x ∈ C → x ∈ U := fun {x} hx => by
    rw [hU]
    refine fun hmem => hx ?_
    obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hmem
    exact mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩
  have hWint : C ⊆ interior W := fun x hx => by
    have hint : IsOpen ((Subtype.val : ↥U → _) '' (S.fibreMk ⁻¹' interior B₀)) :=
      hUo.isOpenMap_subtype_val _ (isOpen_interior.preimage S.continuous_fibreMk)
    exact interior_maximal (image_mono (preimage_mono interior_subset)) hint
      ⟨⟨x, hcore hx⟩, hC _ hx, rfl⟩
  have hmemW : ∀ j p, e j p ∈ W ↔ 0 ≤ p.2 := fun j p => by
    obtain ⟨h, hp⟩ := hproj j p
    rw [show p.2 = ((p.1.1, p.2) : Circle × ℝ).2 from rfl, ← hside j, ← hp]
    exact ⟨fun ⟨z, hz, hzp⟩ => by
      obtain rfl : z = ⟨e j p, h⟩ := Subtype.ext hzp
      exact hz, fun hz => ⟨⟨_, h⟩, hz, rfl⟩⟩
  have hWfr : frontier W ⊆ ⋃ j, range fun x => e j (x, 0) := by
    rintro x ⟨hxW, hxi⟩
    obtain ⟨z, hz, rfl⟩ := hWcl.closure_eq ▸ hxW
    have hzf : S.fibreMk z ∈ frontier B₀ := by
      refine ⟨subset_closure hz, fun hzi => hxi ?_⟩
      exact interior_maximal (image_mono (preimage_mono interior_subset))
        (hUo.isOpenMap_subtype_val _ (isOpen_interior.preimage S.continuous_fibreMk))
        ⟨z, hzi, rfl⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hfr ▸ hzf)
    have hzr : z ∈ S.fibreMk ⁻¹' range (a j) := ⟨_, hu⟩
    rw [← hpre j] at hzr
    obtain ⟨⟨x, s⟩, hxs⟩ := hzr
    obtain ⟨h, hp⟩ := hproj j (x, s)
    rw [show (⟨e j (x, s), h⟩ : ↥U) = z from Subtype.ext hxs, ← hu] at hp
    have hs : (0 : ℝ) = s := congrArg Prod.snd ((ha j).injective hp)
    exact mem_iUnion.2 ⟨j, x, by rw [← hxs, hs]⟩
  -- the component of the core off the region, and the component of the exterior off that
  set k : Canon.SphereThree := f i (1, 0) with hk
  have hKW : (range fun w => f i (w, 0)) ⊆ Wᶜ := by
    rintro _ ⟨w, rfl⟩ ⟨z, -, hz⟩
    have hzU : (z : Canon.SphereThree) ∈ (⋃ l, range fun v => f l (v, 0))ᶜ := hU.subset z.2
    exact hzU (mem_iUnion.2 ⟨i, w, hz.symm⟩)
  have hkW : k ∈ Wᶜ := hKW ⟨1, rfl⟩
  set Ω₀ := connectedComponentIn Wᶜ k with hΩ₀
  have hΩ₀o : IsOpen Ω₀ := hWcl.isOpen_compl.connectedComponentIn
  have hΩ₀W : Ω₀ ⊆ Wᶜ := connectedComponentIn_subset _ _
  have hΩ₀c : IsPreconnected Ω₀ := isPreconnected_connectedComponentIn
  have hKΩ₀ : (range fun w => f i (w, 0)) ⊆ Ω₀ := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isPreconnected_range ((hf i).continuous.comp (by fun_prop))).subset_connectedComponentIn
      ⟨1, rfl⟩ hKW
  set c₀ : Canon.SphereThree := f i (1, 1) with hc₀
  have hc₀C : c₀ ∈ C := fun hmem => by
    obtain ⟨j, q, ⟨-, hq⟩, hqx⟩ := mem_iUnion.1 hmem
    obtain rfl : j = i := by
      by_contra hji
      exact Set.disjoint_left.1 (hdisj hji) ⟨q, hqx⟩ (mem_range_self _)
    rw [(hf j).injective hqx] at hq
    simp at hq
  have hCΩ₀ : C ⊆ Ω₀ᶜ := fun x hx hx' => hΩ₀W hx' (interior_subset (hWint hx))
  set A := connectedComponentIn Ω₀ᶜ c₀ with hA
  have hAsub : A ⊆ Ω₀ᶜ := connectedComponentIn_subset _ _
  have hAcl : IsClosed A := closure_subset_iff_isClosed.1 <|
    (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (hCΩ₀ hc₀C)))
      (closure_minimal hAsub hΩ₀o.isClosed_compl)
  have hCA : C ⊆ A :=
    (isPreconnected_compl_openTubes hf hdisj).subset_connectedComponentIn hc₀C hCΩ₀
  have hCAi : C ⊆ interior A := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    rw [hA, connectedComponentIn_eq (hCA hx)]
    exact connectedComponentIn_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds (hWint hx))
      fun y hy hy' => hΩ₀W hy' (interior_subset hy))
  set Ω := Aᶜ with hΩdef
  have hΩo : IsOpen Ω := hAcl.isOpen_compl
  have hΩc : IsPreconnected Ω :=
    Canon.isPreconnected_compl_connectedComponentIn_compl hΩ₀c ⟨k, hKΩ₀ ⟨1, rfl⟩⟩ c₀
  have hΩ₀Ω : Ω₀ ⊆ Ω := fun x hx hxA => hAsub hxA hx
  have hKΩ : (range fun w => f i (w, 0)) ⊆ Ω := hKΩ₀.trans hΩ₀Ω
  have hΩtube : Ω ⊆ f i '' (univ ×ˢ ball 0 1) := by
    refine hΩc.subset_left_of_subset_union ((hf i).isOpenMap _ (isOpen_univ.prod isOpen_ball))
      (isOpen_iUnion fun j => isOpen_iUnion fun (_ : j ≠ i) =>
        (hf j).isOpenMap (univ ×ˢ ball 0 1) (isOpen_univ.prod isOpen_ball))
      (Set.disjoint_iUnion₂_right.2 fun j hj =>
        (hdisj hj.symm).mono (image_subset_range _ _) (image_subset_range _ _))
      (fun x hx => ?_) ⟨k, hKΩ ⟨1, rfl⟩, _, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h => hx (hCA h))
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have hclΩ : closure Ω ⊆ f i '' (univ ×ˢ ball 0 1) := by
    intro x hx
    have hxC : x ∉ C := fun h => by
      rw [hΩdef, closure_compl] at hx
      exact hx (hCAi h)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 hxC)
    have hxi : x ∈ f i '' (univ ×ˢ closedBall 0 1) :=
      closure_minimal (hΩtube.trans (image_mono (prod_mono_right ball_subset_closedBall)))
        (((isCompact_univ.prod (isCompact_closedBall _ _)).image (hf i).continuous).isClosed) hx
    obtain rfl : j = i := by
      by_contra hji
      exact Set.disjoint_left.1 (hdisj hji) (image_subset_range _ _ hj)
        (image_subset_range _ _ hxi)
    exact hj
  -- the frontier is one of the tori
  have hfrA : closure Ω ∩ A = frontier Ω := by
    rw [frontier, hΩo.interior_eq, Set.sdiff_eq, hΩdef, compl_compl]
  have hfr₀ : frontier Ω ⊆ frontier W := by
    intro x hx
    have hxA : x ∈ A := (hfrA.ge hx).2
    have hx₀ : x ∈ closure Ω₀ := by
      by_contra hcl
      have hmem : connectedComponentIn Ω₀ᶜ x ∈ 𝓝 x :=
        connectedComponentIn_mem_nhds (mem_of_superset
          (isClosed_closure.isOpen_compl.mem_nhds hcl) (compl_subset_compl.2 subset_closure))
      rw [← connectedComponentIn_eq hxA] at hmem
      have hxcl := (hfrA.ge hx).1
      rw [hΩdef, closure_compl] at hxcl
      exact hxcl (mem_interior_iff_mem_nhds.2 hmem)
    have hxW : x ∈ W := by
      by_contra hxW
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx₀ _
        ((hWcl.isOpen_compl.connectedComponentIn).mem_nhds
          (mem_connectedComponentIn (show x ∈ Wᶜ from hxW)))
      refine hAsub hxA ?_
      rw [hΩ₀, connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hxW
    refine ⟨subset_closure hxW, fun hxi => ?_⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx₀ _ (isOpen_interior.mem_nhds hxi)
    exact hΩ₀W hy' (interior_subset hy)
  obtain ⟨x₀, hx₀⟩ : (frontier Ω).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨k, hKΩ ⟨1, rfl⟩⟩, fun h => ?_⟩
    exact (h ▸ mem_univ c₀ : c₀ ∈ Ω) (hCA hc₀C)
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 (hWfr (hfr₀ hx₀))
  have hTorus : PreconnectedSpace Canon.Torus := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact inferInstanceAs (PreconnectedSpace (Circle × Circle))
  have hneg : ∀ p : Canon.Torus × ℝ, p.2 < 0 → e j p ∈ Ω₀ := by
    have hu0 : e j (u, 0) ∈ closure Ω₀ := by
      by_contra hcl
      have hxA : e j (u, 0) ∈ A := (hfrA.ge hx₀).2
      have hmem : connectedComponentIn Ω₀ᶜ (e j (u, 0)) ∈ 𝓝 (e j (u, 0)) :=
        connectedComponentIn_mem_nhds (mem_of_superset
          (isClosed_closure.isOpen_compl.mem_nhds hcl) (compl_subset_compl.2 subset_closure))
      rw [← connectedComponentIn_eq hxA] at hmem
      have hxcl := (hfrA.ge hx₀).1
      rw [hΩdef, closure_compl] at hxcl
      exact hxcl (mem_interior_iff_mem_nhds.2 hmem)
    obtain ⟨_, ⟨p₀, rfl⟩, hp₀⟩ := mem_closure_iff_nhds.1 hu0 _
      ((he j).isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))
    have hp₀' : p₀.2 < 0 := not_le.1 fun h => hΩ₀W hp₀ ((hmemW j p₀).2 h)
    intro p hp
    have hsub : e j '' (univ ×ˢ Iio 0) ⊆ connectedComponentIn Wᶜ (e j p₀) :=
      ((isPreconnected_univ.prod isPreconnected_Iio).image _
        (he j).isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
        ⟨p₀, ⟨mem_univ _, hp₀'⟩, rfl⟩
        (by rintro _ ⟨q, hq, rfl⟩ h; exact not_le.2 hq.2 ((hmemW j q).1 h))
    rw [hΩ₀, connectedComponentIn_eq hp₀]
    exact hsub ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  have hnonneg : ∀ p : Canon.Torus × ℝ, 0 ≤ p.2 → e j p ∈ A := by
    intro p hp
    rw [hA, connectedComponentIn_eq ((hfrA.ge hx₀).2)]
    exact ((isPreconnected_univ.prod isPreconnected_Ici).image _
      (he j).isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨(u, 0), ⟨mem_univ _, le_refl (0 : ℝ)⟩, rfl⟩
      (by rintro _ ⟨q, hq, rfl⟩ h; exact hΩ₀W h ((hmemW j q).2 hq.2))
      ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  have hmemcl : ∀ p : Canon.Torus × ℝ, e j p ∈ closure Ω ↔ p.2 ≤ 0 := by
    intro p
    constructor
    · intro hp
      by_contra hpos
      rw [hΩdef, closure_compl] at hp
      refine hp (interior_maximal ?_
        ((he j).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ)))))
        ⟨p, ⟨mem_univ _, not_le.1 hpos⟩, rfl⟩)
      rintro _ ⟨q, hq, rfl⟩
      exact hnonneg q hq.2.le
    · intro hp
      have hp' : p ∈ closure (univ ×ˢ Iio (0 : ℝ)) := by
        rw [closure_prod_eq, closure_univ, closure_Iio]
        exact ⟨mem_univ _, hp⟩
      refine closure_mono ?_ (image_closure_subset_closure_image
        (he j).isOpenEmbedding.continuous ⟨p, hp', rfl⟩)
      rintro _ ⟨q, hq, rfl⟩
      exact hΩ₀Ω (hneg q hq.2)
  have hfrj : frontier Ω = range fun x => e j (x, 0) := by
    refine Subset.antisymm ?_ ?_
    · have hconn : IsPreconnected (frontier Ω) := hfrA ▸
        Canon.isPreconnected_inter_of_isClosed_of_union_eq_univ isClosed_closure hAcl
          hΩc.closure isPreconnected_connectedComponentIn
          (eq_univ_of_univ_subset fun x _ => (em (x ∈ A)).symm.imp (fun h => subset_closure h) id)
      have hTc : ∀ l, IsClosed (range fun x => e l (x, 0)) := fun l =>
        (isCompact_range ((he l).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
      intro x hx
      by_contra hxj
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hWfr (hfr₀ hx))
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hconn _
        (⋃ l ∈ ({j}ᶜ : Set (Fin m)), range fun x => e l (x, 0))
        (hTc j) (Set.Finite.isClosed_biUnion (toFinite _) fun l _ => hTc l)
        (fun z hz => by
          obtain ⟨l', hl'⟩ := mem_iUnion.1 (hWfr (hfr₀ hz))
          by_cases h : l' = j
          · exact Or.inl (h ▸ hl')
          · exact Or.inr (mem_iUnion₂.2 ⟨l', h, hl'⟩))
        ⟨_, hx₀, u, rfl⟩ ⟨x, hx, mem_iUnion₂.2 ⟨l, fun h => hxj (h ▸ hl), hl⟩⟩
      obtain ⟨l', hne, hl'⟩ := mem_iUnion₂.1 hy'
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨q', hq'⟩ := hl'
      obtain ⟨h1, hp1⟩ := hproj j (q, 0)
      obtain ⟨h2, hp2⟩ := hproj l' (q', 0)
      refine Set.disjoint_left.1 (hadisj hne) ⟨_, hp2.symm⟩ ?_
      rw [show (⟨e l' (q', 0), h2⟩ : ↥U) = ⟨e j (q, 0), h1⟩ from Subtype.ext hq', hp1]
      exact mem_range_self _
    · rintro _ ⟨x, rfl⟩
      rw [← hfrA]
      exact ⟨(hmemcl _).2 le_rfl, hnonneg _ le_rfl⟩
  -- shrink the collar into the tube and turn it round
  obtain ⟨X, Y, -, hY, hX, hY0, hXY⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ)))
    (((hf i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage (he j).isOpenEmbedding.continuous)
    (by rintro ⟨x, t⟩ ⟨-, rfl⟩; exact hclΩ ((hmemcl _).2 le_rfl))
  obtain ⟨ε, hε, hεY⟩ := Metric.isOpen_iff.1 hY 0 (hY0 rfl)
  set σ : ℝ → ℝ := fun t => OpenPartialHomeomorph.univBall (0 : ℝ) ε (-t) with hσ
  have hσo : IsOpenEmbedding σ :=
    ((OpenPartialHomeomorph.univBall (0 : ℝ) ε).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)).comp (Homeomorph.neg ℝ).isOpenEmbedding
  have hσb : ∀ t, σ t ∈ ball (0 : ℝ) ε := fun t => by
    have := (OpenPartialHomeomorph.univBall (0 : ℝ) ε).map_source (x := -t) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hε] at this
  have hσval : ∀ t, σ t = -(ε * (√(1 + t ^ 2))⁻¹ * t) := fun t => by
    simp [hσ, OpenPartialHomeomorph.univBall, hε, OpenPartialHomeomorph.trans',
      OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply]
    ring
  have hσpos : ∀ t, σ t ≤ 0 ↔ 0 ≤ t := fun t => by
    rw [hσval, neg_nonpos]
    exact ⟨fun h => nonneg_of_mul_nonneg_right h (by positivity),
      fun h => mul_nonneg (by positivity) h⟩
  have hσ0 : σ 0 = 0 := by simp [hσval]
  have hscal : IsOpenEmbedding fun p : Canon.Torus × ℝ => e j (p.1, σ p.2) :=
    (he j).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hσo)
  refine ⟨fun p => e j (p.1, σ p.2), Ω, ⟨hscal, fun p y => ?_⟩, ?_, ?_, hΩo,
    ⟨⟨k, hKΩ ⟨1, rfl⟩⟩, hΩc⟩, hKΩ, hclΩ, ?_, fun p => ?_, ?_⟩
  · exact (he j).sameFibre_iff (p.1, σ p.2) y
  · rintro _ ⟨p, rfl⟩
    exact hXY ⟨hX (mem_univ p.1), hεY (hσb p.2)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    obtain ⟨h, -⟩ := hproj j (p.1, σ p.2)
    have hzU : e j (p.1, σ p.2) ∈ (⋃ l, range fun v => f l (v, 0))ᶜ := hU.subset h
    exact hzU (mem_iUnion.2 ⟨i, hmem⟩)
  · simp only [hσ0]
    exact hfrj
  · exact (hmemcl _).trans (hσpos p.2)
  · intro x hx y hxy
    have hmiss : ∀ z, S.SameFibre x z → z ∉ frontier Ω := by
      intro z hz hzf
      rw [hfrj] at hzf
      obtain ⟨q, rfl⟩ := hzf
      obtain ⟨v, rfl⟩ := ((he j).sameFibre_iff (q, 0) x).1 hz.symm
      exact hnonneg ((q.1, v), 0) le_rfl |> fun h => hx h
    have hsub : {z | S.SameFibre x z} ⊆ Ω ∪ (closure Ω)ᶜ := fun z hz => by
      by_cases hzc : z ∈ closure Ω
      · exact Or.inl (not_not.1 fun hzn => hmiss z hz ⟨hzc, hΩo.interior_eq.symm ▸ hzn⟩)
      · exact Or.inr hzc
    exact (isPreconnected_setOf_sameFibre S x).subset_left_of_subset_union hΩo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
      ⟨x, S.sameFibre_self hxy.1, hx⟩ hxy

end SeifertFibration

end Manifold3

end
