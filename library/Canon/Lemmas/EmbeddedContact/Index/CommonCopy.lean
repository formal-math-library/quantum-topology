/-
A pushed copy of a surface which is transverse to several surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.Fibre
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.EmbeddedContact.Index.Turns

/-!
# Common transverse copies

The relative intersection numbers of a surface with several others are all counted by one copy,
pushed by any short motion in the direction of the frame.  It avoids the points which more than one
point of the other surfaces is mapped to.

## Main definitions

* `EmbeddedContact.Parametrisation.sum u u'`: the disjoint union of two surfaces.
* `EmbeddedContact.IsPart j`: the map `j` embeds one surface in another one as an open part.
* `EmbeddedContact.Parametrisation.Avoids u X`: at the punctures the smooth surface `u` tends to
  compact sets which do not meet `X`.
* `EmbeddedContact.IsTransverseTo u v g`: the map `g` of the surface `v` meets the surface `u`
  transversally in finitely many points.

## Main results

* `EmbeddedContact.HasRelativeIntersection.eventually_eq`: short motions in the direction of the
  frame all give the relative intersection number.
* `EmbeddedContact.exists_isPushed_of_hasRelativeIntersection`: the common copy.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The disjoint union of two surfaces. -/
def Parametrisation.sum {M : Type*} (u u' : Parametrisation M) : Parametrisation M where
  Domain := u.Domain ⊕ u'.Domain
  punctures := u.punctures.disjSum u'.punctures
  map := Sum.elim u.map u'.map

/-- The map `j` embeds the surface `u` as an open part of the surface `U`. -/
structure IsPart {M : Type*} {u U : Parametrisation M} (j : u.Domain → U.Domain) : Prop where
  isOpenEmbedding : IsOpenEmbedding j
  mem_punctures_iff (z : u.Domain) : j z ∈ U.punctures ↔ z ∈ u.punctures
  map_eq (z : u.Domain) : U.map (j z) = u.map z
  exists_retraction (z : u.Domain) : ∃ r : U.Domain → u.Domain,
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r (j z) ∧ ∀ y, r (j y) = y

/-- The first surface in the disjoint union. -/
theorem isPart_inl {M : Type*} {u u' : Parametrisation M} :
    IsPart (u := u) (U := u.sum u') Sum.inl where
  isOpenEmbedding := IsOpenEmbedding.inl
  mem_punctures_iff _ := Finset.inl_mem_disjSum
  map_eq _ := rfl
  exists_retraction z := ⟨Sum.elim id fun _ => z,
    (contMDiff_id.sumElim contMDiff_const).contMDiffAt, fun _ => rfl⟩

/-- The second surface in the disjoint union. -/
theorem isPart_inr {M : Type*} {u u' : Parametrisation M} :
    IsPart (u := u') (U := u.sum u') Sum.inr where
  isOpenEmbedding := IsOpenEmbedding.inr
  mem_punctures_iff _ := Finset.inr_mem_disjSum
  map_eq _ := rfl
  exists_retraction z := ⟨Sum.elim (fun _ => z) id,
    (contMDiff_const.sumElim contMDiff_id).contMDiffAt, fun _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Set M} {u u' U v : Parametrisation M} {j : u.Domain → U.Domain}

/-- The surface `u` is compact and smooth off its punctures, where it tends to compact sets which do
not meet `X`. -/
structure Parametrisation.Avoids (u : Parametrisation M) (X : Set M) : Prop where
  isManifold : IsManifold 𝓘(ℂ) ω u.Domain
  compactSpace : CompactSpace u.Domain
  t2Space : T2Space u.Domain
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior
  exists_end (p : u.Domain) : p ∈ u.punctures →
    ∃ σ C, TendsToEnd (fun _ => u.map) p σ C ∧ IsCompact C ∧ Disjoint C X

namespace IsPart

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a point of a part the map of the larger surface is that of the part, after a smooth map. -/
theorem exists_eventuallyEq (h : IsPart j) (z : u.Domain) : ∃ r : U.Domain → u.Domain,
    r (j z) = z ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r (j z) ∧ U.map =ᶠ[𝓝 (j z)] u.map ∘ r := by
  obtain ⟨r, hr, hrj⟩ := h.exists_retraction z
  refine ⟨r, hrj z, hr, ?_⟩
  filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self z)]
  rintro _ ⟨y, rfl⟩
  rw [comp_apply, hrj, h.map_eq]

/-- The map of the larger surface is smooth where that of the part is. -/
theorem contMDiffAt (h : IsPart j) {z : u.Domain}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ U.map (j z) := by
  obtain ⟨r, hrz, hr, he⟩ := h.exists_eventuallyEq z
  exact (ContMDiffAt.comp (j z) (hrz.symm ▸ hu) hr).congr_of_eventuallyEq he

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The limits at a puncture of a part are those of the larger surface. -/
theorem tendsToEnd (h : IsPart j) {p : u.Domain} {σ : ℤˣ} {C : Set M}
    (hp : TendsToEnd (fun _ => u.map) p σ C) : TendsToEnd (fun _ => U.map) (j p) σ C := by
  have h1 {q : ℝ × M → Prop} (hq : ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, q (u.map z)) :
      ∀ᶠ z in 𝓝[≠] j p, ∀ t ∈ Icc (0 : ℝ) 1, q (U.map z) := by
    rw [eventually_nhdsWithin_iff, ← h.isOpenEmbedding.map_nhds_eq, eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.1 hq] with z hz hzp t ht
    rw [h.map_eq]
    exact hz (fun h => hzp (congrArg j h)) t ht
  exact ⟨fun R => h1 (q := fun x => R < ((σ : ℤ) : ℝ) * x.1) (hp.height R),
    fun {N} hN => h1 (q := fun x => x.2 ∈ N) (hp.near hN)⟩

end IsPart

/-- The disjoint union of two surfaces with ends off `X`. -/
theorem Parametrisation.Avoids.sum (h : u.Avoids X) (h' : u'.Avoids X) : (u.sum u').Avoids X where
  isManifold :=
    have := h.isManifold
    have := h'.isManifold
    inferInstanceAs (IsManifold 𝓘(ℂ) ω (u.Domain ⊕ u'.Domain))
  compactSpace :=
    have := h.compactSpace
    have := h'.compactSpace
    inferInstanceAs (CompactSpace (u.Domain ⊕ u'.Domain))
  t2Space :=
    have := h.t2Space
    have := h'.t2Space
    inferInstanceAs (T2Space (u.Domain ⊕ u'.Domain))
  contMDiffOn := by
    have := h.t2Space
    have := h'.t2Space
    rintro (z | z) hz
    · exact (isPart_inl.contMDiffAt (h.contMDiffOn.contMDiffAt (u.isOpen_interior.mem_nhds
        fun h => hz ((isPart_inl.mem_punctures_iff z).2 h)))).contMDiffWithinAt
    · exact (isPart_inr.contMDiffAt (h'.contMDiffOn.contMDiffAt (u'.isOpen_interior.mem_nhds
        fun h => hz ((isPart_inr.mem_punctures_iff z).2 h)))).contMDiffWithinAt
  exists_end := by
    rintro (p | p) hp
    · obtain ⟨σ, C, h1, h2⟩ := h.exists_end p ((isPart_inl.mem_punctures_iff p).1 hp)
      exact ⟨σ, C, isPart_inl.tendsToEnd h1, h2⟩
    · obtain ⟨σ, C, h1, h2⟩ := h'.exists_end p ((isPart_inr.mem_punctures_iff p).1 hp)
      exact ⟨σ, C, isPart_inr.tendsToEnd h1, h2⟩

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {g : v.Domain → ℝ × M}

variable (α) in
/-- The map `g` of the punctured surface `v` meets the surface `u` transversally in finitely many
points. -/
def IsTransverseTo (u v : Parametrisation M) (g : v.Domain → ℝ × M) : Prop :=
  {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2}.Finite ∧
    TransverseOn α u.map g (u.interior ×ˢ v.interior)

/-- A constant map has no transverse intersections. -/
theorem intersectionSign_const {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] (y : ℝ × M) (g : D' → ℝ × M) (z : D) (w : D') :
    intersectionSign α (fun _ : D => y) g z w = 0 := by
  have h1 : pairDeriv (fun _ : D => y) z 1 = 0 := by
    simp only [pairDeriv, mfderiv_const]
    rfl
  rw [intersectionSign, ← volumeForm_apply, (volumeForm α y.2).map_coord_zero 0 h1, sign_zero]
  rfl

/-- A map which is transverse to a surface is transverse to its parts. -/
theorem IsPart.isTransverseTo (h : IsPart j) (hα : IsContactForm o α)
    (hu : ∀ z ∈ u.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z)
    (hg : ∀ w ∈ v.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g w)
    (hU : IsTransverseTo α U v g) : IsTransverseTo α u v g := by
  have hj {z : u.Domain} (hz : z ∈ u.interior) : j z ∈ U.interior :=
    fun h' => hz ((h.mem_punctures_iff z).1 h')
  refine ⟨(hU.1.preimage (h.isOpenEmbedding.injective.prodMap injective_id).injOn).subset
    fun r hr => ⟨⟨hj hr.1.1, hr.1.2⟩, (h.map_eq _).trans hr.2⟩, fun r hr he => ?_⟩
  obtain ⟨ρ, hρz, hρ, hUρ⟩ := h.exists_eventuallyEq r.1
  have hud := (hu _ hr.1).mdifferentiableAt (by simp)
  have hgd := (hg _ hr.2).mdifferentiableAt (by simp)
  refine (intersectionSign_ne_zero_iff hα hud hgd).2 fun y => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := (intersectionSign_ne_zero_iff hα
    ((h.contMDiffAt (hu _ hr.1)).mdifferentiableAt (by simp)) hgd).1
      (hU.2 (j r.1, r.2) ⟨hj hr.1, hr.2⟩ ((h.map_eq _).trans he)) y
  have h1 := exists_mfderiv_eq (hρ.mdifferentiableAt (by simp)) (hρz.symm ▸ hud) hUρ a
  rw [hρz] at h1
  obtain ⟨a', ha'⟩ := h1
  exact ⟨(a', b), (congrArg (· + _) ha').trans hab⟩

/-- **Common copies.** A surface which is moved off the orbits at the ends of several surfaces has a
copy, equal to it near the punctures and as close to it as we like, that is transverse to all of
them. -/
theorem exists_isPushed_of_avoids [T2Space M] (hα : IsContactForm o α) [IsManifold 𝓘(ℂ) ω v.Domain]
    [CompactSpace v.Domain] [T2Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {σ : v.Domain → ℤˣ}
    {C : v.Domain → Set M}
    (hC : ∀ p ∈ v.punctures, TendsToEnd (fun _ => v.map) p (σ p) (C p) ∧ IsCompact (C p))
    {Q : M → M} (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q) (hX : ∀ p ∈ v.punctures, ∀ x ∈ C p, Q x ∈ X)
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) (K : Type*) [Finite K] :
    ∀ u : K → Parametrisation M, (∀ k, (u k).Avoids X) → ∀ w : Parametrisation M, w.Avoids X →
      ∃ g : v.Domain → ℝ × M, IsPushed v Q g ∧ (∀ z ∈ v.interior, (Q (v.map z).2, (g z).2) ∈ W) ∧
        IsTransverseTo α w v g ∧ ∀ k, IsTransverseTo α (u k) v g := by
  induction K using Finite.induction_empty_option with
  | of_equiv f h =>
    intro u hu w hw
    obtain ⟨g, h1, h2, h3, h4⟩ := h (u ∘ f) (fun k => hu (f k)) w hw
    exact ⟨g, h1, h2, h3, f.surjective.forall.2 h4⟩
  | h_empty =>
    intro _ _ w ⟨_, _, _, hws, hwe⟩
    choose! τ B hB using hwe
    obtain ⟨g, S, h1, h2, h3, h4⟩ := exists_isPushed_near hα hws hv
      (fun p hp => ⟨(hB p hp).1, (hB p hp).2.1⟩) hC hQ
      (fun p hp p' hp' _ x hx h => disjoint_left.1 (hB p hp).2.2 h (hX p' hp' x hx)) hW
    exact ⟨g, h1, h2, ⟨h3 ▸ S.finite_toSet, fun r hr he => h4 r (Finset.mem_coe.1 (h3 ▸ ⟨hr, he⟩))⟩,
      nofun⟩
  | h_option h =>
    intro u hu w hw
    obtain ⟨g, h1, h2, h3, h4⟩ := h (fun k => u (some k)) (fun k => hu _) _ (hw.sum (hu none))
    have hs {u : Parametrisation M} (h : u.Avoids X) : ∀ z ∈ u.interior,
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z := fun z hz =>
      have := h.t2Space
      h.contMDiffOn.contMDiffAt (u.isOpen_interior.mem_nhds hz)
    have hg : ∀ w ∈ v.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g w := fun w hw =>
      h1.1.contMDiffAt (v.isOpen_interior.mem_nhds hw)
    exact ⟨g, h1, h2, isPart_inl.isTransverseTo hα (hs hw) hg h3,
      Option.forall.2 ⟨isPart_inr.isTransverseTo hα (hs (hu none)) hg h3, h4⟩⟩

/-- **Short motions** in the direction of the frame all give the relative intersection number. -/
theorem HasRelativeIntersection.eventually_eq [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) {P : ℝ → M → M} (hP : IsMotion P ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q' : ℤ,
      HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε)) q' → q' = q := by
  obtain ⟨Q, hQ, hq⟩ := h.exists_isMotion hα
  obtain ⟨hu, hv, -⟩ := id h
  obtain ⟨-, -, -, -, hue⟩ := id hu
  obtain ⟨-, -, -, -, hve⟩ := id hv
  choose! σ C k hC using hue
  choose! σ' C' k' hC' using hve
  have h1 := hQ.eventually_eq_add (d := 0) hα hJ he hP hu hv hv
    ⟨σ, C, k, fun p hp => (hC p hp).1, rfl, rfl⟩ ⟨σ', C', k', fun p hp => (hC' p hp).1, rfl, rfl⟩
    fun B hB => by
      obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_support_union (Finset.mem_inter.1 hB).1
      obtain ⟨⟨-, γ, T, -, hγ, hγC, -⟩, hp', -⟩ := hC p hp
      exact hasTurns_zero hα hJ ⟨γ, T, hγ, hγC⟩ hp' fun _ _ => rfl
  filter_upwards [hq, h1] with ε h2 h3 q' h4
  simpa using h3 q q' h2 h4

/-- **One transverse copy** of a surface, pushed by a short motion, counts the relative intersection
numbers with several surfaces, and avoids the points over which these have more than one point. -/
theorem exists_isPushed_of_hasRelativeIntersection [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) {K : Type*} [Finite K] {u : K → Parametrisation M}
    (hu : {q | ¬ (fibre u q).Subsingleton}.Finite) {v : Parametrisation M}
    (hv : IsFramedSurface α ψ v) {q : K → ℤ} (hq : ∀ k, HasRelativeIntersection α ψ (u k) v (q k))
    {P : ℝ → M → M} (hP : IsMotion P ψ) {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : v.Domain → ℝ × M, IsPushed v (P ε) g ∧
      (∀ z ∈ v.interior, ((v.map z).2, (g z).2) ∈ W ∧ (fibre u (g z)).Subsingleton) ∧
      ∀ k, {r ∈ (u k).interior ×ˢ v.interior | (u k).map r.1 = g r.2}.Finite ∧
        TransverseOn α (u k).map g ((u k).interior ×ˢ v.interior) ∧
        intersectionCount α (u k).map g ((u k).interior ×ˢ v.interior) = q k := by
  obtain ⟨σ', C', hC'⟩ := hv.exists_ends hα
  choose σ C hC using fun k => (hq k).1.exists_ends hα
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := hv
  have hPs (ε : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (P ε) :=
    hP.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- short motions are close to the identity
  have hclose : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, (x, P ε x) ∈ interior W := by
    refine nhdsWithin_le_nhds ?_
    have h1 : Continuous fun q : ℝ × M => (q.2, P q.1 q.2) :=
      continuous_snd.prodMk hP.contMDiff.continuous
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε x => (x, P ε x) ∈ interior W) fun x _ => (isOpen_interior.preimage h1).mem_nhds
        (by simpa [hP.map_zero] using subset_interior_iff_mem_nhdsSet.2 hW (mem_diagonal x))]
      with ε hε x using hε x (mem_univ x)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, ∀ p ∈ (u k).punctures, ∀ p' ∈ v.punctures, ∀ x ∈ C' p',
      P ε x ∉ C k p :=
    eventually_all.2 fun k => (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2
      fun p' hp' => hP.eventually_notMem hα (hC k p hp).2.1 (hC' p' hp').2.1 (hC' p' hp').2.2
  filter_upwards [hclose, hd, eventually_all.2 fun k => (hq k).eventually_eq hα hJ he hP]
    with ε hε hεd hεq
  have hPc := (hPs ε).continuous
  -- pairs close to the moved points
  let B : Set (M × M) := (fun x : M × M => (P ε x.1, x.2)) '' (interior W)ᶜ
  have hB : Bᶜ ∈ 𝓝ˢ (diagonal M) := by
    refine ((isOpen_interior.isClosed_compl.isCompact.image
      (by fun_prop)).isClosed.isOpen_compl.mem_nhdsSet).2 ?_
    rintro _ hx ⟨x, hx', rfl⟩
    exact hx' ((Prod.ext rfl (mem_diagonal_iff.1 hx) : (x.1, P ε x.1) = x) ▸ hε x.1)
  -- the constant surfaces at the points over which there are several points
  have := hu.to_subtype
  let c (y : ℝ × M) : Parametrisation M := { Domain := v.Domain, punctures := ∅, map := fun _ => y }
  let X : Set M := ⋃ p ∈ v.punctures, P ε '' C' p
  have hc (y : ℝ × M) : (c y).Avoids X := ⟨hv1, hv2, hv3, contMDiffOn_const, by simp [c]⟩
  have huX (k : K) : (u k).Avoids X := by
    obtain ⟨h1, h2, h3, h4, -⟩ := (hq k).1
    refine ⟨h1, h2, h3, h4, fun p hp => ⟨σ k p, C k p, (hC k p hp).1.1, (hC k p hp).1.2, ?_⟩⟩
    refine disjoint_left.2 fun y hy hyX => ?_
    obtain ⟨p', hp', x, hx, rfl⟩ := mem_iUnion₂.1 hyX
    exact hεd k p hp p' hp' x hx hy
  let _ := ChartedSpace.empty ℂ Empty
  let w : Parametrisation M := { Domain := Empty, punctures := ∅, map := nofun }
  have hw : w.Avoids X := ⟨inferInstanceAs (IsManifold 𝓘(ℂ) ω Empty),
    inferInstanceAs (CompactSpace Empty), inferInstanceAs (T2Space Empty), fun z => z.elim,
    fun p => p.elim⟩
  obtain ⟨g, hg, hgB, -, hgu⟩ := exists_isPushed_of_avoids (X := X) hα hvs
    (fun p hp => (hC' p hp).1) (hPs ε) (fun p hp x hx => mem_iUnion₂.2 ⟨p, hp, x, hx, rfl⟩) hB _
      (Sum.elim u fun y : {q | ¬ (fibre u q).Subsingleton} => c y)
        (Sum.rec huX fun y => hc y) w hw
  refine ⟨g, hg, fun z hz => ⟨?_, ?_⟩, fun k => ⟨(hgu (.inl k)).1, (hgu (.inl k)).2, ?_⟩⟩
  · by_contra h
    exact hgB z hz ⟨((v.map z).2, (g z).2), fun h' => h (interior_subset h'), rfl⟩
  · by_contra h
    exact (hgu (.inr ⟨g z, h⟩)).2 (z, z) ⟨Finset.notMem_empty z, hz⟩ rfl
      (intersectionSign_const (g z) g z z)
  · obtain ⟨h1, h2, h3, h4, -⟩ := (hq k).1
    obtain ⟨hf, ht⟩ := hgu (.inl k)
    rw [← hεq k _ (hg.hasIntersectionNumber (fun p hp => (hC k p hp).1) (fun p hp => (hC' p hp).1)
      h4 hPc (fun p hp p' hp' _ => hεd k p hp p' hp') hf.coe_toFinset fun r hr =>
        ht r (hf.mem_toFinset.1 hr).1 (hf.mem_toFinset.1 hr).2)]
    exact finsum_mem_eq_finite_toFinset_sum _ hf

end EmbeddedContact
