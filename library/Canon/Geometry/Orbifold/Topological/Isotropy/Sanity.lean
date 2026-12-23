import Canon.Geometry.Orbifold.Topological.Isotropy
import Canon.Geometry.Orbifold.Topological.Sanity
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Isotropy

/-!
# Tests for the isotropy group of a point of an orbifold

* The chosen chart belongs to the atlas, its group has the least order among the charts of the
  atlas about the point, and the chosen point lies over the given point.  Any other such choice has
  an isomorphic stabilizer.
* The isotropy group is the stabilizer of the chosen point up to elements that act in the same way
  near it.  It is finite, and its order divides the order of the group of the chart.
* The choices are harmless: the isotropy group of `x` can be computed from any point over `x` in any
  chart of the atlas, and two atlases of one orbifold have isomorphic isotropy groups.
* For an effective chart it is the stabilizer of any point over `x`.  An effective chart whose group
  fixes a point over `x` has the isotropy group for its group, the smallest among the groups of the
  charts about `x`.
* In an atlas whose charts all have trivial groups, as for a manifold, every isotropy group is
  trivial.
* The local models: in `ℝⁿ/Γ`, for a finite group `Γ` of linear maps, the isotropy group of the image
  of a point is the stabilizer of the point.
* The mirror: on the half-line `[0, ∞) = ℝ/{±1}` the isotropy group has order two at the origin
  and order one elsewhere, in the atlas of the mirror chart alone and in the atlas with the chart
  of the regular part added.
* On the cone `ℝ²/ℤ_k` the isotropy group has order `k` at the cone point, an elliptic point of order
  `k`, and order one elsewhere.
* For the effective charts `OrbifoldChart` the subgroup `OrbifoldChart.isotropy` and the group
  `OrbifoldAtlas.isotropyGroup` are the stabilizer in the corresponding chart.
-/

namespace OrbifoldIsotropySanity

open TopologicalOrbifold TopologicalOrbifoldSanity MulAction TopologicalSpace Topology
open ComplementaryLemmas.OrbifoldIsotropy

universe u

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-! ### The chosen lift -/

/-- The chosen lift is a lift of the point in a chart of the atlas about the point whose group
has the least order. -/
theorem liftAt_mem_minimalLiftsAt (A : Atlas n X) (x : X) : A.liftAt x ∈ A.minimalLiftsAt x :=
  (A.minimalLiftsAt_nonempty x).some_mem

/-- The chosen chart about a point belongs to the atlas. -/
theorem liftAt_mem_charts (A : Atlas n X) (x : X) : (A.liftAt x).1 ∈ A.charts :=
  (liftAt_mem_minimalLiftsAt A x).1.1

/-- The chosen lift lies over the point. -/
theorem proj_liftAt (A : Atlas n X) (x : X) : (A.liftAt x).1.proj (A.liftAt x).2 = x :=
  (liftAt_mem_minimalLiftsAt A x).1.2

/-- The group of the chosen chart is at most as large as the group of any chart of the atlas
about the point. -/
theorem card_liftAt_le (A : Atlas n X) (x : X) (c : Chart n X) (hc : c ∈ A.charts)
    (hx : x ∈ c.domain) : Nat.card (A.liftAt x).1.Γ ≤ Nat.card c.Γ := by
  obtain ⟨y, hy⟩ : ∃ y : c.cover, c.proj y = x := (Set.ext_iff.1 (range_proj c) _).2 hx
  exact (liftAt_mem_minimalLiftsAt A x).2 ⟨c, y⟩ ⟨hc, hy⟩

/-- The point lies in the domain of the chosen chart. -/
theorem mem_domain_liftAt (A : Atlas n X) (x : X) : x ∈ (A.liftAt x).1.domain := by
  have h := proj_mem_domain (A.liftAt x).1 (A.liftAt x).2
  rwa [proj_liftAt] at h

/-- A property of all the lifts of a point in the charts of an atlas holds for the chosen one. -/
theorem liftAt_induction (A : Atlas n X) (x : X) {motive : (Σ c : Chart n X, c.cover) → Prop}
    (h : ∀ (c : Chart n X) (y : c.cover), c ∈ A.charts → c.proj y = x → motive ⟨c, y⟩) :
    motive (A.liftAt x) :=
  h _ _ (liftAt_mem_charts A x) (proj_liftAt A x)

/-- A chart of the atlas with the same domain as the chosen chart has a group of the same
order. -/
theorem card_eq_card_liftAt (A : Atlas n X) (x : X) (c : Chart n X) (hc : c ∈ A.charts)
    (h : c.domain = (A.liftAt x).1.domain) : Nat.card c.Γ = Nat.card (A.liftAt x).1.Γ :=
  atlas_card_eq_of_domain_eq A hc (liftAt_mem_charts A x) h

/-- The points of a chart over the image of a point form its orbit. -/
theorem preimage_proj_eq_orbit (c : Chart n X) (y : c.cover) :
    c.proj ⁻¹' {c.proj y} = orbit c.Γ y := by
  ext z
  rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, proj_eq_proj_iff]
  rfl

/-- The number of points over `x` in the chosen chart, times the order of the stabilizer of the
chosen one, is the order of the group of the chart. -/
theorem ncard_preimage_mul_card_stabilizer_liftAt (A : Atlas n X) (x : X) :
    ((A.liftAt x).1.proj ⁻¹' {x}).ncard *
      Nat.card (stabilizer (A.liftAt x).1.Γ (A.liftAt x).2) = Nat.card (A.liftAt x).1.Γ := by
  have h := preimage_proj_eq_orbit (A.liftAt x).1 (A.liftAt x).2
  rw [proj_liftAt] at h
  rw [h, ← Nat.card_coe_set_eq, Nat.card_congr (orbitEquivQuotientStabilizer _ _)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- The choice is harmless: two lifts of a point in charts about it whose groups have the least order
have isomorphic stabilizers. -/
theorem nonempty_mulEquiv_of_mem_minimalLiftsAt (A : Atlas n X) (x : X)
    (p q : Σ c : Chart n X, c.cover) (hp : p ∈ A.minimalLiftsAt x) (hq : q ∈ A.minimalLiftsAt x) :
    Nonempty (stabilizer p.1.Γ p.2 ≃* stabilizer q.1.Γ q.2) := by
  have hx {r : Σ c : Chart n X, c.cover} (hr : r ∈ A.minimalLiftsAt x) : x ∈ r.1.domain :=
    hr.1.2 ▸ proj_mem_domain r.1 r.2
  obtain ⟨e, he, hxe, ⟨s⟩, ⟨t⟩⟩ := atlas_exists_transition_both A hp.1.1 hq.1.1 x (hx hp) (hx hq)
  obtain ⟨w, hw⟩ : ∃ w : e.cover, e.proj w = x := (Set.ext_iff.1 (range_proj e) _).2 hxe
  obtain ⟨e₁⟩ := nonempty_mulEquiv_of_isFull s (isFull_of_card_le s (hp.2 ⟨e, w⟩ ⟨he, hw⟩)) w
  obtain ⟨e₂⟩ := nonempty_mulEquiv_of_isFull t (isFull_of_card_le t (hq.2 ⟨e, w⟩ ⟨he, hw⟩)) w
  obtain ⟨e₃⟩ := nonempty_mulEquiv_stabilizer p.1 _ _ ((s.proj_lift w).trans (hw.trans hp.1.2.symm))
  obtain ⟨e₄⟩ := nonempty_mulEquiv_stabilizer q.1 _ _ ((t.proj_lift w).trans (hw.trans hq.1.2.symm))
  exact ⟨e₃.symm.trans (e₁.symm.trans (e₂.trans e₄))⟩

/-- The element of the isotropy group that an element of the stabilizer of the chosen lift gives:
a surjective homomorphism. -/
def toIsotropyGroup (A : Atlas n X) (x : X) :
    stabilizer (A.liftAt x).1.Γ (A.liftAt x).2 →* A.isotropyGroup x :=
  QuotientGroup.mk' _

/-- Every element of the isotropy group comes from the stabilizer of the chosen lift. -/
theorem toIsotropyGroup_surjective (A : Atlas n X) (x : X) :
    Function.Surjective (toIsotropyGroup A x) :=
  QuotientGroup.mk'_surjective _

/-- Two elements of the stabilizer of the chosen lift give the same element of the isotropy group
exactly when they act in the same way near this lift. -/
theorem toIsotropyGroup_eq_iff (A : Atlas n X) (x : X)
    (γ δ : stabilizer (A.liftAt x).1.Γ (A.liftAt x).2) :
    toIsotropyGroup A x γ = toIsotropyGroup A x δ ↔ ∀ᶠ z in 𝓝 (A.liftAt x).2, γ • z = δ • z := by
  refine QuotientGroup.eq.trans ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with z hz
    rw [mul_smul, inv_smul_eq_iff] at hz
    exact hz.symm
  · change ∀ᶠ z in 𝓝 (A.liftAt x).2, (γ⁻¹ * δ) • z = z
    filter_upwards [h] with z hz
    rw [mul_smul, inv_smul_eq_iff, hz]

/-- The isotropy group is finite. -/
theorem finite_isotropyGroup (A : Atlas n X) (x : X) : Finite (A.isotropyGroup x) :=
  .of_surjective _ (toIsotropyGroup_surjective A x)

/-- The order of the isotropy group divides the order of the group of the chart. -/
theorem card_isotropyGroup_dvd (A : Atlas n X) (x : X) :
    Nat.card (A.isotropyGroup x) ∣ Nat.card (A.liftAt x).1.Γ :=
  (Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)

/-! ### Independence of the choices and of the atlas -/

variable {c d : Chart n X}

/-- The stabilizer of a point of the open set `Ũ` of a chart, up to the elements that act trivially
near the point. -/
abbrev LocalGroup (c : Chart n X) (y : c.cover) : Type :=
  stabilizer c.Γ y ⧸ fixingNear c y

/-- A transition does not change this group. -/
theorem nonempty_mulEquiv_lift (s : c.Transition d) (y : c.cover) :
    Nonempty (LocalGroup c y ≃* LocalGroup d (s.lift y)) := by
  let φ : stabilizer c.Γ y →* stabilizer d.Γ (s.lift y) :=
    (s.f.comp (stabilizer c.Γ y).subtype).codRestrict _ fun γ =>
      map_stabilizer_le s y ⟨γ, γ.2, rfl⟩
  let ψ : stabilizer c.Γ y →* LocalGroup d (s.lift y) := (QuotientGroup.mk' _).comp φ
  have hker : fixingNear c y = ψ.ker := by
    ext γ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact (eventually_map_smul_eq_iff s y γ).symm
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨γ, hγ, h⟩ := exists_eventually_smul_eq s y δ δ.2
    refine ⟨⟨γ, hγ⟩, QuotientGroup.eq.2 ?_⟩
    change ∀ᶠ w in 𝓝 (s.lift y), ((s.f γ)⁻¹ * (δ : d.Γ)) • w = w
    filter_upwards [h] with w hw
    rw [mul_smul, hw, inv_smul_smul]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

/-- It is the same for two points of a chart over one point of the space. -/
theorem nonempty_mulEquiv_of_proj_eq (y z : c.cover) (h : c.proj y = c.proj z) :
    Nonempty (LocalGroup c y ≃* LocalGroup c z) := by
  obtain ⟨γ, rfl⟩ := (proj_eq_proj_iff c y z).1 h
  exact nonempty_mulEquiv_lift (Transition.translate γ (Transition.refl c)) y

/-- It is the same for two points over one point of the space in any two charts of an atlas. -/
theorem nonempty_mulEquiv_of_mem_charts (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (y : c.cover) (z : d.cover) (h : c.proj y = d.proj z) :
    Nonempty (LocalGroup c y ≃* LocalGroup d z) := by
  obtain ⟨e, he, hxe, ⟨s⟩, ⟨t⟩⟩ := atlas_exists_transition_both A hc hd (c.proj y)
    (proj_mem_domain c y) (h ▸ proj_mem_domain d z)
  obtain ⟨w, hw⟩ : ∃ w : e.cover, e.proj w = c.proj y := (Set.ext_iff.1 (range_proj e) _).2 hxe
  obtain ⟨e₁⟩ := nonempty_mulEquiv_lift s w
  obtain ⟨e₂⟩ := nonempty_mulEquiv_lift t w
  obtain ⟨e₃⟩ := nonempty_mulEquiv_of_proj_eq _ _ ((s.proj_lift w).trans hw)
  obtain ⟨e₄⟩ := nonempty_mulEquiv_of_proj_eq _ _ ((t.proj_lift w).trans (hw.trans h))
  exact ⟨e₃.symm.trans (e₁.symm.trans (e₂.trans e₄))⟩

/-- The choices are harmless: the isotropy group can be computed from any point over `x` in any
chart of the atlas. -/
theorem nonempty_mulEquiv_isotropyGroup (A : Atlas n X) (hc : c ∈ A.charts) (y : c.cover) :
    Nonempty (LocalGroup c y ≃* A.isotropyGroup (c.proj y)) :=
  nonempty_mulEquiv_of_mem_charts A hc (liftAt_mem_charts A _) y _ (proj_liftAt A _).symm

/-- An atlas and a part of it have isomorphic isotropy groups. -/
theorem nonempty_mulEquiv_of_isSubatlas {A B : Atlas n X} (h : A.IsSubatlas B) (x : X) :
    Nonempty (A.isotropyGroup x ≃* B.isotropyGroup x) := by
  have e := nonempty_mulEquiv_isotropyGroup B (h.1 (liftAt_mem_charts A x)) (A.liftAt x).2
  rwa [proj_liftAt] at e

/-- **The isotropy group depends on the orbifold alone.**  Two atlases that give the same orbifold
have isomorphic isotropy groups at every point. -/
theorem nonempty_mulEquiv_isotropyGroup_of_mk_eq [T2Space X] (A B : Atlas n X)
    (h : TopologicalOrbifold.mk A = TopologicalOrbifold.mk B) (x : X) :
    Nonempty (A.isotropyGroup x ≃* B.isotropyGroup x) := by
  have key : ∀ A B : Atlas n X, Relation.EqvGen Atlas.Mergeable A B →
      Nonempty (A.isotropyGroup x ≃* B.isotropyGroup x) := fun A B hAB => by
    induction hAB with
    | rel A B h =>
      obtain ⟨C, hA, hB⟩ := h
      obtain ⟨e⟩ := nonempty_mulEquiv_of_isSubatlas hA x
      obtain ⟨e'⟩ := nonempty_mulEquiv_of_isSubatlas hB x
      exact ⟨e.trans e'.symm⟩
    | refl A => exact ⟨MulEquiv.refl _⟩
    | symm A B _ ih => exact ih.map MulEquiv.symm
    | trans A B C _ _ ih₁ ih₂ => exact ih₁.elim fun e => ih₂.map e.trans
  exact key A B (mk_eq_mk_iff.1 h)

/-! ### Effective charts -/

/-- In an effective chart only the identity acts trivially near a point. -/
theorem fixingNear_eq_bot (hc : IsEffective c) (y : c.cover) : fixingNear c y = ⊥ := by
  refine eq_bot_iff.2 fun γ hγ => Subgroup.mem_bot.2 (Subtype.ext ?_)
  by_contra h
  have h1 : y ∈ interior {z : c.cover | (γ : c.Γ) • z = z} := mem_interior_iff_mem_nhds.2 hγ
  rwa [hc γ h] at h1

/-- For an effective chart the isotropy group of `x` is the stabilizer of any point over `x`. -/
theorem nonempty_stabilizer_mulEquiv_isotropyGroup (A : Atlas n X) (hc : c ∈ A.charts)
    (he : IsEffective c) (y : c.cover) :
    Nonempty (stabilizer c.Γ y ≃* A.isotropyGroup (c.proj y)) :=
  (nonempty_mulEquiv_isotropyGroup A hc y).map
    ((QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq (fixingNear_eq_bot he y).symm)).trans)

/-- The order of the isotropy group is at most the order of the group of any chart about the
point, in any atlas that gives the same orbifold. -/
theorem card_isotropyGroup_le [T2Space X] (A B : Atlas n X)
    (h : TopologicalOrbifold.mk A = TopologicalOrbifold.mk B) (x : X) (hc : c ∈ B.charts)
    (hx : x ∈ c.domain) : Nat.card (A.isotropyGroup x) ≤ Nat.card c.Γ := by
  obtain ⟨e⟩ := nonempty_mulEquiv_isotropyGroup_of_mk_eq A B h x
  rw [Nat.card_congr e.toEquiv]
  exact (Nat.le_of_dvd Nat.card_pos (card_isotropyGroup_dvd B x)).trans (card_liftAt_le B x c hc hx)

/-- If the group of an effective chart fixes a point over `x`, then it is the isotropy group of `x`:
the smallest among the groups of the charts about `x`. -/
theorem nonempty_group_mulEquiv_isotropyGroup (A : Atlas n X) (hc : c ∈ A.charts)
    (he : IsEffective c) (y : c.cover) (h : ∀ γ : c.Γ, γ • y = y) :
    Nonempty (c.Γ ≃* A.isotropyGroup (c.proj y)) := by
  have e := nonempty_stabilizer_mulEquiv_isotropyGroup A hc he y
  rw [show stabilizer c.Γ y = ⊤ from eq_top_iff.2 fun γ _ => h γ] at e
  exact e.map Subgroup.topEquiv.symm.trans

/-! ### Manifolds -/

/-- In an atlas all of whose charts have trivial groups, every isotropy group is trivial. -/
theorem subsingleton_isotropyGroup (A : Atlas n X) (h : ∀ c ∈ A.charts, Subsingleton c.Γ) (x : X) :
    Subsingleton (A.isotropyGroup x) := by
  have := h _ (liftAt_mem_charts A x)
  exact (toIsotropyGroup_surjective A x).subsingleton

/-- A manifold as an orbifold: its isotropy groups are trivial. -/
theorem subsingleton_isotropyGroup_ofChartedSpace (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    Subsingleton ((Atlas.ofChartedSpace (n := n) M).isotropyGroup x) :=
  subsingleton_isotropyGroup _ (fun _ hc => subsingleton_of_mem_ofLocallyEuclidean _ hc) x

/-! ### The local models -/

section Linear

variable (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))) [Finite Γ]

/-- The action of a finite group of linear maps on `ℝⁿ`, as the full open subset of itself. -/
@[reducible] def linearAction : MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
  topAction Γ n

attribute [local instance] linearAction

omit [Finite Γ] in
/-- A linear map of `ℝⁿ` is continuous. -/
theorem continuousConstSMul_linear : ContinuousConstSMul Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
  ⟨fun γ => Continuous.subtype_mk ((LinearMap.continuous_of_finiteDimensional
    (γ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap).comp
      continuous_subtype_val) _⟩

/-- The quotient of `ℝⁿ` by a finite group of linear maps, with its one chart. -/
def linearChart : Chart n (orbitRel.Quotient Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :=
  haveI := continuousConstSMul_linear Γ
  Chart.quotient Γ n

/-- A linear map that fixes the points near a point is the identity: the chart is effective. -/
theorem isEffective_linearChart : IsEffective (linearChart Γ) := by
  intro γ hγ
  refine Set.eq_empty_of_forall_notMem fun y hy => hγ (Subtype.ext (LinearEquiv.ext fun v => ?_))
  let g : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := γ.1
  let f : ℝ → (linearChart Γ).cover := fun t => ⟨y.1 + t • v, trivial⟩
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = y := Subtype.ext (by simp [f])
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), g (y.1 + t • v) = y.1 + t • v := by
    filter_upwards [hf.continuousAt (h0 ▸ mem_interior_iff_mem_nhds.1 hy)] with t ht
    exact congrArg Subtype.val ht
  obtain ⟨t, ht, hne⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have h2 : g y.1 = y.1 := by simpa using h1.self_of_nhds
  rw [map_add, map_smul, h2, add_right_inj] at ht
  exact smul_right_injective _ hne ht

/-- The local models: in `ℝⁿ/Γ` the isotropy group of the image of a point of `ℝⁿ` is the stabilizer
of the point. -/
theorem nonempty_stabilizer_mulEquiv_linear (y : (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    Nonempty (stabilizer Γ y ≃*
      (Atlas.single (linearChart Γ) rfl).isotropyGroup (Quotient.mk _ y)) :=
  nonempty_stabilizer_mulEquiv_isotropyGroup (Atlas.single (linearChart Γ) rfl)
    (c := linearChart Γ) ⟨(), rfl⟩ (isEffective_linearChart Γ) y

/-- In `ℝⁿ/Γ` the isotropy group of the image of the origin is `Γ`: the group `{±1}` for a mirror
point, a group of rotations for an elliptic point and a dihedral group for a corner reflector. -/
theorem nonempty_mulEquiv_linear_zero :
    Nonempty (Γ ≃* (Atlas.single (linearChart Γ) rfl).isotropyGroup
      (Quotient.mk _ (⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin n)))))) :=
  nonempty_group_mulEquiv_isotropyGroup (Atlas.single (linearChart Γ) rfl) (c := linearChart Γ)
    ⟨(), rfl⟩ (isEffective_linearChart Γ) ⟨0, trivial⟩ fun γ =>
      Subtype.ext (map_zero (γ.1 : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)))

end Linear

/-! ### The mirror and the cone -/

/-- In the mirror chart the stabilizer has order two at the origin and order one elsewhere. -/
theorem card_stabilizer_mirror (y : mirror.cover) :
    Nat.card (stabilizer mirror.Γ y) = if (mirror.proj y : ℝ) = 0 then 2 else 1 := by
  by_cases h : (mirror.proj y : ℝ) = 0
  · have h0 : y.1 0 = 0 := abs_eq_zero.1 ((mirror_proj y).symm.trans h)
    have hy : y = ⟨0, trivial⟩ := by
      apply Subtype.ext
      rw [← pt_coord y.1, h0]
      simp
    rw [if_pos h, hy, stabilizer_mirror_zero, Subgroup.card_top, card_mirror]
  · rw [if_neg h, stabilizer_mirror_of_ne y (fun h0 => h ?_), Subgroup.card_bot]
    rw [mirror_proj, h0]
    simp

/-- The isotropy groups of the half-line, in every atlas that contains its mirror chart: of order
two at the origin, the mirror point, and trivial elsewhere. -/
theorem card_isotropyGroup_mirror (A : Atlas 1 HalfLine) (hA : mirror ∈ A.charts) (x : HalfLine) :
    Nat.card (A.isotropyGroup x) = if (x : ℝ) = 0 then 2 else 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, mirror.proj y = x := (Set.ext_iff.1 (range_proj mirror) _).2 trivial
  obtain ⟨e⟩ := nonempty_stabilizer_mulEquiv_isotropyGroup A hA isEffective_mirror y
  rw [← Nat.card_congr e.toEquiv, card_stabilizer_mirror]

/-- The isotropy groups of the half-line in the atlas of its mirror chart. -/
theorem card_isotropyGroup_single_mirror (x : HalfLine) :
    Nat.card ((Atlas.single mirror rfl).isotropyGroup x) = if (x : ℝ) = 0 then 2 else 1 :=
  card_isotropyGroup_mirror (Atlas.single mirror rfl) ⟨(), rfl⟩ x

/-- The same isotropy groups are found in the atlas with the chart of the regular part added. -/
theorem card_isotropyGroup_mirrorAtlas (x : HalfLine) :
    Nat.card (mirrorAtlas.isotropyGroup x) = if (x : ℝ) = 0 then 2 else 1 :=
  card_isotropyGroup_mirror _ mirror_mem_mirrorAtlas x

/-- The elliptic point of order `k`: on the cone `ℝ²/ℤ_k` the isotropy group has order `k` at the
cone point and order one elsewhere. -/
theorem card_isotropyGroup_cone (k : ℕ) [NeZero k] (v : (cone k).cover) :
    Nat.card ((Atlas.single (cone k) rfl).isotropyGroup ((cone k).proj v)) =
      if v.1 = 0 then k else 1 := by
  have hk : IsEffective (cone k) := by apply isEffective_cone
  obtain ⟨e⟩ := nonempty_stabilizer_mulEquiv_isotropyGroup (c := cone k)
    (Atlas.single (cone k) rfl) ⟨(), rfl⟩ hk v
  exact (Nat.card_congr e.toEquiv).symm.trans (card_stabilizer_cone k v)

/-! ### The effective charts `OrbifoldChart` -/

section Effective

variable {P : StructureGroupoid (EuclideanSpace ℝ (Fin n))}

/-- The chart that an effective chart `OrbifoldChart` gives is effective. -/
theorem isEffective_ofOrbifoldChart (c : OrbifoldChart P X) : IsEffective (ofOrbifoldChart c) :=
  fun γ hγ => c.interior_fixedPoints γ.1 γ.2 fun h => hγ (Subtype.ext h)

/-- For an effective chart the subgroup `OrbifoldChart.isotropy` is the stabilizer in the
corresponding chart. -/
def isotropyEquiv (c : OrbifoldChart P X) (x : (ofOrbifoldChart c).cover) :
    c.isotropy x ≃* stabilizer (ofOrbifoldChart c).Γ x where
  toFun g := ⟨⟨g.1, g.2.1⟩, g.2.2⟩
  invFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The isotropy group is the group `OrbifoldAtlas.isotropyGroup` of an atlas `B` of effective
charts, when the charts of `B` belong to the atlas. -/
theorem nonempty_mulEquiv_isotropyGroup_orbifoldAtlas (A : Atlas n X) (B : OrbifoldAtlas P X)
    (h : ∀ c ∈ B.atlas, ofOrbifoldChart c ∈ A.charts) (x : X) :
    Nonempty (B.isotropyGroup x ≃* A.isotropyGroup x) := by
  obtain ⟨hc, hx⟩ := (B.covers x).choose_spec
  have e := nonempty_stabilizer_mulEquiv_isotropyGroup A (h _ hc) (isEffective_ofOrbifoldChart _)
    hx.choose
  rw [show (ofOrbifoldChart (B.covers x).choose).proj hx.choose = x from hx.choose_spec] at e
  exact e.map (isotropyEquiv _ hx.choose).trans

end Effective

end

end OrbifoldIsotropySanity
