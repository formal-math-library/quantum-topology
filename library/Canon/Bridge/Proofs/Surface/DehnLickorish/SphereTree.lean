/-
Arcs in the two-sphere glued end to end: they neither separate it nor leave a hole.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConnectedHole
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane

/-!
# Trees of arcs in the two-sphere

Closed connected sets that do not separate the sphere stay so when two of them meeting in one
point are united, by Janiszewski's theorem.  An arc is such a set, and the complement of such a set
of more than one point is connected and simply connected.

## Main definitions

* `Canon.Sphere2.IsFullContinuum`: closed, connected and not separating.

## Main results

* `Canon.Sphere2.IsFullContinuum.union`: gluing at a point.
* `Canon.Sphere2.isFullContinuum_arc`: the closure of an open interval mapped injectively.
* `Canon.Sphere2.IsFullContinuum.isSimplyConnected_compl`: the complement.
-/

open Set Function Filter Topology

noncomputable section

namespace Canon.Sphere2

/-- A closed connected subset of the sphere whose complement is connected. -/
structure IsFullContinuum (X : Set Sphere2) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed X
  /-- The set is connected. -/
  isConnected : IsConnected X
  /-- The complement is connected. -/
  isPreconnected_compl : IsPreconnected Xᶜ

/-- Two sets that do not separate the sphere and meet in one point do not separate it together. -/
theorem IsFullContinuum.union {A B : Set Sphere2} (hA : IsFullContinuum A)
    (hB : IsFullContinuum B) {p : Sphere2} (h : A ∩ B = {p}) : IsFullContinuum (A ∪ B) := by
  refine ⟨hA.isClosed.union hB.isClosed,
    hA.isConnected.union (h ▸ singleton_nonempty p) hB.isConnected,
    isPreconnected_of_forall_pair fun a ha b hb => ⟨connectedComponentIn (A ∪ B)ᶜ a,
      connectedComponentIn_subset _ _, mem_connectedComponentIn ha, ?_,
      isPreconnected_connectedComponentIn⟩⟩
  have hsub : ∀ {C : Set Sphere2}, IsFullContinuum C → C ⊆ A ∪ B →
      b ∈ connectedComponentIn Cᶜ a := fun {C} hC hCs =>
    hC.isPreconnected_compl.subset_connectedComponentIn (fun h => ha (hCs h)) subset_rfl
      fun h => hb (hCs h)
  exact mem_connectedComponentIn_compl_union hA.isClosed hB.isClosed
    (h ▸ isPreconnected_singleton) (hsub hA subset_union_left) (hsub hB subset_union_right)

/-- An open interval mapped injectively with two different limits at its ends closes to an arc,
which does not separate the sphere. -/
theorem isFullContinuum_arc {f : ℝ → Sphere2} {a b : ℝ} (hab : a < b) {p q : Sphere2}
    (hc : ContinuousOn f (Ioo a b)) (hi : InjOn f (Ioo a b)) (hp : p ∉ f '' Ioo a b)
    (hq : q ∉ f '' Ioo a b) (hpq : p ≠ q) (hlp : Tendsto f (𝓝[>] a) (𝓝 p))
    (hlq : Tendsto f (𝓝[<] b) (𝓝 q)) :
    IsFullContinuum (insert p (insert q (f '' Ioo a b))) := by
  classical
  set c : ℝ → Sphere2 := extendFrom (Ioo a b) f with hc'
  have hcc : ContinuousOn c (Icc a b) := continuousOn_Icc_extendFrom_Ioo hc hlp hlq
  have hca : c a = p := eq_lim_at_left_extendFrom_Ioo hab hlp
  have hcb : c b = q := eq_lim_at_right_extendFrom_Ioo hab hlq
  have hceq : ∀ t ∈ Ioo a b, c t = f t := fun t ht => extendFrom_extends hc t ht
  set L : ℝ → ℝ := fun u => a + u * (b - a) with hL
  have hLc : ContinuousOn (c ∘ L) (Icc 0 1) := hcc.comp (by fun_prop) fun u hu => by
    constructor <;> simp only [hL] <;> nlinarith [hu.1, hu.2]
  have himg : L '' Icc 0 1 = Icc a b := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      constructor <;> simp only [hL] <;> nlinarith [hu.1, hu.2]
    · intro ht
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
      simp only [hL]
      rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
      ring
  have hcinj : InjOn c (Icc a b) := by
    have hcases : ∀ t ∈ Icc a b, c t = p ∧ t = a ∨ c t = q ∧ t = b ∨
        c t = f t ∧ t ∈ Ioo a b := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · exact .inl ⟨h ▸ hca, h.symm⟩
      · rcases ht.2.eq_or_lt with h' | h'
        · exact .inr (.inl ⟨h' ▸ hcb, h'⟩)
        · exact .inr (.inr ⟨hceq t ⟨h, h'⟩, h, h'⟩)
    intro s hs t ht hst
    rcases hcases s hs with ⟨h₁, hs'⟩ | ⟨h₁, hs'⟩ | ⟨h₁, hs'⟩ <;>
      rcases hcases t ht with ⟨h₂, ht'⟩ | ⟨h₂, ht'⟩ | ⟨h₂, ht'⟩ <;> rw [h₁, h₂] at hst
    · rw [hs', ht']
    · exact absurd hst hpq
    · exact absurd ⟨t, ht', hst.symm⟩ hp
    · exact absurd hst.symm hpq
    · rw [hs', ht']
    · exact absurd ⟨t, ht', hst.symm⟩ hq
    · exact absurd ⟨s, hs', hst⟩ hp
    · exact absurd ⟨s, hs', hst⟩ hq
    · exact hi hs' ht' hst
  have hset : (c ∘ L) '' Icc 0 1 = insert p (insert q (f '' Ioo a b)) := by
    rw [image_comp, himg, ← Ioc_insert_left hab.le, image_insert_eq, ← Ioo_insert_right hab,
      image_insert_eq, hca, hcb]
    congr 2
    exact image_congr fun t ht => hceq t ht
  have hLinj : InjOn (c ∘ L) (Icc 0 1) := hcinj.comp (fun u _ v _ h => by
    simpa [hL, (by linarith : b - a ≠ 0)] using h) fun u hu => himg ▸ mem_image_of_mem L hu
  rw [← hset]
  exact ⟨(isCompact_Icc.image_of_continuousOn hLc).isClosed,
    (isConnected_Icc zero_le_one).image _ hLc, isPreconnected_compl_arc hLc hLinj⟩

/-- The complement of a non-separating continuum of more than one point is simply connected. -/
theorem IsFullContinuum.isSimplyConnected_compl {X : Set Sphere2} (hX : IsFullContinuum X)
    (hne : Xᶜ.Nonempty) {v : Sphere2} (hv : v ∈ X) : IsSimplyConnected Xᶜ := by
  set φ := complexChart v
  obtain ⟨x, hx⟩ := hne
  have he : Nonempty (({v}ᶜ : Set Sphere2) ≃ₜ ℝ × ℝ) :=
    ⟨(((Homeomorph.setCongr (complexChart_source v)).symm.trans φ.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (complexChart_target v)).trans (Homeomorph.Set.univ ℂ))).trans
        Complex.equivRealProdCLM.toHomeomorph⟩
  have hdiff : ({v}ᶜ : Set Sphere2) \ X = Xᶜ :=
    subset_antisymm (fun y hy => hy.2) fun y hy => ⟨fun h => hy (h ▸ hv), hy⟩
  have h := isSimplyConnected_component_diff (isOpen_compl_singleton (x := v)) he
    hX.isClosed.isCompact hX.isConnected.isPreconnected (fun h => h hv rfl) (x := x)
    (hdiff.symm ▸ hx)
  rwa [hdiff, hX.isPreconnected_compl.connectedComponentIn hx] at h

end Canon.Sphere2
