/-
The count of meetings of tuples through the meetings of classes.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Loci

/-!
# Counting meetings of classes

For a splitting pair and an equivariant isotopy the classes of meetings of tuples correspond one
to one to the meetings of the images of the two loci in the classes of the surface.  So local
signs of tuples given by a function of the meeting classes make the intersection number of tuples
a finite sum over these classes.

## Main results

* `Casson.HeegaardLift.eq_of_restriction_eq`
* `Casson.HeegaardLift.IsClassMap.hasIntersectionNumber_of_signs`
* `Casson.HeegaardLift.exists_hasIntersectionNumber_loci`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {q : ↥(surfaceRepresentations g) → N} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {A B : Type*} {p₁ : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} → A}
  {p₂ : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} → B} {r₁ : A → N} {r₂ : B → N}

/-- Restriction along generating words is injective. -/
theorem eq_of_restriction_eq {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Surjective (FreeGroup.lift w)) {u v : SUTwoTuple (Fin g)}
    (h : restriction w u = restriction w v) : u = v := by
  funext i
  obtain ⟨x, hx⟩ := hw (FreeGroup.of i)
  have e : ∀ y : SUTwoTuple (Fin g), FreeGroup.lift (restriction w y) x = y i := fun y => by
    rw [lift_restriction, MonoidHom.comp_apply, hx, FreeGroup.lift_apply_of]
  rw [← e u, h, e v]

/-- If the local sign of every meeting of tuples is `ε` times a function of its classes, the
intersection number is the homology sign times `ε` times the sum of that function over the
meetings of the classes. -/
theorem IsClassMap.hasIntersectionNumber_of_signs (hq : IsClassMap n q)
    (h : IsSplittingPair wU wV)
    (hr₁ : ∀ u, r₁ (p₁ u) = q (restrictionRep h.handlebodyImage_left_subset u))
    (hr₂ : ∀ u, r₂ (p₂ u) = q (restrictionRep h.handlebodyImage_right_subset u))
    (hp₁ : Surjective p₁) (hp₂ : Surjective p₂)
    (hfib₁ : ∀ u v, p₁ u = p₁ v ↔ ∃ k, conjugate k u.1 = v.1)
    (hfib₂ : ∀ u v, p₂ u = p₂ v ↔ ∃ k, conjugate k u.1 = v.1)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) {η : N → N}
    (hη : ∀ x : ↥(surfaceRepresentations g), η (q x) = q ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩)
    (hfin : {p : A × B | η (r₁ p.1) = r₂ p.2}.Finite) {σ : A × B → ℤ} {ε : ℤ}
    (hσ0 : ∀ p : A × B, η (r₁ p.1) ≠ r₂ p.2 → σ p = 0)
    (hσ : ∀ u v (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v),
      Φ 1 (restriction wU u) = restriction wV v →
        HasLocalSign (Φ 1 ∘ restriction wU) (restriction wV) u v
          (ε * σ (p₁ ⟨u, hu⟩, p₂ ⟨v, hv⟩))) :
    HasIntersectionNumber wU wV Φ
      ((homologyMatrix wU wV).det.sign * (ε * ∑ᶠ p, σ p)) := by
  classical
  set T := {p : A × B | η (r₁ p.1) = r₂ p.2}
  have hex : ∀ m : A × B, m ∈ T →
      ∃ x : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} ×
          {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u},
        (p₁ x.1, p₂ x.2) = m ∧ Φ 1 (restriction wU x.1.1) = restriction wV x.2.1 := by
    rintro ⟨a, b⟩ hm
    obtain ⟨u, rfl⟩ := hp₁ a
    obtain ⟨v, rfl⟩ := hp₂ b
    change η (r₁ (p₁ u)) = r₂ (p₂ v) at hm
    rw [hr₁, hr₂, hη] at hm
    obtain ⟨k, hk⟩ := (hq.eq_iff _ _).1 hm.symm
    refine ⟨(u, ⟨conjugate k v.1, v.2.conj k⟩), Prod.ext rfl ((hfib₂ _ _).2 ⟨k, rfl⟩).symm, ?_⟩
    exact ((wordMap_conjugate wV k v.1).trans hk).symm
  have hmem : ∀ u v (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v),
      Φ 1 (restriction wU u) = restriction wV v → (p₁ ⟨u, hu⟩, p₂ ⟨v, hv⟩) ∈ T := by
    intro u v hu hv e
    show η (r₁ (p₁ ⟨u, hu⟩)) = r₂ (p₂ ⟨v, hv⟩)
    rw [hr₁, hr₂, hη]
    exact congrArg q (Subtype.ext e)
  choose ch hch hchΦ using hex
  let rep : {m // m ∈ hfin.toFinset} → SUTwoTuple (Fin g) × SUTwoTuple (Fin g) := fun m =>
    ((ch m.1 (hfin.mem_toFinset.1 m.2)).1.1, (ch m.1 (hfin.mem_toFinset.1 m.2)).2.1)
  let s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ := fun p =>
    if hp : IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 then
      ε * σ (p₁ ⟨p.1, hp.1⟩, p₂ ⟨p.2, hp.2⟩) else 0
  have hs : ∀ m, s (rep m) = ε * σ m.1 := fun m => by
    simp only [s, rep]
    rw [dif_pos ⟨Subtype.property _, Subtype.property _⟩]
    simp only [Subtype.coe_eta]
    rw [hch m.1 (hfin.mem_toFinset.1 m.2)]
  have hinj : Injective rep := fun m m' e => by
    have e1 := hch m.1 (hfin.mem_toFinset.1 m.2)
    have e2 := hch m'.1 (hfin.mem_toFinset.1 m'.2)
    simp only [rep, Prod.ext_iff] at e
    refine Subtype.ext (e1.symm.trans (Eq.trans ?_ e2))
    rw [Subtype.ext e.1, Subtype.ext e.2]
  refine ⟨h.isUnit_det.ne_zero, hΦ,
    ⟨h.handlebodyImage_left_subset, h.handlebodyImage_right_subset⟩,
    Finset.univ.image rep, s, fun p hp => ?_, fun u v hu hv e => ?_, ?_⟩
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    set x := ch m.1 (hfin.mem_toFinset.1 m.2)
    refine ⟨x.1.2, x.2.2, ?_⟩
    rw [hs, ← hch m.1 (hfin.mem_toFinset.1 m.2)]
    exact hσ x.1.1 x.2.1 x.1.2 x.2.2 (hchΦ m.1 (hfin.mem_toFinset.1 m.2))
  · set m : {m // m ∈ hfin.toFinset} :=
      ⟨(p₁ ⟨u, hu⟩, p₂ ⟨v, hv⟩), hfin.mem_toFinset.2 (hmem u v hu hv e)⟩ with hm
    set x := ch m.1 (hfin.mem_toFinset.1 m.2) with hx
    obtain ⟨hxu, hxv⟩ := Prod.ext_iff.1 (hch m.1 (hfin.mem_toFinset.1 m.2))
    obtain ⟨k, hk⟩ := (hfib₁ _ _).1 hxu
    change conjugate k x.1.1 = u at hk
    have hxS : restriction wU x.1.1 ∈ surfaceRepresentations g :=
      h.handlebodyImage_left_subset ⟨x.1.1, x.1.2, rfl⟩
    have hkv : conjugate k x.2.1 = v := by
      refine eq_of_restriction_eq h.surjective_right ?_
      have e1 : restriction wV (conjugate k x.2.1) = conjugate k (restriction wV x.2.1) :=
        wordMap_conjugate wV k x.2.1
      have e2 : restriction wU (conjugate k x.1.1) = conjugate k (restriction wU x.1.1) :=
        wordMap_conjugate wU k x.1.1
      rw [e1, ← hchΦ m.1 (hfin.mem_toFinset.1 m.2), ← hΦ.map_conjugate 1 _ hxS k, ← e2, hk, e]
    refine ⟨rep m, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), k, hk, hkv⟩, ?_⟩
    rintro _ ⟨hp, l, hl1, hl2⟩
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hp
    congr 1
    refine Subtype.ext ?_
    refine (hch m'.1 (hfin.mem_toFinset.1 m'.2)).symm.trans ?_
    exact Prod.ext ((hfib₁ _ ⟨u, hu⟩).2 ⟨l, hl1⟩) ((hfib₂ _ ⟨v, hv⟩).2 ⟨l, hl2⟩)
  · rw [Finset.sum_image hinj.injOn]
    simp only [hs]
    rw [← Finset.mul_sum, Finset.sum_coe_sort hfin.toFinset σ]
    congr 2
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    rw [Finite.coe_toFinset]
    by_contra hn
    exact hp (hσ0 p hn)

/-- A transverse isotopy of the surface locus of a splitting comes with an equivariant isotopy of
tuples for which signs at the meetings of the loci give the intersection number. -/
theorem exists_hasIntersectionNumber_loci {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
    {a b : Fin g → Γ} [SU2Rep.HasTraceCharts Γ (6 * g - 6)]
    [SU2Rep.HasTraceCharts G₁ (3 * g - 3)] [SU2Rep.HasTraceCharts G₂ (3 * g - 3)]
    (hab : SU2Rep.IsStandardGenerators a b)
    {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂} {j₁ : Γ →* G₁}
    {j₂ : Γ →* G₂}
    (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
    {r₁ : SU2Rep.irreducibleLocus G₁ → SU2Rep.irreducibleLocus Γ}
    {r₂ : SU2Rep.irreducibleLocus G₂ → SU2Rep.irreducibleLocus Γ}
    (hr₁ : ∀ x, SU2Rep.RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
    (hr₂ : ∀ x, SU2Rep.RepSpace.IsRestriction j₂ x.1 (r₂ x).1)
    {ψ : ℝ → SU2Rep.irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
      SU2Rep.irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂) :
    ∃ (Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
      (hΦ : IsEquivariantIsotopy Φ),
      (∀ x : ↥(surfaceRepresentations g), ψ 1 (HeegaardLocus.surfaceClass hab x) =
        HeegaardLocus.surfaceClass hab ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩) ∧
      ∀ (σ : SU2Rep.irreducibleLocus G₁ × SU2Rep.irreducibleLocus G₂ → ℤ) (ε : ℤ),
        (∀ p, ψ 1 (r₁ p.1) ≠ r₂ p.2 → σ p = 0) →
        (∀ u v (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v),
          Φ 1 (restriction (generatorWords a b c₁ j₁) u) =
              restriction (generatorWords a b c₂ j₂) v →
            HasLocalSign (Φ 1 ∘ restriction (generatorWords a b c₁ j₁))
              (restriction (generatorWords a b c₂ j₂)) u v
              (ε * σ (handlebodyClass c₁ ⟨u, hu⟩, handlebodyClass c₂ ⟨v, hv⟩))) →
        HasIntersectionNumber (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂) Φ
          ((homologyMatrix (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂)).det.sign *
            (ε * ∑ᶠ p, σ p)) := by
  obtain ⟨Φ, hΦ, hΦq⟩ :=
    (HeegaardLocus.isClassMap_surfaceClass hab).exists_isEquivariantIsotopy_lift hψ
  refine ⟨Φ, hΦ, fun x => (hΦq x).choose_spec.symm, fun σ ε h0 hσ => ?_⟩
  exact (HeegaardLocus.isClassMap_surfaceClass hab).hasIntersectionNumber_of_signs hp
    (apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁)
    (apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂)
    (surjective_handlebodyClass c₁) (surjective_handlebodyClass c₂)
    (fun _ _ => HeegaardLocus.tupleClass_eq_iff (surjective_lift_freeGroupBasis c₁) _ _)
    (fun _ _ => HeegaardLocus.tupleClass_eq_iff (surjective_lift_freeGroupBasis c₂) _ _)
    hΦ (η := ψ 1) (fun x => (hΦq x).choose_spec.symm)
    (finite_meetings_loci hab hp hr₁ hr₂ hψ ht) h0 hσ

end Casson.HeegaardLift

end
