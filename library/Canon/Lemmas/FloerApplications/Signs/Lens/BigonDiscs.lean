/-
The discs of two bigons with the same corners have opposite signs.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.Lens.LensSigns
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber

/-!
# Signs of the discs of two bigons

Two discs from one generator to another fix all points but one, which they move in closed sets that
meet the upper circles in two common points at most.  At the complex structure coordinate systems of
orientations give the two discs opposite signs.

## Main results

* `FarFloer.Signs.eq_neg_of_bigonDiscs`: the signs.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A renumbered family of disjoint circles. -/
theorem isCurveFamily_comp_perm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) (π : Equiv.Perm (Fin d)) :
    IsCurveFamily (c ∘ π) :=
  ⟨fun _ => hc.injective _, fun _ _ hkl => hc.disjoint (π.injective.ne hkl),
    fun _ => hc.contMDiff _, fun _ => hc.velocity_ne_zero _⟩

/-- A closed set in a chart and points that are common to the circles with their index form a lens
box. -/
theorem isLensBox_update {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S} {i : Fin d} {Q : Fin d → S} {L : Set S}
    (ha : IsCurveFamily a) (hQa : ∀ k, Q k ∈ range (a k)) (hQb : ∀ k, Q k ∈ range (b k))
    (hLc : IsClosed L) (hLχ : ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, L ⊆ χ.source)
    (hQL : ∀ k, k ≠ i → Q k ∉ L) : IsLensBox a b i (update (fun k => {Q k}) i L) := by
  refine ⟨fun k => ?_, fun k l hkl => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact hLc.isCompact
    · rw [update_of_ne hk]
      exact isCompact_singleton
  · show Disjoint _ _
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self, update_of_ne hkl.symm]
      exact disjoint_singleton_right.2 (hQL l hkl.symm)
    · rw [update_of_ne hk]
      refine disjoint_singleton_left.2 ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [update_self]
        exact hQL k hk
      · rw [update_of_ne hl]
        exact fun he => disjoint_left.1 (ha.disjoint hkl) (hQa k) (he ▸ hQa l)
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact hLχ
    · rw [update_of_ne hk]
      exact ⟨chartAt ℂ (Q k), IsManifold.chart_mem_maximalAtlas _,
        singleton_subset_iff.2 (mem_chart_source ℂ _)⟩
  · rw [update_of_ne hk]
    exact singleton_subset_iff.2 (hQa k)
  · rw [update_of_ne hk]
    exact singleton_subset_iff.2 (hQb k)
  · rw [update_of_ne hk]
    exact subsingleton_singleton

variable {D : PointedDiagram} {x y : D.Generator} {i : Fin D.d}
  {φ : Bool → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}

/-- **The discs of two bigons with the same corners have opposite signs**, if the closed bigons are
in charts, hold at most one point of the first generator and have at most two common points on the
upper circles. -/
theorem eq_neg_of_bigonDiscs {o : CoherentOrientation {J | IsTamedPath (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    (ho : IsCoordinateSystem o) (hxy : x ≠ y) {Q : Fin D.d → D.Surface}
    (hQ : SymmetricProductSpace.mk Q = x.1) {L : Bool → Set D.Surface} (hLc : ∀ s, IsClosed (L s))
    (hLχ : ∀ s, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface, L s ⊆ χ.source)
    (hQL : ∀ s k, k ≠ i → Q k ∉ L s) {p q : D.Surface}
    (hpq : ∀ r ∈ curveUnion (range ∘ D.upper), r ∈ L true → r ∈ L false → r = p ∨ r = q)
    {u : Bool → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {ε : Bool → ℤ}
    (hu : ∀ s, o.HasDiskSign (x := x) (y := y)
      (complexPath D.d (SymmetricProductSpace D.Surface D.d)) (φ s) {v | IsTranslate (u s) v} (ε s))
    (hC : ∀ s z, u s z ∈ boxSet (update (fun k => {Q k}) i (L s))) : ε false = -ε true := by
  -- the circles numbered by the points of the first generator
  have hperm : ∀ {c : Fin D.d → Circle → D.Surface}, x.1 ∈ torus (range ∘ c) →
      ∃ π : Equiv.Perm (Fin D.d), ∀ k, Q k ∈ range (c (π k)) := fun {c} h => by
    obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus h
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (fun k => c k (σ k)) Q).1
      (hσ.trans hQ.symm)
    exact ⟨π, fun k => ⟨σ (π k), (congrFun hπ k).symm⟩⟩
  obtain ⟨π, hπ⟩ := hperm x.2.1
  obtain ⟨ρ, hρ⟩ := hperm x.2.2
  have ha := isCurveFamily_comp_perm D.isCurveFamily_lower π
  have hb := isCurveFamily_comp_perm D.isCurveFamily_upper ρ
  have hTa : torus (range ∘ (D.lower ∘ π)) = torus (range ∘ D.lower) :=
    torus_comp_perm (range ∘ D.lower) π
  have hTb : torus (range ∘ (D.upper ∘ ρ)) = torus (range ∘ D.upper) :=
    torus_comp_perm (range ∘ D.upper) ρ
  have hup : ∀ z : D.Generator, z.1 ∈ torus (range ∘ (D.upper ∘ ρ)) := fun z => hTb.ge z.2.2
  have hbox : ∀ s, IsLensBox (D.lower ∘ π) (D.upper ∘ ρ) i
      (update (fun k => {Q k}) i (L s)) := fun s =>
    isLensBox_update ha hπ hρ (hLc s) (hLχ s) (hQL s)
  have hO : ∀ s, ∀ v ∈ {v | IsTranslate (u s) v}, ∀ z, v z ∈ boxSet _ := fun s v hv z => by
    obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hv
    exact hC s _
  have hend : ∀ s, x.1 ∈ boxSet _ ∧ y.1 ∈ boxSet _ := fun s => by
    obtain ⟨v, ⟨-, hW, -⟩, hv⟩ := (hu s).2.1
    have h := hO s v (hv ▸ IsTranslate.refl v : v ∈ {v | IsTranslate (u s) v})
    exact ⟨hW.1 ⟨-Complex.I, by simp⟩ rfl ▸ h _, hW.2.1 ⟨Complex.I, by simp⟩ rfl ▸ h _⟩
  have hne : torusParam (D.upper ∘ ρ) x.1 i ≠ torusParam (D.upper ∘ ρ) y.1 i := fun he => by
    refine hxy (Subtype.ext ((mk_torusParam hb (hup x)).symm.trans
      (Eq.trans ?_ (mk_torusParam hb (hup y)))))
    refine congrArg _ (funext fun k => congrArg _ ?_)
    rcases eq_or_ne k i with rfl | hk
    · exact he
    · exact torusParam_eq_of_subsingleton hb (hbox true).subset_upper
        ((hbox true).subsingleton k hk) (hup x) (hend true).1 (hup y) (hend true).2
  have hcorner : ∀ r : Circle, (∀ s, D.upper (ρ i) r ∈ L s) →
      D.upper (ρ i) r = p ∨ D.upper (ρ i) r = q := fun r hr =>
    hpq _ (mem_iUnion.2 ⟨ρ i, r, rfl⟩) (hr true) (hr false)
  have hmem : ∀ z : D.Generator, (∀ s, z.1 ∈ boxSet (update (fun k => {Q k}) i (L s))) → ∀ s,
      D.upper (ρ i) (torusParam (D.upper ∘ ρ) z.1 i) ∈ L s := fun z hz s => by
    have h1 := apply_torusParam_mem hb (hbox s).subset_upper (hup z) (hz s) i
    rwa [update_self] at h1
  refine eq_neg_of_lenses (hbox true) (hbox false) ha hb (fun k l => D.crosses (π k) (ρ l))
    (fun k => D.contMDiff_lower (π k)) (fun k => D.contMDiff_upper (ρ k)) hTa hTb hne (hend true).1
    (hend true).2 (hend false).1 (hend false).2 (fun s hs hs' => ?_) (fun o₀ ho₀ => ?_) (hu true)
    (hu false) (hO true) (hO false)
  · rw [update_self] at hs hs'
    have hinj := (D.upper_isSmoothEmbedding (ρ i)).isEmbedding.injective
    have h1 := hcorner s (Bool.forall_bool.2 ⟨hs', hs⟩)
    have h2 := hcorner _ (hmem x fun s => (hend s).1)
    have h3 := hcorner _ (hmem y fun s => (hend s).2)
    have h4 := hinj.ne hne
    refine Or.imp (@hinj _ _) (@hinj _ _) ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp_all
  · obtain ⟨μ, hμ⟩ := ho₀.exists_hasSignRatio ho
    exact ⟨μ x * μ y, hμ x y _, hμ x y _⟩

end FarFloer.Signs
