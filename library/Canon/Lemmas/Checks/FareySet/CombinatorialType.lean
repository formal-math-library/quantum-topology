/-
The combinatorial types of ideal triangulations are their classes under homeomorphisms.
-/
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.FareySet.SymmetryOrientation
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization

/-!
# The homeomorphisms of a surface and the types of its triangulations

The symmetries of the Farey set act on the ideal triangulations of a punctured surface, which are
recorded by the pairs of cusps that their lifted edges join.  This is the action of the
homeomorphisms of the surface on the triangulations themselves, and so the combinatorial types, the
orbits of the symmetries, are the classes of the triangulations of the surface up to homeomorphisms
that preserve orientation.

## Main results

* `Checks.FareySet.map_eq_of_image_eq`: the symmetry given by a lift of a homeomorphism carries the
  record of a triangulation to the record of its image.
* `Checks.FareySet.modularClass_eq_iff_exists_homeomorph`: two triangulations have one type exactly
  when a homeomorphism that preserves orientation carries one to the other.
* `Checks.FareySet.exists_equiv_modularClass`: the types are the ideal triangulations of the surface
  up to homeomorphism.
-/

open Filter Topology Set
open scoped Manifold

namespace Checks.FareySet

open _root_.FareySet _root_.FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {ι κ F F' : Type*}

/-- **A homeomorphism of the surface carries a triangulation to its image.**  Let the homeomorphism
`φ` carry the ideal triangulation `mu` of the surface to `mu'`, the edge of index `i` to the edge of
index `i`, and let the symmetry `Φ` of the Farey set be the action of a lift of `φ` on the cusps.
Then `Φ` carries the record of `mu` to the record of `mu'`. -/
theorem map_eq_of_image_eq {T T' : IdealTriangulation G p cusp ι}
    {mu : Surface.IdealTriangulation S F ι} {mu' : Surface.IdealTriangulation S F' ι}
    (h : T.IsGeometricLift mu) (h' : T'.IsGeometricLift mu') {φ : S ≃ₜ S}
    (hφ : ∀ i, φ '' mu.edgeSet i = mu'.edgeSet i) {Φ : orderNormalizer G C}
    (hΦ : IsSymmetryOver p cusp φ Φ) : IdealTriangulation.map Φ T = T' := by
  obtain ⟨Ψ, hΨ, hc⟩ := hΦ
  refine ext_label (funext fun s => Option.ext fun i => ?_)
  have hs : (IdealTriangulation.map Φ T).label s = T.label (Sym2.map (Φ⁻¹ : Equiv.Perm C) s) := rfl
  rw [hs, label_eq_some_iff_exists_lift h, label_eq_some_iff_exists_lift h']
  have hpΨ : ∀ w : Ioo (0 : ℝ) 1 → X, p ∘ (Ψ ∘ w) = φ ∘ (p ∘ w) := fun w => funext fun t => hΨ _
  constructor
  · rintro ⟨w, a, b, hs, hw, hi, hr, ha, hb⟩
    refine ⟨Ψ ∘ w, (Φ : Equiv.Perm C) a, (Φ : Equiv.Perm C) b, ?_, Ψ.continuous.comp hw,
      hpΨ w ▸ φ.injective.comp hi, ?_, (hc a ▸ tendsto_map).comp ha, (hc b ▸ tendsto_map).comp hb⟩
    · rw [← Sym2.map_mk, ← hs]
      exact (orderNormalizer.map_map_inv Φ s).symm
    · rw [hpΨ, range_comp, hr, hφ]
  · rintro ⟨w, a, b, rfl, hw, hi, hr, ha, hb⟩
    have hpΨ' : p ∘ (Ψ.symm ∘ w) = φ.symm ∘ (p ∘ w) := funext fun t => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, φ.eq_symm_apply, ← hΨ,
        Function.comp_apply, Ψ.apply_symm_apply]
    have hc' : ∀ c, Tendsto Ψ.symm (cusp c) (cusp ((Φ : Equiv.Perm C).symm c)) := fun c => by
      have := hc ((Φ : Equiv.Perm C).symm c)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, tendsto_map'_iff, Ψ.symm_comp_self]
      exact tendsto_id
    refine ⟨Ψ.symm ∘ w, _, _, rfl, Ψ.symm.continuous.comp hw, hpΨ' ▸ φ.symm.injective.comp hi, ?_,
      (hc' a).comp ha, (hc' b).comp hb⟩
    rw [hpΨ', range_comp, hr, ← hφ]
    exact φ.toEquiv.symm_image_image _

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **Two triangulations have one combinatorial type exactly when a homeomorphism of the surface
carries one to the other.**  Let `T` and `T'` be the records of the ideal triangulations `mu` and
`mu'` of the surface. -/
theorem modularClass_eq_iff_exists_homeomorph {T T' : IdealTriangulation G p cusp ι}
    {mu : Surface.IdealTriangulation S F ι} {mu' : Surface.IdealTriangulation S F' ι}
    (h : T.IsGeometricLift mu) (h' : T'.IsGeometricLift mu') :
    T.modularClass = T'.modularClass ↔
      ∃ φ : S ≃ₜ S, o.HomeomorphPreserves o φ ∧ ∀ i, φ '' mu.edgeSet i = mu'.edgeSet i := by
  rw [modularClass_eq_iff]
  constructor
  · rintro ⟨Φ, rfl⟩
    obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
    obtain ⟨n', mu₀', π', hπ', hL', he'⟩ := h'
    obtain ⟨φ, Ψ, hΨ, -, hne, hφ, -⟩ :=
      T.exists_homeomorph_of_orderNormalizer_of_isCornerMap Φ hπ hL hπ' hL'
    obtain ⟨Φ₀, hΦ₀⟩ := T.exists_perm_cusp hΨ
    refine ⟨φ, T.homeomorphPreserves_of_isSymmetryOver (Φ := Φ) ⟨Ψ, hΨ, fun c => ?_⟩, fun i => by
      rw [← he, ← he', hφ]⟩
    rw [hΦ₀]
    by_contra hc
    have := hne c
    rw [hΦ₀] at this
    exact this.ne (disjoint_iff.1 (T.disjoint_cusp _ _ fun e => hc (congrArg cusp e)))
  · rintro ⟨φ, hφ, he⟩
    have hp := T.isQuotientCoveringMap
    have := mu.t2Space
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
    obtain ⟨Ψ, -, hΨ, -⟩ := hp.exists_lift_homeomorph φ
    obtain ⟨Φ, hΦ⟩ := T.exists_perm_cusp hΨ
    have hs : IsSymmetryOver p cusp φ Φ := ⟨Ψ, hΨ, hΦ⟩
    exact ⟨⟨Φ, T.mem_orderNormalizer_of_isSymmetryOver hφ hs⟩, map_eq_of_image_eq h h' he hs⟩

/-- **The combinatorial types are the ideal triangulations of the surface up to homeomorphism.**
Two ideal triangulations of `S` with edges indexed by `ι` are in one class when a homeomorphism
that preserves orientation carries each edge of the first to the edge of the second with the same
index.  These classes are in bijection with the objects of the modular groupoid: the class of `mu`
goes to the type of its record `T`, in which a pair `s` of cusps has the index `i` exactly when a
lift of the edge `i` of `mu` joins the two cusps. -/
theorem exists_equiv_modularClass (T₀ : IdealTriangulation G p cusp κ) :
    ∃ e : Quot (fun mu mu' : Σ n, Surface.IdealTriangulation S (Fin n) ι =>
        ∃ φ : S ≃ₜ S, o.HomeomorphPreserves o φ ∧ ∀ i, φ '' mu.2.edgeSet i = mu'.2.edgeSet i) ≃
      modularGroupoid G p cusp ι, ∀ mu (T : IdealTriangulation G p cusp ι),
        (∀ s i, T.label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → X) (a b : C), s = s(a, b) ∧
          Continuous w ∧ Function.Injective (p ∘ w) ∧ range (p ∘ w) = mu.2.edgeSet i ∧
            Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
            Tendsto w (comap Subtype.val (𝓝 1)) (cusp b)) →
        e (Quot.mk _ mu) = T.modularClass := by
  choose L hL using fun mu : Σ n, Surface.IdealTriangulation S (Fin n) ι =>
    exists_isGeometricLift_of_farey T₀ mu.2
  have hiff := fun mu mu' => modularClass_eq_iff_exists_homeomorph (o := o) (hL mu) (hL mu')
  refine ⟨Equiv.ofBijective (Quot.lift (fun mu => (L mu).modularClass) fun mu mu' h =>
    (hiff mu mu').2 h) ⟨?_, fun a => ?_⟩, fun mu T hT => congrArg modularClass ?_⟩
  · rintro ⟨mu⟩ ⟨mu'⟩ h
    exact Quot.sound ((hiff mu mu').1 h)
  · obtain ⟨T, rfl⟩ := exists_modularClass_eq a
    obtain ⟨n, mu, h⟩ := exists_isGeometricLift T
    exact ⟨Quot.mk _ ⟨n, mu⟩, congrArg modularClass ((hL ⟨n, mu⟩).unique h)⟩
  · exact ext_label (funext fun s => Option.ext fun i =>
      (label_eq_some_iff_exists_lift (hL mu) s i).trans (hT s i).symm)

end Checks.FareySet
