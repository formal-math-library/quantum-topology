/-
A collar-gluing of every finitary 1-manifold with disks over all disc-like sets.
-/
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Line.Components
import Canon.HomologyTheories.Proofs.Line.DiskPreimages
import Canon.HomologyTheories.Proofs.Line.Disks

/-!
# Finitary 1-manifolds are glued from disks

A finitary `1`-manifold has finitely many components, each a line or a circle.  The function that
is `-1` on the lines and the height on the circles is a collar-gluing under which the preimage of
every disc-like subset of `[-1, 1]` is a finite disjoint union of lines.

## Main result

* `HomologyTheories.exists_isCollarGluing_disk_preimages`
-/

universe u

open Set Topology FactorizationHomology

namespace HomologyTheories

/-- Homeomorphisms between the summands of two disjoint unions give a homeomorphism between the
disjoint unions. -/
def sigmaHomeomorph {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ Σ i, Y i where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

/-- The complement of a point of the circle is a copy of `ℝ^1`. -/
theorem nonempty_homeomorph_compl_singleton_addCircle (a : AddCircle (1 : ℝ)) :
    Nonempty (({a}ᶜ : Set (AddCircle (1 : ℝ))) ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨e⟩ := nonempty_homeomorph_Ioo (lt_add_one s)
  exact nonempty_homeomorph_euclidean_one
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) s).toHomeomorphSourceTarget.symm.trans e)

/-- A space homeomorphic to the line or to the circle has a height with values in `[-1, 1]` that
is a product with a finite fibre over `(-1, 1)` and whose two pieces are disks: `-1` on a line and
the distance to a point, rescaled, on a circle. -/
theorem exists_height_of_line_or_circle {V : Type u} [TopologicalSpace V]
    (h : Nonempty (V ≃ₜ ℝ) ∨ Nonempty (V ≃ₜ Circle)) :
    ∃ g : C(V, ℝ), (∀ x, g x ∈ Icc (-1 : ℝ) 1) ∧ Finite (g ⁻¹' {(0 : ℝ)}) ∧
      (∃ τ : (g ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × (g ⁻¹' {(0 : ℝ)}),
        ∀ x, ((τ x).1 : ℝ) = g x) ∧
      (∃ m, Nonempty ((g ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1))) ∧
      ∃ m, Nonempty ((g ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1)) := by
  let ε := (Homeomorph.uniqueProd (Fin 1) (EuclideanSpace ℝ (Fin 1))).symm
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let g : C(V, ℝ) := ContinuousMap.const V (-1)
    have h0 : IsEmpty (g ⁻¹' {(0 : ℝ)}) := ⟨fun x => by simpa [g] using x.2⟩
    have h1 : IsEmpty (g ⁻¹' Ioo (-1 : ℝ) 1) := ⟨fun x => by simpa [g] using x.2⟩
    have h2 : IsEmpty (g ⁻¹' Ioc (-1 : ℝ) 1) := ⟨fun x => by simpa [g] using x.2⟩
    have h3 : g ⁻¹' Ico (-1 : ℝ) 1 = univ := eq_univ_of_forall fun x => by simp [g]
    obtain ⟨d⟩ := nonempty_homeomorph_euclidean_one
      (((Homeomorph.setCongr h3).trans (Homeomorph.Set.univ V)).trans e)
    exact ⟨g, fun x => by simp [g], inferInstance, ⟨Homeomorph.empty, fun x => h1.elim x⟩,
      ⟨1, ⟨d.trans ε⟩⟩, ⟨0, ⟨Homeomorph.empty⟩⟩⟩
  · let e' := e.trans (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
    let g : C(V, ℝ) := circleHeight.comp ⟨e', e'.continuous⟩
    let σ : ∀ S : Set ℝ, (g ⁻¹' S) ≃ₜ (circleHeight ⁻¹' S) := fun S => e'.sets rfl
    have : Finite (circleHeight ⁻¹' {(0 : ℝ)}) := by
      rw [circleHeight_preimage_zero]
      exact (Set.toFinite _).to_subtype
    obtain ⟨a⟩ := nonempty_homeomorph_compl_singleton_addCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    obtain ⟨b⟩ := nonempty_homeomorph_compl_singleton_addCircle (0 : AddCircle (1 : ℝ))
    exact ⟨g, fun x => circleHeight_mem_Icc (e' x), Finite.of_equiv _ (σ _).toEquiv.symm,
      ⟨(σ _).trans (circleHeightHomeomorph.trans
        ((Homeomorph.refl _).prodCongr (σ _).symm)), fun x => rfl⟩,
      ⟨1, ⟨((σ _).trans (Homeomorph.setCongr circleHeight_preimage_Ico)).trans (a.trans ε)⟩⟩,
      ⟨1, ⟨((σ _).trans (Homeomorph.setCongr circleHeight_preimage_Ioc)).trans (b.trans ε)⟩⟩⟩

/-- For a continuous function glued from continuous functions on the members of a disjoint open
cover, the part of the space over a set of values is the disjoint union of the parts of the
members over it. -/
theorem exists_homeomorph_sigma_preimage {M : Type u} [TopologicalSpace M] {ι : Type*}
    {V : ι → Set M} (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Function.onFun Disjoint V))
    (hc : ⋃ i, V i = univ) {f : C(M, ℝ)} {g : ∀ i, C(V i, ℝ)} (hf : ∀ i (x : V i), f x = g i x)
    (S : Set ℝ) : ∃ Φ : (Σ i, g i ⁻¹' S) ≃ₜ (f ⁻¹' S), ∀ p, (Φ p).1 = p.2.1.1 := by
  let Ψ : (Σ i, g i ⁻¹' S) → (f ⁻¹' S) := fun p =>
    ⟨p.2.1.1, show f p.2.1.1 ∈ S from (hf p.1 p.2.1).symm ▸ p.2.2⟩
  have hΨ : IsHomeomorph Ψ := by
    refine ⟨continuous_sigma fun i => ?_, isOpenMap_sigma.2 fun i => ?_, ?_, fun y => ?_⟩
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro O hO
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
      convert ((hW'.inter (hV i)).preimage (continuous_subtype_val (p := (· ∈ f ⁻¹' S))))
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.1.2⟩
      · rintro ⟨hy, hi⟩
        exact ⟨⟨⟨y.1, hi⟩, show g i ⟨y.1, hi⟩ ∈ S from hf i ⟨y.1, hi⟩ ▸ y.2⟩, hy, rfl⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have hv : x.1.1 = y.1.1 := congrArg Subtype.val hxy
      obtain rfl : i = j :=
        by_contra fun hij => Set.disjoint_left.1 (hd hij) x.1.2 (hv ▸ y.1.2)
      exact congrArg _ (Subtype.ext (Subtype.ext hv))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ y.1 : y.1 ∈ ⋃ i, V i)
      exact ⟨⟨i, ⟨⟨y.1, hi⟩, show g i ⟨y.1, hi⟩ ∈ S from hf i ⟨y.1, hi⟩ ▸ y.2⟩⟩, rfl⟩
  exact ⟨hΨ.homeomorph, fun _ => rfl⟩

/-- Every finitary `1`-manifold has a collar-gluing whose two pieces and collar are finitary and
under which the preimage of every disc-like subset of `[-1, 1]` is a finite disjoint union of
lines. -/
theorem exists_isCollarGluing_disk_preimages (M : Mfld.{u} 1) :
    ∃ f : C(M, ℝ), IsCollarGluing 1 f ∧
      IsFinitaryManifold 1 (f ⁻¹' Ico (-1 : ℝ) 1) ∧ IsFinitaryManifold 1 (f ⁻¹' Ioc (-1 : ℝ) 1) ∧
      IsFinitaryManifold 1 ((f ⁻¹' {(0 : ℝ)}) × ℝ) ∧
      ∀ U, IsExcisive.IsDiscLike U →
        ∃ m : ℕ, Nonempty ((f ⁻¹' U) ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1)) := by
  have := M.2.t2Space
  obtain ⟨k, V, hV, hd, hc, hp⟩ := Line.exists_line_circle_cover M.2
  choose g hg hfin hτ hIco hIoc using fun i => exists_height_of_line_or_circle (hp i)
  let f : C(M, ℝ) := ContinuousMap.liftCover V g
    (fun i j x hxi hxj => by
      obtain rfl : i = j := by_contra fun hij => Set.disjoint_left.1 (hd hij) hxi hxj
      rfl)
    (fun x => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ i, V i)
      exact ⟨i, (hV i).isOpen.mem_nhds hi⟩)
  have hf : ∀ i (x : V i), f x = g i x := fun i x => ContinuousMap.liftCover_coe x
  have split := exists_homeomorph_sigma_preimage (fun i => (hV i).isOpen) hd hc hf
  have hdisk : ∀ S : Set ℝ, (∀ i, ∃ m, Nonempty ((g i ⁻¹' S) ≃ₜ
      Fin m × EuclideanSpace ℝ (Fin 1))) →
      ∃ m, Nonempty ((f ⁻¹' S) ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1)) := fun S h => by
    choose m hm using h
    obtain ⟨Φ, -⟩ := split S
    obtain ⟨l, ⟨ψ⟩⟩ := exists_homeomorph_fin_prod_sigma (F := EuclideanSpace ℝ (Fin 1)) m
    exact ⟨l, ⟨Φ.symm.trans ((sigmaHomeomorph fun i => (hm i).some).trans ψ)⟩⟩
  obtain ⟨Φ₀, -⟩ := split {0}
  obtain ⟨Φ₁, hΦ₁⟩ := split (Ioo (-1) 1)
  have : Finite (f ⁻¹' {(0 : ℝ)}) := Finite.of_equiv _ Φ₀.toEquiv
  have hmem : ∀ x, f x ∈ Icc (-1 : ℝ) 1 := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ i, V i)
    rw [hf i ⟨x, hi⟩]
    exact hg i _
  choose τ hτ using hτ
  let T : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × (f ⁻¹' {(0 : ℝ)}) :=
    ((Φ₁.symm.trans (sigmaHomeomorph fun i =>
      (τ i).trans (Homeomorph.prodComm _ _))).trans Homeomorph.sigmaProdDistrib.symm).trans
      ((Φ₀.prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodComm _ _))
  have hT : ∀ x, ((T x).1 : ℝ) = f x := fun x => by
    obtain ⟨⟨i, y⟩, rfl⟩ := Φ₁.surjective x
    rw [hΦ₁, hf i y.1, ← hτ i y]
    simp only [T, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have hgl : IsCollarGluing 1 f :=
    isCollarGluing_of_homeomorph f M.2.isManifold hmem
      (IsCollarGluing.isManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩).2.2 T hT
  have h1 := hdisk _ hIco
  have h2 := hdisk _ hIoc
  have h0 := exists_homeomorph_disk_prod_real (f ⁻¹' {(0 : ℝ)})
  obtain ⟨a, b, c⟩ := IsCollarGluing.isFinitaryManifold_of_disk_pieces h1 h2 h0
  exact ⟨f, hgl, a, b, c, fun U hU =>
    IsCollarGluing.exists_homeomorph_disk_preimage_of_isDiscLike hgl h1 h2 h0 hU⟩

end HomologyTheories
