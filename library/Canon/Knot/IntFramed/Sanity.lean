/-
Tests for `Canon.Knot.IntFramed`: integer-framed links and their isotopy.
-/
import Canon.Knot.IntFramed
import Canon.Knot.Standard
import Canon.Lemmas.Checks.Knot.FramedLinkBands
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.HopfWithCircleLinking
import Canon.Lemmas.Knot.IntFramedRelabel
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.StereographicParallel

namespace Knot

namespace IntFramedLink

namespace Sanity

open scoped Manifold ContDiff
open Metric

section General

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (IsSphereOrSpace I M)] {l m n : ℕ}

/-! ### The ambient manifolds -/

/-- The 3-sphere is an ambient manifold of integer-framed links. -/
theorem isSphereOrSpace_sphere :
    IsSphereOrSpace (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨rfl, Or.inl rfl⟩

/-- The space `ℝ³` is an ambient manifold of integer-framed links. -/
theorem isSphereOrSpace_space : IsSphereOrSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨rfl, Or.inr rfl⟩

omit [Fact (IsSphereOrSpace I M)] in
/-- An ambient manifold of integer-framed links carries the standard model of `ℝ³`. -/
theorem eq_model_of_isSphereOrSpace (h : IsSphereOrSpace I M) : I = 𝓡 3 :=
  h.1

omit [Fact (IsSphereOrSpace I M)] in
/-- An ambient manifold of integer-framed links is the 3-sphere or `ℝ³`: either it is compact and
homeomorphic to the 3-sphere, or it is not compact and homeomorphic to `ℝ³`. -/
theorem homeomorph_sphere_or_space_of_isSphereOrSpace (h : IsSphereOrSpace I M) :
    (CompactSpace M ∧ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
      (NoncompactSpace M ∧ Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨-, h | h⟩ := h
  · cases h
    exact Or.inl ⟨inferInstance, ⟨Homeomorph.refl _⟩⟩
  · cases h
    exact Or.inr ⟨inferInstance, ⟨Homeomorph.refl _⟩⟩

/-- The disjoint union of two 3-spheres, a compact 3-manifold, is not an ambient manifold of
integer-framed links: it is not connected. -/
theorem not_isSphereOrSpace_sum_sphere :
    ¬ IsSphereOrSpace (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 4)
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)
  rcases homeomorph_sphere_or_space_of_isSphereOrSpace h with ⟨-, ⟨e⟩⟩ | ⟨hn, -⟩
  · have hpre : PreconnectedSpace
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      e.symm.surjective.connectedSpace e.symm.continuous |>.toPreconnectedSpace
    obtain ⟨x⟩ := hconn.toNonempty
    rcases isClopen_iff.1 (isClopen_range_inl (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) with h0 | h1
    · exact (Set.range_nonempty _).ne_empty h0
    · have hx : (Sum.inr x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ _) ∈
          Set.range Sum.inl := h1 ▸ Set.mem_univ _
      simp at hx
  · exact not_compactSpace_iff.2 hn inferInstance

/-- The disjoint union of two copies of `ℝ³` is not an ambient manifold of integer-framed
links: it is not connected either. -/
theorem not_isSphereOrSpace_sum_space :
    ¬ IsSphereOrSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) := by
  intro h
  rcases homeomorph_sphere_or_space_of_isSphereOrSpace h with ⟨hc, -⟩ | ⟨-, ⟨e⟩⟩
  · have : CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
      (Topology.IsClosedEmbedding.inl (X := EuclideanSpace ℝ (Fin 3))
        (Y := EuclideanSpace ℝ (Fin 3))).compactSpace
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3))) this
  · have hpre : PreconnectedSpace (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :=
      e.symm.surjective.connectedSpace e.symm.continuous |>.toPreconnectedSpace
    rcases isClopen_iff.1 (isClopen_range_inl (X := EuclideanSpace ℝ (Fin 3))
        (Y := EuclideanSpace ℝ (Fin 3))) with h0 | h1
    · exact (Set.range_nonempty _).ne_empty h0
    · have hx : (Sum.inr 0 : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) ∈
          Set.range Sum.inl := h1 ▸ Set.mem_univ _
      simp at hx

/-- The 3-sphere with the opposite orientation: each chart is followed by the reflection `x ↦ -x` of
`ℝ³`. -/
noncomputable abbrev mirroredSphere :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  atlas := (·.transHomeomorph (Homeomorph.neg _)) '' atlas _ _
  chartAt x := (chartAt _ x).transHomeomorph (Homeomorph.neg _)
  mem_chart_source x := mem_chart_source _ x
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

/-- The 3-sphere with the opposite orientation is not an ambient manifold of integer-framed links:
self-linking numbers change their sign with the orientation. -/
theorem not_isSphereOrSpace_mirroredSphere :
    ¬ @IsSphereOrSpace (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ mirroredSphere := by
  rintro ⟨-, h | h⟩
  · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e := chartAt (EuclideanSpace ℝ (Fin 3)) v
    have he : e.transHomeomorph (Homeomorph.neg _) = e :=
      congrArg (fun c => @chartAt (EuclideanSpace ℝ (Fin 3)) _ _ _ c v) h
    have htarget : e.target = Set.univ :=
      have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
      stereographic'_target (E := EuclideanSpace ℝ (Fin (3 + 1))) _
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hp : e (e.symm p) = p := e.right_inv (htarget ▸ Set.mem_univ p)
    have h' : -e (e.symm p) = e (e.symm p) := congrArg (fun f => f (e.symm p)) he
    rw [hp] at h'
    have := congrArg (fun q => q 0) h'
    norm_num [p] at this
  · have h' := congrArg (fun X : (X : Type) × (_ : TopologicalSpace X) ×
      ChartedSpace (EuclideanSpace ℝ (Fin 3)) X => @CompactSpace X.1 X.2.1) h
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3)))
      (h' ▸ (inferInstance : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))

/-- The space `ℝ³` with the opposite orientation: its chart is the reflection `x ↦ -x`. -/
noncomputable abbrev mirroredSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  atlas := {(Homeomorph.neg _).toOpenPartialHomeomorph}
  chartAt _ := (Homeomorph.neg _).toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

/-- The space `ℝ³` with the opposite orientation is not an ambient manifold of integer-framed links
either. -/
theorem not_isSphereOrSpace_mirroredSpace :
    ¬ @IsSphereOrSpace (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _ mirroredSpace := by
  rintro ⟨-, h | h⟩
  · have h' := congrArg (fun X : (X : Type) × (_ : TopologicalSpace X) ×
      ChartedSpace (EuclideanSpace ℝ (Fin 3)) X => @CompactSpace X.1 X.2.1) h
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3)))
      (h' ▸ (inferInstance : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have h' : -p = p := congrArg (fun c => @chartAt (EuclideanSpace ℝ (Fin 3)) _ _ _ c p p) h
    have := congrArg (fun q => q 0) h'
    norm_num [p] at this

/-- The ambient manifold of an integer-framed link carries the standard model of `ℝ³` and is the
3-sphere or `ℝ³`: either it is compact and homeomorphic to the 3-sphere, or it is not compact and
homeomorphic to `ℝ³`. -/
theorem ambient (_ : IntFramedLink I M n) :
    I = (𝓡 3) ∧ ((CompactSpace M ∧ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
      (NoncompactSpace M ∧ Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 3)))) :=
  have h : IsSphereOrSpace I M := Fact.out
  ⟨eq_model_of_isSphereOrSpace h, homeomorph_sphere_or_space_of_isSphereOrSpace h⟩

/-- There are no integer-framed links, not even the empty one, in the disjoint union of two
3-spheres or in the disjoint union of two copies of `ℝ³`: these 3-manifolds are not ambient
manifolds of integer-framed links. -/
theorem not_exists_sum :
    (¬ ∃ _ : Fact (IsSphereOrSpace (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Nonempty (IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)) ∧
      ¬ ∃ _ : Fact (IsSphereOrSpace (𝓡 3)
          (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))),
        Nonempty (IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) 0) :=
  ⟨fun ⟨h, _⟩ => not_isSphereOrSpace_sum_sphere h.out,
    fun ⟨h, _⟩ => not_isSphereOrSpace_sum_space h.out⟩

/-! ### The structure -/

/-- A framed link is determined by its link and its framings. -/
theorem eq_iff (L L' : IntFramedLink I M n) :
    L = L' ↔ L.toLink = L'.toLink ∧ L.framing = L'.framing := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    cases L
    cases L'
    simp only at h₁ h₂
    rw [h₁, h₂]

/-- Every link carries every family of integers as framings. -/
theorem exists_framing (K : Link I M n) (f : Fin n → ℤ) :
    ∃ L : IntFramedLink I M n, L.toLink = K ∧ L.framing = f :=
  ⟨⟨K, f⟩, rfl, rfl⟩

/-- There is exactly one framed link without components: the empty framed link. -/
theorem eq_of_zero (L L' : IntFramedLink I M 0) : L = L' := by
  rw [eq_iff]
  exact ⟨Link.ext fun i => i.elim0, funext fun i => i.elim0⟩

/-! ### Isotopy of framed links -/

/-- Isotopy of framed links is reflexive. -/
theorem isotopic_refl (L : IntFramedLink I M n) : L.IsotopicB L := by
  refine ⟨Equiv.refl _, fun _ => false, Link.IsotopicB.of_eq ?_, fun j => rfl⟩
  ext i t
  rfl

/-- Framed links with isotopic underlying links and the same framings are isotopic. -/
theorem isotopic_of_isotopic {L L' : IntFramedLink I M n} (h : L.toLink.IsotopicB L'.toLink)
    (hf : L.framing = L'.framing) : L.IsotopicB L' := by
  refine ⟨Equiv.refl _, fun _ => false, ?_, fun j => by rw [hf]; rfl⟩
  have h0 : (L.toLink.sublink (Equiv.refl (Fin n)).toEmbedding).reorient (fun _ => false) =
      L.toLink := by
    ext i t
    rfl
  rw [h0]
  exact h

/-- A family of links that depends smoothly on a real parameter, carrying framings that do not
change, consists of framed links that are isotopic to one another: the link moves, the framings
follow. -/
theorem isotopic_of_contMDiff_family {F : ℝ → Link I M n}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (f : Fin n → ℤ) (a b : ℝ) : (⟨F a, f⟩ : IntFramedLink I M n).IsotopicB ⟨F b, f⟩ :=
  isotopic_of_isotopic (Link.isotopic_of_isSmoothFamily hF a b) rfl

/-- Isotopy of framed links is symmetric. -/
theorem isotopic_symm {L : IntFramedLink I M m} {L' : IntFramedLink I M n} (h : L.IsotopicB L') :
    L'.IsotopicB L := by
  obtain ⟨e, ε, h₁, h₂⟩ := h
  refine ⟨e.symm, fun i => ε (e.symm i), ?_, fun i => ?_⟩
  · have h₃ := (h₁.symm.sublink e.symm.toEmbedding).reorient fun i => ε (e.symm i)
    have h₄ : (((L.toLink.sublink e.toEmbedding).reorient ε).sublink e.symm.toEmbedding).reorient
        (fun i => ε (e.symm i)) = L.toLink := by
      ext i t
      change L.toLink (e (e.symm i)) (Link.flip (ε (e.symm i)) (Link.flip (ε (e.symm i)) t)) = _
      rw [Link.flip_flip, Equiv.apply_symm_apply]
    rw [h₄] at h₃
    exact h₃
  · rw [h₂, Equiv.apply_symm_apply]

/-- Isotopy of framed links is transitive. -/
theorem isotopic_trans {L : IntFramedLink I M l} {L' : IntFramedLink I M m}
    {L'' : IntFramedLink I M n} (h : L.IsotopicB L') (h' : L'.IsotopicB L'') : L.IsotopicB L'' := by
  obtain ⟨e, ε, h₁, h₂⟩ := h
  obtain ⟨e', ε', h₁', h₂'⟩ := h'
  refine ⟨e'.trans e, fun j => xor (ε (e' j)) (ε' j), ?_, fun j => ?_⟩
  · have h₃ := (h₁.sublink e'.toEmbedding).reorient ε'
    have h₄ : (((L.toLink.sublink e.toEmbedding).reorient ε).sublink e'.toEmbedding).reorient ε' =
        (L.toLink.sublink (e'.trans e).toEmbedding).reorient fun j => xor (ε (e' j)) (ε' j) := by
      ext j t
      change L.toLink (e (e' j)) (Link.flip (ε (e' j)) (Link.flip (ε' j) t)) =
        L.toLink (e (e' j)) (Link.flip (xor (ε (e' j)) (ε' j)) t)
      cases ε (e' j) <;> cases ε' j <;> simp [Link.flip]
    rw [h₄] at h₃
    exact h₃.trans h₁'
  · rw [h₂', h₂]
    rfl

/-- Isotopic framed links have the same number of components. -/
theorem card_eq_of_isotopic {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    (h : L.IsotopicB L') : m = n := by
  obtain ⟨e, -, -, -⟩ := h
  exact (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- Isotopic framed links have the same total framing. -/
theorem sum_framing_eq_of_isotopic {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    (h : L.IsotopicB L') : ∑ j, L'.framing j = ∑ i, L.framing i := by
  obtain ⟨e, -, -, h₂⟩ := h
  simp only [h₂]
  exact Equiv.sum_comp e L.framing

/-- Isotopic framed links have, for each integer, the same number of components with that
framing. -/
theorem card_framing_eq_of_isotopic {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    (h : L.IsotopicB L') (k : ℤ) :
    Fintype.card {j // L'.framing j = k} = Fintype.card {i // L.framing i = k} := by
  obtain ⟨e, -, -, h₂⟩ := h
  refine Fintype.card_congr (e.subtypeEquiv fun j => ?_)
  rw [h₂]

/-- For framed links with the same number of components, isotopy is isotopy of the underlying
links after a relabelling of the components and a reversal of some of them, the relabelling
matching the framings. -/
theorem isotopic_iff (L L' : IntFramedLink I M n) :
    L.IsotopicB L' ↔ ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      ((L.toLink.reindex σ).reorient ε).IsotopicB L'.toLink ∧ ∀ j, L'.framing j = L.framing (σ j) :=
  Iff.rfl

/-- Isotopic framed links have underlying links that are equivalent as unoriented links. -/
theorem unorientedEquivalent_of_isotopic {L L' : IntFramedLink I M n} (h : L.IsotopicB L') :
    L.toLink.UnorientedEquivalent L'.toLink := by
  obtain ⟨σ, ε, h₁, -⟩ := h
  exact ⟨σ, ε, h₁⟩

/-- When all components have the same framing `c`, two framed links are isotopic exactly when
their underlying links are equivalent as unoriented links. -/
theorem isotopic_iff_of_const (K K' : Link I M n) (c : ℤ) :
    (⟨K, fun _ => c⟩ : IntFramedLink I M n).IsotopicB ⟨K', fun _ => c⟩ ↔
      K.UnorientedEquivalent K' :=
  ⟨fun ⟨σ, ε, h, _⟩ => ⟨σ, ε, h⟩, fun ⟨σ, ε, h⟩ => ⟨σ, ε, h, fun _ => rfl⟩⟩

/-- Relabelling the components, the framings following their components, gives an isotopic
framed link. -/
theorem isotopic_reindex (L : IntFramedLink I M n) (σ : Equiv.Perm (Fin n)) :
    L.IsotopicB ⟨L.toLink.reindex σ, fun j => L.framing (σ j)⟩ := by
  refine ⟨σ, fun _ => false, Link.IsotopicB.of_eq ?_, fun j => rfl⟩
  ext i t
  rfl

/-- Reversing the orientation of some components gives an isotopic framed link: framed links
are not oriented. -/
theorem isotopic_reorient (L : IntFramedLink I M n) (ε : Fin n → Bool) :
    L.IsotopicB ⟨L.toLink.reorient ε, L.framing⟩ := by
  refine ⟨Equiv.refl _, ε, Link.IsotopicB.of_eq ?_, fun j => rfl⟩
  ext i t
  rfl

/-- Relabelling the components, with their framings, and reversing some of them at the same time
gives an isotopic framed link. -/
theorem isotopic_reindex_reorient (L : IntFramedLink I M n) (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) :
    L.IsotopicB ⟨(L.toLink.reindex σ).reorient ε, fun j => L.framing (σ j)⟩ :=
  L.isotopicB_reorient_reindex σ ε

/-- Changing a framing changes the isotopy class: a framed knot is not isotopic to the same knot
with another framing. -/
theorem not_isotopic_of_framing_ne (K : Link I M 1) {a b : ℤ} (hab : a ≠ b) :
    ¬ (⟨K, fun _ => a⟩ : IntFramedLink I M 1).IsotopicB ⟨K, fun _ => b⟩ := by
  intro h
  have h' := sum_framing_eq_of_isotopic h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h'
  exact hab h'.symm

/-- A framed link with a component is not isotopic to the empty framed link. -/
theorem not_isotopic_zero (L : IntFramedLink I M (n + 1)) (L' : IntFramedLink I M 0) :
    ¬ L.IsotopicB L' := fun h => by
  have h' := card_eq_of_isotopic h
  omega

end General

/-! ### Framed unknots in the 3-sphere -/

/-- The unknot with framing `k` in the 3-sphere: the great circle `t ↦ (cos t, sin t, 0, 0)` with
the integer `k`. -/
noncomputable def framedUnknot (k : ℤ) :
    IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ⟨SphereTube.greatCircle, fun _ => k⟩

/-- The framing of the `k`-framed unknot is `k`. -/
theorem framing_framedUnknot (k : ℤ) (i : Fin 1) : (framedUnknot k).framing i = k := rfl

/-- The point of the `k`-framed unknot at the parameter `t`. -/
theorem coe_framedUnknot (k : ℤ) (i : Fin 1) (t : ℝ) :
    (((framedUnknot k).toLink i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] :=
  SphereTube.coe_greatCircle i t

/-- Framings may be positive, negative or zero: every integer is the framing of a framed
unknot. -/
theorem exists_framedUnknot (k : ℤ) :
    ∃ L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, L.framing 0 = k :=
  ⟨framedUnknot k, rfl⟩

/-- The unknots with framings `+1` and `-1` are different framed links, and they are not
isotopic. -/
theorem not_isotopic_framedUnknot_one_neg_one : ¬ (framedUnknot 1).IsotopicB (framedUnknot (-1)) :=
  not_isotopic_of_framing_ne _ (by norm_num)

/-- Framed unknots with different framings are not isotopic. -/
theorem isotopic_framedUnknot_iff (a b : ℤ) :
    (framedUnknot a).IsotopicB (framedUnknot b) ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    exact not_isotopic_of_framing_ne _ hab h
  · rintro rfl
    exact isotopic_refl _

/-! ### From `ℝ³` to the 3-sphere -/

section ToSphere

variable {n : ℕ}

/-- Passing to the 3-sphere keeps the framings. -/
theorem framing_toSphere (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.framing = L.framing := rfl

/-- The underlying link of `L.toSphere` is the underlying link of `L`, carried to the 3-sphere
by the inverse stereographic projection. -/
theorem toLink_toSphere (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : L.toSphere.toLink i t = stereoInv (L.toLink i t) := rfl

/-- Different framed links of `ℝ³` give different framed links of the 3-sphere. -/
theorem toSphere_injective :
    Function.Injective
      (toSphere : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → _) := by
  intro L L' h
  rw [eq_iff] at h ⊢
  exact ⟨Link.toSphere_injective h.1, h.2⟩

/-- Isotopic framed links of `ℝ³` are isotopic in the 3-sphere. -/
theorem isotopic_toSphere {m : ℕ} {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    L.toSphere.IsotopicB L'.toSphere := by
  obtain ⟨e, ε, h₁, h₂⟩ := h
  have h₃ := Link.IsotopicB.toSphere h₁
  rw [Link.toSphere_reorient, Link.toSphere_sublink] at h₃
  exact ⟨e, ε, h₃, h₂⟩

/-- Framed links of `ℝ³` are isotopic in the 3-sphere only if they are isotopic in `ℝ³`: the
passage to the sphere is one-to-one on isotopy classes of framed links. -/
theorem isotopic_toSphere_iff {m : ℕ} {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toSphere.IsotopicB L'.toSphere ↔ L.IsotopicB L' := by
  refine ⟨fun h => ?_, isotopic_toSphere⟩
  obtain ⟨e, ε, h₁, h₂⟩ := h
  refine ⟨e, ε, ?_, h₂⟩
  have h₃ : ((L.toLink.sublink e.toEmbedding).reorient ε).toSphere.IsotopicB L'.toLink.toSphere := by
    rw [Link.toSphere_reorient, Link.toSphere_sublink]
    exact h₁
  exact Link.isotopic_toSphere_iff.1 h₃

/-- The Hopf link and the trivial link with two components, carrying the same framings, are not
isotopic framed links, in `ℝ³` or in the 3-sphere: the underlying links of isotopic framed links
are isotopic up to the labels and the orientations of the components. -/
theorem not_isotopic_hopfLink_unlink (a b : ℤ) :
    ¬ (⟨hopfLink, ![a, b]⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).IsotopicB
        ⟨unlink 2, ![a, b]⟩ ∧
      ¬ (toSphere ⟨hopfLink, ![a, b]⟩).IsotopicB (toSphere ⟨unlink 2, ![a, b]⟩) := by
  have h : ¬ (⟨hopfLink, ![a, b]⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).IsotopicB
      ⟨unlink 2, ![a, b]⟩ := fun h =>
    not_unorientedEquivalent_hopfLink_unlink (unorientedEquivalent_of_isotopic h)
  exact ⟨h, fun h' => h (isotopic_toSphere_iff.1 h')⟩

/-- The Hopf link with framings `1` and `-2` is isotopic to the Hopf link with its components
exchanged, one of them reversed, and with framings `-2` and `1`. -/
theorem isotopic_hopfLink_swap_reorient :
    (⟨hopfLink, ![1, -2]⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).IsotopicB
      ⟨(hopfLink.reindex (Equiv.swap 0 1)).reorient ![true, false], ![-2, 1]⟩ :=
  isotopicB_hopfLink_swap

/-- The Hopf link with a distant circle, framed by `1` on the distant circle and by `0` on the
other two, is not isotopic to the same link with the framing `1` moved to a circle of the Hopf link:
the framings follow the components along the bijection of the isotopy, and the other two circles
are linked in the first framed link and unlinked in the second. -/
theorem not_isotopic_hopfWithCircle_framings_moved :
    ¬ (⟨hopfWithCircle, ![0, 0, 1]⟩ :
        IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3).IsotopicB
      ⟨hopfWithCircle, ![0, 1, 0]⟩ := by
  rintro ⟨e, ε, hiso, hf⟩
  have he : e 1 = 2 := by
    have h1 := hf 1
    generalize e 1 = x at h1 ⊢
    fin_cases x <;> simp at h1 ⊢
  have h02 := hiso.linkingNumber_eq 0 2
  rw [Link.linkingNumber_reorient, Link.linkingNumber_sublink, Equiv.coe_toEmbedding,
    linkingNumber_hopfWithCircle_zero_two] at h02
  obtain ⟨h0, h2⟩ | ⟨h0, h2⟩ : e 0 = 0 ∧ e 2 = 1 ∨ e 0 = 1 ∧ e 2 = 0 := by
    have h01 : e 0 ≠ 2 := fun h => absurd (e.injective (h.trans he.symm)) (by decide)
    have h21 : e 2 ≠ 2 := fun h => absurd (e.injective (h.trans he.symm)) (by decide)
    have h20 : e 0 ≠ e 2 := e.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    omega
  · rw [h0, h2, linkingNumber_hopfWithCircle_zero_one] at h02
    revert h02
    cases ε 0 <;> cases ε 2 <;> simp
  · rw [h0, h2, Link.linkingNumber_symm, linkingNumber_hopfWithCircle_zero_one] at h02
    revert h02
    cases ε 0 <;> cases ε 2 <;> simp

/-- A framed link of the 3-sphere that comes from `ℝ³` does not pass through the pole
`(0, 0, 0, 1)`. -/
theorem toSphere_apply_three_ne_one (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) :
    ((L.toSphere.toLink i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 :=
  Link.apply_three_ne_one_of_mem_carrier_toSphere L.toLink
    (Link.apply_mem_carrier L.toLink.toSphere i t)

/-- The framings keep their meaning in the 3-sphere.  If the framing of a component of a framed
link in `ℝ³` is the linking number of the two components of a link `K` in `ℝ³`, such as that
component and a parallel of it, then the framing of the corresponding component in the sphere is
the linking number of the two components of the image of `K` in the sphere. -/
theorem framing_toSphere_eq_sphereLinkingNumber
    (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) (i : Fin n)
    (h : L.framing i = K.linkingNumber 0 1) :
    L.toSphere.framing i = K.toSphere.sphereLinkingNumber 0 1 := by
  rw [Link.sphereLinkingNumber_toSphere, ← h]
  rfl

/-- The Hopf link of `ℝ³` with framings `a` and `b`, seen in the 3-sphere: a framed link with two
components, whose framings are `a` and `b` and whose components have linking number `-1`. -/
theorem toSphere_hopfLink (a b : ℤ) :
    (toSphere ⟨hopfLink, ![a, b]⟩).framing 0 = a ∧ (toSphere ⟨hopfLink, ![a, b]⟩).framing 1 = b ∧
      (toSphere ⟨hopfLink, ![a, b]⟩).toLink.sphereLinkingNumber 0 1 = -1 := by
  refine ⟨rfl, rfl, ?_⟩
  show hopfLink.toSphere.sphereLinkingNumber 0 1 = -1
  rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber_hopfLink (by decide)]

/-- The trivial link with `n` components, all with framing `0`, seen in the 3-sphere: the
framings are `0` and any two components have linking number `0`. -/
theorem toSphere_unlink_zero (n : ℕ) (i j : Fin n) :
    (toSphere ⟨unlink n, fun _ => 0⟩).framing i = 0 ∧
      (toSphere ⟨unlink n, fun _ => 0⟩).toLink.sphereLinkingNumber i j = 0 := by
  refine ⟨rfl, ?_⟩
  show (unlink n).toSphere.sphereLinkingNumber i j = 0
  rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber_unlink]

/-- Every framed link of the 3-sphere comes from `ℝ³` up to isotopy: it is isotopic, with the
same labels, orientations and framings, to the image of a framed link of `ℝ³`. -/
theorem exists_isotopic_toSphere
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ K : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.toLink.IsotopicB K.toSphere.toLink ∧ K.toSphere.framing = L.framing ∧
        L.IsotopicB K.toSphere := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere L.toLink
  exact ⟨⟨k, L.framing⟩, hk, rfl, isotopic_of_isotopic hk rfl⟩

/-- The linking matrix of the image in the 3-sphere of a framed link of `ℝ³` has the framings on
the diagonal and the linking numbers of `ℝ³` elsewhere: the passage to the sphere keeps the
framings and the linking numbers, with their signs. -/
theorem linkingMatrix_toSphere (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : Fin n) :
    L.toSphere.toLink.linkingMatrix L.toSphere.framing i j =
      if i = j then L.framing i else L.toLink.linkingNumber i j := by
  by_cases hij : i = j
  · rw [if_pos hij, hij, Link.linkingMatrix_apply_self]
    rfl
  · rw [if_neg hij, Link.linkingMatrix_apply_of_ne _ _ hij]
    exact Link.sphereLinkingNumber_toSphere L.toLink i j

/-- The Hopf link of `ℝ³` with framings `a` and `b`, seen in the 3-sphere, has the linking matrix
with rows `(a, -1)` and `(-1, b)`. -/
theorem linkingMatrix_toSphere_hopfLink (a b : ℤ) :
    (toSphere ⟨hopfLink, ![a, b]⟩).toLink.linkingMatrix (toSphere ⟨hopfLink, ![a, b]⟩).framing =
      !![a, -1; -1, b] := by
  ext i j
  rw [linkingMatrix_toSphere]
  fin_cases i <;> fin_cases j <;> simp [Link.linkingNumber_hopfLink]

/-- Isotopic framed links of the 3-sphere have the same linking matrix up to the labels and the
orientations of the components: after a bijection `e` between the components and a choice of signs
`d`, the entry `(a, b)` of the linking matrix of the second one is `d a * d b` times the entry
`(e a, e b)` of the linking matrix of the first one.  The framings, on the diagonal, follow their
components, and the linking number of two components changes sign when one of them is reversed. -/
theorem exists_linkingMatrix_apply_of_isotopic {m : ℕ}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    ∃ (e : Fin n ≃ Fin m) (d : Fin n → ℤ), (∀ a, d a = 1 ∨ d a = -1) ∧
      ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
        d a * d b * L.toLink.linkingMatrix L.framing (e a) (e b) := by
  obtain ⟨e, ε, hiso, hf⟩ := h
  refine ⟨e, fun a => bif ε a then -1 else 1, fun a => by cases hε : ε a <;> simp [hε],
    fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [Link.linkingMatrix_apply_self, Link.linkingMatrix_apply_self, hf]
    cases hε : ε a <;> simp [hε]
  · rw [Link.linkingMatrix_apply_of_ne _ _ hab,
      Link.linkingMatrix_apply_of_ne _ _ (fun h => hab (e.injective h)),
      ← hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_reorient,
      Link.sphereLinkingNumber_sublink]
    rfl

end ToSphere

/-! ### Framed links given by a normal vector field

The framed knots and links of the sources carry a normal vector field, as `Knot.FramedLink` does.
In `ℝ³` the integer-framed links are these, with the field taken up to deformation. -/

section Field

variable {n : ℕ}

/-- The integer-framed link `L` in `ℝ³` is the framed link `K`, given with a normal vector field,
with the field recorded by its self-linking numbers: the two have the same link, and for every
small `ε > 0` each component of `K` and its push-off by `ε` along the field are the two
components of a link whose linking number is the framing of that component of `L`. -/
def IsOfField (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  L.toLink = K.toLink ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
    ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, (∀ t, P 0 t = K.toFun i t) ∧
      (∀ t, P 1 t = K.toFun i t + ε • K.framing i t) ∧ P.linkingNumber 0 1 = L.framing i

/-- The framings are the Gauss linking integrals of the components with their small push-offs
along the field, divided by `4π`. -/
theorem isOfField_iff {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    IsOfField L K ↔ L.toLink = K.toLink ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ i : Fin n, linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * L.framing i := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ε₀, hε₀, h⟩
    refine ⟨ε₀, hε₀, fun ε hε hle i => ?_⟩
    obtain ⟨P, h0, h1, hP⟩ := h ε hε hle i
    have e0 : K.toFun i = P 0 := funext fun t => (h0 t).symm
    have e1 : K.pushoff i ε = P 1 := funext fun t => (h1 t).symm
    rw [e0, e1, ← hP, P.linkingNumber_cast (by decide : (0 : Fin 2) ≠ 1)]
    field_simp
  · rintro ⟨ε₁, hε₁, h⟩
    obtain ⟨k, ε₂, hε₂, hk⟩ := K.exists_int_forall_linkingIntegral_pushoff
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
    obtain ⟨-, P, h0, h1⟩ := hk ε hε (hle.trans (min_le_right _ _)) i
    refine ⟨P, fun t => congrFun h0 t, fun t => congrFun h1 t, ?_⟩
    refine P.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_
    rw [h0, h1]
    exact h ε hε (hle.trans (min_le_left _ _)) i

/-- The integer-framed link of a framed link with a normal vector field exists and is unique: the
link is kept and each framing is the self-linking number of the component. -/
theorem existsUnique_isOfField (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃! L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsOfField L K := by
  obtain ⟨k, ε₀, hε₀, hk⟩ := K.exists_int_forall_linkingIntegral_pushoff
  refine ⟨⟨K.toLink, k⟩, isOfField_iff.2 ⟨rfl, ε₀, hε₀, fun ε hε hle i => (hk ε hε hle i).1⟩, ?_⟩
  rintro ⟨L, f⟩ hLf
  obtain ⟨hL, ε₁, hε₁, hf⟩ := isOfField_iff.1 hLf
  have hL' : L = K.toLink := hL
  subst hL'
  congr 1
  funext i
  have h1 := (hk (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _) i).1
  have h2 := hf (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _) i
  rw [h1] at h2
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ hpi h2).symm

/-- Up to deformation a framing is determined by the integers: two framed links with normal
vector fields are isotopic as framed links exactly when their links are isotopic and
corresponding components have the same integer framing. -/
theorem IsOfField.isotopic_iff {L L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (h' : IsOfField L' K') :
    K.IsotopicB K' ↔ L.toLink.IsotopicB L'.toLink ∧ L.framing = L'.framing := by
  obtain ⟨hL, ε₁, hε₁, hf⟩ := isOfField_iff.1 h
  obtain ⟨hL', ε₂, hε₂, hf'⟩ := isOfField_iff.1 h'
  rw [FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq, hL, hL']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ε₃, hε₃, h3⟩
    funext i
    set ε := min ε₁ (min ε₂ ε₃) with hε
    have hε0 : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
    have e1 := hf ε hε0 (min_le_left _ _) i
    have e2 := hf' ε hε0 ((min_le_right _ _).trans (min_le_left _ _)) i
    have e3 := h3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) i
    rw [e1, e2] at e3
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi e3
  · intro hfr
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
    rw [hf ε hε (hle.trans (min_le_left _ _)) i, hf' ε hε (hle.trans (min_le_right _ _)) i, hfr]

/-- Framed links with normal vector fields that are isotopic as framed links give isotopic
integer-framed links. -/
theorem IsOfField.isotopic {L L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (h' : IsOfField L' K')
    (hK : K.IsotopicB K') : L.IsotopicB L' :=
  isotopic_of_isotopic ((h.isotopic_iff h').1 hK).1 ((h.isotopic_iff h').1 hK).2

/-- Renumbering and reversing components, with their fields, does the same to the integer-framed
link. -/
theorem IsOfField.relabel {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K₁ : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) (hc : ∀ i t, K₁.toFun i t = K.toFun (σ i) (Link.flip (ε i) t))
    (hf : ∀ i t, K₁.framing i t = K.framing (σ i) (Link.flip (ε i) t)) :
    IsOfField ⟨(L.toLink.reindex σ).reorient ε, fun i => L.framing (σ i)⟩ K₁ := by
  obtain ⟨hL, δ, hδ, h'⟩ := isOfField_iff.1 h
  refine isOfField_iff.2 ⟨?_, δ, hδ, fun r hr hrδ i => (Eq.trans ?_ (h' r hr hrδ (σ i)))⟩
  · rw [hL]
    exact Link.ext fun i t => (hc i t).symm
  · have e₁ : K₁.toFun i = fun t => K.toFun (σ i) (Link.flip (ε i) t) := funext (hc i)
    have e₂ : K₁.pushoff i r = fun t => K.pushoff (σ i) r (Link.flip (ε i) t) := funext fun t => by
      rw [FramedLink.pushoff, FramedLink.pushoff, hc, hf]
    have hp : Function.Periodic (K.pushoff (σ i) r) (2 * Real.pi) := fun t => by
      rw [FramedLink.pushoff, K.toLink.periodic, K.periodic_framing, FramedLink.pushoff]
    rw [e₁, e₂]
    refine (linkingIntegral_comp_cond (K.toLink.periodic (σ i)) hp (ε i) (ε i)).trans ?_
    cases ε i <;> simp

/-- **Isotopy of integer-framed links and of framed links.**  Integer-framed links are isotopic
exactly when the framed links with normal vector fields are, after a renumbering and a reversal of
some components. -/
theorem IsOfField.isotopicB_iff {L L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (h' : IsOfField L' K') :
    L.IsotopicB L' ↔ ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
      (K₁ : FramedLink (EuclideanSpace ℝ (Fin 3)) n),
      (∀ i t, K₁.toFun i t = K.toFun (σ i) (Link.flip (ε i) t)) ∧
        (∀ i t, K₁.framing i t = K.framing (σ i) (Link.flip (ε i) t)) ∧ K₁.IsotopicB K' := by
  constructor
  · rintro ⟨σ, ε, h₁, h₂⟩
    refine ⟨σ, ε, SharedLemmasB.FramedLinks.reorient (K.reindex σ) ε, fun _ _ => rfl, fun _ _ => rfl,
      ((h.relabel σ ε (fun _ _ => rfl) fun _ _ => rfl).isotopic_iff h').2 ⟨h₁, funext fun j => ?_⟩⟩
    exact (h₂ j).symm
  · rintro ⟨σ, ε, K₁, hc, hf, hK⟩
    obtain ⟨h₁, h₂⟩ := ((h.relabel σ ε hc hf).isotopic_iff h').1 hK
    exact ⟨σ, ε, h₁, fun j => (congrFun h₂ j).symm⟩

/-- **Integer-framed links as annuli.**  For every small `w > 0` the points at distance at most `w`
from the links, measured along the fields, form framed links in the other usual sense, unions of
annuli without numbers and directions (`Skein.FramedLink`), and these are isotopic exactly when
the integer-framed links are. -/
theorem IsOfField.exists_bands_isotopicB_iff
    {L L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (h' : IsOfField L' K') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ δ →
      ∃ B B' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (B : Set (EuclideanSpace ℝ (Fin 3))) =
          {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ K.toFun i t + a • K.framing i t = x} ∧
        (B' : Set (EuclideanSpace ℝ (Fin 3))) =
          {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ K'.toFun i t + a • K'.framing i t = x} ∧
        (B.IsotopicB B' ↔ L.IsotopicB L') := by
  obtain ⟨δ, hδ, hb⟩ := Checks.FramedLinkBands.exists_bands K K'
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  obtain ⟨B, B', hB, hB', e⟩ := hb w hw hwδ
  exact ⟨B, B', hB, hB',
    e.trans (Checks.FramedLinkBands.skeinClass_eq_iff.trans (h.isotopicB_iff h').symm)⟩

/-- A full twist of the field about a component raises its framing by one. -/
theorem IsOfField.twist {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : IsOfField L K) (k : Fin n → ℤ) :
    IsOfField ⟨L.toLink, fun i => L.framing i + k i⟩ (K.twist k) := by
  obtain ⟨hL, ε₁, hε₁, hf⟩ := isOfField_iff.1 h
  obtain ⟨ε₂, hε₂, h2⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist k
  refine isOfField_iff.2 ⟨hL, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
  have e1 := hf ε hε (hle.trans (min_le_left _ _)) i
  have e2 := h2 ε hε (hle.trans (min_le_right _ _)) i
  show linkingIntegral (K.toFun i) ((K.twist k).pushoff i ε) = _
  rw [e2, e1]
  push_cast
  ring

/-- The self-linking number can be arbitrary: on the link of a framed link with a normal vector
field, every choice of integers is the integer framing of some normal vector field. -/
theorem exists_isOfField (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (f : Fin n → ℤ) :
    ∃ K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n, K'.toLink = K.toLink ∧
      IsOfField ⟨K.toLink, f⟩ K' := by
  obtain ⟨L, hL, -⟩ := existsUnique_isOfField K
  refine ⟨K.twist fun i => f i - L.framing i, rfl, ?_⟩
  have h := hL.twist fun i => f i - L.framing i
  have e : (⟨L.toLink, fun i => L.framing i + (f i - L.framing i)⟩ :
      IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) = ⟨K.toLink, f⟩ := by
    rw [hL.1]
    congr 1
    funext i
    ring
  rwa [e] at h

/-- A link in a horizontal plane with a horizontal field, such as a plane curve with the field of
its outward normals, has all framings `0`. -/
theorem isOfField_of_flat (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hK : ∀ i t, K.toFun i t 2 = 0) (hv : ∀ i t, K.framing i t 2 = 0) :
    IsOfField ⟨K.toLink, fun _ => 0⟩ K :=
  isOfField_iff.2 ⟨rfl, 1, one_pos, fun ε _ _ i => by
    rw [K.linkingIntegral_pushoff_eq_zero_of_flat i (hK i) (hv i)]
    simp⟩

/-- The plane circle with the field that turns once around it, `Knot.twistedUnknot`, is the
unknot with framing `-1`. -/
theorem isOfField_twistedUnknot : IsOfField ⟨unknot, fun _ => -1⟩ twistedUnknot :=
  isOfField_iff.2 ⟨rfl, 1, one_pos, fun ε hε hle i => by
    rw [pushoff_twistedUnknot]
    show linkingIntegral unknotCurve (twistedCurve ε) = _
    rw [linkingIntegral_unknotCurve_twistedCurve hε hle]
    push_cast
    ring⟩

/-- The blackboard framing: a knot with a horizontal field perpendicular to it, whose vertical
projection is the knot diagram `D`, has the writhe of `D` as its framing. -/
theorem isOfField_of_isProjectionOf {D : Diagram.PlaneDiagram 1}
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) :
    IsOfField ⟨K.toLink, fun _ => D.writhe⟩ K := by
  obtain ⟨ε₀, hε₀, h⟩ := hD.exists_pos_linkingIntegral_pushoff hK
  exact isOfField_iff.2
    ⟨rfl, ε₀, hε₀, fun ε hε hle i => by rw [Subsingleton.elim i 0]; exact h ε hε hle⟩

end Field

/-! ### The pair of a component and its parallel -/

/-- The pair formed by the great circle and its parallel with respect to the `k` times twisted
tube consists of the great circle and of the curve `t ↦ (e^{it}, e^{ikt}) / √2`. -/
theorem corePair_tube_one (k : ℤ) (t : ℝ) :
    (SphereTube.tube k).corePair 0 1 t = SphereTube.tubeMap k (t, 1) := by
  rw [Tube.corePair_one]
  rfl

/-- The framing is the linking number of a component with its parallel.  The great circle and the
parallel along which its `k` times twisted tube pushes it have linking number `k`, which is the
framing of the `k`-framed unknot: the integer recorded by a framed link is the self-linking number
of the framing, with its sign. -/
theorem sphereLinkingNumber_corePair_tube_eq_framing (k : ℤ) :
    ((SphereTube.tube k).corePair 0).sphereLinkingNumber 0 1 = (framedUnknot k).framing 0 := by
  obtain ⟨k₀, hk₀, hI⟩ := Link.exists_toSphere_eq_of_greatCircle_parallel k
    ((SphereTube.tube k).corePair 0)
    (fun t => by rw [Tube.corePair_zero]; exact SphereTube.coe_greatCircle 0 t)
    (fun t => by rw [Tube.corePair_one]; exact SphereTube.tubeFun_one k t)
  rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere (Link.IsotopicB.of_eq hk₀.symm),
    k₀.linkingNumber_eq_of_linkingIntegral_eq (by decide) hI]
  rfl

/-- Every framed unknot of the 3-sphere is the great circle framed by a tube: for every integer
`k`, the framed link formed by the great circle and the linking number of the great circle with
its parallel in the `k` times twisted tube is the `k`-framed unknot.  For `k = 1` the parallel
`t ↦ (e^{it}, e^{it}) / √2` is a second fibre of the Hopf fibration, and the framing is `+1`. -/
theorem framedUnknot_eq_of_tube (k : ℤ) :
    framedUnknot k =
      ⟨SphereTube.greatCircle, fun i => ((SphereTube.tube k).corePair i).sphereLinkingNumber 0 1⟩ := by
  rw [eq_iff]
  refine ⟨rfl, funext fun i => ?_⟩
  fin_cases i
  exact (sphereLinkingNumber_corePair_tube_eq_framing k).symm

/-- The two components of the pair of a component and its parallel are different curves: the
parallel does not meet the component. -/
theorem corePair_zero_ne_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) (s t : ℝ) : T.corePair i 0 s ≠ T.corePair i 1 t := fun h => by
  have h' := ((T.corePair i).injective h).1
  exact absurd h' (by decide)

/-- For a tube around a framed link, the pair of a component and its parallel consists of that
component and of a closed curve that does not meet it. -/
theorem corePair_tube {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [Fact (IsSphereOrSpace (𝓡 3) M)] {n : ℕ} (L : IntFramedLink (𝓡 3) M n) (T : Tube L.toLink)
    (i : Fin n) (s t : ℝ) :
    T.corePair i 0 t = L.toLink i t ∧ T.corePair i 0 s ≠ T.corePair i 1 t :=
  ⟨T.corePair_zero i t, corePair_zero_ne_one T i s t⟩

end Sanity

end IntFramedLink

end Knot
