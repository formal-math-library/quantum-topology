/-
The group of one tube with free letters over the group of its piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Strands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SurfaceAnnuli
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The group of a band side

Let `B` be the group of the surface tubed along an annulus of the first piece with the other
circles capped, and `U` the pairs of these circles.  The compression of the tubed surface gives a
homomorphism of the free product of `B` with the free group on `U` to the group of the piece: its
range is that of the group of the tubed surface, so it contains the surface and all strands of
the piece, it lifts the inclusion modulo the circles, and the letters go to the circles.

## Main results

* `CyclicSurgery.Split.exists_pairingHom`: the homomorphism of the pairing, for any tube whose
  surface is path connected.
* `CyclicSurgery.Split.exists_bandHom`: the homomorphism.
* `CyclicSurgery.Split.exists_lift_surface_strands`: an injective one lifts surface and strands.
* `CyclicSurgery.Split.range_surfaceAnnuli_le`: surface and strands give the surface with annuli.
-/

open Set Function Topology Real FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type*} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- An injective homomorphism over which the surface and the strands lie lifts them. -/
theorem exists_lift_surface_strands {I : Type*} [Group I]
    (h : I →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hd : ∀ d, S.surfaceHomOne x₀ d ∈ h.range)
    (hs : ∀ j, S.strandOne x₀ j ∈ h.range) :
    ∃ (ip : FundamentalGroup S.surface x₀ →* I) (str : ℕ → I),
      (∀ d, h (ip d) = S.surfaceHomOne x₀ d) ∧ ∀ j, h (str j) = S.strandOne x₀ j :=
  ⟨(MonoidHom.ofInjective hh).symm.toMonoidHom.comp ((S.surfaceHomOne x₀).codRestrict _ hd),
    fun j => (MonoidHom.ofInjective hh).symm ⟨_, hs j⟩,
    fun _ => MonoidHom.apply_ofInjective_symm hh _,
    fun _ => MonoidHom.apply_ofInjective_symm hh _⟩

end

/-- A subgroup with the surface and the strands of the first piece has the image of the group of
the surface with any annuli of that piece. -/
theorem range_surfaceAnnuli_le {M : Type} [TopologicalSpace M] [T2Space M] (S : Split M)
    [PathConnectedSpace S.surface] (x₀ : S.surface)
    (H : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)))
    (hd : ∀ d, S.surfaceHomOne x₀ d ∈ H) (hs : ∀ j, S.strandOne x₀ j ∈ H) (L : Finset ℕ)
    (hL : ∀ l ∈ L, Odd l) :
    (FundamentalGroup.map (⟨Set.inclusion (union_subset (S.surface_subset_side true)
        (iUnion₂_subset fun l hl => S.annulus_subset_pieceOne (hL l hl))), continuous_inclusion _⟩ :
        C((S.surface ∪ ⋃ l ∈ L, S.annulus l : Set M), S.pieceOne))
      (Set.inclusion subset_union_left x₀)).range ≤ H := by
  classical
  rw [MonoidHom.range_eq_map, ← S.closure_surface_strands_eq_top x₀ L, Subgroup.map_le_iff_le_comap,
    sup_le_iff, Subgroup.closure_le]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
    show _ ∈ H
    exact hd (fromPath (qmk p))
  · rintro _ ⟨⟨l, hl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := hL l hl
    show _ ∈ H
    convert hs j using 1
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun t => Subtype.ext ?_)))
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')

include hor hbd hflat hτ hP hΨ hmin in
/-- **The pairing in the group of the piece.**  The tube's surface only has to be path connected,
and the piece injective at the base point: `h` agrees with `κ` modulo the circles left, sends the
letters into their image, each circle to a conjugate of its letter or the inverse, and has the
range of `κ`. -/
theorem exists_pairingHom (hess : ¬ (S.circle 0).Nullhomotopic) {l : ℕ} (hl : Odd l)
    (hpc : IsPathConnected (S.tubedAt l)) (x : S.tubedAt l)
    (hi : Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M))
      (Set.inclusion (union_subset inter_subset_left (S.annulus_subset_pieceOne hl)) x))) :
    let K := S.circleKernel x (S.otherCircles l)
    let κ := FundamentalGroup.map (⟨Set.inclusion (union_subset inter_subset_left
      (S.annulus_subset_pieceOne hl)), continuous_inclusion _⟩ : C(S.tubedAt l, S.pieceOne)) x
    ∃ (U : Type) (_ : Finite U) (idx : S.otherCircles l → U)
      (h : Monoid.Coprod (FundamentalGroup (S.tubedAt l) x ⧸ K) (FreeGroup U) →*
        FundamentalGroup S.pieceOne
          (Set.inclusion (union_subset inter_subset_left (S.annulus_subset_pieceOne hl)) x)),
      Surjective idx ∧
      (∀ k k' : S.otherCircles l, (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k') ∧
      (∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num]) ∧
      (∀ k k' k'', idx k' = idx k → idx k'' = idx k → (k' : ℕ) ≡ k [MOD 2 * S.num] ∨
        (k'' : ℕ) ≡ k [MOD 2 * S.num] ∨ (k' : ℕ) ≡ k'' [MOD 2 * S.num]) ∧
      (∀ g, ∃ k ∈ K, h (.inl (QuotientGroup.mk g)) = κ (g * k)) ∧
      (∀ u, h (.inr (FreeGroup.of u)) ∈ K.map κ) ∧ h.range = κ.range ∧
      ∀ (k : S.otherCircles l) (f : C(Circle, S.tubedAt l)), (∀ u, (f u : M) = S.circle k u) →
        ∀ y, RepresentsLoop y f → ∃ c ∈ κ.range, κ y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
          κ y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹ := by
  intro K κ
  obtain ⟨U, hU, idx, gen, ρ, hidx, hmod, hpair, hpair', hK, hρ, hgen, hle, hconj⟩ :=
    S.exists_pairing hor hbd hflat hτ hP hΨ hmin hess hl hpc x
  set e := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M))
    (Set.inclusion (union_subset inter_subset_left (S.annulus_subset_pieceOne hl)) x)
  have he : ∀ g, e (κ g) = FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.tubedAt l, M)) x g :=
      fun g => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    rfl
  have hρe : ∀ g, ρ g ∈ e.range := fun g => by
    obtain ⟨k, -, hk⟩ := hρ g
    exact ⟨κ (g * k), (he _).trans hk.symm⟩
  let ρ' := (MonoidHom.ofInjective hi).symm.toMonoidHom.comp (ρ.codRestrict e.range hρe)
  have hρ' : ∀ g, e (ρ' g) = ρ g := fun g => MonoidHom.apply_ofInjective_symm hi _
  choose c hc using hgen
  have hc' : ∀ u, e (κ (c u)) = gen u := fun u => (he _).trans (hc u)
  let h : Monoid.Coprod (FundamentalGroup (S.tubedAt l) x ⧸ K) (FreeGroup U) →*
      FundamentalGroup S.pieceOne
        (Set.inclusion (union_subset inter_subset_left (S.annulus_subset_pieceOne hl)) x) :=
    Monoid.Coprod.lift (QuotientGroup.lift K ρ' fun g hg => MonoidHom.mem_ker.2 (hi (by
      rw [hρ', map_one]; exact hK hg))) (FreeGroup.lift fun u => κ (c u))
  have hinl : ∀ g, h (.inl (QuotientGroup.mk g)) = ρ' g := fun g => by simp [h]
  have hinr : ∀ u, h (.inr (FreeGroup.of u)) = κ (c u) := fun u => by simp [h]
  have hdef : ∀ g, ∃ k ∈ K, h (.inl (QuotientGroup.mk g)) = κ (g * k) := fun g => by
    obtain ⟨k, hk, hk'⟩ := hρ g
    exact ⟨k, hk, hi (by rw [hinl, hρ', hk', he])⟩
  have hcirc : ∀ (k : S.otherCircles l) (f : C(Circle, S.tubedAt l)),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ d, κ y = κ d * h (.inr (.of (idx k))) * (κ d)⁻¹ ∨
          κ y = κ d * (h (.inr (.of (idx k))))⁻¹ * (κ d)⁻¹ := fun k f hf y hy => by
    obtain ⟨_, ⟨d, rfl⟩, h'⟩ := hconj k f hf y hy
    exact ⟨d, h'.imp
      (fun h' => hi (by simp only [map_mul, map_inv, hinr, hc', he]; exact h'))
      fun h' => hi (by simp only [map_mul, map_inv, hinr, hc', he]; exact h')⟩
  have hrange : h.range = κ.range := by
    refine le_antisymm ?_ ?_
    · rw [Monoid.Coprod.range_eq, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨k, -, hk⟩ := hdef g
        exact ⟨g * k, hk.symm⟩
      · rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of,
          MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨c u, (hinr u).symm⟩
    · rintro _ ⟨g, rfl⟩
      have hg : e (κ g) ∈ h.range.map e := by
        refine (sup_le ?_ ?_ : ρ.range ⊔ Subgroup.closure (range gen) ≤ _) ((he g) ▸ hle ⟨g, rfl⟩)
        · rintro _ ⟨g, rfl⟩
          exact ⟨_, ⟨_, hinl g⟩, hρ' g⟩
        · refine (Subgroup.closure_le _).2 ?_
          rintro _ ⟨u, rfl⟩
          exact ⟨_, ⟨_, hinr u⟩, hc' u⟩
      obtain ⟨_, hx, hxe⟩ := hg
      exact hi hxe ▸ hx
  refine ⟨U, hU, idx, h, hidx, hmod, hpair, hpair', hdef, fun u => ?_, hrange,
    fun k f hf y hy => ?_⟩
  · obtain ⟨k, rfl⟩ := hidx u
    let f : C(Circle, S.tubedAt l) := ⟨fun u => ⟨S.circle k u, Or.inl (S.circle_mem_surface k u)⟩,
      (S.circle k).continuous.subtype_mk _⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hpc
    obtain ⟨y, hy⟩ := exists_representsLoop x f
    have hyK := S.mem_circleKernel_of_representsLoop k.2 f (fun _ => rfl) hy
    obtain ⟨d, hd | hd⟩ := hcirc k f (fun _ => rfl) y hy
    · exact ⟨d⁻¹ * y * d⁻¹⁻¹, Subgroup.Normal.conj_mem inferInstance y hyK _, by
        simp only [map_mul, map_inv, hd]; group⟩
    · exact ⟨(d⁻¹ * y * d⁻¹⁻¹)⁻¹, inv_mem (Subgroup.Normal.conj_mem inferInstance y hyK _), by
        simp only [map_mul, map_inv, hd]; group⟩
  · obtain ⟨d, hd⟩ := hcirc k f hf y hy
    exact ⟨κ d, ⟨d, rfl⟩, hd⟩

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
  (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1)

include hor hbd h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo in
/-- **The homomorphism of a band side.**  With `K` the kernel of capping the other circles and
`κ` the tubed surface in the first piece, `h` agrees with `κ` modulo `K`, sends the letters into
the image of `K`, each circle to a conjugate of its letter or the inverse, and has the range of
`κ`, in which the surface and all strands of the piece lie. -/
theorem exists_bandHom {l : ℕ} (hl : Odd l) :
    let K := S.circleKernel (S.intoTubed l x₀) (S.otherCircles l)
    let κ : FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) →*
        FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) :=
      FundamentalGroup.map ⟨Set.inclusion (union_subset (S.surface_subset_side true)
        (S.annulus_subset_pieceOne hl)), continuous_inclusion _⟩ (S.intoTubed l x₀)
    ∃ (U : Type) (_ : Finite U) (idx : S.otherCircles l → U)
      (h : Monoid.Coprod (FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) ⧸ K) (FreeGroup U) →*
        FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)),
      Surjective idx ∧
      (∀ k k' : S.otherCircles l, (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k') ∧
      (∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num]) ∧
      (∀ k k' k'', idx k' = idx k → idx k'' = idx k → (k' : ℕ) ≡ k [MOD 2 * S.num] ∨
        (k'' : ℕ) ≡ k [MOD 2 * S.num] ∨ (k' : ℕ) ≡ k'' [MOD 2 * S.num]) ∧
      (∀ g, ∃ k ∈ K, h (.inl (QuotientGroup.mk g)) = κ (g * k)) ∧
      (∀ u, h (.inr (FreeGroup.of u)) ∈ K.map κ) ∧ h.range = κ.range ∧
      (∀ d, S.surfaceHomOne x₀ d ∈ h.range) ∧ (∀ j, S.strandOne x₀ j ∈ h.range) ∧
      ∀ (k : S.otherCircles l) (f : C(Circle, S.tubedAt l)), (∀ u, (f u : M) = S.circle k u) →
        ∀ y, RepresentsLoop y f → ∃ c ∈ κ.range, κ y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
          κ y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹ := by
  intro K κ
  have hM : TopManifold.IsTopologicalManifold 3 M := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  obtain ⟨U, hU, idx, h, hidx, hmod, hpair, hpair', hdef, hinr, hrange, hcirc⟩ :=
    S.exists_pairingHom hor hbd hflat hτ hP hΨ hmin (S.not_nullhomotopic_circle_zero x₀ htwo) hl
      (S.isPathConnected_tubedAt hsurf l) (S.intoTubed l x₀)
      (S.injective_pieceHom x₀ hM h₁ h₂ hflat hinj).1
  refine ⟨U, hU, idx, h, hidx, hmod, hpair, hpair', hdef, hinr, hrange.trans rfl, fun d => ?_,
    fun j => ?_, hcirc⟩
  · refine hrange.ge ⟨FundamentalGroup.map (S.intoTubed l) x₀ d, ?_⟩
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
    rfl
  · exact hrange.ge (S.strand_mem_range_tubedAt hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal
      htwo hl (odd_two_mul_add_one j))

end CyclicSurgery.Split

end
