/-
Tests for stable diffeomorphism of four-dimensional bordisms.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Bordism.StabilisationNumber
import Canon.Lemmas.Bordism.StableSignature
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.Supplements.Bordism.StablyNotDiffeomorphic
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto

/-!
# Tests for stably diffeomorphic bordisms

* Diffeomorphic bordisms are stably diffeomorphic, and the relation is symmetric.
* A stabilisation by `S² × S²` is an oriented connected sum with a closed manifold, and a bordism
  without points has none.
* Stably diffeomorphic bordisms join the same ends: two cylinders on the 3-sphere are not stably
  diffeomorphic to the same manifold with its outgoing ends exchanged.
* The 4-sphere has a sum with one copy of `S² × S²`, and is not stably diffeomorphic to it: the
  numbers of copies are equal.
* The empty 4-manifold is not stably diffeomorphic to the 4-sphere.
* The complex projective plane is not stably diffeomorphic to itself with the opposite orientation.
* Some stably diffeomorphic manifolds are not diffeomorphic, and some need two copies.
-/

namespace BordismB

namespace StablyDiffeomorphicSanity

open scoped Manifold ContDiff

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}

/-- Diffeomorphic bordisms are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_equiv (h : W.Equiv W') : W.IsStablyDiffeomorphic W' :=
  ⟨0, W, W', Equiv.refl W, Equiv.refl W', h⟩

/-- Every bordism is stably diffeomorphic to itself. -/
theorem isStablyDiffeomorphic_refl : W.IsStablyDiffeomorphic W :=
  isStablyDiffeomorphic_of_equiv (Equiv.refl W)

/-- The relation is symmetric. -/
theorem isStablyDiffeomorphic_symm (h : W.IsStablyDiffeomorphic W') :
    W'.IsStablyDiffeomorphic W := by
  obtain ⟨n, V, V', hV, hV', he⟩ := h
  exact ⟨n, V', V, hV', hV, he.symm⟩

/-- One copy of `S² × S²`: a sum is a stabilisation. -/
theorem isStabilisation_one (h : W.IsSphereProductSum W') : IsStabilisation 1 W W' :=
  ⟨W, Equiv.refl W, h⟩

/-- If two bordisms have diffeomorphic sums with one copy each, they are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_sums {V V' : BordismB A B} (h : W.IsSphereProductSum V)
    (h' : W'.IsSphereProductSum V') (he : V.Equiv V') : W.IsStablyDiffeomorphic W' :=
  ⟨1, V, V', isStabilisation_one h, isStabilisation_one h', he⟩

/-- A sum with `S² × S²` is an oriented connected sum with a manifold diffeomorphic to
`S² × S²`, with its orientation. -/
theorem exists_isConnectedSum (h : W.IsSphereProductSum W') :
    ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      S.orientation.Preserves
          ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ ∧
        Manifold3.IsConnectedSum W.orientation S.orientation W'.orientation := by
  obtain ⟨S, ψ, hψ, i₁, i₂, j₁, j₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, -, -⟩ := h
  exact ⟨S, ψ, hψ, Manifold3.isConnectedSum_of_mapsInto a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    a14⟩

/-- The sum is formed in the interior: one map carries both ends of `W` to those of `W'`. -/
theorem exists_map_ends (h : W.IsSphereProductSum W') :
    ∃ j : W.carrier → W'.carrier,
      (∀ a, j (W.inEnd a) = W'.inEnd a) ∧ ∀ b, j (W.outEnd b) = W'.outEnd b := by
  obtain ⟨_, _, -, _, _, j, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hin, hout⟩ := h
  exact ⟨j, hin, hout⟩

/-- Let `j` be continuous off a point of `W`, the centre of a ball `i`.  A set that is open and
closed in the target and holds the image of the punctured ball comes from such a set of `W`. -/
theorem exists_isClopen {X Y : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    {i : EuclideanSpace ℝ (Fin 4) → X} {j : X → Y} (hi : IsOpenMap i)
    (hj : ContinuousOn j {i 0}ᶜ) {V : Set Y} (hV : IsClopen V)
    (hb : ∀ v, v ≠ 0 → j (i v) ∈ V) :
    ∃ U : Set X, IsClopen U ∧ ∀ x, x ≠ i 0 → (x ∈ U ↔ j x ∈ V) := by
  have hP := hj.isOpen_inter_preimage isOpen_compl_singleton hV.isOpen
  have hQ := hj.isOpen_inter_preimage isOpen_compl_singleton hV.compl.isOpen
  have hU : {i 0}ᶜ ∩ j ⁻¹' V ∪ Set.range i = ({i 0}ᶜ ∩ j ⁻¹' Vᶜ)ᶜ := by
    ext x
    by_cases hx : x ∈ Set.range i
    · obtain ⟨v, rfl⟩ := hx
      have : i v ≠ i 0 → j (i v) ∈ V := fun h => hb v fun h0 => h (h0 ▸ rfl)
      simpa using this
    · have : x ≠ i 0 := fun h => hx ⟨0, h.symm⟩
      simp_all
  refine ⟨_, ⟨hU ▸ hQ.isClosed_compl, hP.union hi.isOpen_range⟩, fun x hx => ?_⟩
  rw [hU]
  simp [hx]

/-- The centre of a ball in a bordism lies on no end. -/
theorem ends_ne {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i) :
    (∀ a, W.inEnd a ≠ i 0) ∧ ∀ b, W.outEnd b ≠ i 0 := by
  have hp : ∀ x ∈ (𝓡∂ 4).boundary W.carrier, x ≠ i 0 := by
    rintro _ hx rfl
    exact (𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (((hi 0).isInteriorPoint_iff
      (by simp)).1 BoundarylessManifold.isInteriorPoint) hx
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  exact ⟨fun a => hp _ (W.boundary_eq ▸ Or.inl ⟨(Manifold.halfLineMk 0, a), h0, rfl⟩),
    fun b => hp _ (W.boundary_eq ▸ Or.inr ⟨(Manifold.halfLineMk 0, b), h0, rfl⟩)⟩

/-- A sum joins the ends that `W` joins: when a point of the outgoing end of `W` lies in the
component of a point of the incoming end, the same holds in the sum. -/
theorem outEnd_mem_connectedComponent
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (h : IsInteriorSum S W W') {a : A.carrier} {b : B.carrier}
    (hab : W.outEnd b ∈ connectedComponent (W.inEnd a)) :
    W'.outEnd b ∈ connectedComponent (W'.inEnd a) := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h1i, -, -, -, hj, -, -, -, -, -, -, -, -, hin, hout⟩ := h
  have hj' : ContinuousOn j₁ {i₁ 0}ᶜ := fun x hx =>
    (hj ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hne := ends_ne h1
  have hV : IsClopen (connectedComponent (W'.inEnd a)) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hball : IsPreconnected ((j₁ ∘ i₁) '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Module.lt_rank_of_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 4))).isPreconnected.image _
      (hj'.comp h1.contMDiff.continuous.continuousOn fun v hv => h1i.ne hv)
  obtain ⟨U, hU, hUV⟩ : ∃ U : Set W.carrier, IsClopen U ∧
      ∀ x, x ≠ i₁ 0 → (x ∈ U ↔ j₁ x ∈ connectedComponent (W'.inEnd a)) := by
    by_cases hc : ((j₁ ∘ i₁) '' {0}ᶜ ∩ connectedComponent (W'.inEnd a)).Nonempty
    · exact exists_isClopen h1.isOpenMap hj' hV fun v hv =>
        hball.subset_isClopen hV hc ⟨v, hv, rfl⟩
    · obtain ⟨U, hU, h⟩ := exists_isClopen h1.isOpenMap hj' hV.compl fun v hv hm =>
        hc ⟨_, ⟨v, hv, rfl⟩, hm⟩
      exact ⟨Uᶜ, hU.compl, fun x hx => by simpa using not_congr (h x hx)⟩
  rw [← hout, ← hUV _ (hne.2 b)]
  exact hU.connectedComponent_subset ((hUV _ (hne.1 a)).2 (hin a ▸ mem_connectedComponent)) hab

/-- A sum joins no ends that `W` does not join. -/
theorem outEnd_mem_connectedComponent_of_isInteriorSum
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (h : IsInteriorSum S W W') {a : A.carrier} {b : B.carrier}
    (hab : W'.outEnd b ∈ connectedComponent (W'.inEnd a)) :
    W.outEnd b ∈ connectedComponent (W.inEnd a) := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h1i, -, -, -, hj, hji, hj', hji', -, -, hcov, hint, -, hin, hout⟩ := h
  set U := connectedComponent (W.inEnd a)
  have hU : IsClopen U := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hball (v) : i₁ v ∈ U ↔ i₁ 0 ∈ U := by
    have h := (PreconnectedSpace.isPreconnected_univ (α := EuclideanSpace ℝ (Fin 4))).image i₁
      h1.contMDiff.continuous.continuousOn
    exact ⟨fun hv => h.subset_isClopen hU ⟨_, ⟨v, trivial, rfl⟩, hv⟩ ⟨0, trivial, rfl⟩,
      fun h0 => h.subset_isClopen hU ⟨_, ⟨0, trivial, rfl⟩, h0⟩ ⟨v, trivial, rfl⟩⟩
  have hmeet {x y} (hx : x ≠ i₁ 0) (hy : y ≠ i₂ 0) (e : j₁ x = j₂ y) : x ∈ U ↔ i₁ 0 ∈ U := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := hint.subset ⟨⟨x, hx, rfl⟩, y, hy, e.symm⟩
    rw [← hji (h1i.ne hv) hx hvx, hball]
  -- the side of the sum on which the component of `a` lies
  let V : Set W'.carrier := {z | (∃ x, x ≠ i₁ 0 ∧ x ∈ U ∧ j₁ x = z) ∨
    i₁ 0 ∈ U ∧ ∃ y, y ≠ i₂ 0 ∧ j₂ y = z}
  have hV₁ {x} (hx : x ≠ i₁ 0) : j₁ x ∈ V ↔ x ∈ U := by
    refine ⟨?_, fun hU => Or.inl ⟨x, hx, hU, rfl⟩⟩
    rintro (⟨x', hx', hU', e⟩ | ⟨h0, y, hy, e⟩)
    · exact hji hx' hx e ▸ hU'
    · exact (hmeet hx hy e.symm).2 h0
  have hV₂ {y} (hy : y ≠ i₂ 0) : j₂ y ∈ V ↔ i₁ 0 ∈ U := by
    refine ⟨?_, fun h0 => Or.inr ⟨h0, y, hy, rfl⟩⟩
    rintro (⟨x, hx, hU', e⟩ | ⟨h0, -⟩)
    · exact (hmeet hx hy e).1 hU'
    · exact h0
  have e₁ := isOpenEmbedding_off_point hj hji
  have e₂ := isOpenEmbedding_off_point hj' hji'
  have hq := (e₁.isOpenMap.sumElim e₂.isOpenMap).isQuotientMap (e₁.continuous.sumElim e₂.continuous)
    fun z => by
      obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hcov.superset (Set.mem_univ z)
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  have hV : IsClopen V := by
    have hs₁ : (fun x : ↥({i₁ 0}ᶜ : Set W.carrier) => j₁ x) ⁻¹' V = Subtype.val ⁻¹' U :=
      Set.ext fun x => hV₁ x.2
    have hs₂ : (fun y : ↥({i₂ 0}ᶜ : Set S.carrier) => j₂ y) ⁻¹' V = {_y | i₁ 0 ∈ U} :=
      Set.ext fun y => hV₂ y.2
    have hc : IsClopen {_y : ↥({i₂ 0}ᶜ : Set S.carrier) | i₁ 0 ∈ U} :=
      ⟨isClosed_const, isOpen_const⟩
    exact ⟨hq.isClosed_preimage.1 (isClosed_sum_iff.2
        ⟨hs₁ ▸ hU.1.preimage continuous_subtype_val, hs₂ ▸ hc.1⟩),
      hq.isOpen_preimage.1 (isOpen_sum_iff.2
        ⟨hs₁ ▸ hU.2.preimage continuous_subtype_val, hs₂ ▸ hc.2⟩)⟩
  have hne := ends_ne h1
  rw [← hV₁ (hne.2 b), hout]
  exact hV.connectedComponent_subset (hin a ▸ (hV₁ (hne.1 a)).2 mem_connectedComponent) hab

/-- Diffeomorphic bordisms join the same ends. -/
theorem outEnd_mem_connectedComponent_of_equiv (h : W.Equiv W') {a : A.carrier} {b : B.carrier}
    (hab : W.outEnd b ∈ connectedComponent (W.inEnd a)) :
    W'.outEnd b ∈ connectedComponent (W'.inEnd a) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have h := ψ.continuous.mapsTo_connectedComponent _ hab
  rwa [show ψ (W.outEnd b) = W'.outEnd b from hout _ (h0.trans_lt hδ),
    show ψ (W.inEnd a) = W'.inEnd a from hin _ (h0.trans_lt hε)] at h

/-- A bordism and its stabilisations join the same ends. -/
theorem outEnd_mem_connectedComponent_iff_of_isStabilisation {a : A.carrier} {b : B.carrier} :
    ∀ {n : ℕ} {V : BordismB A B}, IsStabilisation n W V →
      (W.outEnd b ∈ connectedComponent (W.inEnd a) ↔ V.outEnd b ∈ connectedComponent (V.inEnd a))
  | 0, _, h => ⟨outEnd_mem_connectedComponent_of_equiv h,
      outEnd_mem_connectedComponent_of_equiv h.symm⟩
  | _ + 1, _, ⟨_, hU, _, _, _, hs⟩ =>
    (outEnd_mem_connectedComponent_iff_of_isStabilisation hU).trans
      ⟨outEnd_mem_connectedComponent hs, outEnd_mem_connectedComponent_of_isInteriorSum hs⟩

/-- **Property.**  Stably diffeomorphic bordisms join the same ends. -/
theorem outEnd_mem_connectedComponent_iff (h : W.IsStablyDiffeomorphic W') {a : A.carrier}
    {b : B.carrier} : W.outEnd b ∈ connectedComponent (W.inEnd a) ↔
      W'.outEnd b ∈ connectedComponent (W'.inEnd a) := by
  obtain ⟨n, V, V', hV, hV', he⟩ := h
  rw [outEnd_mem_connectedComponent_iff_of_isStabilisation hV,
    outEnd_mem_connectedComponent_iff_of_isStabilisation hV']
  exact ⟨outEnd_mem_connectedComponent_of_equiv he, outEnd_mem_connectedComponent_of_equiv he.symm⟩

/-- A bordism without points has no sum with `S² × S²`. -/
theorem not_isSphereProductSum_of_isEmpty [IsEmpty W.carrier] : ¬ W.IsSphereProductSum W' :=
  fun ⟨_, _, _, i₁, _⟩ => isEmptyElim (i₁ 0)

/-- All stabilisations of a bordism without points are diffeomorphic to it. -/
theorem equiv_of_isStabilisation [IsEmpty W.carrier] :
    ∀ {n : ℕ} {V : BordismB A B}, IsStabilisation n W V → W.Equiv V
  | 0, _, h => h
  | n + 1, _, ⟨U, hU, hs⟩ => by
    obtain ⟨ψ, -⟩ := equiv_of_isStabilisation hU
    have : IsEmpty U.carrier := ψ.toEquiv.symm.isEmpty
    exact absurd hs not_isSphereProductSum_of_isEmpty

/-- A bordism without points is stably diffeomorphic to no bordism with a point. -/
theorem not_isStablyDiffeomorphic_of_isEmpty [IsEmpty W.carrier] [Nonempty W'.carrier] :
    ¬ W.IsStablyDiffeomorphic W' := by
  rintro ⟨n, V, V', hV, hV', he⟩
  obtain ⟨ψ, -⟩ := (equiv_of_isStabilisation hV).trans he
  have : IsEmpty V'.carrier := ψ.toEquiv.symm.isEmpty
  cases n with
  | zero =>
    obtain ⟨φ, -⟩ := hV'
    exact isEmptyElim (φ (Classical.arbitrary W'.carrier))
  | succ n =>
    obtain ⟨U, -, S, -, -, -, i₂, -, j₂, -⟩ := hV'
    exact isEmptyElim (j₂ (i₂ 0))

/-- **Real example.**  The 4-sphere is stably diffeomorphic to itself. -/
theorem isStablyDiffeomorphic_sphere : (sphere 3).IsStablyDiffeomorphic (sphere 3) :=
  isStablyDiffeomorphic_refl

/-- **What fails.**  The empty 4-manifold is not stably diffeomorphic to the 4-sphere. -/
theorem not_isStablyDiffeomorphic_emptyBordism_sphere :
    ¬ (emptyBordism (ClosedOrientedManifold.empty 3)
      (ClosedOrientedManifold.empty 3)).IsStablyDiffeomorphic (sphere 3) :=
  not_isStablyDiffeomorphic_of_isEmpty

/-- **Real example.**  The 4-sphere has a sum with one copy of `S² × S²`. -/
theorem exists_isSphereProductSum_sphere : ∃ V, (sphere 3).IsSphereProductSum V :=
  BordismB.exists_isSphereProductSum_sphere

/-- **What fails.**  The numbers of copies are equal: the 4-sphere is not stably diffeomorphic to
its sum with `S² × S²`, as the two Euler characteristics differ by two. -/
theorem not_isStablyDiffeomorphic_sphere_sum :
    ∃ V, IsStabilisation 1 (sphere 3) V ∧ ¬ (sphere 3).IsStablyDiffeomorphic V := by
  obtain ⟨V, hV⟩ := BordismB.exists_isSphereProductSum_sphere
  exact ⟨V, isStabilisation_one hV, hV.not_isStablyDiffeomorphic⟩

/-- **Real example.**  Sums with `S² × S²` matter: some stably diffeomorphic closed manifolds are
not diffeomorphic. -/
theorem exists_isStablyDiffeomorphic_not_equiv :
    ∃ (A B : ClosedOrientedManifold 3) (W W' : BordismB A B),
      W.IsStablyDiffeomorphic W' ∧ ¬ W.Equiv W' :=
  BordismB.exists_isStablyDiffeomorphic_not_equiv

/-- **Real example.**  One copy of `S² × S²` is not always enough: every stable diffeomorphism
between certain closed manifolds uses two copies or more. -/
theorem exists_isStablyDiffeomorphic_two_le :
    ∃ (A B : ClosedOrientedManifold 3) (W W' : BordismB A B), W.IsStablyDiffeomorphic W' ∧
      ∀ (n : ℕ) (V V' : BordismB A B), IsStabilisation n W V → IsStabilisation n W' V' →
        V.Equiv V' → 2 ≤ n :=
  BordismB.exists_isStablyDiffeomorphic_two_le

/-- **What fails.**  The orientations count: the complex projective plane is not stably
diffeomorphic to itself with the opposite orientation. -/
theorem not_isStablyDiffeomorphic_projectivePlane :
    ¬ (projectivePlaneModel Kirby.ProjectivePlane.orientation).IsStablyDiffeomorphic
      (projectivePlaneModel (-Kirby.ProjectivePlane.orientation)) :=
  BordismB.not_isStablyDiffeomorphic_projectivePlane

/-- Two cylinders on the 3-sphere, side by side. -/
noncomputable def twoCylinders :
    BordismB ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3))
      ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3)) :=
  (cylinder (ClosedOrientedManifold.sphere 3)).sum (cylinder (ClosedOrientedManifold.sphere 3))

/-- **What fails.**  The ends count: two cylinders on the 3-sphere are not stably diffeomorphic to
the same manifold with its outgoing ends exchanged. -/
theorem not_isStablyDiffeomorphic_exchange :
    ¬ twoCylinders.IsStablyDiffeomorphic (twoCylinders.relabelOut
      (ClosedOrientedManifold.sumComm _ _) (ClosedOrientedManifold.preserves_sumComm _ _)) := by
  intro h
  have : ConnectedSpace (ClosedOrientedManifold.sphere 3).carrier :=
    Subtype.connectedSpace (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0
      zero_le_one)
  have := connectedSpace_cylinder (ClosedOrientedManifold.sphere 3)
  obtain ⟨x⟩ : Nonempty (ClosedOrientedManifold.sphere 3).carrier := inferInstance
  have h1 : twoCylinders.outEnd (Sum.inl x) ∈
      connectedComponent (twoCylinders.inEnd (Sum.inl x)) :=
    continuous_inl.mapsTo_connectedComponent ((cylinder _).inEnd x)
      (PreconnectedSpace.connectedComponent_eq_univ ((cylinder _).inEnd x) ▸ Set.mem_univ _)
  have h2 := (outEnd_mem_connectedComponent_iff h).1 h1
  obtain ⟨z, hz⟩ := isClopen_range_inl.connectedComponent_subset ⟨_, rfl⟩ h2
  exact Sum.inl_ne_inr hz

end StablyDiffeomorphicSanity

end BordismB
