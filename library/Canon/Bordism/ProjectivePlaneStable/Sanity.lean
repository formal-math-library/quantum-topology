/-
Tests for `CP²`-stability.
-/
import Canon.Bordism.DirectSum
import Canon.Bordism.EulerTheory
import Canon.Bordism.GluckTwist
import Canon.Bordism.InducedMap
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.ColouringDirectSum
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.GluckCriterion.PlanesCommonSum
import Canon.Lemmas.Bordism.GluckCriterion.TwistSum
import Canon.Lemmas.Bordism.GluckTwistNontrivial
import Canon.Lemmas.Bordism.PlaneSumEulerCharacteristic
import Canon.Lemmas.Bordism.PlaneSumSignature
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Tests for `CP²`-stability

* The relation holds between diffeomorphic bordisms and is symmetric; one sum with each
  orientation gives a related pair when the results are diffeomorphic.
* The empty 4-manifold is not related to the 4-sphere.
* Sums with the plane exist; bordisms with a common sum are related, as are the cylinder on
  `S² × S¹` and the bordism of the Gluck twist.
* The Euler characteristic theories are `CP²`-stable, and so is every direct sum of `CP²`-stable
  theories.  So stable theories need not be invertible: the theory of two colours is stable and is
  a direct sum of two theories, with a space of dimension two on the 3-sphere.
* The relation contains diffeomorphism of bordisms on either side, and related bordisms have the
  same Euler characteristic.
* Related closed 4-manifolds have the same signature.  So the planes of the two orientations are
  not related, although they have a common sum with one plane each and equal Euler
  characteristics: the orientations of the summands matter, and so does which count is which.
* On connected bordisms the choices in the definition do not matter, as the source presupposes:
  the balls give one class, iterated sums are connected and unique, and `W#nCP²#mCP̄²` may be
  formed in any way.
* Stability is a restriction on a theory: a stable theory sends the mapping cylinder of the Gluck
  twist to the identity, so a theory in which the twist acts non-trivially fails it.  There is one.
-/

namespace BordismB

namespace ProjectivePlaneStableSanity

universe u

open CategoryTheory
open Set
open scoped Manifold ContDiff

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}

/-- Diffeomorphic bordisms are related. -/
theorem isProjectivePlaneStablyDiffeomorphic_of_equiv (h : W.Equiv W') :
    W.IsProjectivePlaneStablyDiffeomorphic W' :=
  ⟨0, 0, W, W, W', W', Equiv.refl W, Equiv.refl W, Equiv.refl W', Equiv.refl W', h⟩

/-- The relation is symmetric. -/
theorem isProjectivePlaneStablyDiffeomorphic_symm (h : W.IsProjectivePlaneStablyDiffeomorphic W') :
    W'.IsProjectivePlaneStablyDiffeomorphic W := by
  obtain ⟨n, m, U, V, U', V', a, b, c, d, e⟩ := h
  exact ⟨n, m, U', V', U, V, c, d, a, b, e.symm⟩

/-- One copy of `CP²` with each orientation. -/
theorem isProjectivePlaneStablyDiffeomorphic_of_sums {U V U' V' : BordismB A B}
    (a : IsProjectivePlaneSum Kirby.ProjectivePlane.orientation W U)
    (b : IsProjectivePlaneSum (-Kirby.ProjectivePlane.orientation) U V)
    (c : IsProjectivePlaneSum Kirby.ProjectivePlane.orientation W' U')
    (d : IsProjectivePlaneSum (-Kirby.ProjectivePlane.orientation) U' V') (e : V.Equiv V') :
    W.IsProjectivePlaneStablyDiffeomorphic W' :=
  ⟨1, 1, U, V, U', V', ⟨W, Equiv.refl W, a⟩, ⟨U, Equiv.refl U, b⟩, ⟨W', Equiv.refl W', c⟩,
    ⟨U', Equiv.refl U', d⟩, e⟩

/-- Sums of a bordism without points are diffeomorphic to it. -/
theorem equiv_of_sums (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) [IsEmpty W.carrier] :
    ∀ {n : ℕ} {V : BordismB A B}, IsProjectivePlaneSums o n W V → W.Equiv V
  | 0, _, h => h
  | n + 1, _, ⟨U, hU, _, _, _, i, _⟩ => by
    obtain ⟨ψ, -⟩ := equiv_of_sums o hU
    have : IsEmpty U.carrier := ψ.toEquiv.symm.isEmpty
    exact isEmptyElim (i 0)

/-- Sums of a bordism with a point have a point. -/
theorem nonempty_of_sums (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
    [Nonempty W.carrier] :
    ∀ {n : ℕ} {V : BordismB A B}, IsProjectivePlaneSums o n W V → Nonempty V.carrier
  | 0, _, ⟨ψ, _⟩ => ⟨ψ (Classical.arbitrary _)⟩
  | _ + 1, _, ⟨_, _, _, _, _, _, i, _, j, _⟩ => ⟨j (i 0)⟩

/-- **What fails.**  The empty 4-manifold is not `CP²`-stably diffeomorphic to the 4-sphere. -/
theorem not_isProjectivePlaneStablyDiffeomorphic_emptyBordism_sphere :
    ¬ (emptyBordism (ClosedOrientedManifold.empty 3)
      (ClosedOrientedManifold.empty 3)).IsProjectivePlaneStablyDiffeomorphic (sphere 3) := by
  rintro ⟨n, m, U, V, U', V', a, b, c, d, e⟩
  obtain ⟨ψ, -⟩ := equiv_of_sums _ a
  have : IsEmpty U.carrier := ψ.toEquiv.symm.isEmpty
  obtain ⟨φ, -⟩ := (equiv_of_sums _ b).trans e
  have : IsEmpty V'.carrier := φ.toEquiv.symm.isEmpty
  have := nonempty_of_sums _ c
  obtain ⟨x⟩ := nonempty_of_sums _ d
  exact isEmptyElim x

/-- **Real example.**  The trivial theory is `CP²`-stable. -/
theorem isProjectivePlaneStable_eulerTQFT (ℓ : ℂ) :
    (eulerTQFT 3 0 ℓ).IsProjectivePlaneStable := by
  intro A B W W' _ _ _
  have h : ∀ V : BordismB A B, eulerWeight 0 ℓ V = 1 := fun V => by simp [eulerWeight]
  show eulerMap 0 ℓ (Hom.mk W : A ⟶ B) = eulerMap 0 ℓ (Hom.mk W' : A ⟶ B)
  rw [eulerMap_mk, eulerMap_mk, h, h]

/-- **A blow-up of either sign may be cancelled.**  Two bordisms with a common sum with one plane
are related, the count being `(1, 0)` or `(0, 1)` by the sign. -/
theorem isProjectivePlaneStablyDiffeomorphic_of_blowUp {X : BordismB A B}
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    (ho : o = Kirby.ProjectivePlane.orientation ∨ o = -Kirby.ProjectivePlane.orientation)
    (h : IsProjectivePlaneSum o W X) (h' : IsProjectivePlaneSum o W' X) :
    W.IsProjectivePlaneStablyDiffeomorphic W' := by
  have one : ∀ {U : BordismB A B}, IsProjectivePlaneSum o U X → IsProjectivePlaneSums o 1 U X :=
    fun {U} hU => ⟨U, Equiv.refl U, hU⟩
  have none : ∀ (p : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) (U : BordismB A B),
      IsProjectivePlaneSums p 0 U U := fun _ U => Equiv.refl U
  obtain rfl | rfl := ho
  · exact ⟨1, 0, X, X, X, X, one h, none _ X, one h', none _ X, Equiv.refl X⟩
  · exact ⟨0, 1, W, X, W', X, none _ W, one h, none _ W', one h', Equiv.refl X⟩

/-- **Real example.**  On `S² × S¹` the bordism of any diffeomorphism which is the Gluck twist is
related to the cylinder: the two have a common blow-up. -/
theorem isProjectivePlaneStablyDiffeomorphic_twistedCylinder
    (g : SphereCircle.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier)
    (hg : SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation g)
    (htw : ∀ y, SphereCircle.prod (g y) = gluckTwist (SphereCircle.prod y)) :
    (cylinder SphereCircle.manifold).IsProjectivePlaneStablyDiffeomorphic (ofDiffeo g hg) :=
  let ⟨_, _, ho, hW, hC⟩ := exists_isProjectivePlaneSum_gluckTwist SphereCircle.manifold
    SphereCircle.prod SphereCircle.preserves_prod g hg htw
  isProjectivePlaneStablyDiffeomorphic_of_blowUp ho hC hW

/-- **Real example.**  The Euler characteristic theory is `CP²`-stable for all parameters, though
it is not trivial: both sides of the relation receive equally many planes. -/
theorem isProjectivePlaneStable_eulerTQFT_all (κ ℓ : ℂ) :
    (eulerTQFT 3 κ ℓ).IsProjectivePlaneStable := by
  intro A B W W' _ _ h
  show eulerMap κ ℓ (Hom.mk W : A ⟶ B) = eulerMap κ ℓ (Hom.mk W' : A ⟶ B)
  simp only [eulerMap_mk, eulerWeight, h.eulerCharacteristic_eq]

/-- The cylinder on `S² × S¹` has a sum with the plane in its complex orientation or in the
opposite one. -/
theorem exists_isProjectivePlaneSum_complex_or_reversed :
    ∃ (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
      (V : BordismB SphereCircle.manifold SphereCircle.manifold),
      (o = Kirby.ProjectivePlane.orientation ∨ o = -Kirby.ProjectivePlane.orientation) ∧
      IsProjectivePlaneSum o (cylinder SphereCircle.manifold) V := by
  let L := (cylinderDiffeomorph SphereCircle.manifold).trans
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) SphereCircle.prod)
  have hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (L.symm ∘ Manifold.TwistFamily.southBall) :=
    fun v => IsLocalDiffeomorphAt.comp _ _ (Manifold.TwistFamily.isLocalDiffeomorph_southBall v)
      (L.symm.isLocalDiffeomorph _)
  obtain ⟨oE, hoE⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hi
    (cylinder SphereCircle.manifold).orientation
  obtain ⟨oS, hsign, hrev⟩ : ∃ oS : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane,
      (oS = Kirby.ProjectivePlane.orientation ∨ oS = -Kirby.ProjectivePlane.orientation) ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oS (Kirby.ProjectivePlane.chartInv 2) := by
    obtain ⟨oC, hoC⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
      (Kirby.ProjectivePlane.isLocalDiffeomorph_chartInv 2) Kirby.ProjectivePlane.orientation
    rcases _root_.Orientation.eq_or_eq_neg oE oC (by simp) with rfl | rfl
    · exact ⟨-Kirby.ProjectivePlane.orientation, Or.inr rfl, fun v => by
        show Manifold.Orientation.PreservesAt _ (- -Kirby.ProjectivePlane.orientation) _ _
        rw [Manifold.Orientation.neg_neg]
        exact hoC v⟩
    · refine ⟨Kirby.ProjectivePlane.orientation, Or.inl rfl, fun v => ?_⟩
      rw [← Manifold.Orientation.neg_ofModel]
      exact Manifold.Orientation.preserves_neg_neg_iff.2 hoC v
  let ψ := projectivePlaneModelDiffeo oS
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData (o := oE) (W := cylinder SphereCircle.manifold)
    (S := projectivePlaneModel oS) (i₁ := L.symm ∘ Manifold.TwistFamily.southBall)
    (i₂ := ψ.symm ∘ Kirby.ProjectivePlane.chartInv 2) hi
    (L.symm.injective.comp Manifold.TwistFamily.injective_southBall)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (Kirby.ProjectivePlane.isLocalDiffeomorph_chartInv 2 v)
      (ψ.symm.isLocalDiffeomorph _))
    (ψ.symm.injective.comp
      (Function.LeftInverse.injective (Kirby.ProjectivePlane.chartFun_chartInv 2)))
    hoE
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2
        (preserves_projectivePlaneModelDiffeo oS).diffeomorph_symm _) (hrev v)
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      ((Kirby.ProjectivePlane.isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt
        (by simp)))
  exact ⟨oS, V, hsign, isProjectivePlaneSum_of_isInteriorSum hV.isInteriorSum⟩

/-- **A sum exists.**  The cylinder on `S² × S¹` has a sum with the plane in one of its two
orientations. -/
theorem exists_isProjectivePlaneSum_cylinder :
    ∃ (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
      (V : BordismB SphereCircle.manifold SphereCircle.manifold),
      IsProjectivePlaneSum o (cylinder SphereCircle.manifold) V :=
  let ⟨o, V, _, h⟩ := exists_isProjectivePlaneSum_complex_or_reversed
  ⟨o, V, h⟩

/-- **The two sides take equal numbers of planes.**  The cylinder on `S² × S¹` is not `CP²`-stably
diffeomorphic to its sum with one plane: their Euler characteristics differ by one. -/
theorem exists_not_isProjectivePlaneStablyDiffeomorphic_sum :
    ∃ (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
      (V : BordismB SphereCircle.manifold SphereCircle.manifold),
      (o = Kirby.ProjectivePlane.orientation ∨ o = -Kirby.ProjectivePlane.orientation) ∧
      IsProjectivePlaneSum o (cylinder SphereCircle.manifold) V ∧
      ¬ (cylinder SphereCircle.manifold).IsProjectivePlaneStablyDiffeomorphic V :=
  let ⟨o, V, ho, h⟩ := exists_isProjectivePlaneSum_complex_or_reversed
  ⟨o, V, ho, h, h.not_isProjectivePlaneStablyDiffeomorphic⟩

/-- Iterated sums of a bordism are those of every bordism diffeomorphic to it. -/
theorem isProjectivePlaneSums_congr {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    {W₀ : BordismB A B} (h : W₀.Equiv W) :
    ∀ {n : ℕ} {V : BordismB A B}, IsProjectivePlaneSums o n W V → IsProjectivePlaneSums o n W₀ V
  | 0, _, hV => h.trans hV
  | _ + 1, _, ⟨U, hU, hs⟩ => ⟨U, isProjectivePlaneSums_congr h hU, hs⟩

/-- The relation is read on diffeomorphism classes of bordisms, on either side. -/
theorem isProjectivePlaneStablyDiffeomorphic_congr {W₀ W₀' : BordismB A B} (h : W₀.Equiv W)
    (h' : W₀'.Equiv W') (hs : W.IsProjectivePlaneStablyDiffeomorphic W') :
    W₀.IsProjectivePlaneStablyDiffeomorphic W₀' := by
  obtain ⟨n, m, U, V, U', V', a, b, c, d, e⟩ := hs
  exact ⟨n, m, U, V, U', V', isProjectivePlaneSums_congr h a, b, isProjectivePlaneSums_congr h' c,
    d, e⟩

/-- Related bordisms have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_isProjectivePlaneStablyDiffeomorphic
    (h : W.IsProjectivePlaneStablyDiffeomorphic W') :
    AlgebraicTopology.eulerCharacteristic W.carrier =
      AlgebraicTopology.eulerCharacteristic W'.carrier :=
  h.eulerCharacteristic_eq

/-- Related closed 4-manifolds have the same signature. -/
theorem isSignature_eq_of_isProjectivePlaneStablyDiffeomorphic
    {X X' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (h : X.IsProjectivePlaneStablyDiffeomorphic X') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 X.orientation s) (hs' : Manifold.IsSignature 1 X'.orientation s') :
    s = s' :=
  h.isSignature_eq hs hs'

/-- **What fails.**  The plane with its complex orientation is not related to the plane with the
opposite one: the signatures are `1` and `-1`, though the Euler characteristics agree. -/
theorem not_isProjectivePlaneStablyDiffeomorphic_reversed :
    ¬ (projectivePlaneModel Kirby.ProjectivePlane.orientation).IsProjectivePlaneStablyDiffeomorphic
      (projectivePlaneModel (-Kirby.ProjectivePlane.orientation)) := fun h => by
  have := h.isSignature_eq
    (isSignature_projectivePlaneModel Kirby.ProjectivePlane.isSignature_orientation)
    (isSignature_projectivePlaneModel Kirby.ProjectivePlane.isSignature_orientation.neg_orientation)
  norm_num at this

/-- **The two counts are kept apart.**  The two oriented planes become diffeomorphic after one
sum each, with a plane of the opposite sign for the first and of the complex sign for the second,
yet they are not related. -/
theorem exists_sums_agree_of_opposite_signs :
    ∃ V : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3),
      IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) 1
          (projectivePlaneModel Kirby.ProjectivePlane.orientation) V ∧
        IsProjectivePlaneSums Kirby.ProjectivePlane.orientation 1
          (projectivePlaneModel (-Kirby.ProjectivePlane.orientation)) V ∧
        ¬ (projectivePlaneModel
          Kirby.ProjectivePlane.orientation).IsProjectivePlaneStablyDiffeomorphic
            (projectivePlaneModel (-Kirby.ProjectivePlane.orientation)) := by
  obtain ⟨V, h, h'⟩ := exists_common_projectivePlaneSum
  exact ⟨V, ⟨_, Equiv.refl _, isProjectivePlaneSum_of_isInteriorSum h⟩,
    ⟨_, Equiv.refl _, isProjectivePlaneSum_of_isInteriorSum h'⟩,
    not_isProjectivePlaneStablyDiffeomorphic_reversed⟩

/-- A connected 4-manifold less the centre of a ball is connected. -/
theorem isConnected_compl_centre {X : Type} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
    {i : EuclideanSpace ℝ (Fin 4) → X} (hi : Topology.IsOpenEmbedding i) :
    IsConnected ({i 0}ᶜ : Set X) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine ⟨⟨i (EuclideanSpace.single 0 1), fun e => ?_⟩, ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
      (hi.injective (Set.mem_singleton_iff.1 e))
  · rw [Set.compl_eq_univ_sdiff]
    refine (isPreconnected_univ).diff_singleton_of_isOpen hi.isOpen_range (Set.subset_univ _)
      (Set.mem_range_self 0) ?_
    rw [← Set.image_univ, ← Set.image_singleton, ← Set.image_sdiff hi.injective,
      ← Set.compl_eq_univ_sdiff]
    exact (isConnected_compl_singleton_of_one_lt_rank hr 0).isPreconnected.image _
      hi.continuous.continuousOn

/-- A sum of a connected bordism with a plane is connected. -/
theorem connectedSpace_of_isProjectivePlaneSum
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} [ConnectedSpace W.carrier]
    (h : IsProjectivePlaneSum o W W') : ConnectedSpace W'.carrier := by
  obtain ⟨S, ψ, -, hs⟩ := h
  have := HandleCalculus.ProjectivePlane.connectedSpace
  have : ConnectedSpace S.carrier :=
    ψ.symm.toHomeomorph.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨_, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have hi₁ := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hd.left.contMDiff.continuous hd.left_inj hd.left.isOpenMap
  have hi₂ := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hd.right.contMDiff.continuous hd.right_inj hd.right.isOpenMap
  have c₁ := (isConnected_compl_centre hi₁).image j₁ fun x hx =>
    (hd.smooth₁ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have c₂ := (isConnected_compl_centre hi₂).image j₂ fun x hx =>
    (hd.smooth₂ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  rw [connectedSpace_iff_univ, ← hd.cover]
  refine c₁.union ?_ c₂
  rw [hd.inter]
  exact (Set.nonempty_compl.2 (by
    intro e
    exact absurd (Set.mem_singleton_iff.1 (e.symm.subset (Set.mem_univ
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))))) (by simp))).image i₁ |>.image j₁

/-- **The balls do not matter.**  A connected bordism has one sum with the plane of each
orientation, up to diffeomorphism of bordisms: the symbol `W # CP²` of the source is defined. -/
theorem isProjectivePlaneSum_unique {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    [ConnectedSpace W.carrier] {V V' : BordismB A B}
    (h : IsProjectivePlaneSum o W V) (h' : IsProjectivePlaneSum o W V') : V.Equiv V' := by
  obtain ⟨S, ψ, hψ, hs⟩ := h
  obtain ⟨S', ψ', hψ', hs'⟩ := h'
  have := HandleCalculus.ProjectivePlane.connectedSpace
  have : ConnectedSpace S'.carrier :=
    ψ'.symm.toHomeomorph.surjective.connectedSpace ψ'.symm.continuous
  obtain ⟨_, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have hg : S.orientation.Preserves S'.orientation (ψ.trans ψ'.symm) := fun x =>
    Manifold.Orientation.PreservesAt.comp (f := ψ) (g := ψ'.symm)
      (hψ'.diffeomorph_symm (ψ x)) (hψ x)
      (ψ'.symm.contMDiff.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))
  exact HandleCalculus.interiorSum_unique
    (hd.map_summand (ψ.trans ψ'.symm) hg).isInteriorSum hs'

/-- Iterated sums of a connected bordism are connected and unique. -/
theorem isProjectivePlaneSums_unique {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    [ConnectedSpace W.carrier] : ∀ {n : ℕ} {V V' : BordismB A B},
      IsProjectivePlaneSums o n W V → IsProjectivePlaneSums o n W V' →
        ConnectedSpace V.carrier ∧ V.Equiv V'
  | 0, V, _, h, h' => by
    refine ⟨?_, h.symm.trans h'⟩
    obtain ⟨φ, -⟩ := h
    exact φ.toHomeomorph.surjective.connectedSpace φ.continuous
  | _ + 1, _, _, ⟨U, hU, hs⟩, ⟨U', hU', hs'⟩ => by
    obtain ⟨hc, e⟩ := isProjectivePlaneSums_unique hU hU'
    obtain ⟨S, ψ, hψ, hi⟩ := hs'
    exact ⟨connectedSpace_of_isProjectivePlaneSum hs,
      isProjectivePlaneSum_unique hs ⟨S, ψ, hψ, hi.of_equiv_left e.symm⟩⟩

/-- **The source's notion.**  For connected bordisms the relation says that THE sums with `n` and
`m` planes are diffeomorphic: whether it holds for given counts does not depend on the choices. -/
theorem isProjectivePlaneStablyDiffeomorphic_iff_of_connectedSpace [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] :
    W.IsProjectivePlaneStablyDiffeomorphic W' ↔ ∃ n m : ℕ,
      (∃ U V, IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W U ∧
        IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U V) ∧
      (∃ U V, IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W' U ∧
        IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U V) ∧
      ∀ U V U' V', IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W U →
        IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U V →
        IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W' U' →
        IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U' V' → V.Equiv V' := by
  constructor
  · rintro ⟨n, m, U, V, U', V', a, b, c, d, e⟩
    refine ⟨n, m, ⟨U, V, a, b⟩, ⟨U', V', c, d⟩, fun P Q P' Q' a' b' c' d' => ?_⟩
    have cP := (isProjectivePlaneSums_unique a' a).1
    have cP' := (isProjectivePlaneSums_unique c' c).1
    have h1 := (isProjectivePlaneSums_unique b'
      (isProjectivePlaneSums_congr (isProjectivePlaneSums_unique a' a).2 b)).2
    have h2 := (isProjectivePlaneSums_unique d'
      (isProjectivePlaneSums_congr (isProjectivePlaneSums_unique c' c).2 d)).2
    exact (h1.trans e).trans h2.symm
  · rintro ⟨n, m, ⟨U, V, a, b⟩, ⟨U', V', c, d⟩, h⟩
    exact ⟨n, m, U, V, U', V', a, b, c, d, h U V U' V' a b c d⟩

section DirectSum

variable {A' B' : ClosedOrientedManifold 3} {f : A'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ A.carrier}
  {hf : A'.orientation.Preserves A.orientation f} {g : B.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ B'.carrier}
  {hg : B.orientation.Preserves B'.orientation g}

/-- Diffeomorphic bordisms stay so when their ends are read through diffeomorphisms. -/
theorem equiv_relabel (h : W.Equiv W') :
    ((W.relabelIn f hf).relabelOut g hg).Equiv ((W'.relabelIn f hf).relabelOut g hg) := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hi⟩, ⟨ε', hε', ho⟩⟩ := h
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => hi (p.1, f p.2) hp⟩,
    ⟨ε', hε', fun p hp => ho (p.1, g.symm p.2) hp⟩⟩

/-- Iterated sums stay so when the ends are read through diffeomorphisms. -/
theorem isProjectivePlaneSums_relabel {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} :
    ∀ {n : ℕ} {V : BordismB A B}, IsProjectivePlaneSums o n W V →
      IsProjectivePlaneSums o n ((W.relabelIn f hf).relabelOut g hg)
        ((V.relabelIn f hf).relabelOut g hg)
  | 0, _, h => equiv_relabel h
  | _ + 1, _, ⟨_, hU, S, ψ, hψ, i₁, i₂, j₁, j₂, h⟩ =>
    ⟨_, isProjectivePlaneSums_relabel hU, S, ψ, hψ, i₁, i₂, j₁, j₂, by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hin, hout⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun a => hin (f a),
        fun b => hout (g.symm b)⟩⟩

/-- The relation is natural under diffeomorphisms of the ends. -/
theorem isProjectivePlaneStablyDiffeomorphic_relabel
    (h : W.IsProjectivePlaneStablyDiffeomorphic W') :
    ((W.relabelIn f hf).relabelOut g hg).IsProjectivePlaneStablyDiffeomorphic
      ((W'.relabelIn f hf).relabelOut g hg) := by
  obtain ⟨n, m, U, V, U', V', a, b, c, d, e⟩ := h
  exact ⟨n, m, _, _, _, _, isProjectivePlaneSums_relabel a, isProjectivePlaneSums_relabel b,
    isProjectivePlaneSums_relabel c, isProjectivePlaneSums_relabel d, equiv_relabel e⟩

open ClosedOrientedManifold

/-- A closed oriented manifold is diffeomorphic to the disjoint union of a list of connected
ones. -/
theorem exists_diffeomorph_sumList (M : ClosedOrientedManifold 3) :
    ∃ L : List (ClosedOrientedManifold 3), (∀ C ∈ L, ConnectedSpace C.carrier) ∧
      ∃ φ : (sumList L).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
        (sumList L).orientation.Preserves M.orientation φ := by
  refine induction_on_components (P := fun M => ∃ L : List (ClosedOrientedManifold 3),
    (∀ C ∈ L, ConnectedSpace C.carrier) ∧ ∃ φ : (sumList L).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
      (sumList L).orientation.Preserves M.orientation φ) ?_ ?_ ?_ M
  · rintro M N φ hφ ⟨L, hL, ψ, hψ⟩
    exact ⟨L, hL, ψ.trans φ, preserves_trans hψ hφ⟩
  · exact ⟨[], fun _ h => absurd h List.not_mem_nil, Diffeomorph.refl _ _ _, preserves_refl _⟩
  · rintro C N hC ⟨L, hL, e, he⟩
    refine ⟨C :: L, List.forall_mem_cons.2 ⟨hC, hL⟩, ?_⟩
    cases L with
    | nil =>
      exact ⟨(sumEmpty C).symm.trans (sumCongr (Diffeomorph.refl _ _ _) e),
        preserves_trans (preserves_sumEmpty C).diffeomorph_symm
          (preserves_sumCongr (preserves_refl C) he)⟩
    | cons D L =>
      exact ⟨sumCongr (Diffeomorph.refl _ _ _) e, preserves_sumCongr (preserves_refl C) he⟩

/-- **Stability and direct sums.**  A direct sum of two `CP²`-stable theories is `CP²`-stable. -/
theorem isProjectivePlaneStable_of_isDirectSum {k : Type u} [Field k]
    {Z Z₁ Z₂ : TQFT 3 (ModuleCat.{u} k)} (h : Z.IsDirectSum Z₁ Z₂)
    (h₁ : Z₁.IsProjectivePlaneStable) (h₂ : Z₂.IsProjectivePlaneStable) :
    Z.IsProjectivePlaneStable := by
  intro A B W W' hW hW' hs
  obtain ⟨p₁, i₁, p₂, i₂, -, hmap⟩ := h
  obtain ⟨L, hL, f, hf⟩ := exists_diffeomorph_sumList A
  obtain ⟨L', hL', g, hg⟩ := exists_diffeomorph_sumList B
  have hg' := hg.diffeomorph_symm
  have hr := isProjectivePlaneStablyDiffeomorphic_relabel (hf := hf) (hg := hg') hs
  have key : Z.map (Hom.mk ((W.relabelIn f hf).relabelOut g.symm hg')) =
      Z.map (Hom.mk ((W'.relabelIn f hf).relabelOut g.symm hg')) := by
    rw [hmap L L' hL hL' _ hW, hmap L L' hL hL' _ hW',
      h₁ ((W.relabelIn f hf).relabelOut g.symm hg') _ hW hW' hr,
      h₂ ((W.relabelIn f hf).relabelOut g.symm hg') _ hW hW' hr]
  have e : ∀ V : BordismB A B,
      (Hom.mk ((V.relabelIn f hf).relabelOut g.symm hg') : sumList L ⟶ sumList L') =
        (isoOfDiffeo f hf).hom ≫ (Hom.mk V : A ⟶ B) ≫ (isoOfDiffeo g.symm hg').hom := fun V => by
    refine (Hom.mk_comp_ofDiffeo (V.relabelIn f hf) g.symm hg').symm.trans ?_
    rw [← Hom.ofDiffeo_comp_mk V f hf]
    exact Category.assoc (isoOfDiffeo f hf).hom (Hom.mk V : A ⟶ B) (isoOfDiffeo g.symm hg').hom
  rw [e W, e W', Z.map_comp, Z.map_comp, Z.map_comp, Z.map_comp] at key
  exact (cancel_mono _).1 ((cancel_epi _).1 key)

/-- **Real example.**  The theory which colours the components with the colours `κ` is
`CP²`-stable: a connected bordism has one colouring for each colour. -/
theorem isProjectivePlaneStable_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ] :
    (colouringTQFT k κ 3).IsProjectivePlaneStable := by
  intro A B W W' _ _ _
  show ModuleCat.ofHom (Colouring.colourMap k κ W) = ModuleCat.ofHom (Colouring.colourMap k κ W')
  rw [Colouring.colourMap_eq_spanMap_const, Colouring.colourMap_eq_spanMap_const]

/-- **A stable theory which is not invertible.**  The theory of two colours is `CP²`-stable, a
direct sum of two theories, and its space on every connected manifold has dimension two. -/
theorem exists_isDirectSum_isProjectivePlaneStable (k : Type u) [Field k] :
    ∃ Z Z₁ Z₂ : TQFT 3 (ModuleCat.{u} k), Z.IsDirectSum Z₁ Z₂ ∧ Z.IsProjectivePlaneStable ∧
      ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
        Module.finrank k (Z.obj M) = 2 := by
  refine ⟨colouringTQFT k (Unit ⊕ Unit) 3, _, _, isDirectSum_colouringTQFT_sum k Unit Unit 3,
    isProjectivePlaneStable_colouringTQFT k _, fun M _ => ?_⟩
  let e : LocallyConstant M.carrier (Unit ⊕ Unit) ≃ Unit ⊕ Unit :=
    { toFun := fun c => c (Classical.arbitrary _)
      invFun := fun a => LocallyConstant.const _ a
      left_inv := fun c => (c.eq_const _).symm
      right_inv := fun _ => rfl }
  exact (LinearEquiv.finrank_eq (LinearEquiv.funCongrLeft k k e.symm)).trans
    (Module.finrank_fintype_fun_eq_card k)

end DirectSum

/-- **What fails stability.**  A theory in which the Gluck twist of `S² × S¹` acts non-trivially
is not `CP²`-stable: its mapping cylinder is connected and related to the cylinder. -/
theorem not_isProjectivePlaneStable_of_inducedMap_ne_id {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k))
    (g : SphereCircle.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier)
    (hg : SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation g)
    (htw : ∀ y, SphereCircle.prod (g y) = gluckTwist (SphereCircle.prod y))
    (hne : Z.inducedMap g hg ≠ LinearMap.id) : ¬ Z.IsProjectivePlaneStable := by
  intro h
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace SphereCircle.manifold.carrier :=
    SphereCircle.prod.symm.toHomeomorph.surjective.connectedSpace
      SphereCircle.prod.symm.continuous
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hc : ConnectedSpace (cylinder SphereCircle.manifold).carrier :=
    (cylinderDiffeomorph SphereCircle.manifold).symm.toHomeomorph.surjective.connectedSpace
      (cylinderDiffeomorph SphereCircle.manifold).symm.continuous
  have hmap : Z.map (Hom.ofDiffeo g hg) = 𝟙 (Z.obj SphereCircle.manifold) :=
    (h (ofDiffeo g hg) (cylinder SphereCircle.manifold) hc hc
      (isProjectivePlaneStablyDiffeomorphic_symm
        (isProjectivePlaneStablyDiffeomorphic_twistedCylinder g hg htw))).trans
      (Z.map_id SphereCircle.manifold)
  exact hne ((congrArg ModuleCat.Hom.hom hmap).trans ModuleCat.hom_id)

/-- **A theory which is not stable.**  The finite homotopy theory of some space is not
`CP²`-stable. -/
theorem exists_not_isProjectivePlaneStable :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ¬ Z.IsProjectivePlaneStable := by
  obtain ⟨Z, hZ⟩ := exists_tqft_inducedMap_ne_id
  obtain ⟨τ, hτ, h⟩ := exists_gluckTwistDiffeo
  exact ⟨Z, not_isProjectivePlaneStable_of_inducedMap_ne_id Z τ hτ h (hZ _ _ τ hτ h)⟩

end ProjectivePlaneStableSanity

end BordismB
