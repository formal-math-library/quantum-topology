import Canon.Export.TQFT.ClosedInvariant
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingRegroup
import Canon.Lemmas.Bordism.UnionGluing
import Canon.Lemmas.FurtherNotions.PointAction.GluingSets
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Canon.WRT.TQFT.Sanity

/-!
# Tests of closed invariants and their universal construction

* Closed manifolds with links are the closed extended bordisms with their links, weights and
  links told apart: every closed oriented 3-manifold with a framed link gives one, for instance a
  3-sphere with an unknot; a manifold with boundary gives none, and a point is not a link.
* An admissible invariant is `κ ^ n` on the empty manifold of weight `n`; the zero invariant is
  not admissible, nor is the constant one where `κ ≠ 1`.
* For an invariant of diffeomorphism the pairing by gluing has one value, the kernel is its right
  kernel, diffeomorphic fillings have one vector, bordisms with framed links act on the universal
  constructions by gluing, and disjoint union is a bilinear map of them.
* The vectors of fillings span; the zero invariant gives the zero space; the constant invariant
  one identifies the empty fillings of all weights with one non-zero vector.
* For an admissible invariant the universal construction is a quotient of the space `V_p`, and
  is that space where the values of `θ_p` are unique.
-/

noncomputable section

namespace Export.ClosedInvariantSanity

open scoped Manifold ContDiff
open BordismB Set Skein WRT

variable {p : ℕ} {A : ℂˣ} {θ : LinkedClosedManifold → ℂ} {hp : 3 ≤ p}
  {hA : IsPrimitiveRoot (A : ℂ) (2 * p)}

/-- The empty extended 3-manifold of weight `n`. -/
def nothing (n : ℤ) : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
  ⟨emptyBordism _ _, n⟩

/-- The empty extended 3-manifold has no point. -/
instance (n : ℤ) : IsEmpty (nothing n).toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
    (ClosedOrientedManifold.empty 2)).carrier)

/-- Every closed manifold with a link is a closed extended bordism with its link. -/
theorem exists_eq_of (W : LinkedClosedManifold) : ∃ (E E' : ExtendedSurface)
    (_ : IsEmpty E.surface.carrier) (_ : IsEmpty E'.surface.carrier) (X : ExtendedBordismB E E')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier), W = LinkedClosedManifold.of X L :=
  ⟨W.1.1, W.2.1.1, W.1.2, W.2.1.2, W.2.2.1, W.2.2.2, rfl⟩

/-- Different framed links in one manifold give different closed manifolds with links. -/
theorem of_injective {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E') :
    Function.Injective (LinkedClosedManifold.of X) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).2

/-- The empty manifolds of different weights are different closed manifolds with links. -/
theorem of_nothing_ne {n m : ℤ} (h : n ≠ m) :
    LinkedClosedManifold.of (nothing n) ∅ ≠ LinkedClosedManifold.of (nothing m) ∅ := fun e =>
  h (by simpa [LinkedClosedManifold.of, nothing] using
    congrArg (fun W : LinkedClosedManifold => W.2.2.1.weight) e)

/-- A 3-sphere of weight one with an unknot in it is an example. -/
theorem exists_sphere_link : ∃ W : LinkedClosedManifold,
    Nonempty W.2.2.1.toBordismB.carrier ∧ W.2.2.1.weight = 1 ∧
      (W.2.2.2 : Set W.2.2.1.toBordismB.carrier).Nonempty := by
  obtain ⟨L, hL, -⟩ := TQFTSanity.exists_isExtendedValue_extendedSphere_unknot 1 0
  exact ⟨LinkedClosedManifold.of (extendedSphere 1) L, ⟨hL.choose⟩, rfl, hL⟩

/-- **Every element is a closed manifold**: it is compact and has no boundary. -/
theorem compactSpace_and_boundary_eq_empty (W : LinkedClosedManifold) :
    CompactSpace W.2.2.1.toBordismB.carrier ∧
      (𝓡∂ (2 + 1)).boundary W.2.2.1.toBordismB.carrier = ∅ := by
  refine ⟨inferInstance, W.2.2.1.toBordismB.boundary_eq.trans ?_⟩
  have := W.1.2
  have := W.2.1.2
  exact eq_empty_of_forall_notMem fun x hx => hx.elim (fun ⟨p, _⟩ => isEmptyElim p.2)
    fun ⟨p, _⟩ => isEmptyElim p.2

/-- A 3-manifold with boundary is the manifold of no element. -/
theorem isEmpty_diffeomorph_of_nonempty (W : LinkedClosedManifold) {S S' : ExtendedSurface}
    (Y : ExtendedBordismB S S') [Nonempty S.surface.carrier] :
    IsEmpty (Y.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.2.2.1.toBordismB.carrier) := by
  refine ⟨fun ψ => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty S.surface.carrier›
  have hx : Y.toBordismB.inCollar (Manifold.halfLineMk 0, x) ∈
      (𝓡∂ (2 + 1)).boundary Y.toBordismB.carrier :=
    Y.toBordismB.boundary_eq ▸ Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  have h := mem_image_of_mem ψ hx
  rw [ψ.isLocalDiffeomorph.image_boundary (by simp) ψ.surjective,
    (compactSpace_and_boundary_eq_empty W).2] at h
  exact h

/-- **The elements are the closed oriented 3-manifolds**, with a weight and a framed link, up to
diffeomorphism. -/
theorem exists_isDiffeomorphic_ofClosed (W : LinkedClosedManifold) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace (2 + 1)) X) (_ : IsManifold (𝓡∂ (2 + 1)) ∞ X)
      (_ : BoundarylessManifold (𝓡∂ (2 + 1)) X) (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) (n : ℤ)
      (L : FramedLink (𝓡∂ (2 + 1)) X), W.IsDiffeomorphic
        (LinkedClosedManifold.of (E := ExtendedSurface.empty) (E' := ExtendedSurface.empty)
          ⟨ofClosed X o, n⟩ L) :=
  ⟨W.2.2.1.toBordismB.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (compactSpace_and_boundary_eq_empty W).2,
    W.2.2.1.toBordismB.orientation, W.2.2.1.weight, W.2.2.2, rfl, Diffeomorph.refl _ _ _,
    Manifold.Orientation.Preserves.id _, (image_id _).symm⟩

/-- A point is the link of no element: links are made of annuli. -/
theorem coe_link_ne_singleton (W : LinkedClosedManifold) (x : W.2.2.1.toBordismB.carrier) :
    (W.2.2.2 : Set W.2.2.1.toBordismB.carrier) ≠ {x} := by
  intro h
  obtain ⟨n, b, hb, hL⟩ := W.2.2.2.exists_bands
  have hL' : bandSet b = {x} := hL.symm.trans h
  obtain ⟨i, s, t, ht, -⟩ : x ∈ bandSet b := hL' ▸ mem_singleton x
  have hx (r : ℝ) : b i (r, t) = x := (hL' ▸ ⟨i, r, t, ht, rfl⟩ : b i (r, t) ∈ ({x} : Set _))
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i _ _ _ _ ht ht ((hx 0).trans (hx (1 / 2)).symm)
  have h₂ : 2 * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
  omega

/-- Diffeomorphism of closed manifolds with links is an equivalence relation. -/
theorem equivalence_isDiffeomorphic : Equivalence LinkedClosedManifold.IsDiffeomorphic where
  refl W := ⟨rfl, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, (image_id _).symm⟩
  symm := by
    rintro W W' ⟨hw, ψ, hψ, hL⟩
    refine ⟨hw.symm, ψ.symm, hψ.diffeomorph_symm, ?_⟩
    rw [hL]
    exact (ψ.toEquiv.symm_image_image _).symm
  trans := by
    rintro W W' W'' ⟨hw, ψ, hψ, hL⟩ ⟨hw', ψ', hψ', hL'⟩
    refine ⟨hw.trans hw', ψ.trans ψ', hψ.diffeomorph_trans hψ', ?_⟩
    rw [hL', hL, image_image]
    rfl

/-- Closed manifolds of different weights are not diffeomorphic, nor is a 3-sphere with an unknot
to the 3-sphere without a link. -/
theorem exists_not_isDiffeomorphic (n : ℤ) :
    ¬ (LinkedClosedManifold.of (extendedSphere n) ∅).IsDiffeomorphic
      (LinkedClosedManifold.of (extendedSphere (n + 1)) ∅) ∧
    ∃ L, ¬ (LinkedClosedManifold.of (extendedSphere n) ∅).IsDiffeomorphic
      (LinkedClosedManifold.of (extendedSphere n) L) := by
  refine ⟨fun h => absurd h.1 (by simp [LinkedClosedManifold.of]), ?_⟩
  obtain ⟨L, hL, -⟩ := TQFTSanity.exists_isExtendedValue_extendedSphere_unknot n 0
  refine ⟨L, fun h => hL.ne_empty ?_⟩
  obtain ⟨-, ψ, -, h⟩ := h
  exact h.trans (image_eq_empty.2 rfl)

/-- An admissible invariant takes a value of `θ_p` on every closed manifold with a link. -/
theorem isExtendedValue (h : IsAdmissibleInvariant p hp A hA θ) (W : LinkedClosedManifold) :
    IsExtendedValue p A W.2.2.1 W.2.2.2 (θ W) :=
  have := W.1.2
  have := W.2.1.2
  h.2 _ _ W.2.2.1 W.2.2.2

/-- **An admissible invariant is `κ ^ n` on the empty manifold of weight `n`.** -/
theorem apply_nothing (h : IsAdmissibleInvariant p hp A hA θ) (n : ℤ) :
    θ (LinkedClosedManifold.of (nothing n) ∅) = kappa p A ^ n :=
  (TQFTSanity.isExtendedValue_iff_of_isEmpty (nothing n) ∅ _).1
    (h.2 _ _ (nothing n) ∅)

/-- The zero invariant is not admissible. -/
theorem not_isAdmissibleInvariant_zero : ¬ IsAdmissibleInvariant p hp A hA fun _ => 0 := fun h => by
  simpa using apply_nothing h 0

/-- The constant invariant one is not admissible where `κ ≠ 1`. -/
theorem not_isAdmissibleInvariant_one (hκ : kappa p A ≠ 1) :
    ¬ IsAdmissibleInvariant p hp A hA fun _ => 1 := fun h => by
  simpa using hκ ((apply_nothing h 1).trans (zpow_one _)).symm

/-- The function `θ` is an invariant: it takes the same value on diffeomorphic closed manifolds. -/
def IsInvariant (θ : LinkedClosedManifold → ℂ) : Prop :=
  ∀ W W' : LinkedClosedManifold, W.IsDiffeomorphic W' → θ W = θ W'

section Gluing

variable {R S T : ExtendedSurface} {W₁ : ExtendedBordismB R S} {W₂ : ExtendedBordismB S T}

/-- Two extended bordisms with framed links have a gluing with the union of the links. -/
theorem exists_isGluing_union (K₁ : FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier)
    (K₂ : FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier) :
    ∃ (X : ExtendedBordismB R T) (K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier),
      W₁.IsGluing W₂ X j₁ j₂ ∧ (K : Set X.toBordismB.carrier) =
        j₁ '' (K₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (K₂ : Set W₂.toBordismB.carrier) := by
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_extendedGluing W₁ W₂
  obtain ⟨K, hK⟩ := ((PointStateSpace.isTangle_empty_outCollar_iff W₁ _).2
    ⟨K₁, rfl⟩).exists_framedLink_union hX.1
      ((PointStateSpace.isTangle_empty_inCollar_iff W₂ _).2 ⟨K₂, rfl⟩)
  exact ⟨X, K, j₁, j₂, hX, hK⟩

/-- Two gluings of the same pieces without boundary, with the union of the same links, are
diffeomorphic. -/
theorem isDiffeomorphic_of_isGluing [IsEmpty R.surface.carrier] [IsEmpty T.surface.carrier]
    {X X' : ExtendedBordismB R T} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : W₁.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : W₂.toBordismB.carrier → X'.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁.IsGluing W₂ X' i₁ i₂) {C₁ : Set W₁.toBordismB.carrier} {C₂ : Set W₂.toBordismB.carrier}
    {K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {K' : FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier}
    (hK : (K : Set X.toBordismB.carrier) = j₁ '' C₁ ∪ j₂ '' C₂)
    (hK' : (K' : Set X'.toBordismB.carrier) = i₁ '' C₁ ∪ i₂ '' C₂) :
    (LinkedClosedManifold.of X K).IsDiffeomorphic (LinkedClosedManifold.of X' K') := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  refine ⟨by rw [LinkedClosedManifold.of, LinkedClosedManifold.of, hw, hw', hβ.eq (k := 1) hβ'],
    (hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂), hg.preserves_comparison hg' hψ₁ hψ₂, ?_⟩
  show (K' : Set X'.toBordismB.carrier) = ψ '' (K : Set X.toBordismB.carrier)
  rw [hK, hK', image_union, image_image, image_image]
  simp only [hψ₁, hψ₂]

end Gluing

variable {S S' : ExtendedSurface}

/-- **The pairing of an invariant has one value**: the glued manifold is unique up to
diffeomorphism. -/
theorem existsUnique_isInvariantGluedValue
    (hθ : IsInvariant θ) (M : Filling S)
    {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (N : ExtendedBordismB S E'.1)
    (K : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) :
    ∃! z, IsInvariantGluedValue θ M N K z := by
  have := M.1.2
  have := E'.2
  obtain ⟨X, LX, j₁, j₂, hX, hL⟩ := exists_isGluing_union M.2.2 K
  refine ⟨_, ⟨X, LX, j₁, j₂, hX, hL, rfl⟩, ?_⟩
  rintro _ ⟨X', LX', i₁, i₂, hX', hL', rfl⟩
  exact hθ _ _ (isDiffeomorphic_of_isGluing hX' hX hL' hL)


/-- **Gluing in two orders.**  The values of `θ` on the gluings of `M ∪ W` with `N` are those on the
gluings of `M` with `W ∪ N`. -/
theorem isInvariantGluedValue_iff_of_isGluing
    (hθ : IsInvariant θ) {M : Filling S}
    {W : ExtendedBordismB S S'} {C : Set W.toBordismB.carrier} {X : ExtendedBordismB M.1.1 S'}
    {LX : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {j₁ : M.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (hX : M.2.1.IsGluing W X j₁ j₂)
    (hLX : (LX : Set X.toBordismB.carrier) = j₁ '' (M.2.2 : Set M.2.1.toBordismB.carrier) ∪ j₂ '' C)
    {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}} {N : ExtendedBordismB S' E'.1}
    {K : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {N' : ExtendedBordismB S E'.1}
    {K' : FramedLink (𝓡∂ (2 + 1)) N'.toBordismB.carrier}
    {l₁ : W.toBordismB.carrier → N'.toBordismB.carrier}
    {l₂ : N.toBordismB.carrier → N'.toBordismB.carrier} (hN : W.IsGluing N N' l₁ l₂)
    (hK' : (K' : Set N'.toBordismB.carrier) = l₁ '' C ∪ l₂ '' (K : Set N.toBordismB.carrier))
    {v : ℂ} : IsInvariantGluedValue θ (⟨M.1, X, LX⟩ : Filling S') N K v ↔
      IsInvariantGluedValue θ M N' K' v := by
  have key : ∀ v, IsInvariantGluedValue θ (⟨M.1, X, LX⟩ : Filling S') N K v →
      IsInvariantGluedValue θ M N' K' v := by
    rintro v ⟨Y, LY, k₁, k₂, hY, hLY, rfl⟩
    refine ⟨Y, LY, _, _, hX.assoc hN hY, hLY.trans ?_, rfl⟩
    rw [hLX, hK', union_comm (l₁ '' C)]
    exact FurtherNotions.PointAction.image_gluing_assoc hX.1 hN.1 hY.1 _ _ _
  refine ⟨key v, fun h => ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_isInvariantGluedValue hθ (⟨M.1, X, LX⟩ : Filling S') N K
  rwa [(existsUnique_isInvariantGluedValue hθ M N' K').unique h (key z hz)]

/-- The kernel of an invariant is the right kernel of the pairing. -/
theorem mem_invariantKernel_iff
    (hθ : IsInvariant θ)
    {x : Filling S →₀ ℂ} : x ∈ invariantKernel θ S ↔
      ∀ (E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}) (N : ExtendedBordismB S E'.1)
        (K : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : Filling S → ℂ),
        (∀ M, IsInvariantGluedValue θ M N K (z M)) → Finsupp.linearCombination ℂ z x = 0 := by
  simp only [invariantKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h E' N K z hz => h E' N K ⟨z, fun M => Or.inl (hz M)⟩, fun h E' N K z => ?_⟩
  exact h E' N K z.1 fun M => (z.2 M).resolve_right fun hn =>
    hn.1 (existsUnique_isInvariantGluedValue hθ M N K).exists

/-- **Functoriality.**  An extended bordism with a framed link acts on the universal constructions
of an invariant: the vector of a 3-manifold goes to the vector of its gluing with the bordism. -/
theorem exists_linkMap
    (hθ : IsInvariant θ)
    (W : ExtendedBordismB S S') (LW : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ T : invariantSpace θ S →ₗ[ℂ] invariantSpace θ S',
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
        (LM : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
        (LX : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
        (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing W X j₁ j₂ →
        (LX : Set X.toBordismB.carrier) =
          j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
        T (invariantVector θ M LM) = invariantVector θ X LX := by
  choose X LX j₁ j₂ hX hLX using fun M : Filling S => exists_isGluing_union M.2.2 LW
  let g : Filling S → Filling S' := fun M => ⟨M.1, X M, LX M⟩
  have hle : invariantKernel θ S ≤
      (invariantKernel θ S').comap (Finsupp.lmapDomain ℂ ℂ g) := fun x hx => by
    refine (mem_invariantKernel_iff hθ).2 fun E' N K z hz => ?_
    obtain ⟨N', K', l₁, l₂, hN, hK'⟩ := exists_isGluing_union LW K
    refine Eq.trans ?_ ((mem_invariantKernel_iff hθ).1 hx E' N' K' (z ∘ g) fun M =>
      (isInvariantGluedValue_iff_of_isGluing hθ (hX M) (hLX M) hN hK').1 (hz (g M)))
    exact Finsupp.linearCombination_mapDomain ℂ g x
  refine ⟨(invariantKernel θ S).mapQ _ _ hle, fun E _ M LM Y LY i₁ i₂ hY hLY => ?_⟩
  let F : Filling S := ⟨⟨E, inferInstance⟩, M, LM⟩
  refine Eq.trans (b := invariantVector θ (X F) (LX F)) ?_ ?_
  · exact congrArg (invariantKernel θ S').mkQ (Finsupp.mapDomain_single (f := g) (a := F))
  · refine (Submodule.Quotient.eq _).2 ((mem_invariantKernel_iff hθ).2 fun E' N K z hz => ?_)
    obtain ⟨N', K', l₁, l₂, hN, hK'⟩ := exists_isGluing_union LW K
    have h₁ := (isInvariantGluedValue_iff_of_isGluing hθ (hX F) (hLX F) hN hK').1 (hz (g F))
    have h₂ := (isInvariantGluedValue_iff_of_isGluing hθ (M := F) hY hLY hN hK').1 (hz ⟨F.1, Y, LY⟩)
    have h := (existsUnique_isInvariantGluedValue hθ F N' K').unique h₁ h₂
    refine (map_sub (Finsupp.linearCombination ℂ z) _ _).trans (sub_eq_zero.2 ?_)
    exact ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).trans
      (h.trans ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).symm)

/-- Pieces with a gluing without points have a glued value. -/
theorem exists_isInvariantGluedValue_of_link {S : ExtendedSurface} (M : Filling S)
    {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (N : ExtendedBordismB S E'.1)
    (X : ExtendedBordismB M.1.1 E'.1) (j₁ : M.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : N.toBordismB.carrier → X.toBordismB.carrier) (hX : M.2.1.IsGluing N X j₁ j₂)
    [IsEmpty X.toBordismB.carrier] :
    IsInvariantGluedValue θ M N ∅ (θ ⟨M.1, E', X, ∅⟩) :=
  ⟨X, ∅, j₁, j₂, hX, Set.ext fun x => isEmptyElim x, rfl⟩

/-- The vectors of the fillings span the universal construction. -/
theorem span_invariantVector_eq_top (θ : LinkedClosedManifold → ℂ) (S : ExtendedSurface) :
    Submodule.span ℂ {x : invariantSpace θ S | ∃ (E : ExtendedSurface)
      (_ : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier), invariantVector θ M L = x} =
        ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (invariantKernel θ S) x
  induction a using Finsupp.induction_linear with
  | zero => exact (map_zero (invariantKernel θ S).mkQ).symm ▸ Submodule.zero_mem _
  | add a b ha hb => exact (map_add (invariantKernel θ S).mkQ a b).symm ▸ Submodule.add_mem _ ha hb
  | single M c =>
    have h : Finsupp.single M c = c • Finsupp.single M (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨M.1.1, M.1.2, M.2.1, M.2.2, rfl⟩)

/-- **Diffeomorphic 3-manifolds have one vector**, if the diffeomorphism respects the collar of the
boundary, the weights and the links. -/
theorem invariantVector_eq_of_diffeomorph (hθ : IsInvariant θ) {E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {M : ExtendedBordismB E S}
    {M' : ExtendedBordismB E' S} {L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier}
    (φ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hφ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (M.toBordismB.outCollar q) = M'.toBordismB.outCollar q) (hw : M'.weight = M.weight)
    (hL : (L' : Set M'.toBordismB.carrier) = φ '' (L : Set M.toBordismB.carrier)) :
    invariantVector θ M L = invariantVector θ M' L' := by
  refine (Submodule.Quotient.eq _).2 ((mem_invariantKernel_iff hθ).2 fun E'' N K z hz => ?_)
  have := E''.2
  obtain ⟨X, LX, j₁, j₂, hX, hLX, hzM⟩ := hz ⟨⟨E, inferInstance⟩, M, L⟩
  obtain ⟨e, he, hX'⟩ := hX.exists_of_diffeomorph φ hφ hout hw
  have hj : (j₁ ∘ φ.symm) '' (L' : Set M'.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) := by
    rw [hL, image_image]
    simp
  let X' : ExtendedBordismB E' E''.1 := ⟨X.toBordismB.relabelIn e he, X.weight⟩
  have hM' : IsInvariantGluedValue θ (⟨⟨E', inferInstance⟩, M', L'⟩ : Filling S) N K
      (θ ⟨⟨E', inferInstance⟩, E'', X', LX⟩) :=
    ⟨X', LX, _, _, hX',
      hLX.trans (congrArg (· ∪ j₂ '' (K : Set N.toBordismB.carrier)) hj.symm), rfl⟩
  have h : z ⟨⟨E, inferInstance⟩, M, L⟩ = z ⟨⟨E', inferInstance⟩, M', L'⟩ := by
    rw [← hzM, (existsUnique_isInvariantGluedValue hθ _ N K).unique (hz _) hM']
    exact hθ _ _ ⟨rfl, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
      (image_id _).symm⟩
  refine (map_sub (Finsupp.linearCombination ℂ z) _ _).trans (sub_eq_zero.2 ?_)
  exact ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).trans
    (h.trans ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).symm)

/-- Adding a 3-manifold with a framed link on the right is a linear map. -/
theorem exists_sumRight (hθ : IsInvariant θ) (S : ExtendedSurface) {E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (M' : ExtendedBordismB E' S')
    (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier) :
    ∃ T : invariantSpace θ S →ₗ[ℂ] invariantSpace θ (S.sum S'),
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
        (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
        (K : FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
        (K : Set (M.sum M').toBordismB.carrier) = Sum.inl '' (L : Set M.toBordismB.carrier) ∪
          Sum.inr '' (L' : Set M'.toBordismB.carrier) →
        T (invariantVector θ M L) = invariantVector θ (M.sum M') K := by
  obtain ⟨W, LW, hW⟩ := ExtendedBordismB.exists_isGluing_sum_right (S := S) M' L'
  obtain ⟨T, hT⟩ := exists_linkMap hθ W LW
  refine ⟨T, fun E _ M L K hK => ?_⟩
  obtain ⟨j₁, j₂, hj, hL⟩ := hW E M L
  let X : ExtendedBordismB E (S.sum S') := ⟨(M.sum M').toBordismB.relabelIn
    (toSumEmpty E.surface E'.surface) (preserves_toSumEmpty _ _), (M.sum M').weight⟩
  refine (hT E M L X K j₁ j₂ hj (hK.trans hL.symm)).trans ?_
  exact invariantVector_eq_of_diffeomorph hθ (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ rfl (image_id _).symm

/-- Adding a 3-manifold with a framed link on the left is a linear map. -/
theorem exists_sumLeft (hθ : IsInvariant θ) (S' : ExtendedSurface) {E : ExtendedSurface}
    [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    ∃ T : invariantSpace θ S' →ₗ[ℂ] invariantSpace θ (S.sum S'),
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (M' : ExtendedBordismB E' S')
        (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
        (K : FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
        (K : Set (M.sum M').toBordismB.carrier) = Sum.inl '' (L : Set M.toBordismB.carrier) ∪
          Sum.inr '' (L' : Set M'.toBordismB.carrier) →
        T (invariantVector θ M' L') = invariantVector θ (M.sum M') K := by
  obtain ⟨W, LW, hW⟩ := ExtendedBordismB.exists_isGluing_sum_left (S' := S') M L
  obtain ⟨T, hT⟩ := exists_linkMap hθ W LW
  refine ⟨T, fun E' _ M' L' K hK => ?_⟩
  obtain ⟨j₁, j₂, hj, hL⟩ := hW E' M' L'
  let X : ExtendedBordismB E' (S.sum S') := ⟨(M.sum M').toBordismB.relabelIn
    (toEmptySum E.surface E'.surface) (preserves_toEmptySum _ _), (M.sum M').weight⟩
  refine (hT E' M' L' X K j₁ j₂ hj (hK.trans hL.symm)).trans ?_
  exact invariantVector_eq_of_diffeomorph hθ (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ rfl (image_id _).symm

/-- The union of framed links in the parts of a disjoint union is a framed link. -/
theorem exists_framedLink_sum {E E' : ExtendedSurface} [IsEmpty E'.surface.carrier]
    (M : ExtendedBordismB E S) (M' : ExtendedBordismB E' S')
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier) :
    ∃ K : FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier,
      (K : Set (M.sum M').toBordismB.carrier) = Sum.inl '' (L : Set M.toBordismB.carrier) ∪
        Sum.inr '' (L' : Set M'.toBordismB.carrier) := by
  obtain ⟨W, LW, hW⟩ := ExtendedBordismB.exists_isGluing_sum_right (S := S) M' L'
  obtain ⟨j₁, j₂, hj, hL⟩ := hW E M L
  obtain ⟨K, hK⟩ := ((PointStateSpace.isTangle_empty_outCollar_iff M _).2
    ⟨L, rfl⟩).exists_framedLink_union hj.1
      ((PointStateSpace.isTangle_empty_inCollar_iff W _).2 ⟨LW, rfl⟩)
  exact ⟨K, hK.trans hL⟩

/-- **Disjoint union is a bilinear map** `V(S) × V(S') → V(S ⊔ S')` of the universal constructions
of an invariant. -/
theorem exists_unionMap (hθ : IsInvariant θ) (S S' : ExtendedSurface) :
    ∃ u : invariantSpace θ S →ₗ[ℂ] invariantSpace θ S' →ₗ[ℂ] invariantSpace θ (S.sum S'),
      ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (M : ExtendedBordismB E S) (M' : ExtendedBordismB E' S')
        (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
        (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
        (K : FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
        (K : Set (M.sum M').toBordismB.carrier) = Sum.inl '' (L : Set M.toBordismB.carrier) ∪
          Sum.inr '' (L' : Set M'.toBordismB.carrier) →
        u (invariantVector θ M L) (invariantVector θ M' L') =
          invariantVector θ (M.sum M') K := by
  have (F : Filling S') : IsEmpty F.1.1.surface.carrier := F.1.2
  choose T hT using fun F : Filling S' => exists_sumRight hθ S F.2.1 F.2.2
  have hB : invariantKernel θ S' ≤ LinearMap.ker (Finsupp.linearCombination ℂ T) := fun x hx => by
    refine LinearMap.mem_ker.2 (LinearMap.ext_on (span_invariantVector_eq_top θ S) ?_)
    rintro _ ⟨E, _, M, L, rfl⟩
    obtain ⟨T', hT'⟩ := exists_sumLeft hθ S' M L
    have h : (LinearMap.applyₗ (invariantVector θ M L)) ∘ₗ Finsupp.linearCombination ℂ T =
        T' ∘ₗ (invariantKernel θ S').mkQ := by
      refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
      obtain ⟨K, hK⟩ := exists_framedLink_sum M F.2.1 L F.2.2
      refine Eq.trans ?_ (hT' F.1.1 F.2.1 F.2.2 K hK).symm
      refine Eq.trans ?_ (hT F E M L K hK)
      exact LinearMap.congr_fun ((Finsupp.linearCombination_single ℂ 1 F).trans (one_smul _ _)) _
    exact (LinearMap.congr_fun h x).trans
      ((congrArg T' ((Submodule.Quotient.mk_eq_zero _).2 hx)).trans (map_zero T'))
  refine ⟨((invariantKernel θ S').liftQ _ hB).flip, fun E E' _ _ M M' L L' K hK => ?_⟩
  refine Eq.trans ?_ (hT ⟨⟨E', inferInstance⟩, M', L'⟩ E M L K hK)
  exact LinearMap.congr_fun ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)) _

/-- **The zero invariant gives the zero space.** -/
theorem invariantVector_zero_invariant {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    invariantVector (fun _ => 0) M L = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [invariantKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro E' N K z
  refine ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).trans ?_
  rcases z.2 ⟨⟨E, inferInstance⟩, M, L⟩ with ⟨X, LX, j₁, j₂, hX, hL, h⟩ | ⟨-, h⟩
  exacts [h.symm, h]

/-- The space of the zero invariant is the zero space. -/
theorem subsingleton_invariantSpace_zero (S : ExtendedSurface) :
    Subsingleton (invariantSpace (fun _ => (0 : ℂ)) S) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h : x ∈ (⊤ : Submodule ℂ (invariantSpace (fun _ => (0 : ℂ)) S)) := Submodule.mem_top
  rw [← span_invariantVector_eq_top] at h
  refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_) h)
  rintro _ ⟨E, hE, M, L, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (invariantVector_zero_invariant M L)

open Classical in
/-- **Pairing with a bordism without points is a functional** with the values of the invariant on
the vectors: at the empty surface, `[nothing n] ↦ θ (nothing n)` up to the gluing. -/
theorem exists_functional (θ : LinkedClosedManifold → ℂ) :
    ∃ φ : invariantSpace θ ExtendedSurface.empty →ₗ[ℂ] ℂ, ∀ n : ℤ,
      ∃ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
        IsEmpty X.toBordismB.carrier ∧ X.weight = n ∧
        ∃ L, φ (invariantVector θ (nothing n) ∅) = θ (LinkedClosedManifold.of X L) := by
  let z : Filling ExtendedSurface.empty → ℂ := fun M =>
    if h : ∃ v, IsInvariantGluedValue θ M (E' := ⟨_, inferInstance⟩) (nothing 0) ∅ v then h.choose
    else 0
  have hz : ∀ M, IsInvariantGluedValue θ M (E' := ⟨_, inferInstance⟩) (nothing 0) ∅ (z M) ∨
      ((¬ ∃ v, IsInvariantGluedValue θ M (E' := ⟨_, inferInstance⟩) (nothing 0) ∅ v) ∧
        z M = 0) := fun M => by
    by_cases h : ∃ v, IsInvariantGluedValue θ M (E' := ⟨_, inferInstance⟩) (nothing 0) ∅ v
    · exact Or.inl (by simp only [z, dif_pos h]; exact h.choose_spec)
    · exact Or.inr ⟨h, by simp only [z, dif_neg h]⟩
  have hle : invariantKernel θ ExtendedSurface.empty ≤
      LinearMap.ker (Finsupp.linearCombination ℂ z) :=
    iInf_le_of_le ⟨_, inferInstance⟩ (iInf_le_of_le (nothing 0) (iInf_le_of_le ∅
      (iInf_le_of_le ⟨z, hz⟩ le_rfl)))
  refine ⟨(invariantKernel θ ExtendedSurface.empty).liftQ _ hle, fun n => ?_⟩
  set F : Filling ExtendedSurface.empty := ⟨⟨_, inferInstance⟩, nothing n, ∅⟩
  have hv : IsInvariantGluedValue θ F (E' := ⟨_, inferInstance⟩) (nothing 0) ∅ (z F) := by
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing (nothing n) (nothing 0)
    have := TQFTSanity.isEmpty_of_isGluing hX
    exact (hz F).resolve_right fun h => h.1
      ⟨_, exists_isInvariantGluedValue_of_link F (E' := ⟨_, inferInstance⟩) (nothing 0) X j₁ j₂ hX⟩
  obtain ⟨X, LX, j₁, j₂, hX, -, hval⟩ := hv
  refine ⟨X, TQFTSanity.isEmpty_of_isGluing hX, ?_, LX, ?_⟩
  · have := TQFTSanity.isEmpty_of_isGluing hX
    exact hX.weight_eq_add_of_isEmpty.trans (add_zero n)
  · refine Eq.trans ?_ hval.symm
    exact (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _))

/-- **The constant invariant one** does not see the weight, and does not kill everything. -/
theorem constant_one (n : ℤ) :
    invariantVector (fun _ => (1 : ℂ)) (nothing n) ∅ =
        invariantVector (fun _ => (1 : ℂ)) (nothing 0) ∅ ∧
      invariantVector (fun _ => (1 : ℂ)) (nothing n) ∅ ≠ 0 := by
  constructor
  · refine (Submodule.Quotient.eq _).2 ?_
    simp only [invariantKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro E' N K z
    have hsh : ∀ m m' : ℤ, ∀ v, IsInvariantGluedValue (fun _ => (1 : ℂ))
        (⟨⟨_, inferInstance⟩, nothing m, ∅⟩ : Filling ExtendedSurface.empty) N K v →
        IsInvariantGluedValue (fun _ => (1 : ℂ))
          (⟨⟨_, inferInstance⟩, nothing m', ∅⟩ : Filling ExtendedSurface.empty) N K v := by
      rintro m m' v ⟨⟨B, w⟩, LX, j₁, j₂, ⟨hB, β, hβ, hw⟩, hL, rfl⟩
      refine ⟨⟨B, w - m + m'⟩, LX, j₁, j₂, ⟨hB, β, hβ, ?_⟩, hL, rfl⟩
      simp only [nothing] at hw ⊢
      rw [hw]
      ring
    have key : z.1 ⟨⟨_, inferInstance⟩, nothing n, ∅⟩ = z.1 ⟨⟨_, inferInstance⟩, nothing 0, ∅⟩ := by
      rcases z.2 ⟨⟨_, inferInstance⟩, nothing n, ∅⟩ with h | ⟨h, h'⟩ <;>
        rcases z.2 ⟨⟨_, inferInstance⟩, nothing 0, ∅⟩ with g | ⟨g, g'⟩
      · obtain ⟨X₁, L₁, a₁, b₁, hX₁, hL₁, e⟩ := h
        obtain ⟨X₂, L₂, a₂, b₂, hX₂, hL₂, e'⟩ := g
        exact e.symm.trans e'
      · exact absurd ⟨_, hsh n 0 _ h⟩ g
      · exact absurd ⟨_, hsh 0 n _ g⟩ h
      · exact h'.trans g'.symm
    refine (map_sub (Finsupp.linearCombination ℂ z.1) _ _).trans (sub_eq_zero.2 ?_)
    exact ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).trans
      (key.trans ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _)).symm)
  · intro h
    obtain ⟨φ, hφ⟩ := exists_functional fun _ => (1 : ℂ)
    obtain ⟨X, -, -, L, hv⟩ := hφ n
    rw [h, map_zero] at hv
    exact zero_ne_one hv

/-- The weight is seen by the invariant `weight`: fillings of weights `1` and `0` differ. -/
theorem invariantVector_weight_ne :
    invariantVector (fun W => (W.2.2.1.weight : ℂ)) (nothing 1) ∅ ≠
      invariantVector (fun W => (W.2.2.1.weight : ℂ)) (nothing 0) ∅ := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_functional fun W => (W.2.2.1.weight : ℂ)
  obtain ⟨X₁, -, hw₁, L₁, h₁⟩ := hφ 1
  obtain ⟨X₀, -, hw₀, L₀, h₀⟩ := hφ 0
  rw [h, h₀] at h₁
  simp [LinkedClosedManifold.of, hw₁, hw₀] at h₁

/-- For an admissible invariant its kernel contains that of `θ_p`. -/
theorem stateKernel_le (h : IsAdmissibleInvariant p hp A hA θ) (S : ExtendedSurface) :
    stateKernel p A S ≤ invariantKernel θ S := by
  refine le_iInf fun E' => le_iInf fun N => le_iInf fun K => le_iInf fun z => ?_
  have hz : ∀ M : Filling S, IsGluedValue p A M.2.1 M.2.2 N K (z.1 M) ∨
      ((¬ ∃ v, IsGluedValue p A M.2.1 M.2.2 N K v) ∧ z.1 M = 0) := fun M => by
    refine (z.2 M).imp ?_ ?_
    · rintro ⟨X, LX, j₁, j₂, hX, hL, hv⟩
      exact ⟨X, LX, j₁, j₂, hX, hL, by rw [← hv]; exact isExtendedValue h ⟨M.1, E', X, LX⟩⟩
    · rintro ⟨hn, h0⟩
      refine ⟨fun ⟨v, X, LX, j₁, j₂, hX, hL, _⟩ => hn ⟨_, X, LX, j₁, j₂, hX, hL, rfl⟩, h0⟩
  exact iInf_le_of_le E' (iInf_le_of_le N (iInf_le_of_le K (iInf_le_of_le ⟨z.1, hz⟩ le_rfl)))

/-- **Where `θ_p` is single valued, the universal construction of an admissible invariant is
`V_p`**: the kernels agree. -/
theorem invariantKernel_eq (h : IsAdmissibleInvariant p hp A hA θ)
    (huniq : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (z z' : ℂ), IsExtendedValue p A X L z → IsExtendedValue p A X L z' → z = z')
    (S : ExtendedSurface) : invariantKernel θ S = stateKernel p A S := by
  refine le_antisymm ?_ (stateKernel_le h S)
  refine le_iInf fun E' => le_iInf fun N => le_iInf fun K => le_iInf fun z => ?_
  have hz : ∀ M : Filling S, IsInvariantGluedValue θ M N K (z.1 M) ∨
      ((¬ ∃ v, IsInvariantGluedValue θ M N K v) ∧ z.1 M = 0) := fun M => by
    refine (z.2 M).imp ?_ ?_
    · rintro ⟨X, LX, j₁, j₂, hX, hL, hv⟩
      have := M.1.2
      have := E'.2
      exact ⟨X, LX, j₁, j₂, hX, hL, huniq _ _ X LX _ _ (isExtendedValue h ⟨M.1, E', X, LX⟩) hv⟩
    · rintro ⟨hn, h0⟩
      exact ⟨fun ⟨v, X, LX, j₁, j₂, hX, hL, _⟩ => hn ⟨_, X, LX, j₁, j₂, hX, hL,
        isExtendedValue h ⟨M.1, E', X, LX⟩⟩, h0⟩
  exact iInf_le_of_le E' (iInf_le_of_le N (iInf_le_of_le K (iInf_le_of_le ⟨z.1, hz⟩ le_rfl)))

end Export.ClosedInvariantSanity

end
