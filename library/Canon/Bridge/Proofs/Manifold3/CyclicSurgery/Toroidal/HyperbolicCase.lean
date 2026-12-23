/-
The bound when the piece at the boundary torus is hyperbolic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Core
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingAtoroidal
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.HyperbolicPiece
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.NearStep
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertSimplyConnected
import Canon.Bridge.Proofs.TuraevViro.FilledModel

/-!
# The hyperbolic case

If the piece at the boundary torus has a hyperbolic interior, two slopes at distance at least two
with cyclic fillings keep these while the far sides are replaced by solid tori one after the
other, along slopes outside the exceptional ones.  The manifold which is left is atoroidal.

## Main results

* `Manifold3.CyclicSurgery.noSimplyConnectedPair_of_boundsCyclicSlopes`
* `Manifold3.CyclicSurgery.boundsCyclicSlopes_of_hyperbolicPiece`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- A toral piece bounded by one torus with the distance bound for cyclic fillings has no two
simply connected fillings along slopes at distance at least two. -/
theorem noSimplyConnectedPair_of_boundsCyclicSlopes {X : Type} [TopologicalSpace X]
    (hX : IsToralPiece X) {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) (h : BoundsCyclicSlopes X τ) :
    NoSimplyConnectedPair X τ := by
  intro r₁ r₂ h₁ h₂ W₁ W₂ _ _ _ _ hW₁ hW₂
  by_contra hlt
  rcases h r₁ r₂ h₁ h₂ W₁ W₂ hW₁ hW₂ (Classical.arbitrary W₁) (Classical.arbitrary W₂)
    inferInstance inferInstance with hle | ⟨⟨S⟩⟩
  · exact hlt hle
  · exact false_of_seifert_simplyConnected hX S τ hτ hbd h₁ h₂ (by omega) hW₁ hW₂

/-- The boundary torus of a toral piece bounded by one torus is injective. -/
theorem injective_map_of_isToralPiece {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) (x : Circle × Circle) :
    Injective (FundamentalGroup.map τ x) := by
  let e : Circle × Circle ≃ₜ ↥(Canon.manifoldBoundary 3 X) :=
    hτ.toHomeomorph.trans (Homeomorph.setCongr hbd.symm)
  let e' : C(Circle × Circle, Canon.manifoldBoundary 3 X) := e
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  intro a b hab
  refine (FundamentalGroup.map_homeomorph_bijective e x).1 (hX.isPi1Injective (e x) ?_)
  exact (FundamentalGroup.map_comp_apply ι e' x a).symm.trans
    (hab.trans (FundamentalGroup.map_comp_apply ι e' x b))

/-- The absence of simply connected pairs passes along homeomorphisms. -/
theorem NoSimplyConnectedPair.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : C(Circle × Circle, X)} {σ : C(Circle × Circle, Y)} (φ : X ≃ₜ Y) (hφ : ∀ x, φ (τ x) = σ x)
    (h : NoSimplyConnectedPair X τ) : NoSimplyConnectedPair Y σ := by
  intro r₁ r₂ h₁ h₂ W₁ W₂ _ _ _ _ hW₁ hW₂
  have key : ∀ (r : ℤ × ℤ) (W : Type) [TopologicalSpace W],
      IsDehnFilling Y (fun _ : Unit => range σ) (fun _ u => σ (u ^ r.1, u ^ r.2)) W →
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r.1, u ^ r.2)) W := by
    intro r W _ hW
    have h' := IsDehnFilling.of_homeomorph φ.symm hW
    have hs : ∀ x, φ.symm (σ x) = τ x := fun x => φ.symm_apply_eq.2 (hφ x).symm
    simp only [← range_comp] at h'
    rw [show φ.symm ∘ σ = τ from funext hs] at h'
    simp only [hs] at h'
    exact h'
  exact h r₁ r₂ h₁ h₂ W₁ W₂ (key r₁ W₁ hW₁) (key r₂ W₂ hW₂)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [CompactSpace P]
  [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P]
  {k : ℕ} {T : BoundaryTori P (k + 1)}

/-- The state after the far sides in `J` have been replaced along the slopes `d`. -/
private def IsReplaced (T : BoundaryTori P (k + 1)) (E : Fin k → Finset (ℤ × ℤ)) (r₁ r₂ : ℤ × ℤ)
    (J : Finset (Fin k)) (d : Fin k → ℤ × ℤ) : Prop :=
  ∃ (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M') (_ : SecondCountableTopology M')
    (_ : CompactSpace M') (_ : ConnectedSpace M')
    (_ : ChartedSpace (EuclideanHalfSpace 3) M') (_ : IsManifold (𝓡∂ 3) ∞ M')
    (TM' : BoundaryTori M' 1) (S' : TorusSplit TM' T),
    Manifold.IsOrientableB (𝓡∂ 3) M' ∧
    (∀ l, l ∉ J → (∀ x, Injective (FundamentalGroup.map (S'.farTorus l) x)) ∧
      NoSimplyConnectedPair (S'.far l) (S'.farTorus l)) ∧
    (∀ l ∈ J, IsCoprime (d l).1 (d l).2 ∧ d l ∉ E l ∧
      ∃ g : closedBall (0 : ℂ) 1 × Circle ≃ₜ S'.far l,
        g '' {x | ‖(x.1 : ℂ)‖ = 1} = range (S'.farTorus l) ∧
        ∀ u, g (solidTorusMeridian u) = S'.farTorus l (u ^ (d l).1, u ^ (d l).2)) ∧
    ∀ r, r = r₁ ∨ r = r₂ → ∃ (W : Type) (_ : TopologicalSpace W) (w : W),
      IsDehnFilling M' (fun _ : Unit => range (TM'.torus 0))
        (fun _ => TM'.curve 0 r.1 r.2) W ∧ IsCyclic (FundamentalGroup W w)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace P] [ConnectedSpace P] [IsManifold (𝓡∂ 3) ∞ P] in
/-- A split whose far sides are all solid tori is a filling of the piece. -/
private theorem isDehnFilling_of_solidTori {TM : BoundaryTori M 1} (S : TorusSplit TM T)
    (d : Fin k → ℤ × ℤ)
    (h : ∀ l, ∃ g : closedBall (0 : ℂ) 1 × Circle ≃ₜ S.far l,
      g '' {x | ‖(x.1 : ℂ)‖ = 1} = range (S.farTorus l) ∧
      ∀ u, g (solidTorusMeridian u) = S.farTorus l (u ^ (d l).1, u ^ (d l).2)) :
    IsDehnFilling P (fun l : Fin k => range (T.torus l.succ))
      (fun l => T.curve l.succ (d l).1 (d l).2) M := by
  choose g hbdg hmer using h
  let g' : Fin k → closedBall (0 : ℂ) 1 × Circle → M := fun l x => (g l x : M)
  have hr : ∀ l, range (g' l) = S.far l := fun l => by
    show range (Subtype.val ∘ g l) = _
    rw [(g l).surjective.range_comp, Subtype.range_coe]
  have htor : ∀ l, Subtype.val '' range (S.farTorus l) = S.incl '' range (T.torus l.succ) :=
    fun l => by
      rw [← range_comp, ← range_comp]
      exact congrArg range (funext fun x => S.collar_zero l x)
  refine IsDehnFillingGluing.isDehnFilling (g := g')
    ⟨S.isClosedEmbedding_incl, fun l => (S.isClosed_far l).isClosedEmbedding_subtypeVal.comp
      (g l).isClosedEmbedding, fun l m hlm => by rw [hr, hr]; exact S.pairwise_disjoint_far hlm,
      by simp only [hr]; exact S.range_union_far, fun l => by rw [hr]; exact S.range_inter_far l,
      fun l => by
        show (Subtype.val ∘ g l) '' _ = _
        rw [image_comp, hbdg, htor],
      fun l u => (congrArg Subtype.val (hmer l u)).trans (S.collar_zero l _)⟩
    TopManifold.IsTopologicalManifold.of_chartedSpace fun l =>
      ⟨T.torus l.succ (1, 1), T.iUnion_range_eq_boundary ▸ mem_iUnion.2 ⟨_, mem_range_self _⟩, ?_⟩
  exact (T.connectedComponentIn_eq (mem_range_self _)).symm

/-- **The hyperbolic case.** The distance bound holds for a split at a geometrically atoroidal
piece without Seifert fibration, given hyperbolisation and the atoroidal bound. -/
theorem boundsCyclicSlopes_of_hyperbolicPiece
    (hyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ)
    (hbase : AtoroidalBound) (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {TM : BoundaryTori M 1}
    (S : TorusSplit TM T) (horP : Manifold.IsOrientableB (𝓡∂ 3) P)
    (hP : IsToralPiece P) (hat : IsGeomAtoroidal P) (hsf : IsEmpty (SeifertFibration P))
    (hfar : ∀ i, IsToralPiece (S.far i) ∧
      Canon.manifoldBoundary 3 (S.far i) = range (S.farTorus i) ∧
      BoundsCyclicSlopes (S.far i) (S.farTorus i)) :
    BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ := by
  classical
  intro r₁ r₂ h₁ h₂ W₁ W₂ _ _ hW₁ hW₂ x₁ x₂ hc₁ hc₂
  refine Or.inl (not_lt.1 fun hlt => ?_)
  obtain ⟨Sh, hvol⟩ := exists_completeStructure_interior_of_isToralPiece hyp horP hP hat hsf
  obtain ⟨E, hE⟩ := exists_finite_slopes_atoroidal horP T Sh hvol
  have hind : ∀ J : Finset (Fin k), ∃ d, IsReplaced T E r₁ r₂ J d := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => (1, 0), M, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, TM, S, hor, fun l _ => ?_,
        fun l hl => absurd hl (Finset.notMem_empty l), ?_⟩
      · have hemb : IsEmbedding (S.farTorus l) :=
          ((S.isOpenEmbedding_collar l).isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict
            (S.far l) fun x => (S.collar_mem_far_iff l (x, 0)).2 le_rfl
        exact ⟨injective_map_of_isToralPiece (hfar l).1 hemb (hfar l).2.1,
          noSimplyConnectedPair_of_boundsCyclicSlopes (hfar l).1 hemb (hfar l).2.1 (hfar l).2.2⟩
      · rintro r (rfl | rfl)
        · exact ⟨W₁, inferInstance, x₁, hW₁, hc₁⟩
        · exact ⟨W₂, inferInstance, x₂, hW₂, hc₂⟩
    | @insert i J hi ih =>
      obtain ⟨d, M', _, _, _, _, _, _, _, TM', S', hor', hout, hin, hcyc⟩ := ih
      obtain ⟨t, ht, htE, M'', _, _, _, _, _, _, _, TM'', S'', hor'', hφ, hg, hcyc'⟩ :=
        S'.exists_slope_replacement hor' i (hout i hi).1 (hout i hi).2 h₁ h₂ hlt hcyc (E i)
      refine ⟨update d i t, M'', inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, TM'', S'', hor'', fun l hl => ?_,
        fun l hl => ?_, hcyc'⟩
      · rw [Finset.mem_insert, not_or] at hl
        obtain ⟨φ, hφl⟩ := hφ l hl.1
        refine ⟨fun x => ?_, (hout l hl.2).2.of_homeomorph φ hφl⟩
        let φ' : C(S'.far l, S''.far l) := φ
        have he : φ'.comp (S'.farTorus l) = S''.farTorus l := ContinuousMap.ext hφl
        rw [← he]
        intro a b hab
        refine (hout l hl.2).1 x ((FundamentalGroup.map_homeomorph_bijective φ _).1 ?_)
        exact (FundamentalGroup.map_comp_apply φ' (S'.farTorus l) x a).symm.trans
          (hab.trans (FundamentalGroup.map_comp_apply φ' (S'.farTorus l) x b))
      · rcases Finset.mem_insert.1 hl with rfl | hlJ
        · rw [update_self]
          exact ⟨ht, htE, hg⟩
        have hne : l ≠ i := fun h => hi (h ▸ hlJ)
        obtain ⟨hd, hdE, g, hgb, hgm⟩ := hin l hlJ
        obtain ⟨φ, hφl⟩ := hφ l hne
        rw [update_of_ne hne]
        refine ⟨hd, hdE, g.trans φ, ?_, fun u => ?_⟩
        · rw [show ⇑(g.trans φ) = φ ∘ g from rfl, image_comp, hgb, ← range_comp,
            show ⇑φ ∘ S'.farTorus l = S''.farTorus l from funext hφl]
        · show φ (g (solidTorusMeridian u)) = _
          rw [hgm, hφl]
  obtain ⟨d, M', _, _, _, _, _, _, _, TM', S', hor', -, hin, hcyc⟩ := hind Finset.univ
  have hfill := isDehnFilling_of_solidTori S' d fun l => (hin l (Finset.mem_univ l)).2.2
  obtain ⟨hirr', hsf', hat'⟩ := hE d
    (fun l => ⟨(hin l (Finset.mem_univ l)).1, (hin l (Finset.mem_univ l)).2.1⟩) M' hor' TM' hfill
  obtain ⟨V₁, _, v₁, hV₁, hv₁⟩ := hcyc r₁ (Or.inl rfl)
  obtain ⟨V₂, _, v₂, hV₂, hv₂⟩ := hcyc r₂ (Or.inr rfl)
  rcases hbase M' hor' hirr' hsf' hat' TM' r₁ r₂ h₁ h₂ V₁ V₂ hV₁ hV₂ v₁ v₂ hv₁ hv₂ with hle | ⟨⟨F⟩⟩
  · omega
  · exact hsf'.false F

end Manifold3.CyclicSurgery
