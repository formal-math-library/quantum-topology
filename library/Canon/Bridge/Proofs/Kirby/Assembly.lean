import Canon.Bridge.Proofs.Kirby.Transport
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Manifold.OrientedHomeomorphic

/-!
# From a calculus of moves to homeomorphy of results of surgery

Results of surgery over the half-space are compared with presented manifolds, and chains of moves
between framed links of the sphere with chains between framed links of period one in space.

## Main results

* `Kirby.exists_isSurgery_halfSpace`: surgery on any framed link gives a manifold.
* `Kirby.IsSurgery.homeomorphPreserves_iff_areOrientedHomeomorphic`: results of surgery compare
  as the presented manifolds do.
* `Kirby.eqvGen_transport`: two calculi of moves that simulate each other have the same classes.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Knot.IntFramedLink

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (IsSphereOrSpace I M)] {m n p : ℕ}

/-- Isotopy of unordered unoriented framed links is reflexive. -/
theorem IsotopicB.refl (L : IntFramedLink I M n) : L.IsotopicB L :=
  ⟨Equiv.refl _, fun _ => false, Link.IsotopicB.of_eq (Link.ext fun j t => by simp),
    fun _ => rfl⟩

/-- Isotopy of unordered unoriented framed links is transitive. -/
theorem IsotopicB.trans {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    {L'' : IntFramedLink I M p} (h : L.IsotopicB L') (h' : L'.IsotopicB L'') :
    L.IsotopicB L'' := by
  obtain ⟨e, ε, hiso, hfr⟩ := h
  obtain ⟨e', ε', hiso', hfr'⟩ := h'
  refine ⟨e'.trans e, fun j => ε (e' j) ^^ ε' j, ?_,
    fun j => (hfr' j).trans (hfr (e' j))⟩
  refine Link.IsotopicB.trans ?_ (((hiso.sublink e'.toEmbedding).reorient ε').trans hiso')
  refine Link.IsotopicB.of_eq (Link.ext fun j t => ?_)
  cases h₁ : ε (e' j) <;> cases h₂ : ε' j <;> simp [Link.flip, h₁, h₂]

end Knot.IntFramedLink

namespace Kirby

/-- Framed links of the 3-sphere, with any number of components. -/
private abbrev SphereLinks :=
  Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k

/-- The integer-framed link in the sphere of a framed link of period one in space. -/
private abbrev img (F : Canon.SpatialFramedLink) :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents :=
  (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl (Fin F.numComponents))).toSphere

/-- Isotopy with the image of a framed link of period one does not depend on the numbering of its
components. -/
theorem isotopicB_numbering {m n : ℕ} {F : Canon.SpatialFramedLink}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {a : Fin n ≃ Fin F.numComponents}
    (h : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere) {k : ℕ}
    (b : Fin k ≃ Fin F.numComponents) :
    L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F b).toSphere :=
  h.trans ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b).1
    F.isIsotopicUnoriented_refl)

/-- Surgery on any framed link of the 3-sphere gives a closed connected oriented manifold over the
half-space. -/
theorem exists_isSurgery_halfSpace {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M)
      (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡∂ 3) M), IsSurgery L M o := by
  obtain ⟨F, e, h⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨N, -, hS⟩ := exists_isSurgery_and_isSurgeryPresentation (F := F) (e := e) h
  have : ConnectedSpace N.carrier := hS.connectedSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 3 N.carrier) := ‹_›
  have : T2Space (Manifold.OverHalfSpace 3 N.carrier) :=
    inferInstanceAs (T2Space N.carrier)
  have : CompactSpace (Manifold.OverHalfSpace 3 N.carrier) :=
    inferInstanceAs (CompactSpace N.carrier)
  have : SecondCountableTopology (Manifold.OverHalfSpace 3 N.carrier) :=
    inferInstanceAs (SecondCountableTopology N.carrier)
  exact ⟨Manifold.OverHalfSpace 3 N.carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    hS.of_diffeomorphic ⟨Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞,
      Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart 3 1)
        (Manifold.contMDiffOn_expChart_symm 3 1) (Manifold.Orientation.ofOther N.orientation)⟩⟩

/-- A presented manifold is connected and, over the half-space, results of surgery on two framed
links are related by an orientation-preserving homeomorphism exactly when manifolds presented by
corresponding framed links of period one are. -/
theorem IsSurgery.homeomorphPreserves_iff_areOrientedHomeomorphic {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [BoundarylessManifold (𝓡∂ 3) M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {F F' : Canon.SpatialFramedLink}
    (hM : IsSurgery L M o) (hM' : IsSurgery L' M' o') (hF : L.IsotopicB (img F))
    (hF' : L'.IsotopicB (img F')) :
    ∃ N N' : Canon.ClosedOrientedManifold 3, F.IsSurgeryPresentation N.orientation ∧
      F'.IsSurgeryPresentation N'.orientation ∧
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔
          Canon.AreOrientedHomeomorphic N.orientation N'.orientation) := by
  obtain ⟨e, -⟩ := id hF
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  have hMN := hM.overEuclidean.areOrientedHomeomorphic_of_isSurgeryPresentation hN
    (isotopicB_numbering hF e.symm)
  obtain ⟨e', -⟩ := id hF'
  obtain ⟨N', hN'⟩ := F'.exists_isSurgeryPresentation
  have hMN' := hM'.overEuclidean.areOrientedHomeomorphic_of_isSurgeryPresentation hN'
    (isotopicB_numbering hF' e'.symm)
  refine ⟨N, N', hN, hN', ⟨fun ⟨h, hh⟩ => ?_, fun h => ?_⟩⟩
  · let h' : Manifold.OverEuclidean 3 M ≃ₜ Manifold.OverEuclidean 3 M' :=
      ((Manifold.ModelChange.homeomorph _ M _).symm.trans h).trans
        (Manifold.ModelChange.homeomorph _ M' _)
    have h₁ : (Manifold.OverEuclidean.orientation 3 o).HomeomorphPreserves
        (Manifold.OverEuclidean.orientation 3 o') h' :=
      (Manifold.OverEuclidean.homeomorphPreserves_iff (h := h) (h' := h') fun _ => rfl).2 hh
    exact hMN.symm.trans (Canon.AreOrientedHomeomorphic.trans
      ⟨h', ((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ h').2 h₁⟩
      hMN')
  · obtain ⟨f, hf⟩ := hMN.trans (h.trans hMN'.symm)
    let f' : M ≃ₜ M' := ((Manifold.ModelChange.homeomorph _ M _).trans f).trans
      (Manifold.ModelChange.homeomorph _ M' _).symm
    exact ⟨f', (Manifold.OverEuclidean.homeomorphPreserves_iff (h := f') (h' := f) fun _ => rfl).1
      (((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ f).1 hf)⟩

/-- Two calculi of moves, on framed links of period one and on framed links of the sphere, have
the same classes if each step of either is simulated by a chain of the other. -/
theorem eqvGen_transport
    {S : Canon.SpatialFramedLink → Canon.SpatialFramedLink → Prop}
    {R : SphereLinks → SphereLinks → Prop}
    (hS : ∀ F G, S F G → Relation.EqvGen R ⟨_, img F⟩ ⟨_, img G⟩)
    (hiso : ∀ a b : SphereLinks, a.2.IsotopicB b.2 → Relation.EqvGen R a b)
    (hisoS : ∀ F G : Canon.SpatialFramedLink, F.IsIsotopicUnoriented G → Relation.EqvGen S F G)
    (hR : ∀ (a b : SphereLinks) (F G : Canon.SpatialFramedLink), R a b → a.2.IsotopicB (img F) →
      b.2.IsotopicB (img G) → Relation.EqvGen S F G)
    {a b : SphereLinks} {F G : Canon.SpatialFramedLink} (ha : a.2.IsotopicB (img F))
    (hb : b.2.IsotopicB (img G)) :
    Relation.EqvGen R a b ↔ Relation.EqvGen S F G := by
  constructor
  · intro h
    induction h generalizing F G with
    | rel a b h => exact hR a b F G h ha hb
    | refl a => exact hisoS F G ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
        _ _).2 (ha.symm.trans hb))
    | symm a b _ ih => exact .symm _ _ (ih hb ha)
    | trans a c b _ _ ih₁ ih₂ =>
      obtain ⟨H, e, hH⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne c.2
      have hH' : c.2.IsotopicB (img H) := isotopicB_numbering hH (Equiv.refl _)
      exact .trans _ _ _ (ih₁ ha hH') (ih₂ hH' hb)
  · intro h
    refine .trans _ _ _ (hiso a ⟨_, img F⟩ ha) (.trans _ _ _ ?_ (.symm _ _ (hiso b ⟨_, img G⟩ hb)))
    clear ha hb
    induction h with
    | rel F G h => exact hS F G h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Kirby
