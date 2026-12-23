import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.AlgebraicGeometry.RepresentedOpen
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.ClassicalPointFunction
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Affine opens of a prestack in its underlying scheme

An affine open point of a prestack with an underlying scheme gives an affine open subscheme, the
spectrum of `π₀` of its algebra, which contains a point with values in a field exactly when the
open of the prestack does.  So the affine opens of a cover of the prestack cover the scheme.

## Main results

* `DerivedGeometry.Prestack.exists_toClassicalPoint`
* `DerivedGeometry.Prestack.exists_pointFunction`
* `DerivedGeometry.Prestack.isOpenImmersion_pointFunction`
* `DerivedGeometry.Prestack.exists_openImmersion_of_isUnderlyingScheme`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}

/-- The edges from points to their images under an endomap, given by a homotopy from the
identity, are natural. -/
theorem pointMap_comp_component {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B)
    (H : X ⊗ Δ[1] ⟶ X) (H₀ : ι₀ ≫ H = 𝟙 X) {t : X _⦋0⦌ → X _⦋0⦌}
    (ht : ∀ x, t x = (ι₁ ≫ H).app _ x) (a : ∀ x, SSet.Edge x (t x))
    (ha : ∀ x, (a x).edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
    {x x' : X _⦋0⦌} (c : SSet.Edge x x') (c' : SSet.Edge (t x) (t x'))
    (hc : c'.edge = (ι₁ ≫ H).app _ c.edge) :
    pointMap π p c ≫ pointMap π p (a x') = pointMap π p (a x) ≫ pointMap π p c' := by
  obtain rfl : t = fun x => (ι₁ ≫ H).app _ x := funext ht
  obtain rfl : c.map (ι₁ ≫ H) = c' := SSet.Edge.ext hc.symm
  have key (x) : componentEdge (H ≫ p ≫ π) (q₀ := p ≫ π) (q₁ := (ι₁ ≫ H) ≫ p ≫ π)
      (by rw [← Category.assoc, H₀, Category.id_comp]) (Category.assoc _ _ _).symm x =
        (a x).map (p ≫ π) :=
    SSet.Edge.ext ((InfinityCat.component_eq_app_σ _ x).symm.trans
      ((component_comp H _ x).trans (congrArg _ (ha x).symm)))
  have h := homEquiv_map_comp_componentEdge (H ≫ p ≫ π) (q₀ := p ≫ π) (q₁ := (ι₁ ≫ H) ≫ p ≫ π)
    (by rw [← Category.assoc, H₀, Category.id_comp]) (Category.assoc _ _ _).symm c
  rw [key x, key x'] at h
  exact h

variable (Z) in
/-- Every point has an edge inducing an isomorphism on `π₀` to a point over a discrete algebra,
naturally in the edges of points. -/
theorem exists_toClassicalPoint :
    ∃ (t : Z.points _⦋0⦌ → (classicalPoints Z.obj).left _⦋0⦌)
      (a : ∀ x, SSet.Edge x (Z.classicalPointVertex (t x))),
      (∀ x, IsIso (pointMap (animatedAlgebras.piZero k) Z.proj (a x))) ∧
      ∀ ⦃x x' : Z.points _⦋0⦌⦄ (c : SSet.Edge x x'),
        ∃ c' : SSet.Edge (Z.classicalPointVertex (t x)) (Z.classicalPointVertex (t x')),
          pointMap (animatedAlgebras.piZero k) Z.proj c ≫
              pointMap (animatedAlgebras.piZero k) Z.proj (a x') =
            pointMap (animatedAlgebras.piZero k) Z.proj (a x) ≫
              pointMap (animatedAlgebras.piZero k) Z.proj c' := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  let θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k := adj.unit
  have θ₀ : ι₀ ≫ θ = 𝟙 _ := adj.ι₀_unit
  have θ₁ : ι₁ ≫ θ = animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k :=
    adj.ι₁_unit
  let A : Z.points.Subcomplex := ⊥
  let u₀ : (A : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.points :=
    { app := fun _ => ↾fun z => (z.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim }
  have hh : ∀ W : SSet.{u + 1}, W ◁ (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι =
      fst _ _ ≫ ι₀ := fun W => by rw [horn_one_zero_ι, InfinityCat.whiskerLeft_const_zero]
  obtain ⟨H, hH, -, hH₀⟩ := Z.property.exists_lift_pushoutProduct A.ι
    (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _
      (leftHornInclusions.intro (n := 0) (0 : Fin 2) Fin.last_pos)))
    (Z.proj ▷ Δ[1] ≫ θ) u₀ (fst _ _)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
    (by
      rw [hh, Category.assoc, ι₀_comp_assoc, θ₀]
      exact congrArg (fst _ _ ≫ ·) (Category.comp_id _).symm)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
  have H₀ : ι₀ ≫ H = 𝟙 _ := by
    rw [hh] at hH₀
    have := congrArg ((lift (𝟙 Z.points) (SSet.const hornZeroVertex)) ≫ ·) hH₀
    simpa using this
  have H₁ : (ι₁ ≫ H) ≫ Z.proj =
      Z.proj ≫ animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k := by
    rw [Category.assoc, hH, ι₁_comp_assoc, θ₁]
  let t : Z.points _⦋0⦌ → (classicalPoints Z.obj).left _⦋0⦌ := fun x =>
    ⟨((ι₁ ≫ H).app _ x, (animatedAlgebras.piZero k).app _ (Z.proj.app _ x)),
      congrArg (fun m : Z.points ⟶ animatedAlgebras k => m.app _ x) H₁⟩
  let a (x) : SSet.Edge x (Z.classicalPointVertex (t x)) :=
    MapEdge.component (f := 𝟙 Z.points) (g := ι₁ ≫ H) H H₀ rfl x
  refine ⟨t, a, fun x => ?_, fun x x' c => ⟨c.map (ι₁ ≫ H), ?_⟩⟩
  swap
  · exact pointMap_comp_component _ _ H H₀ (fun _ => rfl) a (fun _ => rfl) c _ rfl
  refine isIso_homEquiv_of_edge_eq (congrArg (fun z => (animatedAlgebras.piZero k).app _ z) ?_)
    (animatedAlgebras.isIso_piZero_unit adj (Z.proj.app _ x))
  change _ = Z.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
  rw [← HoCat.component_comp_map H Z.proj x, hH, HoCat.component_whiskerRight]
  rfl

/-- An isomorphism of algebras is surjective on spectra. -/
theorem surjective_comap_of_isIso {A B : CommAlgCat.{u} k} (f : A ⟶ B) [IsIso f] :
    Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) :=
  (PrimeSpectrum.comapEquiv
    (CommAlgCat.algEquivOfIso (asIso f)).toRingEquiv).symm.surjective

/-- Composable edges of points give composable maps on `π₀`. -/
theorem exists_edge_pointMap_eq_comp {x y z : Z.points _⦋0⦌} (a : SSet.Edge x y)
    (b : SSet.Edge y z) : ∃ c : SSet.Edge x z,
      pointMap (animatedAlgebras.piZero k) Z.proj c =
        pointMap (animatedAlgebras.piZero k) Z.proj a ≫
          pointMap (animatedAlgebras.piZero k) Z.proj b := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  have := SSet.quasicategory₂_truncation (E := Z.points)
  obtain ⟨⟨c, s⟩⟩ := Truncated.Quasicategory₂.fill21 a.toTruncated b.toTruncated
  exact ⟨.ofTruncated c, pointMap_eq_comp_of_compStruct _ _ (SSet.Edge.CompStruct.ofTruncated s)⟩

/-- Edges that differ by a triangle with a degenerate edge have the same map of algebras. -/
theorem pointMap_eq_of_compStruct {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (p : X ⟶ B) {y z : X _⦋0⦌} {b b' : SSet.Edge y z}
    (s : SSet.Edge.CompStruct b (SSet.Edge.id z) b') : pointMap π p b = pointMap π p b' := by
  have h := nerve.homEquiv_comp (s.map (p ≫ π))
  rw [SSet.Edge.map_id] at h
  exact ((Category.comp_id _).symm.trans (congrArg _ (nerve.homEquiv_id _).symm)).trans h

/-- Edges into an open from its initial point have one map on `π₀`. -/
theorem pointMap_eq_of_isStronglyInitial {P : Set (Z.points _⦋0⦌)} {y z : Z.points _⦋0⦌}
    (hy : y ∈ P) (hz : z ∈ P)
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}))
      ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩) (b b' : SSet.Edge y z) :
    pointMap (animatedAlgebras.piZero k) Z.proj b =
      pointMap (animatedAlgebras.piZero k) Z.proj b' := by
  let Y : SSet.{u + 1} := InfinityCat.fullSubcomplex Z.points P
  let z₀ : Y _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff z).2 hz⟩
  let b₀ : SSet.Edge (X := Y) ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩ z₀ :=
    SSet.Edge.mk ⟨b.edge, mem_fullSubcomplex_of_edge b hy hz⟩ (Subtype.ext b.src_eq)
      (Subtype.ext b.tgt_eq)
  let b₀' : SSet.Edge (X := Y) ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩ z₀ :=
    SSet.Edge.mk ⟨b'.edge, mem_fullSubcomplex_of_edge b' hy hz⟩ (Subtype.ext b'.src_eq)
      (Subtype.ext b'.tgt_eq)
  obtain ⟨s⟩ := hinit.nonempty_compStruct b₀ (SSet.Edge.id z₀) b₀'
  exact pointMap_eq_of_compStruct _ _ (s.map (InfinityCat.fullSubcomplex Z.points P).ι)

variable {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}

/-- **The points of an underlying scheme given by all points.**  Every point gives a point of the
underlying scheme in `π₀` of its algebra, naturally in edges; to points over discrete algebras
the maps of algebras are those of edges, and every point of the scheme comes from one of these. -/
theorem exists_pointFunction_extends (he : IsUnderlyingScheme Z.obj X₀ e) :
    ∃ s : ∀ x, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀,
      (∀ v, s (Z.classicalPointVertex v) = classicalPointFunction he v) ∧
      (∀ x y (c : SSet.Edge x y),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y) ∧
      (∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
          pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
        (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
          ∃ b : SSet.Edge x (Z.classicalPointVertex v),
            pointMap (animatedAlgebras.piZero k) Z.proj b = g) ∧
      ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = classicalPointFunction he := ⟨_, rfl⟩
  obtain ⟨hq, hfull, hsurj⟩ := hqdef ▸ classicalPointFunction_spec he
  obtain ⟨t, a, ha, hnat⟩ := exists_toClassicalPoint Z
  let S := algSpec (CommRingCat.of k)
  let τ (x) := pointMap (animatedAlgebras.piZero k) Z.proj (a x)
  have hτ (x) : IsIso (τ x) := ha x
  let s (x) := S.map (inv (τ x)).op ≫ q (t x)
  have hs : ∀ {x} {A : CommAlgCat.{u} k}
      (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶ A),
      S.map g.op ≫ s x = S.map (inv (τ x) ≫ g).op ≫ q (t x) := fun g => by
    rw [op_comp, Functor.map_comp, Category.assoc]
  have hsv : ∀ v, s (Z.classicalPointVertex v) = q v := fun v => by
    change S.map _ ≫ q (t _) = _
    rw [← hq v _ (a (Z.classicalPointVertex v)), ← Category.assoc, ← Functor.map_comp, ← op_comp]
    change S.map (τ _ ≫ inv (τ _)).op ≫ q v = q v
    rw [IsIso.hom_inv_id, op_id, S.map_id]
    exact Category.id_comp _
  refine ⟨s, fun v => (hsv v).trans (congrFun hqdef v), fun x y c => ?_, fun x v g hg => ?_,
    fun A σ => ?_⟩
  · obtain ⟨c', hc'⟩ := hnat c
    have hc : inv (τ x) ≫ pointMap (animatedAlgebras.piZero k) Z.proj c =
        pointMap (animatedAlgebras.piZero k) Z.proj c' ≫ inv (τ y) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact hc'
    refine (hs _).trans ?_
    rw [hc, op_comp, Functor.map_comp, Category.assoc, hq]
  · obtain ⟨c, hc⟩ := hfull (t x) v (inv (τ x) ≫ g) ((hs g).symm.trans (hg.trans (hsv v)))
    obtain ⟨b, hb⟩ := exists_edge_pointMap_eq_comp (a x) c
    exact ⟨b, hb.trans ((congrArg (τ x ≫ ·) hc).trans (IsIso.hom_inv_id_assoc (τ x) g))⟩
  · obtain ⟨v, j, hj⟩ := hsurj A σ
    exact ⟨v, j, (congrArg (_ ≫ ·) (hsv v)).trans hj⟩

/-- An underlying scheme has a function on all points. -/
theorem exists_pointFunction (he : IsUnderlyingScheme Z.obj X₀ e) :
    ∃ s : ∀ x, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀,
      (∀ x y (c : SSet.Edge x y),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y) ∧
      (∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
          pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
        (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
          ∃ b : SSet.Edge x (Z.classicalPointVertex v),
            pointMap (animatedAlgebras.piZero k) Z.proj b = g) ∧
      ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ :=
  let ⟨s, _, hs⟩ := exists_pointFunction_extends he
  ⟨s, hs⟩

set_option maxHeartbeats 400000 in
/-- **A point function is an open immersion at the initial point of an open.** -/
theorem isOpenImmersion_pointFunction
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀}
    (hs : ∀ x y (c : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
    (hfull : ∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
        pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
      (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
        ∃ b : SSet.Edge x (Z.classicalPointVertex v),
          pointMap (animatedAlgebras.piZero k) Z.proj b = g)
    (hsurj : ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
      ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
        (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ)
    {P : Set (Z.points _⦋0⦌)} {y : Z.points _⦋0⦌} (hy : y ∈ P)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P)
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}))
      ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩) :
    IsOpenImmersion (s y).left ∧ ∀ v, Z.classicalPointVertex v ∈ P ↔
      ∃ g, (algSpec _).map (Quiver.Hom.op g) ≫ s y = s (Z.classicalPointVertex v) := by
  let π := animatedAlgebras.piZero k
  let q (v) := s (Z.classicalPointVertex v)
  let F := s y
  have hback : ∀ v g, (algSpec _).map (Quiver.Hom.op g) ≫ F = q v →
      ∃ b : SSet.Edge y (Z.classicalPointVertex v), pointMap π Z.proj b = g :=
    fun v g hg => hfull y v g hg
  have hnat : ∀ v w (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w)),
      (algSpec _).map (pointMap π Z.proj c).op ≫ q v = q w := fun _ _ c => hs _ _ c
  have hmem : ∀ v, Z.classicalPointVertex v ∈ P ↔
      ∃ g, (algSpec _).map (Quiver.Hom.op g) ≫ F = q v := by
    refine fun v => ⟨fun hv => ?_, fun ⟨g, hg⟩ => ?_⟩
    · obtain ⟨c⟩ := hinit.nonempty_edge
        (⟨Z.classicalPointVertex v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩ :
          (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}) _⦋0⦌)
      exact ⟨_, hs y _ (c.map (InfinityCat.fullSubcomplex Z.points P).ι)⟩
    · obtain ⟨b, -⟩ := hback v g hg
      exact hP.mem_of_edge b hy
  refine ⟨Scheme.isOpenImmersion_of_forall_opens (fun S g g' hgg' => ?_) fun B σ => ?_, hmem⟩
  · obtain ⟨v, j, hj⟩ := hsurj S ((algSpec _).map g.op ≫ F)
    have hv : ∀ h : pointRing π Z.proj y ⟶ S,
        (algSpec _).map h.op ≫ F = (algSpec _).map j.hom.op ≫ q v →
          (algSpec _).map (h ≫ j.inv).op ≫ F = q v := by
      intro h hh
      rw [op_comp, Functor.map_comp, Category.assoc, hh, ← Category.assoc, ← Functor.map_comp,
        ← op_comp, j.hom_inv_id]
      exact (congrArg (· ≫ q v) ((algSpec _).map_id _)).trans (Category.id_comp _)
    obtain ⟨b, hb⟩ := hback v _ (hv g hj.symm)
    obtain ⟨b', hb'⟩ := hback v _ (hv g' (hgg'.symm.trans hj.symm))
    have := pointMap_eq_of_isStronglyInitial hy (hP.mem_of_edge b hy) hinit b b'
    exact (cancel_mono j.inv).1 (hb.symm.trans (this.trans hb'))
  · obtain ⟨v, j, rfl⟩ := hsurj B σ
    obtain ⟨W, hW⟩ := hP (Z.classicalPointVertex v)
    refine ⟨TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap j.hom.hom.toRingHom, by fun_prop⟩ W,
      fun C h => ?_⟩
    obtain ⟨v', j', hj'⟩ := hsurj C ((algSpec _).map h.op ≫ (algSpec _).map j.hom.op ≫ q v)
    have hvv' : (algSpec _).map (j.hom ≫ h ≫ j'.inv).op ≫ q v = q v' := by
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← hj', ← Category.assoc, ← Functor.map_comp, ← op_comp, j'.hom_inv_id]
      exact (congrArg (· ≫ q v') ((algSpec _).map_id _)).trans (Category.id_comp _)
    obtain ⟨c, hc⟩ := hfull (Z.classicalPointVertex v) v' _ hvv'
    have h₁ : (∃ g, (algSpec _).map (Quiver.Hom.op g) ≫ F =
          (algSpec _).map h.op ≫ (algSpec _).map j.hom.op ≫ q v) ↔
        ∃ g, (algSpec _).map (Quiver.Hom.op g) ≫ F = q v' := by
      refine ⟨fun ⟨g, hg⟩ => ⟨g ≫ j'.inv, ?_⟩, fun ⟨g, hg⟩ => ⟨g ≫ j'.hom, ?_⟩⟩
      · rw [op_comp, Functor.map_comp, Category.assoc, hg, ← hj', ← Category.assoc,
          ← Functor.map_comp, ← op_comp, j'.hom_inv_id]
        exact (congrArg (· ≫ q v') ((algSpec _).map_id _)).trans (Category.id_comp _)
      · rw [op_comp, Functor.map_comp, Category.assoc, hg, hj']
    rw [h₁, ← hmem v', hW _ c, hc]
    have hsurj' := surjective_comap_of_isIso j'.inv
    change Set.range (PrimeSpectrum.comap j.hom.hom.toRingHom ∘
      PrimeSpectrum.comap h.hom.toRingHom ∘ PrimeSpectrum.comap j'.inv.hom.toRingHom) ⊆ _ ↔ _
    rw [← Function.comp_assoc, hsurj'.range_comp, Set.range_comp, Set.image_subset_iff]
    rfl

/-- **Affine opens of a prestack are affine opens of its underlying scheme.** -/
theorem exists_openImmersion_of_isUnderlyingScheme (he : IsUnderlyingScheme Z.obj X₀ e) :
    ∃ q : ∀ v, (algSpec (CommRingCat.of k)).obj (op (pointRing (animatedAlgebras.piZero k) Z.proj
        (Z.classicalPointVertex v))) ⟶ X₀,
      (∀ (S : CommAlgCat.{u} k) (s : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ q v = s) ∧
      ∀ (P : Set (Z.points _⦋0⦌)) (y : Z.points _⦋0⦌) (hy : y ∈ P),
        IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P →
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}))
          ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩ →
        ∃ F : (algSpec (CommRingCat.of k)).obj
            (op (pointRing (animatedAlgebras.piZero k) Z.proj y)) ⟶ X₀,
          IsOpenImmersion F.left ∧
            ∀ v, Z.classicalPointVertex v ∈ P ↔
              ∃ g, (algSpec _).map (Quiver.Hom.op g) ≫ F = q v := by
  obtain ⟨s, hs, hfull, hsurj⟩ := exists_pointFunction he
  exact ⟨fun v => s (Z.classicalPointVertex v), hsurj, fun P y hy hP hinit =>
    ⟨s y, isOpenImmersion_pointFunction hs hfull hsurj hy hP hinit⟩⟩

end DerivedGeometry.Prestack

end
