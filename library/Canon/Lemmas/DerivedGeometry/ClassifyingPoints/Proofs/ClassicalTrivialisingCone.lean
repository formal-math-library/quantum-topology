import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TrivialisingCone
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ConerveComponents
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartStack
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Classical descent cones trivialising the points of a classifying stack

A covering of a discrete algebra is refined by the Čech conerve of an étale covering of ordinary
algebras: the discrete algebras of components of a conerve of the covering, with the apex moved
back to the algebra.  So a point of a classifying stack over a discrete algebra is the apex of a
descent cone with discrete algebras over which it is trivial.

## Main results

* `DerivedGeometry.exists_discrete_conerve_augmentation`
* `DerivedGeometry.exists_discrete_descentCone_torsor`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.LeftLocalization Opposite
open MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Every animated algebra has a natural arrow to the discrete algebra of its components, which is
invertible at discrete algebras. -/
theorem exists_discretisation_arrow :
    ∃ c : ∀ a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌, SSet.Edge a
        ((animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k).app _ a),
      (∀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
        IsInvertibleEdge (c ((animatedAlgebras.ofAlgebraFunctor k).app _ R))) ∧
      ∀ {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b),
        homotopyHom (c a) ≫ homotopyHom
            (f.map (animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k)) =
          homotopyHom f ≫ homotopyHom (c b) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ν, hν₀, hν₁, hν⟩ := areNaturallyEquivalent_reflection_discretisation (k := k)
  let ρ := (β_ (animatedAlgebras k : SSet.{u + 1}) Δ[1]).hom ≫ animatedAlgebras.reflectionHomotopy k
  have hρ₀ : ι₀ ≫ ρ = 𝟙 _ := by
    refine Eq.trans ?_ (animatedAlgebras.lift_zero_reflectionHomotopy (k := k))
    rw [← Category.assoc]
    congr 1
  have hρ₁ : ι₁ ≫ ρ = animatedAlgebras.reflection k ≫ (animatedAlgebras.discretePart k).ι := by
    refine Eq.trans ?_ (animatedAlgebras.lift_one_reflectionHomotopy (k := k))
    rw [← Category.assoc]
    congr 1
  let ρc : ∀ a, SSet.Edge a
      ((animatedAlgebras.reflection k ≫ (animatedAlgebras.discretePart k).ι).app _ a) :=
    fun a => MapEdge.component ρ hρ₀ hρ₁ a
  have hex : ∀ a, ∃ c : SSet.Edge a
      ((animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k).app _ a),
      homotopyHom c = homotopyHom (ρc a) ≫ homotopyHom (MapEdge.component ν hν₀ hν₁ a) :=
    fun a => TwoCells.exists_homMk_eq _
  choose c hc using hex
  refine ⟨c, fun R => ?_, fun {a b} f => ?_⟩
  · let x := (animatedAlgebras.ofAlgebraFunctor k).app _ R
    let x' : (animatedAlgebras.discretePart k : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, animatedAlgebras.range_ofAlgebraFunctor_le k _ ⟨R, rfl⟩⟩
    have hstat : (ρc x).edge = (SSet.Edge.id x).edge := by
      have key : lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ = SSet.const x := by
        have e : lift (SSet.const x) (𝟙 Δ[1]) ≫ (β_ (animatedAlgebras k : SSet.{u + 1}) Δ[1]).hom =
            lift (𝟙 _) (SSet.const x') ≫ (Δ[1] ◁ (animatedAlgebras.discretePart k).ι) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
          rfl
        rw [reassoc_of% e, animatedAlgebras.whiskerLeft_ι_reflectionHomotopy, lift_snd_assoc,
          SSet.const_comp]
        rfl
      refine (congrArg SSet.yonedaEquiv key).trans ?_
      exact const_app_one (A := (Δ[1] : SSet.{u + 1})) x (SSet.yonedaEquiv (𝟙 _))
    rw [isInvertibleEdge_iff_isIso_class]
    have := (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := SSet.Edge.id x) (f' := ρc x) hstat.symm
        (isInvertibleEdge_id x))
    have := (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
      (f := SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ν)))
      (f' := MapEdge.component ν hν₀ hν₁ x) rfl (hν x))
    change IsIso (homotopyHom (c x))
    rw [hc x]
    exact IsIso.comp_isIso' ‹_› ‹_›
  · have h₁ : homotopyHom (ρc a) ≫ homotopyHom
        (f.map (animatedAlgebras.reflection k ≫ (animatedAlgebras.discretePart k).ι)) =
          homotopyHom f ≫ homotopyHom (ρc b) := homMk_component_square ρ hρ₀ hρ₁ f
    have h₂ : homotopyHom (MapEdge.component ν hν₀ hν₁ a) ≫ homotopyHom
        (f.map (animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k)) =
          homotopyHom (f.map (animatedAlgebras.reflection k ≫
            (animatedAlgebras.discretePart k).ι)) ≫ homotopyHom (MapEdge.component ν hν₀ hν₁ b) :=
      homMk_component_square ν hν₀ hν₁ f
    rw [hc a, hc b, Category.assoc, h₂, reassoc_of% h₁]

variable [Algebra ℚ k]

/-- Every covering of a discrete algebra is refined by the augmentation of a Čech conerve of a
covering with the algebra as apex and discrete algebras below it. -/
theorem exists_discrete_conerve_augmentation (hT : InfinityCat.IsEquivalence (toAnimated k))
    {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b)
    (hf : f.edge ∈ etaleCoverings k) {R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (ha : a = (animatedAlgebras.ofAlgebraFunctor k).app _ R) :
    ∃ (a' b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (f' : SSet.Edge a' b')
      (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k)
      (u : SSet.Edge a (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))))
      (r : SSet.Edge b (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))))),
      f'.edge ∈ etaleCoverings k ∧ IsAugmentedCechConerve f' X ∧
        u.edge = (InfinityCat.augmentationEdge.map X).edge ∧
        Nonempty (SSet.Edge.CompStruct f r u) ∧
        ∀ s : (nerve (AsSmall.{u + 1} SimplexCategory) : SSet.{u + 1}) _⦋0⦌,
          ∃ S : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
            X.app _ (cosimplicialInclusion.app _ s) =
              (animatedAlgebras.ofAlgebraFunctor k).app _ S := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, hcinv, hcnat⟩ := exists_discretisation_arrow (k := k)
  obtain ⟨b₀, f₀, X₀, u₀, r₀, hf₀, hX₀, hu₀, ⟨σ⟩⟩ := exists_conerve_augmentation hT f hf
  obtain ⟨F, hF⟩ := exists_conerveDiagram_eq (X₀ ≫ animatedAlgebras.piZero k)
  obtain ⟨he, hff, hX₁⟩ :=
    (isEtaleConerve_piZero hf₀.1 hf₀.2 hX₀ hF).isAugmentedCechConerve_ofAlgebra hT
  rw [hF, Category.assoc] at hX₁
  let Y := X₀ ≫ animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k
  let z : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  let v : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))
  have hz : X₀.app _ z = a := by
    rw [← (InfinityCat.augmentationEdge.map X₀).src_eq, ← hu₀]
    exact u₀.src_eq
  subst hz
  have hcz : IsInvertibleEdge (c (X₀.app _ z)) := by
    rw [ha]
    exact hcinv R
  have hchoice : ∀ x, ∃ (y : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (ε : SSet.Edge y (Y.app _ x)), IsInvertibleEdge ε ∧
        (x = z → y = X₀.app _ z ∧ ε.edge = (c (X₀.app _ z)).edge) ∧
        (x ≠ z → y = Y.app _ x ∧ ε.edge = (SSet.Edge.id (Y.app _ x)).edge) := fun x => by
    by_cases hx : x = z
    · subst hx
      exact ⟨_, c _, hcz, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨_, SSet.Edge.id _, isInvertibleEdge_id _, fun h => absurd h hx, fun _ => ⟨rfl, rfl⟩⟩
  choose y ε hε hεz hεne using hchoice
  obtain ⟨K, hK₁, hK₀, hKc⟩ := exists_homotopy_of_components Y y ε hε
  have hK : AreNaturallyEquivalent (ι₀ ≫ K) Y :=
    ⟨K, rfl, hK₁, fun x => isInvertibleEdge_of_edge_eq (f := ε x) (hKc x).symm (hε x)⟩
  have hne : ∀ n : SimplexCategory,
      (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of n)) :
        (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌) ≠ z := fun n h => by
    simpa using congrArg AsSmall.down.obj (nerveEquiv.symm.injective h)
  have hY : ∀ n : SimplexCategory, (ι₀ ≫ K).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj
      (WithInitial.of n))) = Y.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of n))) :=
    fun n => (hK₀ _).trans (hεne _ (hne n)).1
  have hs : (ι₀ ≫ K).app _ z = X₀.app _ z := (hK₀ z).trans (hεz z rfl).1
  have hsq := homMk_component_square K rfl hK₁ InfinityCat.augmentationEdge
  have hcv : (MapEdge.component K rfl hK₁ v).edge = (SSet.Edge.id (Y.app _ v)).edge :=
    (hKc v).trans (hεne v (hne _)).2
  suffices key : ∀ (a' b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (p : SSet.Edge a' (Y.app _ z)) (w : SSet.Edge a' b') (q : SSet.Edge b' (Y.app _ v)),
      a' = X₀.app _ z → b' = Y.app _ v →
      p.edge = (c (X₀.app _ z)).edge → q.edge = (SSet.Edge.id (Y.app _ v)).edge →
      homotopyHom p ≫ homotopyHom (InfinityCat.augmentationEdge.map Y) =
        homotopyHom w ≫ homotopyHom q →
      ∃ (u : SSet.Edge (X₀.app _ z) b') (r : SSet.Edge b b'), u.edge = w.edge ∧
        Nonempty (SSet.Edge.CompStruct f r u) by
    obtain ⟨u, r, hu, hr⟩ := key _ _ (MapEdge.component K rfl hK₁ z) _
      (MapEdge.component K rfl hK₁ v) hs (hY _) ((hKc z).trans (hεz z rfl).2) hcv hsq
    refine ⟨_, _, discreteAugmentation F, ι₀ ≫ K, u, r, ⟨he, hff⟩,
      hX₁.of_areNaturallyEquivalent hK, hu, hr, fun s => ?_⟩
    obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective s
    refine ⟨(X₀ ≫ animatedAlgebras.piZero k).app _
      (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of n))), ?_⟩
    refine (congrArg ((ι₀ ≫ K).app _) ?_).trans (hY n)
    exact (nerveEquiv.injective rfl)
  rintro a' b' p w q rfl rfl hp hq hw
  obtain rfl : p = c (X₀.app _ z) := SSet.Edge.ext hp
  obtain rfl : q = SSet.Edge.id _ := SSet.Edge.ext hq
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (homotopyHom (c b) ≫
    homotopyHom (r₀.map (animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k)))
  refine ⟨w, r, rfl, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  change homotopyHom f ≫ homotopyHom r = homotopyHom w
  have h₁ : homotopyHom w = homotopyHom (c (X₀.app _ z)) ≫
      homotopyHom (InfinityCat.augmentationEdge.map Y) := by
    refine ((hw.trans ?_).trans (Category.comp_id _)).symm
    exact congrArg (homotopyHom w ≫ ·) (homMk_id_toTruncated _)
  have h₂ : homotopyHom (InfinityCat.augmentationEdge.map Y) = homotopyHom (u₀.map
      (animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
    congrArg homMk (SSet.Truncated.Edge.ext (congrArg
      ((animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) hu₀.symm))
  have h₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨σ.map (animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k)⟩
  refine (congrArg (homotopyHom f ≫ ·) (show homotopyHom r = _ from hr)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hcnat f).symm).trans
    (Category.assoc _ _ _))).trans ?_
  exact (congrArg (homotopyHom (c (X₀.app _ z)) ≫ ·) (h₃.trans h₂.symm)).trans h₁.symm

/-- **A point of a classifying stack over a discrete algebra is the apex of a descent cone of
discrete algebras over which it is trivial.** -/
theorem exists_discrete_descentCone_torsor (hT : InfinityCat.IsEquivalence (toAnimated k))
    (H : Type u) [CommRing H] [HopfAlgebra k H] {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η)
    (w : W.left _⦋0⦌) {R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hw : W.hom.app _ w = (animatedAlgebras.ofAlgebraFunctor k).app _ R) :
    ∃ (c : DescentCone k) (b₀ : c.cone ⟶ W) (t : c.cone.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧ b₀.left.app _ t = w ∧
        ∀ s : c.diagram.left _⦋0⦌, (∃ v : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ v = b₀.left.app _ (c.inclusion.left.app _ s)) ∧
          ∃ S : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
            c.diagram.hom.app _ s = (animatedAlgebras.ofAlgebraFunctor k).app _ S := by
  obtain ⟨y, e, he, ⟨o⟩⟩ := exists_covering_edge_trivialTorsor hT hη w
  obtain ⟨a', b', f', X, u, r, hf', hX, hu, ⟨σ⟩, hS⟩ :=
    exists_discrete_conerve_augmentation hT (e.map W.hom) he hw
  obtain ⟨b₀, t, ht, hbt, hs⟩ := exists_cone_torsor_of_conerve hη.1 e o hf' hX u r hu σ
  exact ⟨_, b₀, t, ht, hbt, fun s => ⟨hs s, hS s⟩⟩

end DerivedGeometry

end
