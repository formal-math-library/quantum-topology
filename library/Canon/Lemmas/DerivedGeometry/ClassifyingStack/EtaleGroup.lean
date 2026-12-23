import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.AffineGroup.Torsor.Etale
import Canon.Lemmas.DerivedGeometry.AffineMorphism.ClassicalDiagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.UniversalIsomorphism
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TorsorStack
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.UnderNerve
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.EtaleSpec

/-!
# The stack of torsors under an étale group is an Artin stack

The torsors under an étale affine group over a field of characteristic zero form a derived stack,
read on components of animated algebras.  The isomorphisms of two torsors are an étale covering of
their base.  So the stack has affine diagonal, and a torsor over the ground field, such as the
trivial one, is a smooth atlas by a single point.  The points of the group are automorphisms of the
trivial torsor, so the stack is no scheme if there are others than the unit.

## Main definitions

* `DerivedGeometry.torsorPrestack k H`: the stack of torsors.

## Main results

* `DerivedGeometry.torsorPrestack.isSmoothAtlas`: a torsor over the ground field is an atlas.
* `DerivedGeometry.torsorPrestack.isArtinStack`: the torsors form an Artin stack.
* `DerivedGeometry.torsorPrestack.not_isQuasiCompactScheme`: it is no scheme.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat HopfAlgebra
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

/-- The components of a point over an initial animated algebra are initial. -/
theorem nonempty_isInitial_pointRing {k : Type u} [CommRing k] {Y : Prestack k} {x : Y.points _⦋0⦌}
    (hx : IsStronglyInitial (Y.proj.app _ x)) :
    Nonempty (IsInitial (pointRing (animatedAlgebras.piZero k) Y.proj x)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e⟩ := animatedAlgebras.isStronglyInitial_ofAlgebra.nonempty_edge (Y.proj.app _ x)
  have := (isInvertibleEdge_iff_isIso_homEquiv (e.map (animatedAlgebras.piZero k))).1
    ((animatedAlgebras.isStronglyInitial_ofAlgebra.isInvertibleEdge hx e).map _)
  let i := asIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))
  exact ⟨(CommAlgCat.isInitialSelf.ofIso
    (DiscreteValues.nonempty_piZero_ofAlgebra (k := k) k).some.symm).ofIso i⟩

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The stack of locally trivial torsors over the components of animated algebras. -/
def torsorPrestack : Prestack k :=
  ⟨torsorStack k H, isDerivedStack_torsorStack.1⟩

namespace torsorPrestack

/-- The torsor of a point. -/
def torsor : (torsorPrestack k H).points ⟶ nerve (LocallyTrivialTorsor k H) :=
  pullback.fst _ _

/-- A point is a torsor over the components of its algebra. -/
theorem isPullback_torsor : IsPullback (torsor k H) (torsorPrestack k H).proj
    (nerveMap (LocallyTrivialTorsor.forget k H)) (animatedAlgebras.piZero k) :=
  IsPullback.of_hasPullback _ _

/-- The trivial torsor over the ground field. -/
def trivialPoint : (torsorPrestack k H).points _⦋0⦌ :=
  (classifyingToTorsorStack k H).left.app _ (trivialTorsor k H)

/-- The trivial torsor over the ground field lies over an initial algebra. -/
theorem isStronglyInitial_trivialPoint :
    IsStronglyInitial ((torsorPrestack k H).proj.app _ (trivialPoint k H)) := by
  have h : (torsorPrestack k H).proj.app _ (trivialPoint k H) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (congrArg (fun φ : _ ⟶ animatedAlgebras k => φ.app (op ⦋0⦌) (trivialTorsor k H))
      (Over.w (classifyingToTorsorStack k H))).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  exact h ▸ isStronglyInitial_ofAlgebraFunctor_ground k

/-- **The stack of torsors is no scheme** when the group has a point besides the unit, which is an
automorphism of the trivial torsor. -/
theorem not_isQuasiCompactScheme {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) :
    ¬ Prestack.IsQuasiCompactScheme (torsorPrestack k H) := by
  rintro ⟨-, n, P, hP, hcov⟩
  let a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  let l : a ⟶ a := ⟨𝟙 _, g, rfl⟩
  let x := trivialPoint k H
  let e₀ : SSet.Edge (trivialTorsor k H) (trivialTorsor k H) := nerve.edgeMk l
  let e : SSet.Edge x x := e₀.map (classifyingToTorsorStack k H).left
  have hx : IsField (pointRing (animatedAlgebras.piZero k) (torsorPrestack k H).proj x) := by
    obtain ⟨hO⟩ := nonempty_isInitial_pointRing (isStronglyInitial_trivialPoint k H)
    exact MulEquiv.isField (Field.toIsField k) (CommAlgCat.algEquivOfIso
      (hO.uniqueUpToIso CommAlgCat.isInitialSelf)).toMulEquiv
  obtain ⟨i, hi⟩ := hcov x hx
  obtain ⟨v, hv⟩ := (hP i).2
  let w : (InfinityCat.fullSubcomplex (torsorPrestack k H).points (P i) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  obtain ⟨E, hE⟩ := exists_map_ι_eq (x := w) (y := w) e
  obtain ⟨f⟩ := hv.nonempty_edge w
  obtain ⟨t⟩ := hv.nonempty_compStruct f E f
  have key := nerve.homEquiv_comp ((t.map (InfinityCat.fullSubcomplex _ (P i)).ι).map (torsor k H))
  rw [hE] at key
  let T := componentTorsors k H ⋙ torsorClassifyingFunctor k H
  have aux {ψ : nerve (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶
      nerve (LocallyTrivialTorsor k H)} (hψ : ψ = nerveMap T) {c : LocallyTrivialTorsor k H}
      {m : c ⟶ nerveEquiv (ψ.app _ (trivialTorsor k H))}
      (h : m ≫ nerve.homEquiv ((nerve.edgeMk l).map ψ) = m) : T.map l = 𝟙 _ := by
    subst hψ
    exact (ClassicalPrestack.torsors k H).eq_id_of_comp_eq ((discretePiZero k).map_id _)
      ((congrArg (m ≫ ·) (nerve.homEquiv_edgeMk_map_nerveMap l T)).symm.trans h)
  have := (fullyFaithfulClassifyingFunctor k H).faithful
  exact hg (congrArg ActedFunctor.QuotientPoint.Hom.elem (T.map_injective
    ((aux (pullback.lift_fst _ _ _) key).trans (T.map_id a).symm)))

variable {k H}

/-- The base of the torsor of a point. -/
theorem base_torsor (x : (torsorPrestack k H).points _⦋0⦌) :
    (nerveEquiv ((torsor k H).app _ x)).base =
      pointRing (animatedAlgebras.piZero k) (torsorPrestack k H).proj x :=
  congrArg (fun φ : _ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (φ.app (op ⦋0⦌) x))
    (isPullback_torsor k H).w

variable {x : (torsorPrestack k H).points _⦋0⦌}
  (hx : IsStronglyInitial ((torsorPrestack k H).proj.app _ x)) [Algebra ℚ k]

include hx

/-- A point over an initial algebra is initial over its torsor. -/
theorem isInitialOver_torsor : IsInitialOver (torsor k H) x := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e⟩ := animatedAlgebras.isStronglyInitial_ofAlgebra.nonempty_edge
    ((torsorPrestack k H).proj.app _ x)
  exact IsInitialOver.of_isPullback (isPullback_torsor k H)
    (FurtherNotions.DerivedAlgebras.isInitialOver_piZero_of_isEtale
      (animatedAlgebras.isEtale_of_isInvertibleEdge e
        (animatedAlgebras.isStronglyInitial_ofAlgebra.isInvertibleEdge hx e)))

variable [Algebra.Etale k H]

/-- Every torsor has an étale covering of its base over which it receives, universally, a map from
the torsor of `x`. -/
theorem exists_edge (y : (torsorPrestack k H).points _⦋0⦌) :
    ∃ (y' : (torsorPrestack k H).points _⦋0⦌) (e : SSet.Edge y y')
      (W : Under (nerveEquiv ((torsor k H).app _ x)))
      (m : nerveEquiv ((torsor k H).app _ y) ⟶ W.right),
        IsCoCartesianEdge (torsor k H) e.edge ∧ (torsor k H).app _ e.edge = ComposableArrows.mk₁ m ∧
          (∀ {W' : Under (nerveEquiv ((torsor k H).app _ x))}
            (m' : nerveEquiv ((torsor k H).app _ y) ⟶ W'.right), ∃! h : W ⟶ W', m ≫ h.right = m') ∧
          animatedAlgebras.IsEtale ((torsorPrestack k H).proj.app _ e.edge) ∧
          Function.Surjective (PrimeSpectrum.comap m.base.hom.toRingHom) := by
  obtain ⟨hO⟩ := base_torsor x ▸ nonempty_isInitial_pointRing hx
  let V := nerveEquiv ((torsor k H).app _ y)
  let T := (nerveEquiv ((torsor k H).app _ x)).torsor.baseChange (hO.to V.base).hom
  let φ := LocallyTrivialTorsor.isomHom V.torsor T
  have hφ : φ.hom.toRingHom.Etale :=
    RingHom.etale_algebraMap.2 (V.torsor.isTorsor.etale_isomAlgebra T.isTorsor)
  obtain ⟨S, i, hi⟩ := exists_edge_of_etale
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (LocallyTrivialTorsor.forget k H)
    (isPullback_torsor k H) y φ hφ
  obtain ⟨W, m, hm, hW⟩ := LocallyTrivialTorsor.exists_universalArrow hO V i
  obtain ⟨y', e, hec, hem, he⟩ := hi m hm
  refine ⟨y', e, W, m, hec, hem, hW, he, ?_⟩
  refine (congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 1 =>
    Function.Surjective (PrimeSpectrum.comap c.hom.hom.toRingHom)) hm).mpr ?_
  change Function.Surjective (PrimeSpectrum.comap (i.hom.hom.toRingHom.comp φ.hom.toRingHom))
  rw [PrimeSpectrum.comap_comp]
  exact (V.torsor.isTorsor.comap_isomAlgebra_surjective T.isTorsor).comp
    (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso i).toRingEquiv).symm.surjective

/-- **A torsor over the ground field is a smooth point.** -/
theorem isSmoothPoint : Prestack.IsSmoothPoint (torsorPrestack k H) x := by
  have := animatedAlgebras.quasicategory k
  let Y := torsorPrestack k H
  let p := torsor k H
  let O := nerveEquiv (p.app _ x)
  let G := Under.forget O
  let f : pullback (nerveMap G) p ⟶ Y.points := pullback.snd _ _
  have sq : IsPullback (pullback.fst _ _) f (nerveMap G) p := IsPullback.of_hasPullback _ _
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  let z₀ : (nerve (Under O) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 O))
  obtain ⟨x₀, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 z₀ x (ComposableArrows.ext₀ rfl)
  have hx₀ : IsStronglyInitial x₀ := by
    intro n σ hσ
    obtain ⟨τ, hτ⟩ := nerve_boundary_extension_of_isInitial (Under.mkIdInitial (X := O)) n
      (σ ≫ pullback.fst _ _) ((congrArg ((pullback.fst (nerveMap G) p).app _) hσ).trans hx₁)
    obtain ⟨l, hl, hl'⟩ := isInitialOver_torsor hx n (σ ≫ f) (τ ≫ nerveMap G)
      (by rw [Category.assoc, ← sq.w, ← Category.assoc, ← hτ, Category.assoc])
      ((congrArg (f.app _) hσ).trans hx₂)
    exact ⟨sq.lift τ l hl'.symm, sq.hom_ext
      (by rw [Category.assoc, sq.lift_fst, hτ]) (by rw [Category.assoc, sq.lift_snd, hl])⟩
  have hf := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
    (leftFibrations_nerveMap_under _)
  refine IsAffineMorphismWith.of_isStronglyInitial Prestack.isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property (f := f)
    ⟨animatedAlgebras.quasicategory k, Y.property,
      MorphismProperty.comp_mem leftHornInclusions.rlp f Y.proj hf Y.property, fun y => ?_⟩
    hf (altSlice.leftFibrations_forget _) hx₀ (HomInitial.isStronglyInitial_identity _)
    ((SSet.yonedaEquiv_const _).trans hx₂.symm)
  obtain ⟨y', e, W, m, hec, hem, hW, he, -⟩ := exists_edge hx y
  obtain ⟨c, hc, hce⟩ := exists_isStronglyInitial_of_universalArrow G sq e hec m hem hW
  exact ⟨c, hc, hce ▸ he.isSmooth⟩

/-- **A torsor over the ground field is a smooth atlas.** -/
theorem isSmoothAtlas : Prestack.IsSmoothAtlas (torsorPrestack k H) fun _ : PUnit.{u + 2} => x := by
  refine ⟨fun _ => isSmoothPoint hx, fun y q => ?_⟩
  obtain ⟨y', e, W, m, -, hem, -, -, hm⟩ := exists_edge hx y
  have hy' : nerveEquiv.symm W.right = (torsor k H).app _ y' := by
    rw [← e.tgt_eq, δ_naturality_apply, hem]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨e', -⟩ := (isInitialOver_torsor hx).exists_edge
    ((nerve.edgeMk W.hom).ofEq (ComposableArrows.ext₀ rfl) hy')
  have hm' : ComposableArrows.mk₁
      (pointMap (animatedAlgebras.piZero k) (torsorPrestack k H).proj e) =
        ComposableArrows.mk₁ m.base := by
    refine (mk₁_homEquiv_map _ e).trans ?_
    rw [← (isPullback_torsor k H).w]
    exact (congrArg ((nerveMap (LocallyTrivialTorsor.forget k H)).app _) hem).trans
      (nerveMap_app_mk₁ _ _)
  exact ⟨PUnit.unit, y', e, e', (congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 1 =>
    Function.Surjective (PrimeSpectrum.comap c.hom.hom.toRingHom)) hm').mpr hm q⟩

omit hx

variable (k H)

/-- **The stack of torsors has affine diagonal.** -/
theorem hasAffineDiagonal : HasAffineDiagonal (torsorPrestack k H).proj := by
  refine hasAffineDiagonal_of_universalPair
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (LocallyTrivialTorsor.forget k H)
    (isPullback_torsor k H) (torsorPrestack k H).property ?_
  rintro ⟨B, P, hP⟩ ⟨B', Q, hQ⟩ w
  obtain rfl : B = B' := w
  have hφ : (LocallyTrivialTorsor.isomHom P Q).hom.toRingHom.Etale :=
    RingHom.etale_algebraMap.2 (P.isTorsor.etale_isomAlgebra Q.isTorsor)
  refine ⟨_, LocallyTrivialTorsor.isomHom P Q, hφ, fun S i => ?_⟩
  obtain ⟨V, s, t, hst, hs, hV⟩ := LocallyTrivialTorsor.exists_universalPair hP hQ i
  exact ⟨V, s, t, hst.trans (Category.id_comp _).symm, hs, fun s' t' h =>
    hV s' t' (h.trans (Category.id_comp _))⟩

/-- **The stack of torsors under an étale group is an Artin stack.** -/
theorem isArtinStack : Prestack.IsArtinStack (torsorPrestack k H) :=
  ⟨isDerivedStack_torsorStack, hasAffineDiagonal k H, PUnit, inferInstance, _,
    isSmoothAtlas (isStronglyInitial_trivialPoint k H)⟩

end torsorPrestack

end DerivedGeometry
