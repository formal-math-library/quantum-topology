import Canon.Bordism.Higher.Postcompose
import Canon.Lemmas.Topology.OrthonormalFrameBases
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismProgram.BaseChange.Proofs.ClassMap

/-!
# Structured bordisms under a change of base

An isometric map of vector bundles over a map of base spaces sends bordisms with a structure in
the one bundle to bordisms with a structure in the other.  Over a weak homotopy equivalence of
the bases this is a weak equivalence at every index.

## Main definitions

* `CobordismProgram.BaseChange.bundleMap f ι hι`: the map of bordisms of an isometric map of
  bundles.
* `CobordismProgram.BaseChange.frameBundleMap f ι hι`: the map it induces on frames.

## Main results

* `CobordismProgram.BaseChange.isWeakEquivalence_bundleMap`: the invariance.
-/

open CategoryTheory Opposite Set Topology Bundle HigherBord HigherCat

noncomputable section

namespace CobordismProgram.BaseChange

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {E' : Y → Type} [∀ y, NormedAddCommGroup (E' y)] [∀ y, InnerProductSpace ℝ (E' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  (f : C(Y, X)) (ι : ∀ y, E' y ≃ₗᵢ[ℝ] E (f y))

/-- The map of total spaces of a family of linear isometries over a map of bases. -/
def totalMap (z : TotalSpace (EuclideanSpace ℝ (Fin n)) E') :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.proj) (ι z.proj z.snd)

variable (hι : Continuous (totalMap (n := n) f ι))

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E'] in
include hι in
/-- An isometric map of bundles is a family of fibrewise isomorphisms. -/
theorem isFibrewiseIso_totalMap (l : ℕ) :
    IsFibrewiseIso fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n)) E' =>
      totalMap f ι p.2 :=
  ⟨hι.comp continuous_snd, fun _ => f, fun _ y => (ι y).toLinearEquiv,
    f.continuous.comp continuous_snd, fun _ => rfl⟩

/-- The map of structured bordisms of an isometric map of bundles. -/
def bundleMap (hι : Continuous (totalMap (n := n) f ι)) (d : ℕ) :
    PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n d ⟶
      PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            StableStrTuple.postcomp (fun q => totalMap f ι q.2)
              (isFibrewiseIso_totalMap f ι hι L.unop.len) p
          naturality := fun L L' g => by
            ext p : 3
            exact (StableStrTuple.postcomp_spatial (isFibrewiseIso_totalMap f ι hι _)
              g.unop.toOrderHom p).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact (StableStrTuple.postcomp_reindex (isFibrewiseIso_totalMap f ι hι _)
          (fun i => (g.unop i).toOrderHom) p).symm }
  naturality m m' g := by
    ext K L p : 6
    exact (StableStrTuple.postcomp_gamma (isFibrewiseIso_totalMap f ι hι _) g.hom.toFun p).symm

/-- The map of frames of an isometric map of bundles. -/
def frameBundleMap (hι : Continuous (totalMap (n := n) f ι)) :
    C(OrthonormalFrameB n E', OrthonormalFrameB n E) where
  toFun q := OrthonormalFrameB.mk (f q.proj) (q.basis.map (ι q.proj))
  continuous_toFun := OrthonormalFrameB.isInducing_toProd.continuous_iff.2
    ((f.continuous.comp OrthonormalFrameB.continuous_proj).prodMk (continuous_pi fun i =>
      (hι.comp (OrthonormalFrameB.continuous_basis_apply i)).congr fun q =>
        congrArg (TotalSpace.mk (f q.proj)) (OrthonormalBasis.map_apply _ _ _).symm))

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E'] in
/-- The map of frames is equivariant. -/
theorem frameBundleMap_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : OrthonormalFrameB n E') :
    frameBundleMap f ι hι (g • q) = g • frameBundleMap f ι hι q := by
  refine congrArg (OrthonormalFrameB.mk (f q.proj)) (DFunLike.ext _ _ fun j => ?_)
  change (OrthonormalBasis.map (rotateBasis g q.basis) (ι q.proj)) j =
    rotateBasis g (q.basis.map (ι q.proj)) j
  simp [rotateBasis_apply]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E']

/-- The map of bordisms acts on the classes of frames as the map of frames. -/
theorem classAt_postcomp {m l : ℕ} {k : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E' n n m k l)
    (q : (p.postcomp (fun q => totalMap f ι q.2)
      (isFibrewiseIso_totalMap f ι hι l)).forget.toFamily.total)
    (q' : p.forget.toFamily.total) (hq : q.1 = q'.1) :
    CobordismLow.classAt _ q =
      classMap (frameBundleMap f ι hι) (frameBundleMap_smul f ι hι)
        (CobordismLow.classAt p q') := by
  obtain ⟨⟨u, v⟩, β, hx⟩ := CobordismLow.exists_isRepAt p q'.2
  rw [CobordismLow.classAt_eq_of_isRepAt q' ⟨β, hx⟩, classMap_mk]
  refine CobordismLow.classAt_eq_of_isRepAt q ⟨β, fun c => ⟨_, hx c, ?_⟩⟩
  change ((FramedTuple.pointInf q'.1, ∑ j, c j • v j),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f u.proj)
      ((ι u.proj) (∑ j, c j • u.basis j))) =
    ((FramedTuple.pointInf q.1, ∑ j, c j • v j),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f u.proj)
        (∑ j, c j • (u.basis.map (ι u.proj)) j))
  simp [hq]

variable {hι}

include hι in
/-- **Invariance in the base.** An isometric map of bundles over a weak homotopy equivalence
induces a weak equivalence of structured bordisms at every index. -/
theorem isWeakEquivalence_bundleMap (hw : f.IsWeakHomotopyEquiv)
    (d : CobordismLow.Local.Index n) :
    HigherCat.IsWeakEquivalence ((Functor.uncurry.map (bundleMap f ι hι n)).app d) := by
  have h := isWeakEquivalence_fieldBordMap_classMap (frameBundleMap f ι hι)
    (frameBundleMap_smul f ι hι) OrthonormalFrameB.isPrincipalBundle_proj
    OrthonormalFrameB.isPrincipalBundle_proj (f := f) (fun _ => rfl) hw d
  have e : (Functor.uncurry.map (bundleMap f ι hι n)).app d ≫
      (CobordismLow.strToFieldBord E).app d =
        (CobordismLow.strToFieldBord E').app d ≫
          (CobordismLow.Opens.fieldBordMap (classMap (frameBundleMap f ι hι)
            (frameBundleMap_smul f ι hι)) (classMap_isAdmissible _ _)).app d := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Canon.Bordism.StructuredFamily.eq_of_value_eq ?_ fun z hz hz' => ?_
    · exact bordismFamily_toOfDim_injective
        (congrArg StablePBordTuple.toOfDim
          (StableStrTuple.forget_postcomp (isFibrewiseIso_totalMap f ι hι _) p))
    · exact classAt_postcomp f ι hι _ _ _ rfl
  exact IsWeakEquivalence.of_comp_right (CobordismLow.isWeakEquivalence_strToFieldBord d)
    (e ▸ (CobordismLow.isWeakEquivalence_strToFieldBord d).comp h)

end CobordismProgram.BaseChange
