import Canon.Bordism.Higher.ForgetFraming
import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.CoherentPairingPrecomp
import Canon.Topology.ClassifyingReduction.Sanity

/-!
# Tests for the forgetful functor from framed bordisms

* Along an orthonormal frame over a point: the map keeps the bordisms, is injective on the
  simplices of every level, is the pairing of the framed bordisms with the frames of the bundle
  at a constant family, and sends the point with its standard framing to the point with the
  structure of the frame.  Rotating framings and frame together changes nothing, and a path of
  frames gives homotopies between the maps along its ends.
* For the trivial bundle over a point, whose structures are the framings, the map along the
  standard frame is the identity and along another frame it is not; frames over two different
  points of `X`, for instance of the circle, give different maps.
* The forgetful functor to the oriented bordisms keeps the bordisms and sends the framed point to
  the point with the positive frame.  Up to homotopy it depends neither on the point of the
  principal bundle nor on a rotation of the framings, so only the orientation is kept.
* In dimension one, for the point with the trivial line bundle as classifying pair, it is the
  identity of the 1-framed bordisms.
-/

namespace HigherBord

namespace ForgetFramingSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Bundle
open HigherCat HigherCat.NUpleSimplicialSpace

/-! ### The forgetful functor -/

section Forget

variable {n d : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The forgetful functor takes a framed bordism to the same bordism: followed by the map that
forgets the `(X, E)`-structure, it is the map that forgets the framing. -/
theorem forgetFramingAlong_forget (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (d : ℕ) :
    PBordFrGamma.forgetFramingAlong x b d ≫ PBordStrGamma.forget (EuclideanSpace ℝ (Fin n)) E n d =
      PBordFrGamma.forget n d := by
  ext m K L p : 8
  exact StableStrTuple.forget_postcomp (isFibrewiseIso_frameMap x b _) p

/-- On the simplices of every level, the forgetful functor along the frame `b` over `x` is
the pairing of the framed bordisms with the frames of `E`, at the constant family of frames
at `b`. -/
theorem forgetFramingAlong_app_eq_frame (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.forgetFramingAlong x b d).app m).app K).app L p =
      StableStrTuple.frame (ContinuousMap.const _ (OrthonormalFrameB.mk x b)) p :=
  rfl

/-- The forgetful functor is injective on the simplices of every level: a framing is
recovered from the `(X, E)`-structure that it determines, by the inverse of the isometry of
the frame. -/
theorem forgetFramingAlong_app_injective (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((((PBordFrGamma.forgetFramingAlong x b d).app m).app K).app L) := by
  intro p q h
  have hinj : Function.Injective (GraphInf.post (d := d)
      (fun q : ExtSimplex L.unop.len × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => frameMap x b q.2)) := by
    intro z z' hz
    have h1 : z.1 = z'.1 := by
      have := congrArg Prod.fst hz
      exact this
    have h2 : frameMap x b z.2 = frameMap x b z'.2 := by
      have := congrArg Prod.snd hz
      exact this
    have h3 : b.repr.symm z.2.snd = b.repr.symm z'.2.snd := Bundle.TotalSpace.mk_inj.1 h2
    exact Prod.ext h1 (Bundle.TotalSpace.ext (Subsingleton.elim _ _)
      (heq_of_eq (b.repr.symm.injective h3)))
  have h1 : p.1.1 = q.1.1 := congrArg (fun t : StableStrTuple _ E n d _ _ _ => t.1.1) h
  have h2 : ∀ β, GraphInf.post (fun q => frameMap x b q.2) '' p.1.2 β =
      GraphInf.post (fun q => frameMap x b q.2) '' q.1.2 β := fun β =>
    congrArg (fun t : StableStrTuple _ E n d _ _ _ => t.1.2 β) h
  exact Subtype.ext (Prod.ext h1 (funext fun β => hinj.image_injective (h2 β)))

/-- The forgetful functor sends the point with its standard framing to the point with the
`(X, E)`-structure of the frame. -/
theorem forgetFramingAlong_point (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    objMap ((PBordFrGamma.forgetFramingAlong x b n).app (1 : ℕ)) (PBordFrGamma.point n) =
      PBordStrGamma.point x b :=
  StableStrTuple.frame_point (OrthonormalFrameB.mk x b)

/-- Rotating the framings and the frame by the same orthogonal matrix `g` does not change the
structure: the forgetful functor along the frame `g • b` takes a framed bordism with its
framing rotated by `g` to the image of the bordism under the forgetful functor along `b`. -/
theorem forgetFramingAlong_rotate (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (p : (((PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.forgetFramingAlong x (rotateBasis g b) d).app m).app K).app L
        (StableStrTuple.rotate (ContinuousMap.const _ g) p) =
      (((PBordFrGamma.forgetFramingAlong x b d).app m).app K).app L p :=
  StableStrTuple.frame_smul_rotate (ContinuousMap.const _ g)
    (ContinuousMap.const _ (OrthonormalFrameB.mk x b)) p

end Forget

/-! ### The choice of the frame up to homotopy -/

section Choice

variable {n d : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Every constant map of vertex sets maps the extended simplex to one vertex. -/
theorem map_const_eq_vertex {l : ℕ} (i : Fin 2) (s : ExtSimplex l) :
    ExtSimplex.map (fun _ : Fin (l + 1) => i) s = ExtSimplex.vertex i := by
  refine Subtype.ext (funext fun j => ?_)
  simp only [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]
  by_cases h : i = j
  · subst h; simp [s.2]
  · simp [h, Ne.symm h]

/-- **Frames joined by a path give homotopic forgetful functors.**  A path from the frame `b` to
the frame `b'` gives simplicial homotopies, one for every level, from the forgetful functor along
`b` to the one along `b'`, natural in the multi-index and in Segal's category: over the parameter
`t` the bordisms get the structure of the frame at the time `t`. -/
theorem exists_homotopy_forgetFramingAlong_of_path {x x' : X} {b : OrthonormalBasis (Fin n) ℝ (E x)}
    {b' : OrthonormalBasis (Fin n) ℝ (E x')}
    (γ : Path (OrthonormalFrameB.mk x b) (OrthonormalFrameB.mk x' b')) (d : ℕ) :
    ∃ H : ∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).obj m).obj K ⊗ Δ[1] ⟶
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K,
      (∀ m K, SSet.ι₀ ≫ H m K = ((PBordFrGamma.forgetFramingAlong x b d).app m).app K ∧
        SSet.ι₁ ≫ H m K = ((PBordFrGamma.forgetFramingAlong x' b' d).app m).app K) ∧
      (∀ (m : SegalGamma) (K K' : (Fin d → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
        ((PBordFrGamma n d).obj m).map g ▷ _ ≫ H m K' =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g) ∧
      ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).map f).app K ▷ _ ≫ H m' K =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K := by
  let β : C(ExtSimplex 1, OrthonormalFrameB n E) :=
    ⟨fun s => γ.extend (s.1 1),
      γ.continuous_extend.comp ((continuous_apply _).comp continuous_subtype_val)⟩
  let σ : (Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) :=
    SSet.yonedaEquiv.symm β
  have hend : ∀ (i : Fin 2) (L : SimplexCategoryᵒᵖ),
      σ.app L ((SSet.const (X := (Δ[0] : SSet.{0})) (SSet.stdSimplex.obj₀Equiv.symm i)).app L
          ((SSet.stdSimplex.objEquiv).symm (SimplexCategory.const _ _ 0))) =
        ContinuousMap.const _ (γ.extend ((ExtSimplex.vertex i : ExtSimplex 1).1 1)) := by
    intro i L
    refine ContinuousMap.ext fun s => ?_
    exact congrArg (fun s : ExtSimplex 1 => γ.extend (s.1 1)) (map_const_eq_vertex i s)
  refine ⟨fun m K => _ ◁ σ ≫ PBordFrGamma.frame E m K, fun m K => ⟨?_, ?_⟩,
    fun m K K' g => ?_, fun m m' f K => ?_⟩
  · ext L p
    refine (congrArg (fun c => StableStrTuple.frame c p) ((hend 0 L).trans ?_)).trans
      (forgetFramingAlong_app_eq_frame x b m K L p).symm
    exact congrArg (ContinuousMap.const _) (by simp [ExtSimplex.vertex])
  · ext L p
    refine (congrArg (fun c => StableStrTuple.frame c p) ((hend 1 L).trans ?_)).trans
      (forgetFramingAlong_app_eq_frame x' b' m K L p).symm
    exact congrArg (ContinuousMap.const _) (by simp [ExtSimplex.vertex])
  · rw [← whisker_exchange_assoc, PBordFrGamma.frame_map, Category.assoc]
  · rw [← whisker_exchange_assoc, PBordFrGamma.frame_app, Category.assoc]

/-- **The point of the principal bundle does not matter.**  For a classifying pair of a
homomorphism to `O(n)`, for the oriented bordisms the inclusion of `SO(n)`, the forgetful
functors along the frames of any two points of the principal bundle are homotopic. -/
theorem exists_homotopy_forgetFramingAlong_of_isClassifyingReduction
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {G P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
    {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {pr : P → X}
    {φ : P → (orthonormalFrameBundle n E).TotalSpace}
    (h : IsClassifyingReduction χ pr φ) (p q : P) (d : ℕ) :
    ∃ H : ∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).obj m).obj K ⊗ Δ[1] ⟶
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K,
      (∀ m K, SSet.ι₀ ≫ H m K =
          ((PBordFrGamma.forgetFramingAlong (φ p).proj (φ p).basis d).app m).app K ∧
        SSet.ι₁ ≫ H m K =
          ((PBordFrGamma.forgetFramingAlong (φ q).proj (φ q).basis d).app m).app K) ∧
      (∀ (m : SegalGamma) (K K' : (Fin d → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
        ((PBordFrGamma n d).obj m).map g ▷ _ ≫ H m K' =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g) ∧
      ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).map f).app K ▷ _ ≫ H m' K =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K := by
  have : Subsingleton (ZerothHomotopy P) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (x := p)).symm.subsingleton_congr.2 (h.2.1.2 0 p)
  have : PathConnectedSpace P :=
    pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨⟦p⟧⟩, this⟩
  exact exists_homotopy_forgetFramingAlong_of_path
    ((PathConnectedSpace.somePath p q).map h.2.2.1) d

end Choice

/-! ### Framed bordisms as bordisms with a structure: the trivial bundle over a point -/

section Standard

/-- **The standard frame.**  For the trivial bundle with fibre `ℝ^n` over a point, whose
structures are the framings, the forgetful functor along the standard frame is the identity
of the framed bordisms.  In dimension one, where a framing of a bordism is an orientation,
this is the forgetful functor from the 1-framed to the oriented bordisms. -/
theorem forgetFramingAlong_standardFrame (n d : ℕ) :
    PBordFrGamma.forgetFramingAlong PUnit.unit (EuclideanSpace.basisFun (Fin n) ℝ) d =
      𝟙 (PBordFrGamma n d) := by
  ext m K L p : 8
  exact StableStrTuple.frame_standardFrame p

/-- **The frame matters.**  Along the frame `g • e` of the trivial bundle over a point, where
`e` is the standard frame and `g` an orthogonal matrix other than the unit matrix, the
forgetful functor is not the identity of the framed bordisms: it sends the point whose
framing is rotated by `g` to the point with its standard framing. -/
theorem forgetFramingAlong_rotateBasis_ne (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ≠ 1) :
    PBordFrGamma.forgetFramingAlong PUnit.unit
        (rotateBasis g (EuclideanSpace.basisFun (Fin n) ℝ)) n ≠ 𝟙 (PBordFrGamma n n) := by
  intro h
  have h1 := forgetFramingAlong_rotate (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    PUnit.unit (EuclideanSpace.basisFun (Fin n) ℝ) g (1 : ℕ) (op (zeroIndex n)) (op ⦋0⦌)
    (PBordFrGamma.point n)
  rw [h, forgetFramingAlong_standardFrame] at h1
  exact PBordFrGamma.rotate_point_ne n hg h1

/-- In positive dimension the forgetful functor along the opposite of the standard frame is
not the identity.  In dimension one the frames of the line are the standard frame and its
opposite, and the forgetful functors along them are the identity and the reversal of the
orientations. -/
theorem forgetFramingAlong_neg_ne (n : ℕ) (hn : 1 ≤ n) :
    PBordFrGamma.forgetFramingAlong PUnit.unit
        (rotateBasis (-1) (EuclideanSpace.basisFun (Fin n) ℝ)) n ≠ 𝟙 (PBordFrGamma n n) :=
  forgetFramingAlong_rotateBasis_ne n (neg_one_ne_one_orthogonalGroup hn)

end Standard

/-! ### The oriented bordisms -/

section Oriented

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
    Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)

/-- The forgetful functor to the oriented bordisms keeps the bordisms, and it sends the point
with its standard framing to the point with the positive frame. -/
theorem forgetFraming_forget_and_point (q : Q) :
    (∀ d, PBordFrGamma.forgetFraming hφ q d ≫
        PBordStrGamma.forget (EuclideanSpace ℝ (Fin n)) E n d = PBordFrGamma.forget n d) ∧
      objMap ((PBordFrGamma.forgetFraming hφ q n).app (1 : ℕ)) (PBordFrGamma.point n) =
        PBordStrGamma.point (OrthonormalFrameB.proj (φ q)) (OrthonormalFrameB.basis (φ q)) :=
  ⟨fun d => forgetFramingAlong_forget _ _ d, forgetFramingAlong_point _ _⟩

/-- The positive frame does not matter: the forgetful functors of two points of the principal
bundle are joined by homotopies. -/
theorem exists_homotopy_forgetFraming (q q' : Q) (d : ℕ) :
    ∃ H : ∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).obj m).obj K ⊗ Δ[1] ⟶
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K,
      (∀ m K, SSet.ι₀ ≫ H m K = ((PBordFrGamma.forgetFraming hφ q d).app m).app K ∧
        SSet.ι₁ ≫ H m K = ((PBordFrGamma.forgetFraming hφ q' d).app m).app K) ∧
      (∀ (m : SegalGamma) (K K' : (Fin d → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
        ((PBordFrGamma n d).obj m).map g ▷ _ ≫ H m K' =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g) ∧
      ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).map f).app K ▷ _ ≫ H m' K =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K :=
  exists_homotopy_forgetFramingAlong_of_isClassifyingReduction hφ q q' d

/-- Only the orientation of a framing is kept: rotating the framings by a rotation `g` amounts to
moving the point of the principal bundle, so the result is joined by homotopies to the forgetful
functor of the unrotated framing. -/
theorem exists_homotopy_forgetFraming_rotate (g : Matrix.rotationGroup n) (q : Q) (d : ℕ) :
    (∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordFrGamma n d).obj m).obj K).obj L),
      (((PBordFrGamma.forgetFraming hφ (g • q) d).app m).app K).app L
          (StableStrTuple.rotate (ContinuousMap.const _ (g : Matrix.orthogonalGroup (Fin n) ℝ)) p) =
        (((PBordFrGamma.forgetFraming hφ q d).app m).app K).app L p) ∧
    ∃ H : ∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).obj m).obj K ⊗ Δ[1] ⟶
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K,
      (∀ m K, SSet.ι₀ ≫ H m K = ((PBordFrGamma.forgetFraming hφ q d).app m).app K ∧
        SSet.ι₁ ≫ H m K = ((PBordFrGamma.forgetFraming hφ (g • q) d).app m).app K) ∧
      (∀ (m : SegalGamma) (K K' : (Fin d → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
        ((PBordFrGamma n d).obj m).map g ▷ _ ≫ H m K' =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g) ∧
      ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin d → SimplexCategory)ᵒᵖ),
        ((PBordFrGamma n d).map f).app K ▷ _ ≫ H m' K =
          H m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K := by
  refine ⟨fun m K L p => ?_, exists_homotopy_forgetFraming hφ q (g • q) d⟩
  have h := hφ.2.2.2.2 g q
  show (((PBordFrGamma.forgetFramingAlong (OrthonormalFrameB.proj (φ (g • q)))
    (OrthonormalFrameB.basis (φ (g • q))) d).app m).app K).app L _ = _
  rw [h]
  exact forgetFramingAlong_rotate _ _ _ m K L p

end Oriented

/-! ### The oriented bordisms of dimension one -/

/-- **The forgetful functor from the 1-framed to the oriented bordisms of dimension one.**  The
point with the trivial line bundle and its standard frame is a classifying pair of the inclusion
of `SO(1)` in `O(1)`, and the forgetful functor to it is the identity of the 1-framed bordisms:
in dimension one a framing is an orientation. -/
theorem exists_forgetFraming_eq_id (d : ℕ) [MulAction (Matrix.rotationGroup 1) PUnit.{1}] :
    ∃ hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 1 :
        Matrix.rotationGroup 1 →* Matrix.orthogonalGroup (Fin 1) ℝ)
      (fun _ : PUnit.{1} => PUnit.unit.{1})
      (fun _ : PUnit.{1} => (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ) :
        (orthonormalFrameBundle 1
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))).TotalSpace)),
      PBordFrGamma.forgetFraming hφ PUnit.unit d = 𝟙 (PBordFrGamma 1 d) :=
  ⟨ClosedManifoldSanity.isClassifyingReduction_line _, forgetFramingAlong_standardFrame 1 d⟩

/-! ### A structure other than a point: the base point of the frame -/

section BasePoint

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The points with the structures of frames over two different points of `X` are different
bordisms with an `(X, E)`-structure. -/
theorem strPoint_ne_of_ne {x x' : X} (hx : x ≠ x') (b : OrthonormalBasis (Fin n) ℝ (E x))
    (b' : OrthonormalBasis (Fin n) ℝ (E x')) :
    PBordStrGamma.point x b ≠ PBordStrGamma.point x' b' := by
  intro h
  let z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0 :=
    (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩)
  have hz : z ∈ (PBordStrGamma.point x b).1.2 0 :=
    (PBordStrGamma.mem_point_graph x b z).2
      ⟨rfl, fun _ => ⟨by norm_num, by norm_num⟩, rfl, by simp [z]⟩
  rw [h] at hz
  exact hx (congrArg TotalSpace.proj ((PBordStrGamma.mem_point_graph x' b' z).1 hz).2.2.2)

/-- **The forgetful functor depends on the base point of the frame.**  Along frames over two
different points of `X` the forgetful functors from the framed bordisms are different maps:
they send the point with its standard framing to points whose structures lie over the two
different points of `X`. -/
theorem forgetFramingAlong_ne_of_ne {x x' : X} (hx : x ≠ x') (b : OrthonormalBasis (Fin n) ℝ (E x))
    (b' : OrthonormalBasis (Fin n) ℝ (E x')) :
    PBordFrGamma.forgetFramingAlong x b n ≠ PBordFrGamma.forgetFramingAlong x' b' n := by
  intro h
  refine strPoint_ne_of_ne hx b b' ?_
  rw [← forgetFramingAlong_point x b, ← forgetFramingAlong_point x' b', h]

end BasePoint

/-! ### The circle: two points, and two frames over one point -/

section Circle

open Bundle.ClassifyingReductionSanity

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The rotation of the plane by the angle `1` is not the unit matrix. -/
theorem rotation_one_ne_one :
    ClassifyingReductionSanity.rotation (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : Matrix.orthogonalGroup (Fin 2) ℝ =>
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  have h2 : Real.cos 1 = 1 := by simpa [ClassifyingReductionSanity.rotation] using h1
  have h3 := (Real.cos_eq_one_iff_of_lt_of_lt (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.two_le_pi])).mp h2
  exact one_ne_zero h3

/-- **Two points of the circle.**  Along the standard frames over the base point of the
circle and over the class of `1/2`, the forgetful functors from the `2`-framed bordisms to
the bordisms with the structure of the circle are different maps. -/
theorem forgetFramingAlong_circle_ne :
    PBordFrGamma.forgetFramingAlong (E := Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
        (0 : UnitAddCircle) (EuclideanSpace.basisFun (Fin 2) ℝ) 2 ≠
      PBordFrGamma.forgetFramingAlong (E := Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
        ((1 / 2 : ℝ) : UnitAddCircle) (EuclideanSpace.basisFun (Fin 2) ℝ) 2 := by
  refine forgetFramingAlong_ne_of_ne (E := Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
    (fun h => ?_) _ _
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h.symm
  have h2 : (2 * m : ℤ) = 1 := by
    have : (2 : ℝ) * (m : ℝ) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hm
      linarith
    exact_mod_cast this
  omega

end Circle

end ForgetFramingSanity

end HigherBord
