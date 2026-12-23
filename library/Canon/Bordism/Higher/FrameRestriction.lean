/-
Restriction of field theories on bordisms with an (X, E)-structure along the frames of E.
-/
import Canon.Bordism.Higher.FramedAction
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.SingularAction
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Topology.OrthonormalFrameBundle

/-!
# Restriction of field theories along the frames of a vector bundle

An orthonormal frame of a fibre of a vector bundle `E` of rank `n` over `X` is a linear
isometry from `ℝ^n` onto that fibre, so it turns an `n`-framing of a bordism into an
`(X, E)`-structure: the bordism is sent to the base point of the frame, and the framing is
followed by the isometry. A family of frames parametrised by the extended simplex does this
for families of bordisms, parameter by parameter. So the frames of `E` pair with the framed
bordisms into the bordisms with an `(X, E)`-structure, compatibly with all structure maps, and
a field theory `Z` on the latter restricts to a family of framed field theories parametrised
by the space of frames: the frame `b` goes to the framed field theory `M ↦ Z (M, b)`. This is
the map from the bundle of frames to the space of framed field theories through which the
cobordism hypothesis for `(X, E)`-manifolds classifies `Z`; it is equivariant for the
orthogonal group, which rotates the frames and the framings.

## Main definitions

* `HigherBord.frameTotal β`: the family of maps from the trivial bundle over a point to `E`
  given by a family `β` of frames.
* `HigherBord.StableStrTuple.frame β p`: the simplex of tuples of bordisms with an
  `(X, E)`-structure obtained from the simplex `p` of tuples of framed bordisms and the
  simplex `β` of frames.
* `HigherBord.PBordFrGamma.frame E m K`: the resulting map of simplicial sets.
* `HigherBord.PBordStrGamma.restrictFrames Z`: the map from the singular simplices of the
  space of frames of `E` to the space of framed field theories given by a field theory `Z` on
  bordisms with an `(X, E)`-structure.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Bundle

namespace HigherBord

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}
variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The family of linear maps from the trivial bundle with fibre `ℝ^n` over a point to the
bundle `E` given by a family `β` of orthonormal frames of `E` parametrised by the extended
simplex: over the parameter `s` a vector `v` goes to the vector `∑ i, v i • b i` of the fibre
of `E` over the base point of the frame `β s`, where `b` is its basis. -/
noncomputable def frameTotal (β : ExtSimplex l → OrthonormalFrameB n E)
    (p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (β p.1).proj ((β p.1).basis.repr.symm p.2.snd)

/-- The value of the family of a family of frames, as a linear combination of the frame. -/
theorem frameTotal_eq_sum (β : ExtSimplex l → OrthonormalFrameB n E)
    (p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    frameTotal β p = TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (β p.1).proj
      (∑ i, (p.2.snd : EuclideanSpace ℝ (Fin n)) i • (β p.1).basis i) := by
  unfold frameTotal
  rw [OrthonormalBasis.sum_repr_symm]

/-- Rotating the vectors of `ℝ^n` and the frames by the same family of orthogonal matrices
does not change the family of maps of a family of frames. -/
theorem frameTotal_smul_rotateTotal (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (β : ExtSimplex l → OrthonormalFrameB n E) :
    (fun q => frameTotal (fun s => γ s • β s) (q.1, rotateTotal γ q)) = frameTotal β := by
  funext q
  rw [frameTotal_eq_sum, frameTotal_eq_sum]
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (β q.1).proj)
    (sum_mulVec_smul_rotateBasis (γ q.1) (β q.1).basis (WithLp.ofLp q.2.snd))

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A continuous family of orthonormal frames gives a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_frameTotal (β : C(ExtSimplex l, OrthonormalFrameB n E)) :
    IsFibrewiseIso (frameTotal β) := by
  refine ⟨?_, fun s _ => (β s).proj, fun s _ => (β s).basis.repr.symm.toLinearEquiv,
    (OrthonormalFrameB.continuous_proj.comp β.continuous).comp continuous_fst, fun _ => rfl⟩
  have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (Y := ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    (Finset.univ : Finset (Fin n)) (f := fun p => (β p.1).proj)
    ((OrthonormalFrameB.continuous_proj.comp β.continuous).comp continuous_fst)
    (c := fun i p => (p.2.snd : EuclideanSpace ℝ (Fin n)) i)
    (v := fun i p => (β p.1).basis i)
    (fun i _ => (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_snd)))
    (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp
      (β.continuous.comp continuous_fst))
  exact h.congr fun p => (frameTotal_eq_sum β p).symm

namespace StableStrTuple

/-- The simplex of tuples of disjoint bordisms with an `(X, E)`-structure obtained from a
simplex `p` of tuples of framed bordisms and a simplex `β` of orthonormal frames of `E`: the
bordisms are kept, the bordism over the parameter `s` is sent to the base point of the frame
`β s`, and its framing is followed by the isometry `v ↦ ∑ i, v i • b i` from `ℝ^n` onto the
fibre of `E` over that point, where `b` is the basis of `β s`. -/
noncomputable def frame (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin n)) E n d m k l :=
  p.postcomp (frameTotal β) (isFibrewiseIso_frameTotal β)

/-- The structure given by a simplex of frames commutes with the spatial structure maps, the
simplex of frames being reparametrised along the map of extended simplices. -/
theorem frame_spatial (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (f : Fin (l' + 1) →o Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.frame β).spatial f =
      (p.spatial f).frame (β.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) :=
  postcomp_spatial (isFibrewiseIso_frameTotal β) f p

/-- The structure given by a simplex of frames commutes with the simplicial structure maps. -/
theorem frame_reindex (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.frame β).reindex g = (p.reindex g).frame β :=
  postcomp_reindex (isFibrewiseIso_frameTotal β) g p

/-- The structure given by a simplex of frames commutes with the action of pointed maps. -/
theorem frame_gamma (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.frame β).gamma f = (p.gamma f).frame β :=
  postcomp_gamma (isFibrewiseIso_frameTotal β) f p

/-- The structure given by a simplex of frames does not change the underlying bordisms. -/
theorem forget_frame (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.frame β).forget = p.forget :=
  forget_postcomp (isFibrewiseIso_frameTotal β) p

/-- Rotating the framings and the frames by the same simplex of the orthogonal group does
not change the structure that they give. -/
theorem frame_smul_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).frame
        (HigherCat.extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ γ β) =
      p.frame β :=
  (postcomp_postcomp (isFibrewiseIso_rotateTotal γ) (isFibrewiseIso_frameTotal _) p).trans
    (postcomp_congr (frameTotal_smul_rotateTotal γ β) _ _ p)

end StableStrTuple

open HigherCat

variable (E) in
/-- The pairing of the framed bordisms with the frames of `E` into the bordisms with an
`(X, E)`-structure, on the simplicial sets of `K`-simplices of `m`-tuples: an `l`-simplex of
tuples of framed bordisms and an `l`-simplex of frames, a continuous family of orthonormal
frames of `E` parametrised by the extended simplex, go to the tuple of the same bordisms,
the bordism over the parameter `s` being sent to the base point of the frame at `s` with its
framing followed by the isometry of that frame. -/
noncomputable def PBordFrGamma.frame (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n d).obj m).obj K ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) ⟶
      ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K where
  app L := ↾fun p => StableStrTuple.frame p.2 p.1
  naturality L L' θ := by
    ext p
    exact (StableStrTuple.frame_spatial p.2 θ.unop.toOrderHom p.1).symm

/-- The pairing with the frames commutes with the simplicial structure maps. -/
theorem PBordFrGamma.frame_map (m : SegalGamma) {K K' : (Fin d → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') :
    ((PBordFrGamma n d).obj m).map g ▷ _ ≫ PBordFrGamma.frame E m K' =
      PBordFrGamma.frame E m K ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g := by
  ext L p
  exact (StableStrTuple.frame_reindex p.2 (fun i => (g.unop i).toOrderHom) p.1).symm

/-- The pairing with the frames commutes with the maps induced by pointed maps. -/
theorem PBordFrGamma.frame_app {m m' : SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n d).map f).app K ▷ _ ≫ PBordFrGamma.frame E m' K =
      PBordFrGamma.frame E m K ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K := by
  ext L p
  exact (StableStrTuple.frame_gamma p.2 f.hom.toFun p.1).symm

/-- The pairing with the frames does not change when the orthogonal group acts on the
framed bordisms and on the frames. -/
theorem PBordFrGamma.frame_smulApp (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (x : (((PBordFrGamma n d).obj m).obj K).obj c)
    (s : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj c) :
    (PBordFrGamma.frame E m K).app c (smulApp _ _ g x, smulApp _ _ g s) =
      (PBordFrGamma.frame E m K).app c (x, s) :=
  StableStrTuple.frame_smul_rotate g s x

/-- The restriction of a field theory `Z` on bordisms with an `(X, E)`-structure along the
frames of `E`: the map of simplicial sets from the singular simplices of the space of
orthonormal frames of `E` to the space of `n`-framed field theories that sends a frame `b` to
the framed field theory `M ↦ Z (M, b)`, where `(M, b)` is the framed bordism `M` sent to
the base point of `b` with its framing followed by the isometry of `b`; a simplex of frames
goes to the simplex of framed field theories given by the same formula parameter by
parameter. -/
noncomputable def PBordStrGamma.restrictFrames {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) ⟶
      (symmMonoidalFun (PBordFrGamma n n) A).core :=
  symmMonoidalFun.restrict (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) Z

/-- The restriction of a field theory along the frames is equivariant for the orthogonal
group, which acts on the frames and, through the framings, on the framed field theories. -/
theorem PBordStrGamma.isModHom_restrictFrames {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordStrGamma.restrictFrames Z) :=
  symmMonoidalFun.isModHom_restrict _ (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
    (fun m K c g x s => PBordFrGamma.frame_smulApp m K c g x s) Z

end HigherBord
