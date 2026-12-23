import Canon.CobordismLurie.FibrewiseAction
import Canon.CobordismLurie.FibrewiseBounded.Sanity
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.CobordismLurie.FibrewiseAction.FramePoint

/-!
# Tests for rotations and frames on fibrewise bounded framed bordisms

Forgetting the action gives back the fibrewise bounded framed bordisms; the inclusion of the
library's bordisms commutes with the rotations and with the pairing with frames.  Both change
graphs value by value and keep intervals and manifolds, also for families without a common bound.
A rotation by a matrix other than the unit moves the included framed point.  Paired with a frame
the included point is the point labelled by it, different frames give different points, a point
rotated by `g` is the point labelled by the frame turned by `g⁻¹`, the standard frame changes
nothing, and rotating a bordism and a frame together changes nothing.
-/

namespace CobordismLurie.FibrewiseActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord
open FamilyExamples

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Forgetting the action gives back the `Γ`-object of fibrewise bounded framed bordisms. -/
theorem mod_comp_forget (n d : ℕ) :
    PBordFrFibGamma.mod n d ⋙ (Functor.whiskeringRight _ _ _).obj
        (Mod.forget (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) =
      PBordFrFibGamma n d :=
  rfl

/-- The instance through which the action is used is that of the functor to module objects. -/
theorem mod_obj_mod (n d : ℕ) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (((PBordFrFibGamma.mod n d).obj m).obj K).mod = PBordFrFibGamma.modObj n d m K :=
  rfl

/-- The inclusion of the library's framed bordisms commutes with rotating the framings. -/
theorem toFib_smul
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((HigherBord.PBordFrGamma n d).obj m).obj K).obj L) :
    (((PBordFrGamma.toFib n d).app m).app K).app L
        ((((HigherBord.PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)) =
      (((PBordFrFibGamma.mod n d).obj m).obj K).mod.smul.app L
        (γ, (((PBordFrGamma.toFib n d).app m).app K).app L p) :=
  Subtype.ext rfl

/-- A family of matrices keeps the intervals and multiplies every value of a framing over the
parameter `s` by the matrix at `s`. -/
theorem mem_smul_graph
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrFibGamma n d).obj m).obj K).obj L) (β : Fin m)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d L.unop.len) :
    ((((PBordFrFibGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)).1.1 = p.1.1 ∧
      (z ∈ ((((PBordFrFibGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 β ↔
        ∃ z' ∈ p.1.2 β, z.1 = z'.1 ∧ z.2 = ⟨PUnit.unit, WithLp.toLp 2
          (((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) from γ)
            z'.1.1.2.2 : Matrix (Fin n) (Fin n) ℝ).mulVec (WithLp.ofLp z'.2.snd))⟩) := by
  refine ⟨rfl, ⟨?_, ?_⟩⟩
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z', hz', rfl, rfl⟩
  · rintro ⟨z', hz', h1, h2⟩
    exact ⟨z', hz', Prod.ext h1.symm h2.symm⟩

/-- Rotating keeps the manifolds. -/
theorem support_smul
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrFibGamma n d).obj m).obj K).obj L) (β : Fin m) :
    GraphInf.support _ _ (((((PBordFrFibGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 β) =
      GraphInf.support _ _ (p.1.2 β) :=
  GraphInf.support_image_post _ _

/-- A matrix other than the unit moves the included framed point. -/
theorem smul_point_ne (n : ℕ) {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ≠ 1) :
    (((PBordFrFibGamma.mod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
        (ContinuousMap.const (ExtSimplex 0) g,
          (((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
            (HigherBord.PBordFrGamma.point n)) ≠
      (((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
        (HigherBord.PBordFrGamma.point n) := fun h =>
  HigherBord.PBordFrGamma.rotate_point_ne n hg (Subtype.ext (congrArg (fun z => z.1) h :))

/-- The action is defined on families without a common bound: for every family of matrices some
such family, rotated, still comes from no bordism of the library. -/
theorem exists_smul_not_toFib {k : Fin d → ℕ}
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin d) ℝ)).obj (op ⦋1⦌)) :
    ∃ q : (((PBordFrFibGamma d d).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)).obj (op ⦋1⦌),
      ∀ p, (((PBordFrGamma.toFib d d).app (1 : ℕ)).app _).app _ p ≠
        (((PBordFrFibGamma.mod d d).obj (1 : ℕ)).obj _).mod.smul.app _ (γ, q) := by
  obtain ⟨q, hq⟩ := FibrewiseBoundedSanity.exists_not_toFib (d := d) (k := k)
  refine ⟨q, fun p hp => ?_⟩
  have h := (FibrewiseBoundedSanity.exists_toFib_eq_iff _).1 ⟨p, hp⟩
  obtain ⟨p', hp'⟩ := (FibrewiseBoundedSanity.exists_toFib_eq_iff q).2 fun β => by
    obtain ⟨C, hC⟩ := h β
    exact ⟨C, fun y hy => hC y (by rw [support_smul]; exact hy)⟩
  exact hq p' hp'

section Frame

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The inclusion of the library's bordisms commutes with the pairing with frames. -/
theorem toFib_frame (p : (((HigherBord.PBordFrGamma n d).obj m).obj K).obj L)
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj L) :
    (((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n d).app m).app K).app L
        ((HigherBord.PBordFrGamma.frame E m K).app L (p, β)) =
      (PBordFrFibGamma.frame E m K).app L
        ((((PBordFrGamma.toFib n d).app m).app K).app L p, β) :=
  Subtype.ext rfl

/-- A family of frames keeps the intervals, sends the bordism over the parameter `s` to the base
point of the frame at `s`, and a value `v` of the framing to the combination `∑ i, v i • b i` of
that frame. -/
theorem mem_frame_graph (p : (((PBordFrFibGamma n d).obj m).obj K).obj L)
    (b : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj L) (β : Fin m)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) E d L.unop.len) :
    ((PBordFrFibGamma.frame E m K).app L (p, b)).1.1 = p.1.1 ∧
      (z ∈ ((PBordFrFibGamma.frame E m K).app L (p, b)).1.2 β ↔
        ∃ z' ∈ p.1.2 β, z.1 = z'.1 ∧
          z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
            ((show C(ExtSimplex L.unop.len, OrthonormalFrameB n E) from b) z'.1.1.2.2).proj
            (∑ i, (z'.2.snd : EuclideanSpace ℝ (Fin n)) i •
              ((show C(ExtSimplex L.unop.len, OrthonormalFrameB n E) from b)
                z'.1.1.2.2).basis i)) := by
  refine ⟨rfl, ⟨?_, ?_⟩⟩
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z', hz', rfl, frameTotal_eq_sum _ _⟩
  · rintro ⟨z', hz', h1, h2⟩
    exact ⟨z', hz', Prod.ext h1.symm ((frameTotal_eq_sum _ _).trans h2.symm)⟩

/-- The pairing with frames keeps the manifolds. -/
theorem support_frame (p : (((PBordFrFibGamma n d).obj m).obj K).obj L)
    (b : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj L) (β : Fin m) :
    GraphInf.support _ _ (((PBordFrFibGamma.frame E m K).app L (p, b)).1.2 β) =
      GraphInf.support _ _ (p.1.2 β) :=
  GraphInf.support_image_post _ _

/-- The included framed point paired with a frame `b` is the included point with the
`(X, E)`-structure of `b`. -/
theorem frame_point (b : OrthonormalFrameB n E) :
    (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b) =
      (((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
          (op (zeroIndex n))).app (op ⦋0⦌) (HigherBord.PBordStrGamma.point b.proj b.basis) :=
  Subtype.ext (congrArg (fun q => q.1) (StableStrTuple.frame_point b) :)

/-- Frames over different base points give different points. -/
theorem frame_point_ne {b b' : OrthonormalFrameB n E} (h : b.proj ≠ b'.proj) :
    (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b) ≠
      (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b') := by
  intro he
  have hz := (HigherBord.PBordFrGamma.mem_point_graph n
    (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩)).2
    ⟨rfl, fun _ => by show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num, rfl, by simp⟩
  obtain ⟨z', -, hz'⟩ := (Set.ext_iff.1 (congrArg (fun q => q.1.2 (0 : Fin 1)) he) _).1
    (show GraphInf.post (frameTotal fun _ => b) _ ∈
      GraphInf.post (frameTotal fun _ => b) '' (HigherBord.PBordFrGamma.point n).1.2 0 from
        ⟨_, hz, rfl⟩)
  exact h (congrArg (fun q => q.2.proj) hz').symm

/-- Over a point the standard frame changes nothing. -/
theorem frame_standardFrame (p : (((PBordFrFibGamma n d).obj m).obj K).obj L) :
    (PBordFrFibGamma.frame (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) m K).app L
        (p, ContinuousMap.const (ExtSimplex L.unop.len) (standardFrame n)) = p :=
  (FibStrTuple.postcomp_congr frameTotal_standardFrame
    (isFibrewiseIso_frameTotal (ContinuousMap.const (ExtSimplex L.unop.len) (standardFrame n)))
    isFibrewiseIso_snd p).trans (FibStrTuple.postcomp_snd p)

/-- Rotating a bordism and the frames by the same matrices changes nothing. -/
theorem frame_smul
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrFibGamma n d).obj m).obj K).obj L)
    (b : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj L) :
    (PBordFrFibGamma.frame E m K).app L (smulApp _ _ γ p, smulApp _ _ γ b) =
      (PBordFrFibGamma.frame E m K).app L (p, b) :=
  PBordFrFibGamma.frame_smulApp m K L γ p b

/-- Pairing with a rotated frame is pairing the inversely rotated bordism. -/
theorem frame_smul_right
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrFibGamma n d).obj m).obj K).obj L)
    (b : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj L) :
    (PBordFrFibGamma.frame E m K).app L (p, smulApp _ _ γ b) =
      (PBordFrFibGamma.frame E m K).app L (smulApp _ _ (invApp _ γ) p, b) := by
  conv_rhs => rw [← frame_smul γ (smulApp _ _ (invApp _ γ) p) b]
  congr 2
  rw [← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]

/-- At a vertex: the included framed point rotated by `g` and paired with a frame `b` is the
point with the structure of the frame `g⁻¹ • b` (Remark 2.4.19). -/
theorem frame_smul_point (g : Matrix.orthogonalGroup (Fin n) ℝ) (b : OrthonormalFrameB n E) :
    (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrFibGamma.mod n n).obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
          (ContinuousMap.const (ExtSimplex 0) g,
            (((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
              (HigherBord.PBordFrGamma.point n)),
          ContinuousMap.const (ExtSimplex 0) b) =
      (((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
          (op (zeroIndex n))).app (op ⦋0⦌)
        (HigherBord.PBordStrGamma.point (g⁻¹ • b).proj (g⁻¹ • b).basis) := by
  rw [← frame_point (g⁻¹ • b)]
  have h := frame_smul (n := n) (m := (1 : ℕ)) (K := op (zeroIndex n)) (L := op ⦋0⦌)
    (ContinuousMap.const (ExtSimplex 0) g)
    ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
      (HigherBord.PBordFrGamma.point n))
    (ContinuousMap.const (ExtSimplex 0) (g⁻¹ • b) :
      (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj (op ⦋0⦌))
  refine Eq.trans (congrArg (fun q => (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app
    (op ⦋0⦌) (_, q)) ?_) h
  exact ContinuousMap.ext fun _ => (smul_inv_smul g b).symm

/-- Different frames, over one base point or over two, give the included framed point different
values: the pairing tells a frame from its rotations and reorderings. -/
theorem frame_point_injective :
    Function.Injective fun b : OrthonormalFrameB n E =>
      (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) b) :=
  PBordFrFibGamma.frame_point_injective

/-- A matrix and its inverse, which is its transpose, turn a frame to different values at the
included framed point unless the matrix squares to the unit. -/
theorem frame_inv_smul_point_ne {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g * g ≠ 1)
    (b : OrthonormalFrameB n E) :
    (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) (g⁻¹ • b)) ≠
      (PBordFrFibGamma.frame E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0) (g • b)) :=
  PBordFrFibGamma.frame_inv_smul_point_ne hg b

end Frame

/-- Over two points the included framed point has two images: its pairings with the standard
bases of the two fibres differ. -/
theorem frame_point_bool_ne (n : ℕ) :
    (PBordFrFibGamma.frame (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) (1 : ℕ)
        (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0)
            (OrthonormalFrameB.mk true (EuclideanSpace.basisFun (Fin n) ℝ))) ≠
      (PBordFrFibGamma.frame (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) (1 : ℕ)
        (op (zeroIndex n))).app (op ⦋0⦌)
        ((((PBordFrGamma.toFib n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
          (HigherBord.PBordFrGamma.point n), ContinuousMap.const (ExtSimplex 0)
            (OrthonormalFrameB.mk false (EuclideanSpace.basisFun (Fin n) ℝ))) :=
  frame_point_ne Bool.noConfusion

end CobordismLurie.FibrewiseActionSanity
