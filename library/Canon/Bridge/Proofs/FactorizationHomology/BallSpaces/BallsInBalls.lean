import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.Simplices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscsEquivalence

/-!
# Little discs as embeddings of balls in balls

The spaces of rectilinear families of little discs map to the singular simplicial sets of the
spaces of framed embeddings of families of balls in families of balls, a disc going to its affine
embedding of the ball; these maps are weak equivalences.

## Main definitions

* `Canon.RectilinearFamily.toBalls`: the morphisms of balls of a family of little discs;
* `Canon.LittleDiscs.toBallsHom`: the map on spaces of morphisms.

## Main results

* `Canon.LittleDiscs.isWeakEquivalence_toBallsHom`.
-/

noncomputable section

open CategoryTheory Opposite Set Topology Simplicial TopologicalSpace
open scoped unitInterval
open FactorizationHomology (FrFam Piece Emb1 BallMap toInf GLn FramedManifold)

namespace Canon

variable {n l : ℕ} {X Y : SegalGamma}

/-- The coordinates of Euclidean space as those of `ℝ^0 × ℝ^n`. -/
def ballCoord (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 0 → ℝ) × (Fin n → ℝ) :=
  (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 0 → ℝ)).prod
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

theorem ballCoord_injective : Function.Injective (ballCoord n) := fun _ _ h ↦
  (EuclideanSpace.equiv (Fin n) ℝ).injective (congrArg Prod.snd h)

theorem toInf_ballCoord (p : EuclideanSpace ℝ (Fin n)) :
    toInf 0 n (ballCoord n p) = (0, EuclideanSpace.equiv (Fin n) ℝ p) :=
  FactorizationHomology.toInf_zero _

/-- The whole unit ball as a piece is the ball. -/
theorem graph_openPiece_top :
    ((unitBallManifold n).openPiece (ballCoord n) ballCoord_injective ⊤).graph =
      (FramedManifold.ball n).graph := by
  have hvec : ∀ (p : (unitBallManifold n).carrier) (w : Fin n → ℝ),
      EuclideanSpace.equiv (Fin n) ℝ ((unitBallManifold n).frameMap p w) = w := fun p w ↦ by
    have hv : ∀ b, (unitBallManifold n).vec p b = EuclideanSpace.single b 1 := fun _ ↦ rfl
    rw [FramedSubmanifold.frameMap_apply]
    funext a
    simp [hv, Pi.single_apply]
  ext ⟨y, u, w⟩
  constructor
  · intro h
    have hy : y ∈ ((unitBallManifold n).openPiece (ballCoord n) ballCoord_injective ⊤).support :=
      ⟨u, w, h⟩
    obtain ⟨p, hp⟩ :=
      ((unitBallManifold n).openPieceHomeomorph (ballCoord n) ballCoord_injective ⊤).surjective
        ⟨y, hy⟩
    obtain rfl : toInf 0 n (ballCoord n p.1.1) = y := congrArg Subtype.val hp
    obtain rfl := ((unitBallManifold n).mem_openPiece_iff _ _ ⊤ p u w).1 h
    refine FactorizationHomology.mem_graph_ball_iff.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [toInf_ballCoord]
    · rw [toInf_ballCoord]
    · rw [toInf_ballCoord, hvec]
    · rw [toInf_ballCoord]
      change (EuclideanSpace.equiv (Fin n) ℝ).symm (EuclideanSpace.equiv (Fin n) ℝ p.1.1) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact p.1.2
  · intro h
    obtain ⟨⟨hy, hu, rfl⟩, hb⟩ := FactorizationHomology.mem_graph_ball_iff.1 h
    let p : (⊤ : Opens (unitBallManifold n).carrier) :=
      ⟨⟨(EuclideanSpace.equiv (Fin n) ℝ).symm y.2, hb⟩, trivial⟩
    have hy' : y = toInf 0 n (ballCoord n p.1.1) := by
      rw [toInf_ballCoord]
      exact Prod.ext hy ((EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply y.2).symm
    rw [hy']
    refine ((unitBallManifold n).mem_openPiece_iff _ _ ⊤ p u u.2).2 ?_
    rw [toInf_ballCoord, hvec]
    exact Prod.ext hu rfl

/-- The copies of the whole ball as the balls. -/
def tupleBallsHom (n : ℕ) (Y : SegalGamma) :
    (BallDiscs.tuple n Y).pieces (ballCoord n) ballCoord_injective ⟶ SegalGamma.balls n Y :=
  ⟨fun j ↦ Sum.inr ⟨j, Emb1.incl _ _ graph_openPiece_top.subset
      (IsHomeomorph.isOpenEmbedding (isHomeomorph_iff_exists_inverse.2
        ⟨continuous_inclusion _, Set.inclusion (Emb1.support_mono graph_openPiece_top.superset),
          fun _ ↦ rfl, fun _ ↦ rfl, continuous_inclusion _⟩))⟩,
    fun _ _ _ _ _ hne h h' ↦ absurd
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm) hne⟩

/-- The balls as the copies of the whole ball. -/
def ballsTupleHom (n : ℕ) (Y : SegalGamma) :
    SegalGamma.balls n Y ⟶ (BallDiscs.tuple n Y).pieces (ballCoord n) ballCoord_injective :=
  ⟨fun j ↦ Sum.inr ⟨j, Emb1.incl _ _ graph_openPiece_top.superset
      (IsHomeomorph.isOpenEmbedding (isHomeomorph_iff_exists_inverse.2
        ⟨continuous_inclusion _, Set.inclusion (Emb1.support_mono graph_openPiece_top.subset),
          fun _ ↦ rfl, fun _ ↦ rfl, continuous_inclusion _⟩))⟩,
    fun _ _ _ _ _ hne h h' ↦ absurd
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm) hne⟩

/-- The copies of the whole ball and the balls are isomorphic families. -/
def tupleBallsIso (n : ℕ) (Y : SegalGamma) :
    (BallDiscs.tuple n Y).pieces (ballCoord n) ballCoord_injective ≅ SegalGamma.balls n Y where
  hom := tupleBallsHom n Y
  inv := ballsTupleHom n Y
  hom_inv_id := Subtype.ext (funext fun j ↦ congrArg Sum.inr (congrArg (Sigma.mk j)
    (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ one_mul 1))))
  inv_hom_id := Subtype.ext (funext fun j ↦ congrArg Sum.inr (congrArg (Sigma.mk j)
    (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ one_mul 1))))

namespace RectilinearFamily

variable (f : RectilinearFamily n X Y l)

/-- The affine map of the ball of a disc with a target at a point of the simplex. -/
def ballMap (i : Fin X.card) (j : Fin Y.card) (h : f.map.toFun i = some j)
    (s : TopologicalSimplex l) : BallMap n :=
  ⟨(f.centre i s, f.radius i s), f.radius_pos i s, f.inside i s (by simp [h])⟩

theorem continuous_ballMap (i : Fin X.card) (j : Fin Y.card) (h : f.map.toFun i = some j) :
    Continuous (f.ballMap i j h) :=
  ((f.centre i).continuous.prodMk (f.radius i).continuous).subtype_mk _

open scoped Classical in
/-- The affine embeddings of a ball in the balls of the target. -/
def ballEmb (i : Fin X.card) (s : TopologicalSimplex l) (j : Fin Y.card) :
    Option (Emb1 ((SegalGamma.balls n X).piece i) ((SegalGamma.balls n Y).piece j)) :=
  if h : f.map.toFun i = some j then some (Emb1.ballAffine (f.ballMap i j h s)) else none

theorem ballEmb_eq (i : Fin X.card) (s : TopologicalSimplex l) (j : Fin Y.card)
    (h : f.map.toFun i = some j) :
    f.ballEmb i s j = some (Emb1.ballAffine (f.ballMap i j h s)) :=
  dif_pos h

/-- The morphism of families of balls of a family of little discs at a point. -/
def toBalls (s : TopologicalSimplex l) : SegalGamma.balls n X ⟶ SegalGamma.balls n Y :=
  ⟨fun i ↦ FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) (f.map.toFun i) (f.ballEmb i s),
    FrFam.Slot.isDisjoint_ofOption _ _ fun i i' j ε ε' hne hi hi' hε hε' ↦ by
      rw [f.ballEmb_eq i s j hi] at hε
      rw [f.ballEmb_eq i' s j hi'] at hε'
      obtain rfl := Option.some.inj hε
      obtain rfl := Option.some.inj hε'
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      rw [Emb1.ballAffine_map_apply, Emb1.ballAffine_map_apply] at hq
      have he := congrArg Subtype.val
        ((FactorizationHomology.ballHomeomorph n).injective hq)
      rw [BallMap.apply_coe, BallMap.apply_coe] at he
      change f.centre i' s + f.radius i' s • _ = f.centre i s + f.radius i s • _ at he
      have hsep := f.separated i i' s hne (by simp [hi]) (hi.trans hi'.symm)
      set x := (FactorizationHomology.ballHomeomorph n).symm p
      set y := (FactorizationHomology.ballHomeomorph n).symm q
      have h₁ : dist (f.centre i s) (f.centre i s + f.radius i s • x.1) < f.radius i s := by
        rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i s)]
        nlinarith [f.radius_pos i s, mem_ball_zero_iff.1 x.2]
      have h₂ : dist (f.centre i' s + f.radius i' s • y.1) (f.centre i' s) < f.radius i' s := by
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i' s)]
        nlinarith [f.radius_pos i' s, mem_ball_zero_iff.1 y.2]
      rw [he] at h₂
      linarith [dist_triangle (f.centre i s) (f.centre i s + f.radius i s • x.1)
        (f.centre i' s)]⟩

theorem continuous_toBalls : Continuous f.toBalls := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  rcases h : f.map.toFun i with _ | j
  · exact continuous_const.congr fun s ↦ rfl
  · refine ((continuous_inr (X := PUnit.{1}) (Y := Σ j, Emb1 ((SegalGamma.balls n X).piece i)
        ((SegalGamma.balls n Y).piece j))).comp ((@continuous_sigmaMk _
        (fun j' ↦ Emb1 ((SegalGamma.balls n X).piece i) ((SegalGamma.balls n Y).piece j')) _ j).comp
      (Emb1.continuous_ballAffine.comp (f.continuous_ballMap i j h)))).congr fun s ↦ ?_
    exact (FrFam.Slot.ofOption_some_of_eq_some (Y := SegalGamma.balls n Y) (e := f.ballEmb i s)
      (f.ballEmb_eq i s j h)).symm

/-- The morphisms of balls are those of the families of embeddings of the discs. -/
theorem toBalls_eq (s : TopologicalSimplex l) :
    f.toBalls s = (BallDiscs.ofRectilinear f).toContinuous.homAt (ballCoord n)
      ballCoord_injective s ≫ (tupleBallsIso n Y).hom := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have hmap : (BallDiscs.ofRectilinear f).toContinuous.map.toFun i = f.map.toFun i :=
    congrArg (fun m : X ⟶ Y ↦ m.toFun i) (BallDiscs.map_ofRectilinear f)
  rw [FrFam.comp_val]
  rcases h : f.map.toFun i with _ | j
  · rw [ContinuousDiscs.homAt_eq_inl _ _ _ i s (hmap.trans h)]
    exact congrArg (fun o ↦ FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) o (f.ballEmb i s)) h
  · rw [ContinuousDiscs.homAt_eq_inr _ _ _ i s j (hmap.trans h)]
    refine ((congrArg (fun o ↦ FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) o (f.ballEmb i s))
      h).trans (FrFam.Slot.ofOption_some_of_eq_some (Y := SegalGamma.balls n Y)
        (e := f.ballEmb i s) (f.ballEmb_eq i s j h))).trans ?_
    refine congrArg Sum.inr (congrArg (Sigma.mk j) (Emb1.ext (ContinuousMap.ext fun p ↦ ?_)
      (ContinuousMap.ext fun ⟨p, t⟩ ↦ ?_)))
    · refine Subtype.ext ?_
      show ((FactorizationHomology.ballHomeomorph n) _ : FactorizationHomology.Inf n) =
        toInf 0 n (ballCoord n _)
      rw [FactorizationHomology.ballHomeomorph_coe, toInf_ballCoord]
      exact congrArg (fun z ↦ ((0 : ℕ → ℝ), EuclideanSpace.equiv (Fin n) ℝ z))
        (BallDiscs.toFun_ofRectilinear f i
          (by rw [BallDiscs.map_ofRectilinear, h]; exact Option.some_ne_none j) _ s).symm
    · refine Eq.trans ?_ (one_mul _).symm
      refine Units.ext (ContinuousLinearMap.ext fun v ↦ ?_)
      rw [Emb1.ballAffine_path_apply, FactorizationHomology.scalarPower_apply,
        FramedDisc.toEmb1_path_apply, FactorizationHomology.matrixUnit_apply]
      refine Eq.trans ?_ (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec v)
        (BallDiscs.homotopy_ofRectilinear f i
          (by rw [BallDiscs.map_ofRectilinear, h]; exact Option.some_ne_none j) _ s t).symm)
      simp [Matrix.smul_mulVec, ballMap]

end RectilinearFamily

namespace LittleDiscs

variable (n X Y)

/-- Little discs as simplices of the spaces of morphisms between families of balls. -/
def toBallsHom : homSpace n X Y ⟶
    TopCat.toSSet.obj (TopCat.of (SegalGamma.balls n X ⟶ SegalGamma.balls n Y)) where
  app K := ↾fun f ↦ (TopCat.toSSetObjEquiv _ K).symm
    ⟨RectilinearFamily.toBalls f, RectilinearFamily.continuous_toBalls f⟩
  naturality _ K' _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    (TopCat.toSSetObjEquiv _ K').injective (ContinuousMap.ext fun _ ↦ rfl)

/-- The spaces of little discs are those of rectilinear families over all maps. -/
def homSpaceIso : homSpace n X Y ≅ BallDiscs.rectilinearSpace n X Y fun _ ↦ True :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun f ↦ ⟨f, trivial⟩
      invFun := fun f ↦ f.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl

/-- Little discs are, up to homotopy, the framed embeddings of balls in balls. -/
theorem isWeakEquivalence_toBallsHom : IsWeakEquivalence (toBallsHom n X Y) := by
  let κ : TopCat.of (SegalGamma.balls n X ⟶
        (BallDiscs.tuple n Y).pieces (ballCoord n) ballCoord_injective) ≅
      TopCat.of (SegalGamma.balls n X ⟶ SegalGamma.balls n Y) :=
    { hom := TopCat.ofHom ⟨fun g ↦ g ≫ (tupleBallsIso n Y).hom,
        (FrFam.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)⟩
      inv := TopCat.ofHom ⟨fun g ↦ g ≫ (tupleBallsIso n Y).inv,
        (FrFam.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun (g : SegalGamma.balls n X ⟶
          (BallDiscs.tuple n Y).pieces (ballCoord n) ballCoord_injective) ↦ by
        show (g ≫ (tupleBallsIso n Y).hom) ≫ (tupleBallsIso n Y).inv = g
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun (g : SegalGamma.balls n X ⟶
          SegalGamma.balls n Y) ↦ by
        show (g ≫ (tupleBallsIso n Y).inv) ≫ (tupleBallsIso n Y).hom = g
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  have hfac : toBallsHom n X Y = (homSpaceIso n X Y).hom ≫
      BallDiscs.ofRectilinearMap n X Y (fun _ ↦ True) ≫
      DiscsInOpens.toContinuousMap _ X (BallDiscs.tuple n Y) (fun _ ↦ True) ≫
      ContinuousDiscs.toHom _ (ballCoord n) ballCoord_injective X _ (fun _ ↦ True) ≫
      TopCat.toSSet.map κ.hom :=
    SSet.hom_ext fun K ↦ ConcreteCategory.hom_ext _ _ fun f ↦
      (TopCat.toSSetObjEquiv _ K).injective (ContinuousMap.ext fun s ↦
        RectilinearFamily.toBalls_eq f s)
  rw [hfac]
  have : IsIso (TopCat.toSSet.map κ.hom) := (TopCat.toSSet.mapIso κ).isIso_hom
  have := ContinuousDiscs.isIso_toHom (unitBallManifold n) (ballCoord n) ballCoord_injective X
    (BallDiscs.tuple n Y)
  exact (IsWeakEquivalence.of_isIso _).comp
    ((BallDiscs.isWeakEquivalence_ofRectilinearMap n X Y _).comp
      ((DiscsInOpens.isWeakEquivalence_toContinuousMap _ X _ _).comp
        ((IsWeakEquivalence.of_isIso _).comp (IsWeakEquivalence.of_isIso _))))

end LittleDiscs

end Canon
