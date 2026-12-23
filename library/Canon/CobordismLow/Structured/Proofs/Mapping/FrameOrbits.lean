import Canon.Bordism.Higher.FrameEvaluation
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitPairing

/-!
# Frames and framed bordisms modulo the orthogonal group

The pairs of a simplex of frames of a bundle and a simplex of framed bordisms, modulo the
simplices of the orthogonal group, map to the bordisms with the tangential structure of the
bundle. Restriction of field theories along the frames is precomposition with this map, so it is
a weak equivalence as soon as the map is local.

## Main definitions

* `CobordismLow.frameOrbits E`: the diagram of orbits.
* `CobordismLow.frameOrbitsToBord E`: its map to the bordisms with an `(X, E)`-structure.
* `CobordismLow.restrictionAt E C k`: restriction along the frames at a multi-index `k`.

## Main results

* `CobordismLow.isWeakEquivalence_restrictionAt_iff`: it is a weak equivalence exactly when
  precomposition with the map of orbits, multiplied by the walking cell, is one.
* `CobordismLow.isWeakEquivalence_evalFrames_iff`: at the multi-index zero, restriction
  along the frames is precomposition with the map of orbits.
* `CobordismLow.isLocal_frameOrbitsToBord_iff`: the map of orbits is local exactly when restriction
  along the frames is a weak equivalence into every target.
* `CobordismLow.isWeakEquivalence_evalFrames_of_isLocal`: restriction along the frames
  is a weak equivalence when the map of orbits is local.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord

namespace CobordismLow

namespace PairOrbit

universe u

variable {D : Type} [SmallCategory D] {G : SSet.{u}} [GrpObj G] {F : D ⥤ SSet.{u}}
  {S : SSet.{u}} [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
  [ModObj G S] {F' : D ⥤ SSet.{u}} (R : D ⥤ SSet.{u})

/-- An invariant natural pairing curried is precomposition with the map out of the orbits,
followed by the comparison with the equivariant maps. -/
theorem curry_pair (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (C : D ⥤ SSet.{u}) :
    letI := coherentNat.modObj G F C
    equivariantHom.curry G (coherentNat.pair ι hι C) (coherentNat.pair_smulApp G ι hι hinv C) =
      coherentNat.precomp (desc ι hι hinv) C ≫ toEquivariant G F S C := by
  ext q φ
  rfl

/-- A further diagram is carried through the orbits unchanged. -/
def keepMap :
    letI : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d => tensorLeftModObj G (F.obj d) (R.obj d)
    haveI : ∀ (d d' : D) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
      fun _ _ f => isModHom_tensorHom G _ (F.map f) (R.map f)
    diagram G (F ⊗ R) S ⟶ diagram G F S ⊗ R :=
  letI : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d => tensorLeftModObj G (F.obj d) (R.obj d)
  haveI : ∀ (d d' : D) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
    fun _ _ f => isModHom_tensorHom G _ (F.map f) (R.map f)
  desc (pairKeep R (pairing G F S)) (pairKeep_natural R (pairing_natural G F S))
    fun d c g x s => Prod.ext (pairing_invariant G F S d c g (Prod.fst x) s) rfl

/-- Carrying a diagram through the orbits is an isomorphism. -/
theorem isIso_keepMap :
    letI : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d => tensorLeftModObj G (F.obj d) (R.obj d)
    haveI : ∀ (d d' : D) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
      fun _ _ f => isModHom_tensorHom G _ (F.map f) (R.map f)
    IsIso (keepMap (G := G) (F := F) (S := S) R) := by
  let _ : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d => tensorLeftModObj G (F.obj d) (R.obj d)
  have _ : ∀ (d d' : D) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
    fun _ _ f => isModHom_tensorHom G _ (F.map f) (R.map f)
  have : ∀ d, IsIso ((keepMap (G := G) (F := F) (S := S) R).app d) := fun d => by
    have : ∀ c, IsIso (((keepMap (G := G) (F := F) (S := S) R).app d).app c) := fun c => by
      refine (isIso_iff_bijective _).2
        ⟨fun v w h => ?_, fun z => ?_⟩
      · obtain ⟨⟨⟨x, r⟩, s⟩, rfl⟩ := Quot.exists_rep v
        obtain ⟨⟨⟨x', r'⟩, s'⟩, rfl⟩ := Quot.exists_rep w
        obtain ⟨h₁, rfl⟩ : Quot.mk (Rel G F S d c) (x, s) = Quot.mk (Rel G F S d c) (x', s') ∧
          r = r' := Prod.ext_iff.1 h
        let g : Quot (Rel G F S d c) → Quot (Rel G (F ⊗ R) S d c) :=
          Quot.map (fun y => ((y.1, r), y.2)) fun y _ ⟨a, ha⟩ => ⟨a, by subst ha; rfl⟩
        exact congrArg g h₁
      · obtain ⟨q, r⟩ := z
        induction q using Quot.ind with
        | _ y => exact ⟨Quot.mk _ ((y.1, r), y.2), rfl⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end PairOrbit

section Frames

universe u in
/-- Precomposition with an isomorphism of source diagrams is an isomorphism. -/
theorem isIso_precomp {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) [IsIso α]
    (G : D ⥤ SSet.{u}) : IsIso (coherentNat.precomp α G) :=
  ⟨coherentNat.precomp (inv α) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The orthogonal group acts on every value of the diagram of framed bordisms. -/
noncomputable abbrev framedBordModObj (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        ((Functor.uncurry.obj (PBordFrGamma n n)).obj d) :=
  PBordFrGamma.modObj n n d.1 d.2

attribute [local instance] framedBordModObj

/-- The maps of the diagram of framed bordisms are equivariant. -/
theorem framedBordIsModHom (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    IsModHom
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        ((Functor.uncurry.obj (PBordFrGamma n n)).map f) :=
  inferInstanceAs (IsModHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (((PBordFrGamma n n).map f.1).app d.2 ≫ ((PBordFrGamma n n).obj d'.1).map f.2))

attribute [local instance] framedBordIsModHom

/-- The orbits of the pairs of a framed bordism and a frame under the orthogonal group. -/
noncomputable def frameOrbits : Local.Diagram n :=
  PairOrbit.diagram
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (Functor.uncurry.obj (PBordFrGamma n n))
    (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E))

/-- The pairing of framed bordisms and frames, as a natural pairing of diagrams. -/
theorem framePairing_natural (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    (Functor.uncurry.obj (PBordFrGamma n n)).map f ▷ _ ≫ PBordFrGamma.frame E d'.1 d'.2 =
      PBordFrGamma.frame E d.1 d.2 ≫
        (Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f :=
  symmMonoidalFun.pairing_natural (fun m _ _ g => PBordFrGamma.frame_map m g)
    (fun _ _ f K => PBordFrGamma.frame_app f K) d d' f

/-- A frame turns a framed bordism into a bordism with an `(X, E)`-structure, compatibly with
the rotations: the map out of the orbits. -/
noncomputable def frameOrbitsToBord :
    frameOrbits E ⟶ Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) :=
  PairOrbit.desc (fun d => PBordFrGamma.frame E d.1 d.2) (framePairing_natural E)
    fun d c g x s => PBordFrGamma.frame_smulApp d.1 d.2 c g x s

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : (Fin n → SimplexCategory)ᵒᵖ)

/-- The walking cell of a multi-index, as a diagram on the indices. -/
abbrev cellDiagram : Local.Diagram n :=
  CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{0} n).obj k.unop

/-- The restriction along the frames of the cells of a multi-index of field theories, to
equivariant maps into the cells of that multi-index of framed field theories. -/
noncomputable def restrictionAt :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).obj k ⟶
      (equivariantHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E))
        ((symmMonoidalFun (PBordFrGamma n n) C).obj k)).toSSet :=
  letI : ∀ d, ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Functor.uncurry.obj (PBordFrGamma n n) ⊗ cellDiagram k).obj d) :=
    fun d => tensorLeftModObj
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (((PBordFrGamma n n).obj d.1).obj d.2) _
  haveI : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          ((Functor.uncurry.obj (PBordFrGamma n n) ⊗ cellDiagram k).map f) :=
    fun _ _ f => isModHom_tensorHom
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _
        ((Functor.uncurry.obj (PBordFrGamma n n)).map f) _
  equivariantHom.curry
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (coherentNat.pair
      (pairKeep (F := Functor.uncurry.obj (PBordFrGamma n n))
        (F' := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (cellDiagram k) fun d => PBordFrGamma.frame E d.1 d.2)
      (pairKeep_natural _ (framePairing_natural E)) (Functor.uncurry.obj C))
    (coherentNat.pair_smulApp
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ _
      (fun d c g x s => by
        refine Prod.ext ?_ rfl
        exact PBordFrGamma.frame_smulApp (E := E) d.1 d.2 c g (Prod.fst x) s)
      (Functor.uncurry.obj C))

/-- Restriction at a multi-index is a weak equivalence exactly when precomposition with the map
of orbits times the walking cell is one. -/
theorem isWeakEquivalence_restrictionAt_iff :
    IsWeakEquivalence (restrictionAt E C k) ↔ IsWeakEquivalence (coherentNat.precomp
      (frameOrbitsToBord E ▷ cellDiagram k) (Functor.uncurry.obj C)) := by
  let _ : ∀ d, ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Functor.uncurry.obj (PBordFrGamma n n) ⊗ cellDiagram k).obj d) :=
    fun d => tensorLeftModObj
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (((PBordFrGamma n n).obj d.1).obj d.2) _
  have _ : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          ((Functor.uncurry.obj (PBordFrGamma n n) ⊗ cellDiagram k).map f) :=
    fun _ _ f => isModHom_tensorHom
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _
        ((Functor.uncurry.obj (PBordFrGamma n n)).map f) _
  let S := ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E)
  let ι := pairKeep (F := Functor.uncurry.obj (PBordFrGamma n n))
    (F' := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
    (S := S) (cellDiagram k) fun d => PBordFrGamma.frame E d.1 d.2
  let Φ := PairOrbit.desc ι (pairKeep_natural _ (framePairing_natural E))
    (fun d c g x s => Prod.ext (PBordFrGamma.frame_smulApp d.1 d.2 c g (Prod.fst x) s) rfl :
      ∀ d c (g :
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c) x
          (s : S.obj c),
        (ι d).app c (smulApp
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x,
            smulApp
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) S g s)
                = (ι d).app c (x, s))
  have hΦ : Φ = PairOrbit.keepMap (G :=
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) (S := S)
      (cellDiagram k) ≫
      frameOrbitsToBord E ▷ cellDiagram k := by
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind
    rfl
  have e : restrictionAt E C k = coherentNat.precomp Φ (Functor.uncurry.obj C) ≫
      PairOrbit.toEquivariant
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ S
          (Functor.uncurry.obj C) := PairOrbit.curry_pair ι _ _ _
  have hkeep : IsIso (PairOrbit.keepMap (G :=
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) (F :=
      Functor.uncurry.obj (PBordFrGamma n n))
      (S := S) (cellDiagram k)) := PairOrbit.isIso_keepMap _
  have hT := PairOrbit.isIso_toEquivariant (G :=
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (F := Functor.uncurry.obj (PBordFrGamma n n) ⊗ cellDiagram k) (S := S)
    (C := Functor.uncurry.obj C)
  have hK := isIso_precomp (PairOrbit.keepMap (G :=
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (F := Functor.uncurry.obj (PBordFrGamma n n)) (S := S) (cellDiagram k))
    (Functor.uncurry.obj C)
  have hT' := @isWeakEquivalence_of_isIso _ _ _ hT
  have hK' := @isWeakEquivalence_of_isIso _ _ _ hK
  refine e ▸ hΦ ▸ ?_
  erw [coherentNat.precomp_comp]
  exact ⟨fun h => hK'.of_comp_right (hT'.of_comp_right h), fun h => (h.comp hK').comp hT'⟩

/-- The cells of multi-index zero form a point at every index. -/
theorem isIso_fst_cellDiagram_zero {n : ℕ} (Y : Local.Diagram n) :
    IsIso (CartesianMonoidalCategory.fst Y (cellDiagram (op (zeroIndex n)))) := by
  have hsub : ∀ (d : Local.Index n) (c : SimplexCategoryᵒᵖ) (r r' :
      ((cellDiagram (op (zeroIndex n))).obj d).obj c), r = r' := by
    intro d c ⟨r⟩ ⟨r'⟩
    induction r using Quot.ind with
    | _ f => induction r' using Quot.ind with
      | _ f' => exact congrArg ULift.up (congrArg (Quot.mk _)
          (funext fun i => SimplexCategory.isTerminalZero.hom_ext (f i) (f' i)))
  have : ∀ d, IsIso ((CartesianMonoidalCategory.fst Y
      (cellDiagram (op (zeroIndex n)))).app d) := fun d => by
    have : ∀ c, IsIso (((CartesianMonoidalCategory.fst Y
        (cellDiagram (op (zeroIndex n)))).app d).app c) := fun c =>
      (isIso_iff_bijective _).2 ⟨fun v w h => Prod.ext h (hsub d c _ _),
        fun y => ⟨(y, ULift.up (Quot.mk _ (toZero d.2.unop))), rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Restriction along the frames is a weak equivalence exactly when precomposition with the map
of orbits is one. -/
theorem isWeakEquivalence_evalFrames_iff
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ↔ IsWeakEquivalence
      (coherentNat.precomp (frameOrbitsToBord (n := n) E) (Functor.uncurry.obj C)) := by
  let R : Local.Diagram n := cellDiagram (op (zeroIndex n))
  let B := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
  have := isIso_fst_cellDiagram_zero B
  have := isIso_fst_cellDiagram_zero (frameOrbits (n := n) E)
  have e : frameOrbitsToBord E ▷ R = CartesianMonoidalCategory.fst _ R ≫
      frameOrbitsToBord E ≫ inv (CartesianMonoidalCategory.fst B R) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact whiskerRight_fst _ _
  have := isIso_precomp (CartesianMonoidalCategory.fst (frameOrbits E) R)
    (Functor.uncurry.obj C)
  have := isIso_precomp (inv (CartesianMonoidalCategory.fst B R)) (Functor.uncurry.obj C)
  refine (isWeakEquivalence_restrictionAt_iff E C (op (zeroIndex n))).trans ?_
  rw [e, coherentNat.precomp_comp, coherentNat.precomp_comp]
  exact ⟨fun h => (isWeakEquivalence_of_isIso _).of_comp_left
      ((isWeakEquivalence_of_isIso _).of_comp_right h),
    fun h => ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)⟩

/-- The map of orbits is local exactly when restriction along the frames is a weak equivalence
into every target of locality. -/
theorem isLocal_frameOrbitsToBord_iff
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Local.IsLocal (frameOrbitsToBord (n := n) E) ↔
      ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, Local.IsTarget C →
        IsWeakEquivalence (PBordStrGamma.evalFrames n E C) :=
  forall_congr' fun C => imp_congr_right fun _ =>
    (isWeakEquivalence_evalFrames_iff E C).symm

/-- Restriction along the frames is a weak equivalence into every symmetric monoidal complete
target when the map of orbits is local. -/
theorem isWeakEquivalence_evalFrames_of_isLocal
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (h : Local.IsLocal (frameOrbitsToBord (n := n) E)) (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (PBordStrGamma.evalFrames n E C) :=
  (isLocal_frameOrbitsToBord_iff E).1 h C (Local.isTarget_of_isSymmetricMonoidalComplete hC)

end Frames

end CobordismLow
