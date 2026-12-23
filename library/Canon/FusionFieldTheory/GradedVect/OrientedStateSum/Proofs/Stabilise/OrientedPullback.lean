/-
Oriented theories pulled back to bordisms with a structure group of rotations.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignClasses
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Oriented theories on structured bordisms

A classifying pair of the rotations gives every frame of its bundle a sign, positive on the frames
of the pair and equivariant. Through it a structured bordism is an oriented one, and an oriented
theory pulled back along it restricts to the same framed theory at all frames of the pair: it is a
theory of the constant fixed point of its positive half.

## Main results

* `FusionFieldTheory.Stabilise.exists_signClasses`: **the sign of a frame.**
* `FusionFieldTheory.Stabilise.isTheoryOfFixedPoint_signPullback`: **the pulled back theory.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism Bundle
open CobordismLow (mapPoint isAdmissible_mapPoint frameFamily stdRestrict)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismGeneral.StructureGroup
open FusionFieldTheory.Extension (Signs frameAt)

noncomputable section

namespace FusionFieldTheory.Stabilise

/-- When a pairing followed by a map of diagrams does not depend on a simplex of parameters, the
restriction along that simplex of a precomposed family is a precomposed family. -/
theorem pair_precomp_app_eq {D : Type} [SmallCategory D] {F F' F'' : D ⥤ SSet.{0}} {S : SSet.{0}}
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) {C : D ⥤ SSet.{0}}
    (α : F' ⟶ F'') (β : F ⟶ F'') {L : SimplexCategoryᵒᵖ} (w : (coherentNat F'' C).obj L)
    (s : S.obj L)
    (h : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (f : L ⟶ c) (x : (F.obj d).obj c),
      (α.app d).app c ((ι d).app c (x, S.map f s)) = (β.app d).app c x) :
    (coherentNat.pair ι hι C).app L ((coherentNat.precomp α C).app L w, s) =
      (coherentNat.precomp β C).app L w := by
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  change pairTwist S Δ[m] (ι σ.left) (SSet.yonedaEquiv.symm s) ≫ α.app σ.left ▷ _ ≫ _ =
    β.app σ.left ▷ _ ≫ _
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  exact h σ.left c (SSet.stdSimplex.objEquiv x.2.2).op x.1

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- **The sign of a frame.** A classifying pair of the rotations gives the frames of its bundle
signs, equivariantly, the positive one at the frames of the pair. -/
theorem exists_signClasses
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    ∃ c : C(OrthonormalFrameB n E, Signs n),
      (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) b, c (g • b) = g • c b) ∧
        ∀ q, c (φ q) = QuotientGroup.mk 1 := by
  classical
  obtain ⟨hpr, -, hφc, hproj, hsmul⟩ := hφ
  have hF : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ)
      (OrthonormalFrameB.proj : OrthonormalFrameB n E → X) :=
    (orthonormalFrameBundle n E).isPrincipalBundle
  have hex : ∀ b : OrthonormalFrameB n E, ∃ z : Matrix.orthogonalGroup (Fin n) ℝ × Q,
      z.1 • φ z.2 = b := fun b => by
    obtain ⟨q, hq⟩ := hpr.surjective b.proj
    obtain ⟨g, hg⟩ := hF.exists_smul_eq (p := φ q) (q := b) ((hproj q).trans hq)
    exact ⟨(g, q), hg⟩
  choose z hz using hex
  have hwd : ∀ (b : OrthonormalFrameB n E) (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : Q),
      g • φ q = b → (QuotientGroup.mk (z b).1 : Signs n) = QuotientGroup.mk g := by
    intro b g q hb
    have hp : pr q = pr (z b).2 := by
      rw [← hproj, ← hproj]
      refine (hF.map_smul g _).symm.trans ((congrArg _ (hb.trans (hz b).symm)).trans
        (hF.map_smul _ _))
    obtain ⟨r, hr⟩ := hpr.exists_smul_eq hp
    have h₁ : g = (z b).1 * Matrix.rotationGroup.inclusion n r := by
      have h₂ : (((z b).1 * Matrix.rotationGroup.inclusion n r)⁻¹ * g) • φ q = φ q := by
        refine (mul_smul _ g (φ q)).trans ((congrArg _ hb).trans (inv_smul_eq_iff.2 ?_))
        exact (hz b).symm.trans ((congrArg _ ((congrArg φ hr.symm).trans (hsmul r q))).trans
          (mul_smul (z b).1 _ (φ q)).symm)
      exact (inv_mul_eq_one.1 (hF.eq_one_of_smul_eq h₂)).symm
    refine QuotientGroup.eq.2 ?_
    rw [h₁, inv_mul_cancel_left]
    exact r.2
  have hcont : Continuous fun b => (QuotientGroup.mk (z b).1 : Signs n) := by
    rw [continuous_iff_continuousAt]
    intro b₀
    obtain ⟨e, hx, -⟩ := hpr b₀.proj
    obtain ⟨e', hx', he'⟩ := hF b₀.proj
    let s : X → Q := fun y => e.toOpenPartialHomeomorph.symm (y, 1)
    have hU : IsOpen (e'.baseSet ∩ e.baseSet) := e'.open_baseSet.inter e.open_baseSet
    have hN : IsOpen (OrthonormalFrameB.proj (n := n) (E := E) ⁻¹'
        (e'.baseSet ∩ e.baseSet)) := hU.preimage hF.continuous
    have hs : ContinuousOn s e.baseSet :=
      e.toOpenPartialHomeomorph.continuousOn_invFun.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => e.mem_target.2 hy
    have hφs : ∀ y ∈ e.baseSet, OrthonormalFrameB.proj (φ (s y)) = y := fun y hy =>
      (hproj _).trans (e.proj_symm_apply' hy)
    have hformula : ∀ b ∈ OrthonormalFrameB.proj (n := n) (E := E) ⁻¹'
        (e'.baseSet ∩ e.baseSet),
        (QuotientGroup.mk (z b).1 : Signs n) =
          QuotientGroup.mk ((e' b).2⁻¹ * (e' (φ (s b.proj))).2) := by
      intro b hb
      have hsrc : φ (s b.proj) ∈ e'.source := e'.mem_source.2 ((hφs _ hb.2).symm ▸ hb.1)
      obtain ⟨g, hg⟩ := hF.exists_smul_eq (p := φ (s b.proj)) (q := b) (hφs _ hb.2)
      refine (hwd b g _ hg).trans (congrArg _ ?_)
      have h := congrArg Prod.snd (he' _ hsrc g).2
      rw [hg] at h
      rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    refine ContinuousOn.continuousAt ?_ (hN.mem_nhds ⟨hx', hx⟩)
    refine ContinuousOn.congr ?_ hformula
    refine QuotientGroup.continuous_mk.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · exact (continuous_snd.comp_continuousOn (e'.continuousOn_toFun.mono fun b hb =>
        e'.mem_source.2 hb.1)).inv
    · refine continuous_snd.comp_continuousOn (e'.continuousOn_toFun.comp
        (hφc.comp_continuousOn (hs.comp hF.continuous.continuousOn fun b hb => hb.2))
        fun b hb => e'.mem_source.2 ?_)
      exact (hφs _ hb.2).symm ▸ hb.1
  refine ⟨⟨fun b => QuotientGroup.mk (z b).1, hcont⟩, fun g b => ?_, fun q => ?_⟩
  · refine (hwd _ (g * (z b).1) (z b).2 ?_).trans rfl
    exact (mul_smul g (z b).1 _).trans (congrArg (g • ·) (hz b))
  · exact hwd _ 1 q (one_smul _ _)

omit [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- Signs of frames on bordisms with a structure are the signs of the frames on bordisms with a
framing. -/
theorem fieldBordMap_frameFamily (c : C(OrthonormalFrameB n E, Signs n))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) b, c (g • b) = g • c b)
    {d : CobordismLow.Local.Index n} {L : SimplexCategoryᵒᵖ}
    (u : C(Canon.TopologicalSimplex L.unop.len, OrthonormalFrameB n E))
    (σ : StructuredFamily (framingStructure n) (Bridge.toCanonGamma.obj d.1).1
      (fun i => (d.2.unop i).len) L.unop) :
    ((fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app d).app L (frameFamily u σ) =
      frameFamily (c.comp u) σ :=
  rfl

omit [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- A framed bordism with the constant structure of a point. -/
theorem toFrames_frameAt_app {P : Type} [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (b : P)
    (d : CobordismLow.Local.Index n) (K : SimplexCategoryᵒᵖ)
    (p : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj K) :
    ((TwoDim.toFrames n ≫ frameAt b).app d).app K p =
      frameFamily (stdRestrict (ContinuousMap.const _ b)) (FramedTuple.toOfDim p) := by
  rw [TwoDim.toFrames, frameAt, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

omit [MulAction (Matrix.rotationGroup n) Q] in
/-- The restriction of a pulled back theory to frames of positive sign is constant. -/
theorem restrictFramesMap_signPullback {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (c : C(OrthonormalFrameB n E, Signs n))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) b, c (g • b) = g • c b)
    (W : (coherentNat (fieldBord (structureClassType n (Signs n))) (Functor.uncurry.obj A)) _⦋0⦌)
    {L : SimplexCategoryᵒᵖ} (f : op ⦋0⦌ ⟶ L) (F : C(ExtSimplex L.unop.len, OrthonormalFrameB n E))
    (hF : ∀ s, c (F s) = QuotientGroup.mk 1) :
    (PBordStrGamma.restrictFramesMap E A).app L
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map f
          ((coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
              (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫
            CobordismLow.strToFieldBord E ≫
              fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)) _).app (op ⦋0⦌) W), F) =
      (symmMonoidalFun (PBordFrGamma n n) A).core.map f
        ((TwoDim.fromFieldModel A).app (op ⦋0⦌)
          ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs n)) _).app (op ⦋0⦌) W)) := by
  let α := fst _ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ CobordismLow.strToFieldBord E ≫
    fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)
  let β := frameAt (n := n) (QuotientGroup.mk 1 : Signs n)
  let R : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)
  let β' : Functor.uncurry.obj (PBordFrGamma n n) ⊗ R ⟶
      fieldBord (structureClassType n (Signs n)) :=
    fst _ R ≫ TwoDim.toFrames n ≫ β
  have key := pair_precomp_app_eq
    (pairKeep (F := Functor.uncurry.obj (PBordFrGamma n n))
      (F' := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) R
      fun d => PBordFrGamma.frame E d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural
      (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)))
    (C := Functor.uncurry.obj A) α β' ((coherentNat _ _).map f W)
    (F : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) : SSet.{0}).obj L)
    fun d K g x => ?_
  · change (coherentNat.pair
        (pairKeep (F := Functor.uncurry.obj (PBordFrGamma n n))
          (F' := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) R
          fun d => PBordFrGamma.frame E d.1 d.2)
        (pairKeep_natural _ (symmMonoidalFun.pairing_natural
          (fun m _ _ g => PBordFrGamma.frame_map m g)
          (fun _ _ f K => PBordFrGamma.frame_app f K))) (Functor.uncurry.obj A)).app L
        ((coherentNat _ _).map f ((coherentNat.precomp α _).app (op ⦋0⦌) W), _) =
      (coherentNat _ _).map f ((coherentNat.precomp (fst _ R ≫ TwoDim.toFrames n) _).app (op ⦋0⦌)
        ((coherentNat.precomp β _).app (op ⦋0⦌) W))
    have hα := NatTrans.naturality_apply (coherentNat.precomp α (Functor.uncurry.obj A)) f W
    have hβ := NatTrans.naturality_apply (coherentNat.precomp β' (Functor.uncurry.obj A)) f W
    have hc₁ : coherentNat.precomp β' (Functor.uncurry.obj A) =
        coherentNat.precomp β (Functor.uncurry.obj A) ≫
          coherentNat.precomp (fst _ R ≫ TwoDim.toFrames n) _ :=
      (congrArg (coherentNat.precomp · (Functor.uncurry.obj A))
        (Category.assoc (fst _ R) _ β).symm).trans (coherentNat.precomp_comp _ _ _)
    rw [hc₁] at hβ key
    rw [hα] at key
    exact key.trans hβ
  · refine (congrArg (fun p => ((fieldBordMap (mapPoint c hc)
      (isAdmissible_mapPoint c hc)).app d).app K p)
        (CobordismLow.strToFields_frame (a := K.unop)
          ((ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).map g F)
          x.1)).trans ((fieldBordMap_frameFamily c hc _ _).trans ?_)
    have hu : c.comp (stdRestrict ((ContinuousMap.yonedaPresheaf extSimplexTop
        (OrthonormalFrameB n E)).map g F)) =
        stdRestrict (ContinuousMap.const _ (QuotientGroup.mk 1 : Signs n)) :=
      ContinuousMap.ext fun _ => hF _
    exact (congrArg (fun u => frameFamily (n := n) u (FramedTuple.toOfDim x.1)) hu).trans
      (toFrames_frameAt_app (QuotientGroup.mk 1 : Signs n) d K x.1).symm

/-- **The pulled back theory.** An oriented theory pulled back along equivariant signs, positive
at the frames of a classifying pair, is a theory of the constant fixed point of its positive
half. -/
theorem isTheoryOfFixedPoint_signPullback {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    [ContinuousSMul (Matrix.rotationGroup n) Q]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (c : C(OrthonormalFrameB n E, Signs n))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1)
    (W : (coherentNat (fieldBord (structureClassType n (Signs n))) (Functor.uncurry.obj A)) _⦋0⦌)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌)
    (hb : b.1 = Functor.HomObj.ofNatTrans (SSet.const ((TwoDim.fromFieldModel A).app (op ⦋0⦌)
      ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs n)) _).app (op ⦋0⦌) W)))) :
    PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion n) E hφ
      ((coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫
        CobordismLow.strToFieldBord E ≫
          fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)) _).app (op ⦋0⦌) W) b := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  obtain ⟨v⟩ := nonempty_homotopyFixedPoints_extSing (G := Matrix.rotationGroup n)
    hφ.2.1.1 hφ.2.1.2
  refine ⟨v, congrArg SSet.π₀.mk (Subtype.ext ?_)⟩
  rw [hb]
  refine Functor.HomObj.ext (funext fun L => funext fun f => ?_)
  ext e
  refine (restrictFramesMap_signPullback c hc W f
    (ContinuousMap.comp ⟨φ, hφ.2.2.1⟩ _) fun _ => hcq _).trans ?_
  exact congrArg (fun g => (symmMonoidalFun (PBordFrGamma n n) A).core.map g _)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

end FusionFieldTheory.Stabilise
