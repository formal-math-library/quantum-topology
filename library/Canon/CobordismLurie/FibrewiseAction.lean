import Canon.CobordismLurie.FibrewiseBounded
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Postcompose
import Canon.Bordism.Higher.FrameRestriction
import Canon.Topology.OrthonormalFrameBundle

/-!
# Rotations and frames on fibrewise bounded framed bordisms

A family of orthogonal matrices over the extended simplex rotates the framings of a family of
fibrewise bounded framed bordisms parameter by parameter, and a family of orthonormal frames of
a bundle `E` over `X` turns it into a family with an `(X, E)`-structure.  Both change the
structure alone, with the formulas of the library's bordisms, so they commute with all structure
maps and with the inclusion of the bordisms that are bounded over whole extended simplices.

## Main definitions

* `CobordismLurie.FibStrTuple.postcomp`: a tuple with its structures followed by a family of
  fibrewise linear isomorphisms of bundles.
* `CobordismLurie.PBordFrFibGamma.mod n d`: the fibrewise bounded framed bordisms with the action
  of the simplicial group of `O(n)`.
* `CobordismLurie.PBordFrFibGamma.frame E m K`: their pairing with the frames of `E` into the
  fibrewise bounded `(X, E)`-bordisms.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Bundle
open HigherBord HigherCat

namespace CobordismLurie

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

namespace FibStrTuple

section Postcompose

variable {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {E : X → Type} {E' : X' → Type} {E'' : X'' → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [∀ x, AddCommGroup (E'' x)] [∀ x, Module ℝ (E'' x)] [∀ x, TopologicalSpace (E'' x)]
  [TopologicalSpace (TotalSpace F'' E'')] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']

/-- The images of the graphs form a tuple again. -/
theorem postcomp_property {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F' E' r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = GraphInf.post Φ '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F' E' (GraphInf.post Φ '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := h β
    obtain ⟨τ, hτI, -, hτG⟩ := σ.exists_postcomp hΦ
    exact ⟨τ, hτI.trans hI, by rw [hτG, hG]⟩
  · show Disjoint (GraphInf.support F' E' _) (GraphInf.support F' E' _)
    rw [GraphInf.support_image_post, GraphInf.support_image_post]
    exact hdisj hββ'

/-- The tuple with the structure of every entry followed by a family `Φ` of fibrewise linear
isomorphisms: the intervals are kept and every graph is replaced by its image. -/
def postcomp (Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E') (hΦ : IsFibrewiseIso Φ)
    (p : FibStrTuple F E n d m k l) : FibStrTuple F' E' n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.post Φ '' p.1.2 β), postcomp_property hΦ p⟩

/-- Following the structures with the identity family changes nothing. -/
theorem postcomp_snd (p : FibStrTuple F E n d m k l) :
    p.postcomp (fun q => q.2) isFibrewiseIso_snd = p :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    Set.image_id' (p.1.2 β)))

/-- The result depends on the family only as a map. -/
theorem postcomp_congr {Φ Φ' : ExtSimplex l × TotalSpace F E → TotalSpace F' E'} (h : Φ = Φ')
    (hΦ : IsFibrewiseIso Φ) (hΦ' : IsFibrewiseIso Φ') (p : FibStrTuple F E n d m k l) :
    p.postcomp Φ hΦ = p.postcomp Φ' hΦ' := by
  subst h
  rfl

/-- Following the structures with two families in turn is following them with the composite. -/
theorem postcomp_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    {Φ' : ExtSimplex l × TotalSpace F' E' → TotalSpace F'' E''} (hΦ : IsFibrewiseIso Φ)
    (hΦ' : IsFibrewiseIso Φ') (p : FibStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).postcomp Φ' hΦ' = p.postcomp (fun q => Φ' (q.1, Φ q)) (hΦ.comp hΦ') :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    Set.image_image (GraphInf.post Φ') (GraphInf.post Φ) (p.1.2 β)))

/-- Changing the structures commutes with the spatial structure maps, the family being
reparametrised along the map of extended simplices. -/
theorem postcomp_spatial {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (f : Fin (m' + 1) → Fin (l + 1)) (p : FibStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).spatial f =
      (p.spatial f).postcomp (fun q => Φ (ExtSimplex.map f q.1, q.2))
        (hΦ.comp_left (ExtSimplex.continuous_map f)) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  ext z
  constructor
  · rintro ⟨z₀, hz₀, hz⟩
    have h1 : z₀.1 = (GraphInf.map f z).1 := congrArg Prod.fst hz
    refine ⟨(z.1, z₀.2), ?_, Prod.ext rfl ?_⟩
    · show GraphInf.map f (z.1, z₀.2) ∈ p.1.2 β
      rwa [show GraphInf.map f (z.1, z₀.2) = z₀ from Prod.ext h1.symm rfl]
    · show Φ (ExtSimplex.map f z.1.1.2.2, z₀.2) = z.2
      rw [show ExtSimplex.map f z.1.1.2.2 = z₀.1.1.2.2 from congrArg (fun y => y.1.2.2) h1.symm]
      exact congrArg Prod.snd hz
  · rintro ⟨z₁, hz₁, rfl⟩
    exact ⟨GraphInf.map f z₁, hz₁, rfl⟩

/-- Changing the structures commutes with the simplicial structure maps. -/
theorem postcomp_reindex {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : FibStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).reindex g = (p.reindex g).postcomp Φ hΦ := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact Set.image_inter_preimage (GraphInf.post Φ) (p.1.2 β)
    {z : GraphInf F' E' d l | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)} |>.symm

/-- Changing the structures commutes with the action of pointed maps. -/
theorem postcomp_gamma {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (f : Fin (m + 1) → Fin (m' + 1)) (p : FibStrTuple F E n d m k l) :
    (p.postcomp Φ hΦ).gamma f = (p.gamma f).postcomp Φ hΦ :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (Set.image_iUnion₂ _ _).symm))

end Postcompose

/-- The tuple of fibrewise bounded framed bordisms with the framing over the parameter `s`
followed by the rotation `v ↦ γ s v` of `ℝ^n`. -/
noncomputable def rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l :=
  p.postcomp (rotateTotal γ) (isFibrewiseIso_rotateTotal γ)

/-- Rotating by the constant family at the unit matrix changes nothing. -/
theorem rotate_one (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.rotate (ContinuousMap.const (ExtSimplex l) 1) = p :=
  (postcomp_congr rotateTotal_one _ isFibrewiseIso_snd p).trans (postcomp_snd p)

/-- Rotating by a pointwise product is rotating twice. -/
theorem rotate_mul (γ γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.rotate (extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') =
      (p.rotate γ').rotate γ :=
  (postcomp_congr (rotateTotal_mul γ γ') _
    ((isFibrewiseIso_rotateTotal γ').comp (isFibrewiseIso_rotateTotal γ)) p).trans
    (postcomp_postcomp _ _ p).symm

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The tuple of fibrewise bounded `(X, E)`-bordisms given by a tuple of framed ones and a family
`β` of frames: the bordism over the parameter `s` goes to the base point of `β s`, and its
framing is followed by the isometry of that frame. -/
noncomputable def frame (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    FibStrTuple (EuclideanSpace ℝ (Fin n)) E n d m k l :=
  p.postcomp (frameTotal β) (isFibrewiseIso_frameTotal β)

/-- Rotating the framings and the frames by the same family of matrices gives the same
structure. -/
theorem frame_smul_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (p : FibStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    (p.rotate γ).frame
        (extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ γ β) =
      p.frame β :=
  (postcomp_postcomp (isFibrewiseIso_rotateTotal γ) (isFibrewiseIso_frameTotal _) p).trans
    (postcomp_congr (frameTotal_smul_rotateTotal γ β) _ _ p)

end FibStrTuple

/-- The action of the orthogonal group `O(n)` on the `Γ`-object of fibrewise bounded framed
bordisms, as a functor to module objects over the simplicial group of `O(n)`: an `l`-simplex of
the group, a continuous family `γ` of orthogonal matrices over the extended simplex, keeps the
bordisms of an `l`-simplex of tuples and follows the framing over the parameter `s` by the
rotation `v ↦ γ s v` of `ℝ^n`.  The maps of multi-indices and of pointed sets act as in
`CobordismLurie.PBordFrFibGamma`.

See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the action is given on the uncompleted Γ-object that Bord^fr_n completes, in the model with bounded members; as for the library's framed bordisms g follows a framing with v ↦ g v, parameter by parameter; the action on field theories is a separate definition. -/
noncomputable def PBordFrFibGamma.mod (n d : ℕ) :
    SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)) where
  obj m :=
    { obj := fun K =>
        { X := ((PBordFrFibGamma n d).obj m).obj K
          mod :=
            { smul :=
                { app := fun L => ↾fun p => FibStrTuple.rotate p.1 p.2
                  naturality := fun L L' θ => by
                    ext p
                    exact (FibStrTuple.postcomp_spatial (isFibrewiseIso_rotateTotal p.1)
                      θ.unop.toOrderHom p.2).symm }
              one_smul := by
                ext L p
                exact FibStrTuple.rotate_one p.2
              mul_smul := by
                ext L p
                exact FibStrTuple.rotate_mul p.1.1 p.1.2 p.2 } }
      map := fun g => Mod.Hom.mk' (((PBordFrFibGamma n d).obj m).map g) (by
        ext L p
        exact FibStrTuple.postcomp_reindex (isFibrewiseIso_rotateTotal p.1)
          (fun i => (g.unop i).toOrderHom) p.2)
      map_id := fun K => Mod.hom_ext _ _ (((PBordFrFibGamma n d).obj m).map_id K)
      map_comp := fun g h => Mod.hom_ext _ _ (((PBordFrFibGamma n d).obj m).map_comp g h) }
  map f :=
    { app := fun K => Mod.Hom.mk' (((PBordFrFibGamma n d).map f).app K) (by
        ext L p
        exact FibStrTuple.postcomp_gamma (isFibrewiseIso_rotateTotal p.1) f.hom.toFun p.2)
      naturality := fun K K' g => Mod.hom_ext _ _ (((PBordFrFibGamma n d).map f).naturality g) }
  map_id m := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrFibGamma n d).map_id m)
  map_comp f g := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((PBordFrFibGamma n d).map_comp f g)

/-- The orthogonal group acts on the simplicial set of `K`-simplices of `m`-tuples of fibrewise
bounded framed bordisms by rotating the framings. -/
noncomputable instance PBordFrFibGamma.modObj (n d : ℕ) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrFibGamma n d).obj m).obj K) :=
  (((PBordFrFibGamma.mod n d).obj m).obj K).mod

/-- The simplicial structure maps commute with the action of the orthogonal group. -/
instance PBordFrFibGamma.isModHom_map (n d : ℕ) (m : SegalGamma)
    {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrFibGamma n d).obj m).map g) :=
  (((PBordFrFibGamma.mod n d).obj m).map g).isModHom

/-- The maps induced by pointed maps commute with the action of the orthogonal group. -/
instance PBordFrFibGamma.isModHom_app (n d : ℕ) {m m' : SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrFibGamma n d).map f).app K) :=
  (((PBordFrFibGamma.mod n d).map f).app K).isModHom

section Frame

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

variable (E) in
/-- The pairing of the fibrewise bounded framed bordisms with the bundle of orthonormal frames of
`E`, a vector bundle with a continuous inner product, into the fibrewise bounded
`(X, E)`-bordisms: an `l`-simplex of tuples and an `l`-simplex `β` of frames go to the tuple of the
same bordisms, the one over the parameter `s` sent to the base point of `β s` with its framing
followed by the isometry of that frame.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: Remark 2.4.19 states this for the point; it is extended to every bordism and parameter by the formula of the library's pairing; the bordisms are those whose members are bounded one by one. -/
noncomputable def PBordFrFibGamma.frame (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrFibGamma n d).obj m).obj K ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop (orthonormalFrameBundle n E).TotalSpace ⟶
      ((PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).obj K where
  app L := ↾fun p => FibStrTuple.frame p.2 p.1
  naturality L L' θ := by
    ext p
    exact (FibStrTuple.postcomp_spatial (isFibrewiseIso_frameTotal p.2)
      θ.unop.toOrderHom p.1).symm

/-- The pairing with the frames commutes with the simplicial structure maps. -/
theorem PBordFrFibGamma.frame_map (m : SegalGamma) {K K' : (Fin d → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') :
    ((PBordFrFibGamma n d).obj m).map g ▷ _ ≫ PBordFrFibGamma.frame E m K' =
      PBordFrFibGamma.frame E m K ≫
        ((PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n d).obj m).map g := by
  ext L p
  exact (FibStrTuple.postcomp_reindex (isFibrewiseIso_frameTotal p.2)
    (fun i => (g.unop i).toOrderHom) p.1).symm

/-- The pairing with the frames commutes with the maps induced by pointed maps. -/
theorem PBordFrFibGamma.frame_app {m m' : SegalGamma} (f : m ⟶ m')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrFibGamma n d).map f).app K ▷ _ ≫ PBordFrFibGamma.frame E m' K =
      PBordFrFibGamma.frame E m K ≫
        ((PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n d).map f).app K := by
  ext L p
  exact (FibStrTuple.postcomp_gamma (isFibrewiseIso_frameTotal p.2) f.hom.toFun p.1).symm

/-- The pairing does not change when the orthogonal group acts on the bordisms and on the
frames. -/
theorem PBordFrFibGamma.frame_smulApp (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (x : (((PBordFrFibGamma n d).obj m).obj K).obj c)
    (s : (ContinuousMap.yonedaPresheaf extSimplexTop
      (orthonormalFrameBundle n E).TotalSpace).obj c) :
    (PBordFrFibGamma.frame E m K).app c (smulApp _ _ g x, smulApp _ _ g s) =
      (PBordFrFibGamma.frame E m K).app c (x, s) :=
  FibStrTuple.frame_smul_rotate g s x

end Frame

end CobordismLurie
