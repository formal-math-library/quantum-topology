import Canon.Bridge.Proofs.FactorizationHomology.Agree.Faithful
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Compatibility
import Canon.Bridge.Proofs.FactorizationHomology.CubeBall.Scaling
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Basic
import Canon.Bridge.Proofs.FactorizationHomology.CubeDeformation.Hom
import Canon.Bridge.Proofs.FactorizationHomology.Finality.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Single cubes and balls among families of pieces

The maps to families of pieces from the collage of cubes and from the discs and open subsets of a
framed manifold are weak equivalences on the spaces of maps out of cubes and out of discs, and
every family of single cubes and balls is equivalent to the image of a number of cubes and to
that of a number of discs.

## Main results

* `FactorizationHomology.CubeCollage.isWeakEquivalence_fibreMap_toFrOp`
* `FactorizationHomology.CubeCollage.exists_isEquivalenceEdge_toFrOp`
* `FactorizationHomology.CubeCollage.ofFrOp_toFrOp_toGamma`
* `Canon.DiscsAndOpens.isWeakEquivalence_fibreMap_toFrOp`
* `Canon.DiscsAndOpens.exists_isEquivalenceEdge_toFrOp`
* `Canon.DiscsAndOpens.toFrOp_ofFrOp_toGamma`
-/

open CategoryTheory Simplicial Opposite Topology
open scoped unitInterval

universe w

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrFam

/-- The edge of a morphism with an inverse up to paths is an equivalence. -/
theorem isEquivalenceEdge_ofNerve_mk₁ {X Y : FrFam.{w} n} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : Joined (f ≫ g) (𝟙 X)) (hgf : Joined (g ≫ f) (𝟙 Y)) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  have path : ∀ {Z : FrFam.{w} n} (h : Z ⟶ Z), Joined h (𝟙 Z) →
      ∃ s : (SimplicialCategory.sHom Z Z) _⦋1⦌,
        (SimplicialCategory.sHom Z Z).δ 1 s = SimplicialCategory.homEquiv' Z Z (𝟙 Z) ∧
        (SimplicialCategory.sHom Z Z).δ 0 s = SimplicialCategory.homEquiv' Z Z h := by
    intro Z h hj
    obtain ⟨s, hs1, hs0⟩ :=
      (exists_edge_toSSet_iff_joined (TopCat.of (Z ⟶ Z)) (𝟙 Z) h).2 hj.symm
    rw [← homEquiv'_eq] at hs0 hs1
    exact ⟨s, hs1, hs0⟩
  obtain ⟨s, hs1, hs0⟩ := path _ hfg
  obtain ⟨t, ht1, ht0⟩ := path _ hgf
  obtain ⟨e, he', he⟩ := CoherentNerve.exists_invStruct_of_homotopies f g s hs1 hs0 t ht1 ht0
  exact SSet.isEquivalenceEdge_of_edge_eq (e := e) he' ⟨he.some⟩

/-- Morphisms whose composites are joined to the identities give an equivalence edge. -/
theorem exists_isEquivalenceEdge_vertex {X Y : FrFam.{w} n} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : Joined (f ≫ g) (𝟙 X)) (hgf : Joined (g ≫ f) (𝟙 Y)) :
    ∃ e : SSet.Edge (FrOp.vertex X) (FrOp.vertex Y), SSet.IsEquivalenceEdge_o e :=
  let e : SSet.Edge (FrOp.vertex X) (FrOp.vertex Y) :=
    SSet.Edge.mk ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (FrOp.δ_one_ofNerve_app_mk₁ f) (FrOp.δ_zero_ofNerve_app_mk₁ f)
  ⟨e, SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl
    (isEquivalenceEdge_ofNerve_mk₁ f g hfg hgf)⟩

variable {k : ℕ} {P Q R : Fin k → Piece n}

/-- Embeddings of the members in the members in the same places as a morphism of families. -/
def mapPieces (f : ∀ i, Emb1 (P i) (Q i)) : FrFam.of.{w} P ⟶ FrFam.of Q :=
  ⟨fun i ↦ Sum.inr ⟨i, f i⟩, fun _ _ _ _ _ hne h h' ↦ (hne
    ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm)).elim⟩

theorem mapPieces_comp (f : ∀ i, Emb1 (P i) (Q i)) (g : ∀ i, Emb1 (Q i) (R i)) :
    mapPieces.{w} f ≫ mapPieces g = mapPieces fun i ↦ (g i).comp (f i) :=
  Subtype.ext (funext fun i ↦ Slot.comp_inr_inr (Y := FrFam.of.{w} Q) (Z := FrFam.of.{w} R)
    (mapPieces.{w} g).1 i (f i) (rfl : (mapPieces.{w} g).1 i = _))

theorem joined_mapPieces {f f' : ∀ i, Emb1 (P i) (Q i)} (h : ∀ i, Joined (f i) (f' i)) :
    Joined (mapPieces.{w} f) (mapPieces f') := by
  let γ := fun i ↦ (h i).somePath
  refine ⟨⟨⟨fun t ↦ mapPieces fun i ↦ γ i t, ?_⟩,
    congrArg mapPieces (funext fun i ↦ (γ i).source),
    congrArg mapPieces (funext fun i ↦ (γ i).target)⟩⟩
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  have hc : Continuous fun t ↦ (⟨i, γ i t⟩ :
      Σ j : Fin k, Emb1 (P i) ((FrFam.of.{w} Q).piece j)) :=
    continuous_sigmaMk.comp (γ i).continuous
  exact (continuous_inr (X := PUnit.{1})).comp hc

/-- Families with equivalent members are equivalent. -/
theorem exists_isEquivalenceEdge_of_pieces (h : ∀ i, ∃ (f : Emb1 (P i) (Q i))
    (g : Emb1 (Q i) (P i)), Joined (g.comp f) (Emb1.id _) ∧ Joined (f.comp g) (Emb1.id _)) :
    ∃ e : SSet.Edge (FrOp.vertex (FrFam.of.{w} P)) (FrOp.vertex (FrFam.of Q)),
      SSet.IsEquivalenceEdge_o e := by
  choose f g hgf hfg using h
  refine exists_isEquivalenceEdge_vertex (mapPieces f) (mapPieces g) ?_ ?_
  · rw [mapPieces_comp]
    exact joined_mapPieces hgf
  · rw [mapPieces_comp]
    exact joined_mapPieces hfg

end FrFam

/-- A single cube or the ball. -/
def Piece.IsCubeOrBall (P : Piece n) : Prop :=
  P = Sum.inl 1 ∨ P = Sum.inr (FramedManifold.ball n)

/-- The pieces which are a single cube or the ball are all equivalent. -/
theorem Piece.IsCubeOrBall.exists_equiv {P Q : Piece n} (hP : P.IsCubeOrBall)
    (hQ : Q.IsCubeOrBall) : ∃ (f : Emb1 P Q) (g : Emb1 Q P),
      Joined (g.comp f) (Emb1.id P) ∧ Joined (f.comp g) (Emb1.id Q) := by
  obtain ⟨f, g, hgf, hfg⟩ := Emb1.exists_ball_equiv_cube n
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
  · exact ⟨.id _, .id _, by rw [Emb1.id_comp], by rw [Emb1.id_comp]⟩
  · exact ⟨g, f, hfg, hgf⟩
  · exact ⟨f, g, hgf, hfg⟩
  · exact ⟨.id _, .id _, by rw [Emb1.id_comp], by rw [Emb1.id_comp]⟩

/-- The vertices of families of single cubes and balls. -/
def IsCubeOrBallVertex (v : (FrOp.{w} n) _⦋0⦌) : Prop :=
  ∀ i, ((FrOp.family v).piece i).IsCubeOrBall

/-- A family of cubes and balls is equivalent to one of as many copies of either. -/
theorem IsCubeOrBallVertex.exists_isEquivalenceEdge {v : (FrOp.{w} n) _⦋0⦌}
    (hv : IsCubeOrBallVertex v) {P : Piece n} (hP : P.IsCubeOrBall) :
    ∃ e : SSet.Edge v (FrOp.vertex (FrFam.of fun _ : Fin (FrOp.family v).card ↦ P)),
      SSet.IsEquivalenceEdge_o e := by
  obtain ⟨e, he⟩ := FrFam.exists_isEquivalenceEdge_of_pieces.{w}
    (P := (FrOp.family v).piece) (Q := fun _ ↦ P) fun i ↦ (hv i).exists_equiv hP
  have hv' : FrOp.vertex (FrFam.of (FrOp.family v).piece) = v := CoherentNerve.vertex_ext rfl
  have key : ∀ {z : (FrOp.{w} n) _⦋0⦌}, FrOp.vertex (FrFam.of (FrOp.family v).piece) = z →
      ∃ e : SSet.Edge z (FrOp.vertex (FrFam.of fun _ : Fin (FrOp.family v).card ↦ P)),
        SSet.IsEquivalenceEdge_o e := by
    rintro _ rfl
    exact ⟨e, he⟩
  exact key hv'

namespace CubeCollage

/-- A number of cubes as a vertex. -/
def cubesVertex (n k : ℕ) : (nerve n) _⦋0⦌ :=
  (CoherentNerve.ofNerve (ForgetEnrichment SSet.{0} (CubeCollage n))).app _
    (nerveEquiv.symm (ForgetEnrichment.of SSet.{0} (cubesObj n k)))

theorem isCubesVertex_cubesVertex (k : ℕ) : IsCubesVertex (cubesVertex n k) :=
  isCubes_cubesObj k

theorem toFrOp_cubesVertex (k : ℕ) :
    (toFrOp n).app _ (cubesVertex n k) = FrOp.vertex (cubes n k) :=
  CoherentNerve.vertex_ext rfl

/-- Forgetting the side is a weak equivalence on the maps out of numbers of cubes. -/
theorem isWeakEquivalence_homMap {X : CubeCollage n} (hX : IsCubes X) (Y : CubeCollage n) :
    Canon.IsWeakEquivalence (TopCat.toSSet.map (homMap X Y)) := by
  rcases X with k | X
  swap
  · exact (not_isCubes_familyObj X hX).elim
  rcases Y with l | Y
  · let a : RectFam.{0} n := ⟨cubes n k, isRectilinear_id_cubes k⟩
    let b : RectFam.{0} n := ⟨cubes n l, isRectilinear_id_cubes l⟩
    obtain ⟨e, he⟩ := RectFam.exists_homotopyEquiv_homMap a b
    let h : ((cubesObj n k : CubeCollage n) ⟶ cubesObj n l) ≃ₜ (a ⟶ b) :=
      { toFun := fun f ↦ ⟨f.1, f.2.1 hX (isCubes_cubesObj l)⟩
        invFun := fun g ↦ ⟨g.1, fun _ _ ↦ g.2, fun _ ↦ hX⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
    let e' := h.toHomotopyEquiv.trans e
    have := Canon.IsWeakEquivalence.toSSet_map
      (X := TopCat.of ((cubesObj n k : CubeCollage n) ⟶ cubesObj n l))
      (Y := TopCat.of (cubes n k ⟶ cubes n l)) e'
    rwa [show TopCat.ofHom e'.toFun = homMap (cubesObj n k) (cubesObj n l) from
      TopCat.hom_ext (ContinuousMap.ext fun f ↦ he (h f))] at this
  · let h : ((cubesObj n k : CubeCollage n) ⟶ familyObj Y) ≃ₜ (cubes n k ⟶ Y) :=
      { toFun := fun f ↦ f.1
        invFun := fun g ↦ ⟨g, fun _ hY ↦ absurd hY (not_isCubes_familyObj Y), fun _ ↦ hX⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id _ }
    exact Canon.IsWeakEquivalence.toSSet_map
      (X := TopCat.of ((cubesObj n k : CubeCollage n) ⟶ familyObj Y))
      (Y := TopCat.of (cubes n k ⟶ Y)) h.toHomotopyEquiv

/-- The map to families of pieces is a weak equivalence on the spaces of maps out of numbers of
cubes. -/
theorem isWeakEquivalence_fibreMap_toFrOp {a : (nerve n) _⦋0⦌} (ha : IsCubesVertex a)
    (b : (nerve n) _⦋0⦌) :
    Canon.IsWeakEquivalence (SSet.fibreMap (toFrOp n) (SSet.yonedaEquiv.symm a) b) :=
  SSet.isWeakEquivalence_fibreMap_of_enrichedFunctor
    (C := ForgetEnrichment SSet.{0} (CubeCollage n)) (D := FrFam.{0} n) forgetFunctor
    (fun _ _ ↦ kanComplex_hom _ _)
    (fun X Y ↦ inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)))))
    (toFrOp n) (fun _ _ ↦ rfl) a b (isWeakEquivalence_homMap ha _)

/-- Every family of cubes and balls is equivalent to the image of a number of cubes. -/
theorem exists_isEquivalenceEdge_toFrOp {z : (FrOp.{0} n) _⦋0⦌} (hz : IsCubeOrBallVertex z) :
    ∃ a, IsCubesVertex a ∧
      ∃ e : SSet.Edge z ((toFrOp n).app _ a), SSet.IsEquivalenceEdge_o e := by
  refine ⟨cubesVertex n (FrOp.family z).card, isCubesVertex_cubesVertex _, ?_⟩
  rw [toFrOp_cubesVertex]
  exact hz.exists_isEquivalenceEdge (Or.inl rfl)

/-- The image of a number of cubes is a family of single cubes. -/
theorem isCubeOrBallVertex_toFrOp {a : (nerve n) _⦋0⦌} (ha : IsCubesVertex a) :
    IsCubeOrBallVertex ((toFrOp n).app _ a) := by
  change ∀ i, ((family (Canon.coherentNerve.point a)).piece i).IsCubeOrBall
  have key : ∀ X : CubeCollage n, IsCubes X → ∀ i, ((family X).piece i).IsCubeOrBall := by
    rintro (k | X) hX
    · exact fun _ ↦ Or.inl rfl
    · exact (not_isCubes_familyObj X hX).elim
  exact key _ ha

/-- Forgetting the sides, then taking the collage of the families, keeps the maps of pointed
sets. -/
theorem ofFrOp_toFrOp_toGamma :
    toFrOp n ≫ ofFrOp n ≫ (toGamma n).toNerve = (toGamma n).toNerve :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end CubeCollage

end FactorizationHomology

namespace Canon.DiscsAndOpens

open FactorizationHomology (FrFam FrOp IsCubeOrBallVertex)

variable {n N r : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  (L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The objects that are families of discs. -/
def IsDiscsObj (X : DiscsAndOpens M) : Prop := X.obj.isLeft

variable (M) in
/-- A number of discs as a vertex. -/
def discsVertex (X : SegalGamma) : (nerve M) _⦋0⦌ :=
  (CoherentNerve.ofNerve (ForgetEnrichment SSet.{0} (DiscsAndOpens M))).app _
    (nerveEquiv.symm (ForgetEnrichment.of SSet.{0} (of (.inl X))))

theorem toFrOp_discsVertex (X : SegalGamma) :
    (toFrOp M L hL).app _ (discsVertex M X) = FrOp.vertex (SegalGamma.balls n X) :=
  CoherentNerve.vertex_ext rfl

theorem isDiscs_toFamilies_iff (v : (nerve M) _⦋0⦌) :
    DiscsAndFamilies.IsDiscs (coherentNerve.point ((toFamilies M).app _ v)) ↔
      IsDiscsObj (coherentNerve.point v) := by
  change ((familiesObj (coherentNerve.point v).obj).isLeft : Prop) ↔ _
  unfold IsDiscsObj
  rcases (coherentNerve.point v).obj with X | U <;> rfl

theorem isWeakEquivalence_toFrFam_map {X : DiscsAndOpens M} (hX : IsDiscsObj X)
    (Y : DiscsAndOpens M) : IsWeakEquivalence ((toFrFam M L hL).map X Y) := by
  rcases X with X | U
  swap
  · cases hX
  rcases Y with Y | U
  · let φ : ((of (.inl X) : DiscsAndOpens M) ⟶[SSet.{0}] of (.inl Y)) ⟶
        LittleDiscs.homSpace n X Y :=
      { app := fun _ ↦ ↾fun f ↦ match f with | .discs g => g
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl }
    have : IsIso φ := by
      have : ∀ d, IsIso (φ.app d) := fun d ↦ (isIso_iff_bijective _).2
        ⟨fun f g h ↦ by
          cases f with | discs f => cases g with | discs g => exact congrArg _ h,
          fun g ↦ ⟨.discs g, rfl⟩⟩
      exact NatIso.isIso_of_isIso_app _
    have e : (toFrFam M L hL).map (of (.inl X)) (of (.inl Y)) = φ ≫ LittleDiscs.toBallsHom n X Y :=
      SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
        cases f with | discs g => exact toFrFam_map_discs L hL X Y d g
    exact (congrArg IsWeakEquivalence e).mpr
      ((IsWeakEquivalence.of_isIso φ).comp (LittleDiscs.isWeakEquivalence_toBallsHom n X Y))
  · exact (congrArg IsWeakEquivalence (toFrFam_map_embedding L hL X U)).mpr
      (isWeakEquivalence_toPiecesHom M L hL X U)

/-- The map to families of pieces is a weak equivalence on the spaces of maps out of families
of discs. -/
theorem isWeakEquivalence_fibreMap_toFrOp {a : (nerve M) _⦋0⦌}
    (ha : DiscsAndFamilies.IsDiscs (coherentNerve.point ((toFamilies M).app _ a)))
    (b : (nerve M) _⦋0⦌) :
    IsWeakEquivalence (SSet.fibreMap (toFrOp M L hL) (SSet.yonedaEquiv.symm a) b) :=
  SSet.isWeakEquivalence_fibreMap_of_enrichedFunctor
    (C := ForgetEnrichment SSet.{0} (DiscsAndOpens M)) (D := FrFam.{0} n) (toFrFam M L hL)
    (fun _ _ ↦ kanComplex_hom _ _)
    (fun X Y ↦ inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)))))
    (toFrOp M L hL) (fun _ _ ↦ rfl) a b
    (isWeakEquivalence_toFrFam_map L hL ((isDiscs_toFamilies_iff a).1 ha) _)

/-- The image of a family of discs is a family of balls. -/
theorem isCubeOrBallVertex_toFrOp {a : (nerve M) _⦋0⦌}
    (ha : DiscsAndFamilies.IsDiscs (coherentNerve.point ((toFamilies M).app _ a))) :
    IsCubeOrBallVertex ((toFrOp M L hL).app _ a) := by
  have h := (isDiscs_toFamilies_iff a).1 ha
  change ∀ i, (piece L hL (coherentNerve.point a).obj i).IsCubeOrBall
  unfold IsDiscsObj at h
  rcases e : (coherentNerve.point a).obj with X | U
  · exact fun _ ↦ Or.inr rfl
  · rw [e] at h
    cases h

/-- Every family of cubes and balls is equivalent to the image of a family of discs. -/
theorem exists_isEquivalenceEdge_toFrOp {z : (FrOp.{0} n) _⦋0⦌} (hz : IsCubeOrBallVertex z) :
    ∃ a : (nerve M) _⦋0⦌,
      DiscsAndFamilies.IsDiscs (coherentNerve.point ((toFamilies M).app _ a)) ∧
      ∃ e : SSet.Edge z ((toFrOp M L hL).app _ a), SSet.IsEquivalenceEdge_o e := by
  refine ⟨discsVertex M ⟨(FrOp.family z).card⟩, (isDiscs_toFamilies_iff _).2 rfl, ?_⟩
  rw [toFrOp_discsVertex]
  exact hz.exists_isEquivalenceEdge (Or.inr rfl)

/-- The map to families of pieces, then to the collage, keeps the maps of pointed sets. -/
theorem toFrOp_ofFrOp_toGamma :
    toFrOp M L hL ≫ FactorizationHomology.CubeCollage.ofFrOp n ≫
        (FactorizationHomology.CubeCollage.toGamma n).toNerve = (toGamma M).toNerve :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun S ↦ by
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq ?_
    refine SegalGamma.Hom.ext ?_
    exact index_pieceHom L hL _ _

end Canon.DiscsAndOpens
