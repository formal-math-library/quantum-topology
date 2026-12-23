import Canon.CraneYetter.Proofs.ConjectureProofs.OrientedUpgrade
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.FurtherProofs.TrivialTheory

/-!
# The oriented field theory of the category of vector spaces

For the category of finite-dimensional vector spaces the conjecture of Brochier, Jordan and Snyder
holds: its object in `BrFus` is the unit, the constant field theory at the unit is an oriented
upgrade of its framed field theory, and the value of this field theory at every closed oriented
4-manifold is `1`, as is every state sum.

## Main results

* `FurtherProofs.CraneYetter.isScalarValue_trivialTheory`: the constant field theory has the
  value `1` at every closed 4-morphism.
* `FurtherProofs.CraneYetter.exists_orientedTheory_vect`: the conjecture for vector spaces.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CraneYetter

open PrTensor PrTensor.BrTensPresentation.IsScalarValue

section Loops

/-- The 4-fold looping at the image of the object `e` of the unit part. -/
abbrev unitLooping (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 4)) (e : (A.obj (0 : ℕ)).Obj) :
    NUpleSimplicialSpace.{u} 0 :=
  iteratedLooping 4 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- The iterated identity of the image of the object `e` of the unit part. -/
abbrev unitLoopBase (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 4))
    (e : (A.obj (0 : ℕ)).Obj) : UnitLoop 4 A e :=
  iteratedLooping.base 4 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- The 4-fold looping at the object `x`, written out: the arrows from the identity arrow of the
identity arrow of the identity arrow of `x` to itself. -/
abbrev loopFour (X : NUpleSimplicialSpace.{u} 4) (x : X.Obj) : NUpleSimplicialSpace.{u} 0 :=
  (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).homSpace
    ((X.homSpace x x).idHom (X.idHom x)) ((X.homSpace x x).idHom (X.idHom x))).homSpace
    (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).idHom ((X.homSpace x x).idHom (X.idHom x)))
    (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).idHom ((X.homSpace x x).idHom (X.idHom x)))

/-- The written-out 4-fold looping is the iterated looping. -/
theorem loopFour_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (e : (A.obj (0 : ℕ)).Obj) :
    loopFour (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) = unitLooping A e :=
  rfl

/-- Objects read along an equality of spaces stay in one path component. -/
theorem π₀_mk_cast_eq {W W' : NUpleSimplicialSpace.{u} 0} (h : W = W') {a b : W.Obj}
    (hab : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) a) =
      SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) b) := by
  subst h
  exact hab

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} {e : (A.obj (0 : ℕ)).Obj}
  {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f} {h : EndThree A g}

/-- The identity arrow of the unit 3-cell, read as a 4-fold loop, is the iterated identity of the
unit. -/
theorem loopOfEq_idHom (hp : IsUnitCellsAt A e x f g h) :
    loopOfEq A e x f g h hp (((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g).idHom h) =
      unitLoopBase A e := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  refine eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj
    (?_ : (⟨_, _⟩ : Σ W : NUpleSimplicialSpace.{u} 0, W.Obj) =
      ⟨unitLooping A e, unitLoopBase A e⟩)).2)
  rfl

/-- Arrows of one path component, read as 4-fold loops, lie in one path component. -/
theorem π₀_mk_loopOfEq_eq (hp : IsUnitCellsAt A e x f g h) {y y' : EndFour A h}
    (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (loopOfEq A e x f g h hp y) = SSet.π₀.mk (loopOfEq A e x f g h hp y') := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  exact π₀_mk_cast_eq (loopFour_eq A e) hy

end Loops

/-- A pre-modular category with one simple object has no state sum but `1`: all labels carry the
unit object, and the scalars of the dumbbells cancel. -/
theorem eq_one_of_isStateSum {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    [Subsingleton (TensorCat.SimpleClass C)] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 4) M} {T : TriangulationB M} {z : k}
    (h : _root_.CraneYetter.IsStateSum k θ M o T z) : z = 1 := by
  obtain ⟨S, B, oT, hC, -, ⟨a₀, ha₀⟩, -, -, -, -, rfl⟩ := h
  obtain rfl : S = fun _ => 𝟙_ C := funext fun a => by rw [Subsingleton.elim a a₀, ha₀]
  have := hC.1.monoidalPreadditiveB
  have := hC.1.monoidalLinear
  have := hC.1.toIsSemisimple
  have hunit := hC.1.unit_end
  have hfin : Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = 1 := by
    rw [(Linear.homCongr k (λ_ (𝟙_ C)) (Iso.refl (𝟙_ C))).finrank_eq]
    exact (bijective_algebraMap_end_iff_finrank _).1 hunit
  have hd : TensorCat.ribbonScalarDim k θ (𝟙_ C) = 1 :=
    hC.2.1.ribbonScalarDim_unit k (TensorCat.id_ne_zero_of_bijective_algebraMap hunit)
  have hι : Unique (Fin (Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C))) := by
    rw [hfin]
    infer_instance
  have : Unique (TensorCat.SimpleClass C) := uniqueOfSubsingleton a₀
  have := _root_.CraneYetter.Colouring.unique (K := T.complex.toPreAbstractSimplicialComplex)
    (I := TensorCat.SimpleClass C)
    (ι := fun _ _ _ => Fin (Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C)))
  unfold _root_.CraneYetter.IsStateSum.stateSum
  rw [finsum_unique, _root_.CraneYetter.finprod_fifteenJ_unit k B hunit oT _ hC.2, hd]
  simp only [hd, one_pow, inv_one, mul_one, finsum_unique, one_zpow, finprod_one]

variable {k : Type} [Field k] {S : SubBrTens k} {F B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}

/-- The constant field theory at the unit has the value `1` at every closed 4-morphism. -/
theorem isScalarValue_trivialTheory (hB : IsSymmetricMonoidalComplete B)
    (Q : BrTensPresentation S B) (hQ : BrTensPresentation.IsStrictAtUnit Q)
    {e : (B.obj (0 : ℕ)).Obj} (he : IsUnitCellsAt B e (Q.obj (unitObj S)) (Q.one (unitOne S))
      (Q.two (unitTwo S)) (Q.three (unitThree S)))
    {p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p)) :
    BrTensPresentation.IsScalarValue Q hQ (symmMonoidalFun.ofNatTrans (trivialTheory F e)) p 1 := by
  refine ⟨e, he, ?_⟩
  have h₁ := isLoopValue_trivialTheory (k := 4) hB.1 e hp
  refine (symmMonoidalFun.isLoopValue_congr (k := 4) _ _ ?_).1 h₁
  refine (congrArg SSet.π₀.mk (loopOfEq_idHom he)).symm.trans (π₀_mk_loopOfEq_eq he ?_)
  have h₂ := Q.four_id (unitThree S)
  rw [← CenteredBimod.scalar_one] at h₂
  exact h₂.symm

/-- **The conjecture for vector spaces.** In every model of `BrFus` and for every identification of
it with `BrFus` that is strict at the unit, every classifying pair of the rotation group has an
oriented field theory whose value at the point is the unit, the category of vector spaces, and whose
value at every closed oriented 4-manifold is the state sum of every pre-modular category with one
simple object. -/
theorem exists_orientedTheory_vect (hB : IsSymmetricMonoidalComplete B)
    (Q : BrTensPresentation S B) (hQ : BrTensPresentation.IsStrictAtUnit Q)
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] [MulAction (Matrix.rotationGroup 4) P]
    (E : Y → Type) [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℝ (E y)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
    (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace) :
    ∃ Z : (symmMonoidalFun
        (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj,
      (∀ q : P, IsEquivalentObj (B.obj (1 : ℕ))
        ((HigherBord.PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle 4 E).proj (φ q))
          (φ q).snd B).app (op ⦋0⦌) Z) (Q.obj (unitObj S))) ∧
      ∀ {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
        [Subsingleton (TensorCat.SimpleClass C)]
        (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
        [BoundarylessManifold (𝓡∂ 4) M] (o : Manifold.Orientation (𝓡∂ 4) M)
        (T : TriangulationB M) (z : k), _root_.CraneYetter.IsStateSum k θ M o T z →
          ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
              (1 : ℕ)).obj (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
            HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
              BrTensPresentation.IsScalarValue Q hQ Z p z := by
  obtain ⟨e, he⟩ := id hQ
  refine ⟨symmMonoidalFun.ofNatTrans (trivialTheory _ e), fun q => ?_,
    fun M _ _ _ _ _ _ _ o T z hz p hp => ?_⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2
      (congrArg SSet.π₀.mk ((evalObj_trivialTheory _ e _).trans he.1.symm))
  · obtain rfl := eq_one_of_isStateSum hz
    exact isScalarValue_trivialTheory hB Q hQ he (hp.haveSameFaces (SegalGamma.zeroHom (1 : ℕ)))

end FurtherProofs.CraneYetter
