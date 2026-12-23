/-
The compactly supported direct image of vector spaces on the points of stacks.
-/
import Canon.Lemmas.ComplementaryLemmas.PointSheaves.Basic
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Units

/-!
# Kernels of vector spaces

The direct sums over the fibres are a compactly supported direct image for the faithful maps that do not
change the stabilizers of the points. Kernels on sets are matrices of vector spaces, and are composed
like matrices.
-/

universe w u v

open CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry.Perfectoid ComplementaryLemmas.FunctorSheaves

noncomputable section

namespace ComplementaryLemmas.PointSheaves

variable {C : Type u} [Category.{0} C]

/-- The maps that are faithful over every `T` and, over `pt`, surjective on automorphisms. -/
def stabilizerPreserving (pt : C) : MorphismProperty (Cᵒᵖ ⥤ Cat.{0, 0}) := fun X _ f =>
  PerfdData.IsRelativelyZeroTruncated f ∧ ∀ (x : X.obj (op pt))
    (β : (f.app _).toFunctor.obj x ≅ (f.app _).toFunctor.obj x),
      ∃ α : x ≅ x, (f.app _).toFunctor.map α.hom = β.hom

open TwoFiberProduct in
/-- A 2-cartesian square gives a cartesian square of isomorphism classes. -/
theorem isPullback_classes {pt : C} {W X Y S : Cᵒᵖ ⥤ Cat.{0, 0}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsTwoCartesian a b f g) (hf : stabilizerPreserving pt f) :
    IsPullback ((classes pt).map a) ((classes pt).map b) ((classes pt).map f)
      ((classes pt).map g) := by
  obtain ⟨c, hc, e⟩ := h
  have H := (isEquivalence_lift_iff hc (op pt)).1 (e _)
  refine IsPullback.of_forall_isPullback_app fun j => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun w w' => ?_, fun x y => ?_⟩
  · ext w
    obtain ⟨w, rfl⟩ := Quotient.exists_rep w
    exact Quotient.sound ⟨((cell hc (op pt)).obj w).iso⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep w
    obtain ⟨w', rfl⟩ := Quotient.exists_rep w'
    rintro ⟨h₁, h₂⟩
    obtain ⟨φ⟩ := Quotient.exact h₁
    obtain ⟨ψ⟩ := Quotient.exact h₂
    obtain ⟨m⟩ := H.nonempty_iso φ ψ (hf.2 _)
    exact Quotient.sound ⟨m⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    intro h₁
    obtain ⟨α⟩ := Quotient.exact h₁
    obtain ⟨w, φ, ψ, -⟩ := H.surj x y α
    exact ⟨Quotient.mk _ w, Quotient.sound ⟨φ⟩, Quotient.sound ⟨ψ⟩⟩

variable (P : PerfdData.{u, 0, w} C) (sm : PerfdData.CohomologicalSmoothness C) {pt : C}

/-- A map with a retraction has fibres with at most one point. -/
theorem finite_fiber_of_comp {X Y : Discrete PUnit.{1} ⥤ Type} {f : X ⟶ Y} (r : Y ⟶ X)
    (h : f ≫ r = 𝟙 X) (y : Y.Elements) : Finite (Fiber f y) := by
  have key (x : X.obj y.1) : r.app y.1 (f.app y.1 x) = x :=
    types_congr_hom (NatTrans.congr_app h y.1) x
  have : Subsingleton (Fiber f y) := ⟨fun x x' => Subtype.ext (by
    rw [← key x.1, ← key x'.1, x.2, x'.2])⟩
  infer_instance

/-- Tensor products of vector spaces preserve direct sums. -/
theorem preservesColimitsOfShape_tensorRight (W : Vec) (I : Type) :
    PreservesColimitsOfShape (Discrete I) (tensorRight W) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight W)

/-- The projection formula. -/
def projectionIso {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y) (M : X.Elements ⥤ Vec)
    (N : Y.Elements ⥤ Vec) : (push Vec f).obj (M ⊗ (pull Vec f).obj N) ≅ (push Vec f).obj M ⊗ N :=
  have := preservesColimitsOfShape_tensorRight
  @asIso _ _ _ _ (projection f M N) (isIso_projection f M N)

/-- The projection map is natural in both families. -/
theorem projection_naturality {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y)
    {M M' : X.Elements ⥤ Vec} {N N' : Y.Elements ⥤ Vec} (α : M ⟶ M') (β : N ⟶ N') :
    (push Vec f).map (α ⊗ₘ (pull Vec f).map β) ≫ (projectionIso f M' N').hom =
      (projectionIso f M N).hom ≫ ((push Vec f).map α ⊗ₘ β) := by
  ext y : 2
  refine hom_ext fun x => ?_
  refine (incl_pushMap_assoc f _ y x _).trans ((congrArg _ (incl_projection f M' N' y x)).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (incl_projection f M N y x))).symm))
  refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    (Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)
  exact congrArg₂ _ (incl_pushMap f α y x).symm (β.naturality _).symm

/-- The projection formula with the inverse image on the left. -/
def projectionIso' {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y) (N : Y.Elements ⥤ Vec)
    (M : X.Elements ⥤ Vec) : (push Vec f).obj ((pull Vec f).obj N ⊗ M) ≅ N ⊗ (push Vec f).obj M :=
  (push Vec f).mapIso (β_ _ _) ≪≫ projectionIso f M N ≪≫ β_ _ _

/-- The projection map with the inverse image on the left is natural in both families. -/
theorem projection_naturality' {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y)
    {M M' : X.Elements ⥤ Vec} {N N' : Y.Elements ⥤ Vec} (β : N ⟶ N') (α : M ⟶ M') :
    (push Vec f).map ((pull Vec f).map β ⊗ₘ α) ≫ (projectionIso' f N' M').hom =
      (projectionIso' f N M).hom ≫ (β ⊗ₘ (push Vec f).map α) := by
  rw [projectionIso', projectionIso', Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc,
    BraidedCategory.braiding_naturality, Functor.map_comp_assoc, reassoc_of% projection_naturality,
    BraidedCategory.braiding_naturality, Category.assoc, Category.assoc]

open TwoFiberProduct in
/-- Base changes of maps that are faithful and preserve stabilizers are of the same kind. -/
theorem stabilizerPreserving_of_isCatPullback {W X Y S : Cᵒᵖ ⥤ Cat.{0, 0}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (i : ∀ (T : Cᵒᵖ) (w : W.obj T),
      (f.app T).toFunctor.obj ((a.app T).toFunctor.obj w) ≅
        (g.app T).toFunctor.obj ((b.app T).toFunctor.obj w))
    (H : ∀ T, IsCatPullback (a.app T).toFunctor (b.app T).toFunctor (f.app T).toFunctor
      (g.app T).toFunctor (i T)) (hf : stabilizerPreserving pt f) : stabilizerPreserving pt b := by
  refine ⟨fun T => ?_, fun w β => ?_⟩
  · have := hf.1 T
    exact (H T).faithful
  · obtain ⟨α, hα⟩ := hf.2 _ (i _ w ≪≫ (g.app (op pt)).toFunctor.mapIso β ≪≫ (i _ w).symm)
    obtain ⟨m, -, hm⟩ := (H (op pt)).exists_iso α β (by simp [hα])
    exact ⟨m, hm⟩

open TwoFiberProduct in
theorem stabilizerPreserving_of_isTwoCartesian {W X Y S : Cᵒᵖ ⥤ Cat.{0, 0}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsTwoCartesian a b f g) :
    (stabilizerPreserving pt f → stabilizerPreserving pt b) ∧
      (stabilizerPreserving pt g → stabilizerPreserving pt a) := by
  obtain ⟨c, hc, e⟩ := h
  have H (T : Cᵒᵖ) := (isEquivalence_lift_iff hc T).1 (e T)
  exact ⟨stabilizerPreserving_of_isCatPullback _ H,
    stabilizerPreserving_of_isCatPullback _ fun T => (H T).flip⟩

/-- The direct image of families of vector spaces, in the second variable of a tensor product. -/
def kernels (h : IsPoint P pt) : PerfdData.CompactifiableKernels (theory P sm h) where
  IsCompactifiable := stabilizerPreserving pt
  isRelativelyZeroTruncated hf := hf.1
  isCompactifiable_id X := ⟨fun T => inferInstanceAs (𝟭 _).Faithful, fun x β => ⟨β, rfl⟩⟩
  isCompactifiable_comp {X Y Z f g} hf hg := by
    refine ⟨fun T => ?_, fun x β => ?_⟩
    · have := hf.1 T
      have := hg.1 T
      exact inferInstanceAs ((f.app T).toFunctor ⋙ (g.app T).toFunctor).Faithful
    · obtain ⟨β', h'⟩ := hg.2 _ β
      obtain ⟨α, h''⟩ := hf.2 _ β'
      exact ⟨α, (congrArg _ h'').trans h'⟩
  isCompactifiable_of_comp {X Y Z f g} hf hg := by
    refine ⟨fun T => ?_, fun x β => ?_⟩
    · have : ((f.app T).toFunctor ⋙ (g.app T).toFunctor).Faithful := hf.1 T
      exact Functor.Faithful.of_comp (f.app T).toFunctor (g.app T).toFunctor
    · obtain ⟨α, h'⟩ := hf.2 x ((g.app (op pt)).toFunctor.mapIso β)
      have := hg.1 (op pt)
      exact ⟨α, (g.app (op pt)).toFunctor.map_injective h'⟩
  isCompactifiable_of_isTwoCartesian := stabilizerPreserving_of_isTwoCartesian
  isCompactifiable_of_isOpen U _ :=
    ⟨fun _ => ⟨fun _ => Subsingleton.elim (α := _ ⟶ (_ : Discrete _)) _ _⟩,
      fun _ _ => ⟨Iso.refl _, Subsingleton.elim (α := _ ⟶ (_ : Discrete _)) _ _⟩⟩
  lowerShriek f _ := push Vec ((classes pt).map f)
  nonempty_lowerShriek_id X := ⟨eqToIso (by rw [(classes pt).map_id]) ≪≫ pushId Vec _⟩
  nonempty_lowerShriek_comp f g _ _ :=
    ⟨eqToIso (by rw [(classes pt).map_comp]) ≪≫ (pushComp Vec _ _).symm⟩
  nonempty_baseChange h hf :=
    have := isIso_baseChange (V := Vec) (isPullback_classes h hf)
    ⟨(asIso (baseChange Vec (isPullback_classes h hf).w)).symm⟩
  nonempty_pullback_monoidal f := ⟨inferInstanceAs ((Functor.whiskeringLeft _ _ Vec).obj _).Monoidal⟩
  nonempty_projection f _ := ⟨NatIso.ofComponents (fun p => projectionIso ((classes pt).map f) p.1 p.2)
    fun φ => projection_naturality _ φ.1 φ.2⟩
  nonempty_projection' f _ := ⟨NatIso.ofComponents
    (fun p => projectionIso' ((classes pt).map f) p.1 p.2) fun φ =>
      projection_naturality' _ φ.1 φ.2⟩
  nonempty_lowerShriek_open U _ := ⟨Iso.refl _⟩
  nonempty_lowerShriek_proper p _ hp := nonempty_push_iso_star _ (h.finite_fiber p hp)
  nonempty_lowerShriek_diag f hf _ := nonempty_push_iso_star _
    (finite_fiber_of_comp ((classes pt).map (Functor.fiberProductFst f f)) (by
      rw [← Functor.map_comp, ← (classes pt).map_id]
      exact congrArg _ ((pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _))))

variable {F G : Cᵒᵖ ⥤ Type} in
theorem stabilizerPreserving_whiskerRight (pt : C) (f : F ⟶ G) :
    stabilizerPreserving pt (Functor.whiskerRight f typeToCat) :=
  ⟨fun _ => ⟨fun _ => Subsingleton.elim (α := _ ⟶ (_ : Discrete _)) _ _⟩,
    fun _ _ => ⟨Iso.refl _, Subsingleton.elim (α := _ ⟶ (_ : Discrete _)) _ _⟩⟩

section Matrices

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductDiag
  fiberProductProj13)

/-- The isomorphism classes of the points of `I × J`. -/
def pairEquiv (pt : C) (I J : Type) :
    ((classes pt).obj (fiberProduct (toPoint C I) (toPoint C J))).obj ⟨⟨⟩⟩ ≃ I × J :=
  have h := (isPullback_classes (isTwoCartesian_fiberProduct (toPoint C I) (toPoint C J))
    (stabilizerPreserving_whiskerRight pt _)).map ((evaluation _ _).obj ⟨⟨⟩⟩)
  Equiv.ofBijective (fun q => (discEquiv pt I (((classes pt).map (fiberProductFst _ _)).app _ q),
    discEquiv pt J (((classes pt).map (fiberProductSnd _ _)).app _ q))) (by
    refine ⟨fun q q' e => ?_, fun ⟨i, j⟩ => ?_⟩
    · exact Types.ext_of_isPullback h ((discEquiv pt I).injective (congrArg Prod.fst e))
        ((discEquiv pt J).injective (congrArg Prod.snd e))
    · obtain ⟨q, h₁, h₂⟩ := Types.exists_of_isPullback h ((discEquiv pt I).symm i)
        ((discEquiv pt J).symm j) (Quotient.sound ⟨eqToIso rfl⟩)
      exact ⟨q, Prod.ext ((discEquiv pt I).eq_symm_apply.1 h₁)
        ((discEquiv pt J).eq_symm_apply.1 h₂)⟩)

/-- The entries of a kernel on sets. -/
def entry {pt : C} {I J : Type} (A : Sh pt (fiberProduct (toPoint C I) (toPoint C J))) (i : I)
    (j : J) : Vec :=
  A.obj ⟨⟨⟨⟩⟩, (pairEquiv pt I J).symm (i, j)⟩

variable {P sm} in
/-- A set over the point. -/
def setObj (h : IsPoint P pt) (I : Type) :
    ((kernels P sm h).IsAdmissible (disc C PUnit.{1})).FullSubcategory :=
  ⟨Over.mk (toPoint C I), stabilizerPreserving_whiskerRight pt _⟩

/-- The index in the middle of a point of `I × J × L`. -/
theorem pairEquiv_snd {I J L : Type} (x : ((classes pt).obj (fiberProduct
    (fiberProductSnd (toPoint C I) (toPoint C J))
      (fiberProductFst (toPoint C J) (toPoint C L)))).obj ⟨⟨⟩⟩) :
    (pairEquiv pt I J (((classes pt).map (fiberProductFst _ _)).app _ x)).2 =
      (pairEquiv pt J L (((classes pt).map (fiberProductSnd _ _)).app _ x)).1 :=
  congrArg (discEquiv pt J) (types_congr_hom (NatTrans.congr_app (isPullback_classes
    (isTwoCartesian_fiberProduct (fiberProductSnd (toPoint C I) (toPoint C J))
      (fiberProductFst (toPoint C J) (toPoint C L)))
    ((stabilizerPreserving_of_isTwoCartesian (isTwoCartesian_fiberProduct _ _)).1
      (stabilizerPreserving_whiskerRight pt _))).w _) x)

theorem pairEquiv_proj13 {I J L : Type} (x : ((classes pt).obj (fiberProduct
    (fiberProductSnd (toPoint C I) (toPoint C J))
      (fiberProductFst (toPoint C J) (toPoint C L)))).obj ⟨⟨⟩⟩) :
    pairEquiv pt I L (((classes pt).map (fiberProductProj13 _ _ _)).app _ x) =
      ((pairEquiv pt I J (((classes pt).map (fiberProductFst _ _)).app _ x)).1,
        (pairEquiv pt J L (((classes pt).map (fiberProductSnd _ _)).app _ x)).2) := by
  refine Prod.ext (congrArg (discEquiv pt I) ?_) (congrArg (discEquiv pt L) ?_)
  · have := congrArg (fun k => (((classes pt).map k).app ⟨⟨⟩⟩) x)
      (TwoFiberProduct.proj13_fst (toPoint C I) (toPoint C J) (toPoint C L))
    rw [Functor.map_comp, Functor.map_comp] at this
    exact this
  · have := congrArg (fun k => (((classes pt).map k).app ⟨⟨⟩⟩) x)
      (TwoFiberProduct.proj13_snd (toPoint C I) (toPoint C J) (toPoint C L))
    rw [Functor.map_comp, Functor.map_comp] at this
    exact this

/-- The point of `I × J × L` with given projections. -/
theorem isPullback_triple (pt : C) (I J L : Type) : IsPullback
    (((classes pt).map (fiberProductFst (fiberProductSnd (toPoint C I) (toPoint C J))
      (fiberProductFst (toPoint C J) (toPoint C L)))).app ⟨⟨⟩⟩)
    (((classes pt).map (fiberProductSnd _ _)).app ⟨⟨⟩⟩)
    (((classes pt).map (fiberProductSnd _ _)).app ⟨⟨⟩⟩)
    (((classes pt).map (fiberProductFst _ _)).app ⟨⟨⟩⟩) :=
  (isPullback_classes (isTwoCartesian_fiberProduct (fiberProductSnd (toPoint C I) (toPoint C J))
    (fiberProductFst (toPoint C J) (toPoint C L)))
      ((stabilizerPreserving_of_isTwoCartesian (isTwoCartesian_fiberProduct _ _)).1
        (stabilizerPreserving_whiskerRight pt _))).map ((evaluation _ _).obj ⟨⟨⟩⟩)

/-- The points of `I × J × L` over `(i, l)` are the elements of `J`. -/
theorem bijective_middle (pt : C) {I J L : Type} (i : I) (l : L) : Function.Bijective
    fun x : Fiber ((classes pt).map (fiberProductProj13 (toPoint C I) (toPoint C J) (toPoint C L)))
      ⟨⟨⟨⟩⟩, (pairEquiv pt I L).symm (i, l)⟩ =>
        (pairEquiv pt I J (((classes pt).map (fiberProductFst _ _)).app _ x.1)).2 := by
  have key (x : Fiber ((classes pt).map (fiberProductProj13 (toPoint C I) (toPoint C J)
      (toPoint C L))) ⟨⟨⟨⟩⟩, (pairEquiv pt I L).symm (i, l)⟩) :=
    (pairEquiv_proj13 x.1).symm.trans ((pairEquiv pt I L).eq_symm_apply.1 x.2)
  refine ⟨fun x x' e => Subtype.ext (Types.ext_of_isPullback (isPullback_triple pt I J L)
    ((pairEquiv pt I J).injective (Prod.ext ?_ e)) ((pairEquiv pt J L).injective (Prod.ext ?_ ?_))),
    fun j => ?_⟩
  · exact (congrArg Prod.fst (key x)).trans (congrArg Prod.fst (key x')).symm
  · exact (pairEquiv_snd x.1).symm.trans (e.trans (pairEquiv_snd x'.1))
  · exact (congrArg Prod.snd (key x)).trans (congrArg Prod.snd (key x')).symm
  · obtain ⟨x, h₁, h₂⟩ := Types.exists_of_isPullback (isPullback_triple pt I J L)
      ((pairEquiv pt I J).symm (i, j)) ((pairEquiv pt J L).symm (j, l))
      ((discEquiv pt J).injective (by
        have e₁ := congrArg Prod.snd ((pairEquiv pt I J).apply_symm_apply (i, j))
        have e₂ := congrArg Prod.fst ((pairEquiv pt J L).apply_symm_apply (j, l))
        exact e₁.trans e₂.symm))
    refine ⟨⟨x, (pairEquiv pt I L).eq_symm_apply.2 ((pairEquiv_proj13 x).trans ?_)⟩, ?_⟩
    · rw [h₁, h₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · exact congrArg Prod.snd ((pairEquiv pt I J).eq_symm_apply.1 h₁)

/-- **Kernels on sets are matrices**, and are composed like matrices. -/
theorem nonempty_entry_comp (h : IsPoint P pt) {I J L : Type}
    (A : Sh pt (fiberProduct (toPoint C I) (toPoint C J)))
    (B : Sh pt (fiberProduct (toPoint C J) (toPoint C L))) (i : I) (l : L) :
    Nonempty (entry (((kernels P sm h).comp (setObj h I) (setObj h J) (setObj h L)).obj (A, B)) i l ≅
      ∐ fun j => entry A i j ⊗ entry B j l) := by
  refine ⟨Sigma.whiskerEquiv (Equiv.ofBijective _ (bijective_middle pt i l)) fun x => eqToIso
    (congrArg₂ (fun M N : Vec => M ⊗ N) (congrArg (fun q => A.obj ⟨⟨⟨⟩⟩, q⟩) ?_)
      (congrArg (fun q => B.obj ⟨⟨⟨⟩⟩, q⟩) ?_))⟩
  all_goals
    have key := (pairEquiv_proj13 x.1).symm.trans ((pairEquiv pt I L).eq_symm_apply.1 x.2)
  · exact (pairEquiv pt I J).symm_apply_eq.2 (Prod.ext (congrArg Prod.fst key).symm rfl)
  · exact (pairEquiv pt J L).symm_apply_eq.2
      (Prod.ext (pairEquiv_snd x.1) (congrArg Prod.snd key).symm)

/-- The points of the diagonal of `I × I`. -/
theorem pairEquiv_diag {I : Type} (x : ((classes pt).obj (disc C I)).obj ⟨⟨⟩⟩) :
    pairEquiv pt I I (((classes pt).map (fiberProductDiag (toPoint C I))).app _ x) =
      (discEquiv pt I x, discEquiv pt I x) := by
  refine Prod.ext (congrArg (discEquiv pt I) ?_) (congrArg (discEquiv pt I) ?_)
  · have := congrArg (fun k => (((classes pt).map k).app ⟨⟨⟩⟩) x) (show fiberProductDiag (toPoint C I) ≫
      fiberProductFst _ _ = 𝟙 _ from TwoFiberProduct.liftOfIso_fst _ _ _ _ _ _)
    rw [Functor.map_comp, (classes pt).map_id] at this
    exact this
  · have := congrArg (fun k => (((classes pt).map k).app ⟨⟨⟩⟩) x) (show fiberProductDiag (toPoint C I) ≫
      fiberProductSnd _ _ = 𝟙 _ from TwoFiberProduct.liftOfIso_snd _ _ _ _ _ _)
    rw [Functor.map_comp, (classes pt).map_id] at this
    exact this

/-- The identity kernel of a set vanishes outside the diagonal. -/
theorem isZero_entry_id (h : IsPoint P pt) {I : Type} {i j : I} (hij : i ≠ j) :
    IsZero (entry ((kernels P sm h).id (setObj h I)) i j) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun x => by
    have e := (pairEquiv_diag x.1).symm.trans ((pairEquiv pt I I).eq_symm_apply.1 x.2)
    exact (hij ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))).elim)

/-- The identity kernel of a set is the unit on the diagonal. -/
theorem nonempty_entry_id (h : IsPoint P pt) {I : Type} (i : I) :
    Nonempty (entry ((kernels P sm h).id (setObj h I)) i i ≅ 𝟙_ Vec) := by
  let u : Unique (Fiber ((classes pt).map (fiberProductDiag (toPoint C I)))
      ⟨⟨⟨⟩⟩, (pairEquiv pt I I).symm (i, i)⟩) :=
    { default := ⟨(discEquiv pt I).symm i, (pairEquiv pt I I).eq_symm_apply.2
        ((pairEquiv_diag _).trans (by rw [Equiv.apply_symm_apply]))⟩
      uniq := fun x => Subtype.ext ((discEquiv pt I).eq_symm_apply.2 (congrArg Prod.fst
        ((pairEquiv_diag x.1).symm.trans ((pairEquiv pt I I).eq_symm_apply.1 x.2)))) }
  exact ⟨@coproductUniqueIso _ _ _ u _⟩

end Matrices

end ComplementaryLemmas.PointSheaves
