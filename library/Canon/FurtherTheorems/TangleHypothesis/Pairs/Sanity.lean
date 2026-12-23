import Canon.HigherCat.Pointed.Sanity
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.PairsOverObjects
import Canon.FurtherTheorems.TangleHypothesis.Pairs
import Canon.FurtherTheorems.TangleHypothesis.Sanity
import Canon.Tangle.Higher.Evaluation.Sanity

/-!
# Tests for the values of functors out of the delooped tangles

* The pairs with a given object `x` are the `m`-fold endomorphisms of `x`, for every target.
* A coherent map from the families of intervals is an object, up to weak homotopy equivalence, for
  every target.  So over an `(∞, m + k)`-category `C` the pairs are those in which the object is one
  of `C` itself.
* In an ordinary category the pairs for `m = 1` are the objects with an endomorphism, and for
  `m = 0` any two objects are a pair.  So `{0 < 1}` has two pairs for `m = 1` and four for `m = 0`.
* The pair of a functor consists of its values at the empty tangle and at the point.
* The objects of the category of functors are the homotopy coherent maps.
-/

namespace FurtherTheorems.TangleHypothesis

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherFusion.BoolOrder HigherTangle SSet.modelCategoryQuillen

universe u

/-- A homotopy coherent map is the map of the object that it gives. -/
theorem precomp_fst_comp_toMap {n : ℕ} (A C : NUpleSimplicialSpace.{u} n) :
    (coherentNat.precomp (fst A _) C : coherentNat A C ⟶ (functorCategory A C).core) ≫
      functorCategory.toMap A C = 𝟙 (coherentNat A C) :=
  (coherentNat.precomp_comp _ _ _).symm.trans
    ((congrArg (coherentNat.precomp · C) (lift_fst _ _)).trans (coherentNat.precomp_id _ _))

/-- The objects of the category of functors are the homotopy coherent maps. -/
theorem isIso_toMap {n : ℕ} (A C : NUpleSimplicialSpace.{u} n) :
    IsIso (functorCategory.toMap A C) :=
  @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (isIso_precomp_fst A C) inferInstance
    (precomp_fst_comp_toMap A C)

variable (m k : ℕ)

/-- The `m`-morphism of a pair. -/
noncomputable def cellOf (C : NUpleSimplicialSpace.{0} (m + k)) :
    pairSpace m k C ⟶ C.obj (op (cellIndex (m + k) m)) :=
  hoPullback.fst _ _ ≫
    coherentNat.evalAt (F := representable (cellIndex (m + k) m)) _ (ULift.up (𝟙 _))

/-- The object of a pair. -/
noncomputable def objectOf (C : NUpleSimplicialSpace.{0} (m + k)) : pairSpace m k C ⟶ C.core :=
  hoPullback.snd _ _ ≫
    coherentNat.evalAt (op (zeroIndex _)) (IntN.unit (m + k) (op (zeroIndex _)))

/-- The endomorphism of a functor is its value at the point. -/
theorem evPair_fst_evalAt (C : NUpleSimplicialSpace.{0} (m + k)) :
    evPair m k C ≫ hoPullback.fst _ _ ≫
        coherentNat.evalAt (F := representable (cellIndex (m + k) m)) (op (cellIndex (m + k) m))
          (ULift.up (𝟙 (cellIndex (m + k) m))) =
      functorCategory.toMap _ C ≫ coherentNat.evalAt _ (Tang.point 0 m k) := by
  have h := coherentNat.precomp_evalAt (G := C) (representable.desc (Tang.point 0 m k))
    (op (cellIndex (m + k) m)) (ULift.up (𝟙 (cellIndex (m + k) m)))
  rw [EvaluationSanity.desc_app_id] at h
  rw [← h, evPair, Category.assoc]
  exact congrArg (functorCategory.toMap _ C ≫ ·) (hoPullback.lift_fst_assoc _ _)

/-- The object of a functor is its value at the empty tangle. -/
theorem evPair_objectOf (C : NUpleSimplicialSpace.{0} (m + k)) :
    evPair m k C ≫ objectOf m k C = functorCategory.toMap _ C ≫ coherentNat.evalAt _
      (((Tang.empty 0 m k).app (op (zeroIndex _))).app (op ⦋0⦌) (IntN.unit (m + k) _)) := by
  rw [← coherentNat.precomp_evalAt, evPair, objectOf, Category.assoc]
  exact congrArg (functorCategory.toMap _ C ≫ ·) (hoPullback.lift_snd_assoc _ _)

/-- The functor of a map `F` of `(m + k)`-uple simplicial spaces. -/
def functorOf {n : ℕ} {A C : NUpleSimplicialSpace.{u} n} (F : A ⟶ C) : (functorCategory A C).Obj :=
  (coherentNat.precomp (fst A _) C).app (op ⦋0⦌) (coherentNat.ofNatTrans F)

/-- The functor of a map is this map. -/
theorem toMap_functorOf {n : ℕ} {A C : NUpleSimplicialSpace.{u} n} (F : A ⟶ C) :
    (functorCategory.toMap A C).app (op ⦋0⦌) (functorOf F) = coherentNat.ofNatTrans F :=
  congrArg (fun t => t.app (op ⦋0⦌) (coherentNat.ofNatTrans F)) (precomp_fst_comp_toMap A C)

/-- The object of a map `F` is the image of the empty tangle. -/
theorem objectOf_evPair_functorOf {C : NUpleSimplicialSpace.{0} (m + k)} (F : Tang 0 m k ⟶ C) :
    (objectOf m k C).app (op ⦋0⦌) ((evPair m k C).app (op ⦋0⦌) (functorOf F)) =
      (F.app (op (zeroIndex _))).app (op ⦋0⦌)
        (((Tang.empty 0 m k).app (op (zeroIndex _))).app (op ⦋0⦌) (IntN.unit (m + k) _)) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (functorOf F)) (evPair_objectOf m k C)).trans
    ((congrArg _ (toMap_functorOf F)).trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- The endomorphism of a map `F` is the image of the point. -/
theorem cellOf_evPair_functorOf {C : NUpleSimplicialSpace.{0} (m + k)} (F : Tang 0 m k ⟶ C) :
    (cellOf m k C).app (op ⦋0⦌) ((evPair m k C).app (op ⦋0⦌) (functorOf F)) =
      (F.app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (Tang.point 0 m k) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (functorOf F)) (evPair_fst_evalAt m k C)).trans
    ((congrArg _ (toMap_functorOf F)).trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- The pairs whose object is `x` are the `m`-fold endomorphisms of `x`. -/
theorem exists_isPullback_kEnd (C : NUpleSimplicialSpace.{0} (m + k)) (x : C.Obj) :
    ∃ j : kEnd m C x ⟶ pairSpace m k C, j ≫ cellOf m k C = kEnd.toCell m C x ∧
      IsPullback j (hoPullback.snd _ _) (hoPullback.snd _ _) (SSet.const (coherentNat.ofNatTrans
        (NUpleSimplicialSpace.constAt (IntN (m + k)) x)) : Δ[0] ⟶ _) := by
  let t : Δ[0] ⟶ coherentNat (IntN (m + k)) C :=
    SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (IntN (m + k)) x))
  have ht : (SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt
      (representableBoundary.{0} (cellIndex (m + k) m)) x)) : Δ[0] ⟶ _) =
        t ≫ coherentNat.precomp (boundaryIntervals m k) C := by
    rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, NUpleSimplicialSpace.comp_constAt]
  let j : kEnd m C x ⟶ pairSpace m k C := hoPullback.map (𝟙 _) t (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans ht)
  refine ⟨j, ?_, ⟨⟨hoPullback.map_snd _ _ _ _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => hoPullback.mk (s.fst ≫ hoPullback.fst _ _) s.snd (s.fst ≫ hoPullback.path _ _)
      ?_ ?_) (fun s => ?_) (fun s => hoPullback.mk_snd _ _ _ _ _) fun s l h₁ h₂ => ?_⟩⟩⟩
  · exact (hoPullback.map_fst_assoc _ _ _ _ _ _).trans
      (congrArg (hoPullback.fst _ _ ≫ ·) (Category.id_comp _))
  · rw [Category.assoc, hoPullback.condition₀, Category.assoc]
  · rw [ht, ← Category.assoc, ← s.condition, Category.assoc, hoPullback.condition₁, Category.assoc]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, Category.comp_id, hoPullback.mk_fst]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc]
      exact s.condition.symm
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        CategoryTheory.Functor.map_id, Category.comp_id]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.mk_fst, ← h₁, Category.assoc, hoPullback.map_fst, Category.comp_id]
    · rw [hoPullback.mk_snd, h₂]
    · rw [hoPullback.mk_path, ← h₁, Category.assoc, hoPullback.map_path,
        CategoryTheory.Functor.map_id, Category.comp_id]

/-- The contraction of the coherent maps out of the families of intervals. -/
noncomputable def contraction {n : ℕ} (C : NUpleSimplicialSpace.{0} n) :
    coherentNat (IntN n) C ⊗ Δ[1] ⟶ coherentNat (IntN n) C :=
  coherentNat.pair (IntN.contraction n) (fun _ _ g => (IntN.contraction_naturality n g).symm) C

/-- An end of the contraction of the coherent maps out of the families of intervals. -/
theorem comp_contraction {n : ℕ} (C : NUpleSimplicialSpace.{0} n) {α : IntN n ⟶ IntN n}
    (j : Fin 2) (e : ∀ X : SSet.{0}, X ⟶ X ⊗ Δ[1])
    (he : ∀ X L x, (e X).app L x =
      (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ j)))
    (h : ∀ K, e _ ≫ IntN.contraction n K = α.app K) :
    e _ ≫ contraction C = coherentNat.precomp α C := by
  ext L φ
  refine (congrArg ((contraction C).app L) (he _ L φ)).trans (Subtype.ext ?_)
  funext r σ
  refine congrArg (· ≫ φ.1 r σ) (NatTrans.ext (funext fun c => ?_))
  ext x
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (congrArg (fun t => t.app c x.1) (h σ.left))
    refine congrArg ((IntN.contraction n σ.left).app c) (Eq.trans ?_ (he _ c x.1).symm)
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl))
  · rfl

/-- A coherent map from the families of intervals is an object: evaluation at the unit intervals is
a weak homotopy equivalence. -/
theorem isWeakEquivalence_evalAt_unit {n : ℕ} (C : NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (coherentNat.evalAt (F := IntN n) (G := C) (op (zeroIndex n))
      (IntN.unit n _)) := by
  let u : representable.{0} (zeroIndex n) ⟶ IntN n :=
    representable.desc (IntN.unit n (op (zeroIndex n)))
  let p : IntN n ⟶ representable.{0} (zeroIndex n) :=
    { app := fun K => SSet.const (ULift.up (toZero K.unop))
      naturality := fun K K' g => by
        ext L x
        exact congrArg ULift.up (funext fun i => Subsingleton.elim _ _) }
  have hup : u ≫ p = 𝟙 _ := by
    ext K L x
    exact congrArg ULift.up (funext fun i => Subsingleton.elim _ _)
  have hu : IsWeakEquivalence (coherentNat.precomp u C) := by
    refine isWeakEquivalence_of_homotopyInverse _ (coherentNat.precomp p C) ?_ ?_
    · rw [← coherentNat.precomp_comp]
      refine (HomotopyClass.mk_eq_of_homotopy
        { h := contraction C
          h₀ := (comp_contraction C (α := 𝟙 _) 0 (fun _ => SSet.ι₀) (fun _ _ _ => rfl)
            (IntN.ι₀_contraction n)).trans (coherentNat.precomp_id _ _)
          h₁ := comp_contraction C 1 (fun _ => SSet.ι₁) (fun _ _ _ => rfl)
            fun K => (IntN.ι₁_contraction n K).trans ?_
          rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }).symm
      rfl
    · rw [← coherentNat.precomp_comp, hup, coherentNat.precomp_id]
  exact (congrArg IsWeakEquivalence (coherentNat.precomp_evalAt u _ _)).mp
    (hu.comp (CellSanity.isWeakEquivalence_evalAt_representable (zeroIndex n) C))

/-- The pairs of an object `x` of an `(∞, m + k)`-category, an `m`-morphism `η` and a path from the
boundary of `η` to the constant boundary at `x` are all pairs, up to weak homotopy equivalence. -/
theorem isWeakEquivalence_toPairSpace_of_isCompleteNFoldSegal {C : NUpleSimplicialSpace.{0} (m + k)}
    (hC : IsCompleteNFoldSegal C) : IsWeakEquivalence (objectPairs.toPairSpace m k C) :=
  isWeakEquivalence_toPairSpace m k fun K => hC.2.1 K.unop

/-- Into a target with discrete levels, the coherent map from the families of intervals of an object
`x` is the constant one. -/
theorem eq_ofNatTrans_constAt {n : ℕ} {C : NUpleSimplicialSpace.{0} n}
    {Q : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type} (hC : C = Q ⋙ discrete)
    (f : coherentNat (IntN n) C _⦋0⦌) :
    f = coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (IntN n) (C := C)
      ((coherentNat.evalAt (op (zeroIndex n)) (IntN.unit n _)).app (op ⦋0⦌) f)) := by
  subst hC
  obtain ⟨α, hα⟩ := FurtherNotions.FunctorCategorySpace.exists_eq_ofNatTrans (Q := Q) f
  obtain rfl : f = coherentNat.ofNatTrans α := Subtype.ext hα
  rw [coherentNat.evalAt_ofNatTrans]
  refine congrArg coherentNat.ofNatTrans
    (NatTrans.ext (funext fun K => discrete_hom_ext fun I => ?_))
  have h : SSet.π₀.mk I = SSet.π₀.mk (IntN.unit n K) :=
    (IntN.isWeakEquivalence_toUnit n K).bijective_mapπ₀.1 (congrArg SSet.π₀.mk rfl)
  refine (congrArg (discreteHomEquiv (α.app K)) h).trans (Eq.trans ?_
    (PointedSanity.constAt_app_vertex (IntN n) (C := Q ⋙ discrete) _ K I).symm)
  exact congrArg (fun t => t.app (op ⦋0⦌) (IntN.unit n (op (zeroIndex n))))
    (α.naturality (toZero K.unop).op)

/-- In an ordinary higher category, the pairs are the objects with an `m`-fold endomorphism. -/
theorem exists_pair_iff {C : NUpleSimplicialSpace.{0} (m + k)}
    {Q : (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ Type} (hC : C = Q ⋙ discrete) (x : C.Obj)
    (c : (C.obj (op (cellIndex (m + k) m))) _⦋0⦌) :
    (∃ v : Δ[0] ⟶ pairSpace m k C,
        v ≫ objectOf m k C = SSet.const x ∧ v ≫ cellOf m k C = SSet.const c) ↔
      ∃ w : Δ[0] ⟶ kEnd m C x, w ≫ kEnd.toCell m C x = SSet.const c := by
  obtain ⟨j, hj, hp⟩ := exists_isPullback_kEnd m k C x
  let e : coherentNat (IntN (m + k)) C ⟶ C.core :=
    coherentNat.evalAt (op (zeroIndex _)) (IntN.unit (m + k) _)
  have hev : SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (IntN (m + k)) x)) ≫
      e = (SSet.const x : Δ[0] ⟶ _) := (SSet.const_comp _ _).trans (congrArg SSet.const
    ((coherentNat.evalAt_ofNatTrans _ _ _).trans (PointedSanity.constAt_app_obj (IntN _) x _)))
  constructor
  · rintro ⟨v, hx, hc⟩
    obtain ⟨f, hf⟩ : ∃ f, SSet.const f = v ≫ hoPullback.snd _ _ :=
      ⟨SSet.yonedaEquiv _, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
    have hfx : e.app (op ⦋0⦌) f = x := by
      have h := (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ e) hf).trans
        ((Category.assoc _ _ _).trans hx))
      exact (SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
    have hv : v ≫ hoPullback.snd _ _ = 𝟙 _ ≫ SSet.const (coherentNat.ofNatTrans
        (NUpleSimplicialSpace.constAt (IntN (m + k)) x)) := by
      rw [← hf, Category.id_comp, eq_ofNatTrans_constAt hC f]
      exact congrArg (fun y => SSet.const (coherentNat.ofNatTrans
        (NUpleSimplicialSpace.constAt (IntN (m + k)) y))) hfx
    refine ⟨hp.lift v (𝟙 _) hv, ?_⟩
    rw [← hj, ← Category.assoc, hp.lift_fst, hc]
  · rintro ⟨w, hw⟩
    refine ⟨w ≫ j, ?_, ?_⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ?_).trans (SSet.comp_const w x))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) hp.w).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hev).trans (SSet.comp_const _ x))
    · rw [Category.assoc, hj, hw]

/-- In an ordinary category the pairs for `m = 1` are the objects with an endomorphism. -/
theorem exists_pair_nerve_iff (𝒞 : Type) [SmallCategory 𝒞] (x : 𝒞) {a b : 𝒞} (f : a ⟶ b) :
    (∃ v : Δ[0] ⟶ pairSpace 1 0 (PointedSanity.nerveSpace 𝒞),
        v ≫ objectOf 1 0 _ = SSet.const (PointedSanity.nerveObj x) ∧
          v ≫ cellOf 1 0 _ = SSet.const (PointedSanity.nerveHom f)) ↔ a = x ∧ b = x :=
  (exists_pair_iff 1 0 (Q := (Pi.eval _ 0).op ⋙ nerve 𝒞) rfl _ _).trans
    (PointedSanity.exists_point_kEnd_nerve_iff 𝒞 x f)

/-- For `m = 0` any two objects are a pair. -/
theorem exists_pair_zero {C : NUpleSimplicialSpace.{0} (0 + k)}
    {Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ ⥤ Type} (hC : C = Q ⋙ discrete) (x : C.Obj)
    (y : (C.obj (op (cellIndex (0 + k) 0))) _⦋0⦌) :
    ∃ v : Δ[0] ⟶ pairSpace 0 k C,
      v ≫ objectOf 0 k C = SSet.const x ∧ v ≫ cellOf 0 k C = SSet.const y :=
  (exists_pair_iff 0 k hC x y).2 (PointedSanity.exists_point_kEnd_zero C x y)

/-- The coherent maps to a target with discrete levels have only constant paths. -/
theorem hasConstantPaths_coherentNat {n : ℕ} (A : NUpleSimplicialSpace.{0} n)
    (Q : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type) : HasConstantPaths (coherentNat A (Q ⋙ discrete)) :=
  let j : discrete.obj (A ⟶ Q ⋙ discrete) ⟶ coherentNat A (Q ⋙ discrete) :=
    { app := fun Δ => ↾fun α =>
        ⟨CoherentFamily.ofNatTrans α _, CoherentFamily.ofNatTrans_isCoherent _ _⟩
      naturality := fun Δ Δ' f => by
        ext c
        exact Subtype.ext (funext fun n => funext fun σ => (whiskerLeft_fst_assoc _ _ _).symm) }
  have : IsIso j := (NatTrans.isIso_iff_isIso_app _).2 fun Δ => (isIso_iff_bijective _).2
    ⟨fun α β h => FurtherNotions.FunctorCategorySpace.ofNatTrans_injective (Q := Q)
      (n := Δ.unop) (congrArg Subtype.val h), fun φ =>
        (FurtherNotions.FunctorCategorySpace.exists_eq_ofNatTrans (Q := Q) φ).imp fun _ hα =>
          Subtype.ext hα.symm⟩
  hasConstantPaths_of_iso (asIso j).symm

/-- A coherent map out of a walking cell to a target with discrete levels is determined by its
value. -/
theorem evalAt_representable_injective {n : ℕ} (a : Fin n → SimplexCategory)
    (Q : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type) :
    Function.Injective ((coherentNat.evalAt (F := representable.{0} a) (G := Q ⋙ discrete) (op a)
      (ULift.up (𝟙 a))).app (op ⦋0⦌)) := by
  intro f g h
  obtain ⟨α, hα⟩ := FurtherNotions.FunctorCategorySpace.exists_eq_ofNatTrans (Q := Q) f
  obtain ⟨β, hβ⟩ := FurtherNotions.FunctorCategorySpace.exists_eq_ofNatTrans (Q := Q) g
  obtain rfl : f = coherentNat.ofNatTrans α := Subtype.ext hα
  obtain rfl : g = coherentNat.ofNatTrans β := Subtype.ext hβ
  replace h := (coherentNat.evalAt_ofNatTrans α _ _).symm.trans
    (h.trans (coherentNat.evalAt_ofNatTrans β _ _))
  refine congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun K => discrete_hom_ext ?_))
  rintro ⟨u⟩
  have e : ∀ γ : representable.{0} a ⟶ Q ⋙ discrete, (γ.app K).app (op ⦋0⦌) (ULift.up u) =
      Q.map u.op ((γ.app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a))) := fun γ =>
    (congrArg ((γ.app K).app (op ⦋0⦌)) (congrArg ULift.up (Category.comp_id u).symm)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) (ULift.up (𝟙 a))) (γ.naturality u.op))
  exact (e α).trans ((congrArg (Q.map u.op) h).trans (e β).symm)

/-- In an ordinary higher category a pair is determined by its object and its `m`-morphism. -/
theorem pair_ext {C : NUpleSimplicialSpace.{0} (m + k)}
    {Q : (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ Type} (hC : C = Q ⋙ discrete)
    {v w : Δ[0] ⟶ pairSpace m k C} (h₁ : v ≫ objectOf m k C = w ≫ objectOf m k C)
    (h₂ : v ≫ cellOf m k C = w ≫ cellOf m k C) : v = w := by
  have key : ∀ {X Y : SSet.{0}} (e : X ⟶ Y), Function.Injective (e.app (op ⦋0⦌)) →
      ∀ {a b : Δ[0] ⟶ X}, a ≫ e = b ≫ e → a = b := fun e he a b h =>
    SSet.yonedaEquiv.injective (he ((SSet.yonedaEquiv_comp a e).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_comp b e))))
  have hf : v ≫ hoPullback.fst _ _ = w ≫ hoPullback.fst _ _ := by
    subst hC
    exact key _ (evalAt_representable_injective _ Q)
      ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm))
  have hs : v ≫ hoPullback.snd _ _ = w ≫ hoPullback.snd _ _ :=
    key _ (fun f g h => (eq_ofNatTrans_constAt hC f).trans ((congrArg (fun x =>
        coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (IntN (m + k)) x)) h).trans
          (eq_ofNatTrans_constAt hC g).symm))
      ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
  refine hoPullback.hom_ext hf hs ?_
  have hZ : HasConstantPaths (coherentNat (representableBoundary.{0} (cellIndex (m + k) m)) C) :=
    hC ▸ hasConstantPaths_coherentNat _ Q
  have hp : ∀ u : Δ[0] ⟶ pairSpace m k C, u ≫ hoPullback.path _ _ =
      (u ≫ hoPullback.fst _ _) ≫ coherentNat.precomp (representableBoundaryι _) C ≫
        pathSpace.const _ := fun u => by
    rw [Category.assoc, hoPullback.condition₀_assoc, hZ.ev_comp_const, Category.comp_id]
  rw [hp, hp, hf]

/-- The ordered set `{0 < 1}` has two pairs for `m = 1`, the two objects with their identities. -/
theorem card_π₀_pairSpace_one_zero :
    Nat.card (SSet.π₀ (pairSpace 1 0 (catSpace (Fin 2)))) = 2 := by
  let ψ : SSet.π₀ (pairSpace 1 0 (catSpace (Fin 2))) → Fin 2 := fun p =>
    ((discreteHomEquiv (objectOf 1 0 (catSpace (Fin 2))) p : ComposableArrows (Fin 2) 0).obj 0)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨v, rfl⟩ := p.mk_surjective
      obtain ⟨w, rfl⟩ := q.mk_surjective
      let C := catSpace (Fin 2)
      let o (v : pairSpace 1 0 C _⦋0⦌) : ComposableArrows (Fin 2) 0 := (objectOf 1 0 C).app _ v
      let c (v : pairSpace 1 0 C _⦋0⦌) : ComposableArrows (Fin 2) 1 := (cellOf 1 0 C).app _ v
      have hc (v : pairSpace 1 0 C _⦋0⦌) : (c v).left = (o v).obj 0 ∧ (c v).right = (o v).obj 0 :=
        (exists_pair_nerve_iff (Fin 2) ((o v).obj 0) (c v).hom).1 ⟨SSet.const v,
          (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)),
          (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₁ rfl rfl
            (Subsingleton.elim _ _)))⟩
      have ho : o v = o w := ComposableArrows.ext₀ h
      have hcc : c v = c w := ComposableArrows.ext₁ ((hc v).1.trans (h.trans (hc w).1.symm))
        ((hc v).2.trans (h.trans (hc w).2.symm)) (Subsingleton.elim _ _)
      have hvw : (SSet.const v : Δ[0] ⟶ _) = SSet.const w :=
        pair_ext 1 0 (Q := catCells (Fin 2)) rfl
          ((SSet.const_comp _ _).trans ((congrArg SSet.const ho).trans (SSet.const_comp _ _).symm))
          ((SSet.const_comp _ _).trans ((congrArg SSet.const hcc).trans (SSet.const_comp _ _).symm))
      exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_const v).symm.trans
        ((congrArg SSet.yonedaEquiv hvw).trans (SSet.yonedaEquiv_const w)))
    · obtain ⟨v, hv, -⟩ := (exists_pair_nerve_iff (Fin 2) x (𝟙 x)).2 ⟨rfl, rfl⟩
      refine ⟨SSet.π₀.mk (SSet.yonedaEquiv v), ?_⟩
      exact congrArg (fun t : ComposableArrows (Fin 2) 0 => t.obj 0)
        ((SSet.yonedaEquiv_comp v _).symm.trans ((congrArg SSet.yonedaEquiv hv).trans
          (SSet.yonedaEquiv_const _)))
  rw [Nat.card_congr (Equiv.ofBijective ψ hψ), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- It has four pairs for `m = 0`, the pairs of objects. -/
theorem card_π₀_pairSpace_zero_one :
    Nat.card (SSet.π₀ (pairSpace 0 1 (catSpace (Fin 2)))) = 4 := by
  let C := catSpace (Fin 2)
  let o (v : SSet.π₀ (pairSpace 0 1 C)) : ComposableArrows (Fin 2) 0 :=
    discreteHomEquiv (objectOf 0 1 C) v
  let c (v : SSet.π₀ (pairSpace 0 1 C)) : ComposableArrows (Fin 2) 0 :=
    discreteHomEquiv (cellOf 0 1 C) v
  let ψ (p : SSet.π₀ (pairSpace 0 1 C)) : Fin 2 × Fin 2 := ((o p).obj 0, (c p).obj 0)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨v, rfl⟩ := p.mk_surjective
      obtain ⟨w, rfl⟩ := q.mk_surjective
      have ho : (objectOf 0 1 C).app (op ⦋0⦌) v = (objectOf 0 1 C).app (op ⦋0⦌) w :=
        ComposableArrows.ext₀ (F := o (.mk v)) (G := o (.mk w)) (congrArg Prod.fst h)
      have hc : (cellOf 0 1 C).app (op ⦋0⦌) v = (cellOf 0 1 C).app (op ⦋0⦌) w :=
        ComposableArrows.ext₀ (F := c (.mk v)) (G := c (.mk w)) (congrArg Prod.snd h)
      have hvw : (SSet.const v : Δ[0] ⟶ _) = SSet.const w :=
        pair_ext 0 1 (Q := catCells (Fin 2)) rfl
          ((SSet.const_comp _ _).trans ((congrArg SSet.const ho).trans (SSet.const_comp _ _).symm))
          ((SSet.const_comp _ _).trans ((congrArg SSet.const hc).trans (SSet.const_comp _ _).symm))
      exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_const v).symm.trans
        ((congrArg SSet.yonedaEquiv hvw).trans (SSet.yonedaEquiv_const w)))
    · obtain ⟨v, hv, hw⟩ := exists_pair_zero 1 (C := C) (Q := catCells (Fin 2)) rfl
        (ComposableArrows.mk₀ x.1) (ComposableArrows.mk₀ x.2)
      have e {S : Type} (g : pairSpace 0 1 C ⟶ discrete.obj S) {y : S}
          (h : v ≫ g = SSet.const (Y := discrete.obj S) y) : g.app _ (SSet.yonedaEquiv v) = y :=
        (SSet.yonedaEquiv_comp v _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
          (SSet.yonedaEquiv_const _))
      exact ⟨SSet.π₀.mk (SSet.yonedaEquiv v), Prod.ext
        (congrArg (fun t : ComposableArrows (Fin 2) 0 => t.obj 0) (e _ hv))
        (congrArg (fun t : ComposableArrows (Fin 2) 0 => t.obj 0) (e _ hw))⟩
  rw [Nat.card_congr (Equiv.ofBijective ψ hψ), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin]

end FurtherTheorems.TangleHypothesis
