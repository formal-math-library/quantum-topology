import Canon.InfinityCat.Collage.Proofs.Contractible
import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerPointSpace
import Canon.Lemmas.DerivedGeometry.ReducedPoints.UnderIndexThickenings

/-!
# Contractibility of the cones of points with given reduction

Let `A` be reduced, `R₁` a reduced algebra of finite type over it and `ρ : H₀(S) → A` surjective
with nilpotent kernel. On the algebras `z` of finite type over `A` with a map from `R₁` to their
reduction, the points of `S` with the given reduction have a contractible cone space: choose
`P = k[x₁, …, xₙ]` onto `R₁`. The points over the thickenings of `z ⊗ P` have as colimit the pairs
of a point over `z` and one over the formal completion of `P`, naturally in `z`.

## Main results

* `ReducedPoints.isContractible_coneSpace_pointSpace`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry CommDGAlgCat CoherentNerve.Collage

open scoped TensorProduct

namespace CoherentNerve.Collage

variable {E : Type (u + 1)} [Category.{u} E] {M : Eᵒᵖ ⥤ SSet.{u}} {G : ℕᵒᵖ ⥤ E ⥤ E}
  {u₁ : ℕᵒᵖ ⥤ E} (ν : ∀ m, 𝟭 E ⟶ G.obj (op m))
  (μ : ∀ m, (Functor.const E).obj (u₁.obj (op m)) ⟶ G.obj (op m))
  (hν : ∀ {m l : ℕ} (h : m ⟶ l) (x : E), (ν l).app x ≫ (G.map h.op).app x = (ν m).app x)
  (hμ : ∀ {m l : ℕ} (h : m ⟶ l) (x : E),
    (μ l).app x ≫ (G.map h.op).app x = u₁.map h.op ≫ (μ m).app x)
  (d : Cocone (u₁.rightOp ⋙ M))

/-- The pair of restrictions along the two natural maps, at one stage. -/
noncomputable def pairLeg (m : ℕ) : (G.obj (op m)).op ⋙ M ⟶ tensorConst M d.pt where
  app a := lift (M.map ((ν m).app a.unop).op) (M.map ((μ m).app a.unop).op ≫ d.ι.app m)
  naturality a b f := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      rw [lift_fst]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ ((congrArg (lift _ _ ≫ ·) (whiskerRight_fst _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _)))).symm
      refine (M.map_comp _ _).symm.trans ((congrArg M.map ?_).trans (M.map_comp _ _))
      exact congrArg Quiver.Hom.op ((ν m).naturality f.unop).symm
    · refine (Category.assoc _ _ _).trans ?_
      rw [lift_snd]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ ((congrArg (lift _ _ ≫ ·) (whiskerRight_snd _ _)).trans
        (lift_snd _ _)).symm
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine (M.map_comp _ _).symm.trans (congrArg M.map ?_)
      exact congrArg Quiver.Hom.op (((μ m).naturality f.unop).symm.trans (Category.id_comp _))

include hν hμ in
/-- The pairs of restrictions commute with the transition maps. -/
theorem pairLeg_map {m l : ℕ} (h : m ⟶ l) (a : Eᵒᵖ) :
    M.map ((G.map h.op).app a.unop).op ≫ (pairLeg ν μ d l).app a = (pairLeg ν μ d m).app a := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
    refine Eq.trans ?_ (lift_fst _ _).symm
    exact (M.map_comp _ _).symm.trans (congrArg (fun f => M.map f.op) (hν h a.unop))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
    refine Eq.trans ?_ (lift_snd _ _).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ d.ι.app l) ((M.map_comp _ _).symm.trans
      ((congrArg (fun f => M.map f.op) (hμ h a.unop)).trans (M.map_comp _ _)))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (d.w h))

/-- The presheaves over a tower of functors, over the pairs. -/
noncomputable def pairCocone :
    Cocone (G.rightOp ⋙ Functor.opHom E E ⋙ (Functor.whiskeringRight _ _ _).obj M) where
  pt := tensorConst M d.pt
  ι :=
    { app := pairLeg ν μ d
      naturality := fun _ _ h => (NatTrans.ext (funext (pairLeg_map ν μ hν hμ d h))).trans
        (Category.comp_id _).symm }

end CoherentNerve.Collage

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommAlgCat.{u} k}
  {Z : (semifreeAlgebras k).Obj}
  (ρ : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)

/-- The points with given reduction of the algebras over `A`. -/
noncomputable abbrev reducedPointSpace : (Over A)ᵒᵖ ⥤ SSet.{u} :=
  pointSpace ρ (AlgHom.id k A)

/-- The values of a space-valued functor on a tower of quotients, over that on the algebra. -/
noncomputable def completionCocone (P : (Over A)ᵒᵖ ⥤ SSet.{u}) {D : Over A} {G : ℕᵒᵖ ⥤ Over A}
    (q : (Functor.const ℕᵒᵖ).obj D ⟶ G) : Cocone (G.rightOp ⋙ P) where
  pt := P.obj (op D)
  ι :=
    { app := fun j => P.map (q.app (op j)).op
      naturality := fun i j g => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (P.map_comp _ _).symm.trans (congrArg P.map ?_)
        exact congrArg Quiver.Hom.op ((q.naturality g.op).symm.trans (Category.id_comp _)) }

variable [IsReduced A] (R₁ : Index A)

/-- A space-valued functor on algebras over `A`, on the algebras under an index. -/
noncomputable abbrev underSpace (P : (Over A)ᵒᵖ ⥤ SSet.{u}) : (UnderIndex R₁)ᵒᵖ ⥤ SSet.{u} :=
  (underIndexForget R₁).op ⋙ P

/-- The points with given reduction, under an index. -/
noncomputable abbrev underPointSpace : (UnderIndex R₁)ᵒᵖ ⥤ SSet.{u} :=
  underSpace R₁ (reducedPointSpace ρ)

variable {R₁} {n : ℕ} (π : MvPolynomial (Fin n) k →ₐ[k] R₁.obj.left)

/-- The point of the polynomials in `A`. -/
noncomputable abbrev polynomialPoint : CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ A :=
  CommAlgCat.ofHom (R₁.obj.hom.hom.comp π)

omit [Algebra ℚ k] in
/-- The two points of a joint algebra in `A` agree. -/
theorem jointPointOver_eq (x : UnderIndex R₁) :
    jointPointOver π x = jointPoint x.right.obj.hom.hom (polynomialPoint π).hom := by
  refine Algebra.TensorProduct.ext' fun b p => ?_
  rw [show (b ⊗ₜ[k] p : underAlg x ⊗[k] MvPolynomial (Fin n) k) = (b ⊗ₜ 1) * (1 ⊗ₜ p) by simp,
    map_mul, map_mul, jointPointOver_tmul_one, jointPointOver_one_tmul]
  simp [polynomialPoint]

/-- A joint algebra maps to its thickenings. -/
noncomputable def toThickenings (x : UnderIndex R₁) :
    (Functor.const ℕᵒᵖ).obj (jointOver (polynomialPoint π) x.right.obj) ⟶
      Prod.sectL ℕᵒᵖ x ⋙ thickeningsOver π where
  app j := Over.homMk (CommAlgCat.ofHom
      (Ideal.Quotient.mkₐ k (jointIdeal π x ^ (j.unop + 1))))
    (CommAlgCat.hom_ext (jointPointOver_eq π x))
  naturality _ _ _ := Over.OverMorphism.ext (CommAlgCat.hom_ext
    (Algebra.TensorProduct.ext' fun _ _ => rfl))

/-- The polynomials map to the thickenings of `π`. -/
noncomputable def toGenerators :
    (Functor.const ℕᵒᵖ).obj (polynomialOver (polynomialPoint π)) ⟶ generatorsOver π where
  app j := Over.homMk (CommAlgCat.ofHom
      (Ideal.Quotient.mkₐ k (RingHom.ker π ^ (j.unop + 1))))
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  naturality _ _ _ := Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

variable [IsNoetherianRing k]

/-- The points over the completion of a joint algebra. -/
theorem isWeakEquivalence_desc_thickenings (hρ : ∀ x, ρ x = 0 → IsNilpotent x) (x : UnderIndex R₁)
    {c : Cocone ((Prod.sectL ℕᵒᵖ x ⋙ thickeningsOver π).rightOp ⋙ reducedPointSpace ρ)}
    (hc : IsColimit c) :
    HigherCat.IsWeakEquivalence (hc.desc
      (completionCocone (reducedPointSpace ρ) (toThickenings π x))) := by
  have : Algebra.FiniteType k x.right.obj.left := x.right.property
  have : Algebra.FiniteType k (x.right.obj.left ⊗[k] MvPolynomial (Fin n) k) :=
    Algebra.FiniteType.trans this (inferInstance : Algebra.FiniteType x.right.obj.left
      (x.right.obj.left ⊗[k] MvPolynomial (Fin n) k))
  have : IsNoetherianRing (jointOver (polynomialPoint π) x.right.obj).left :=
    Algebra.FiniteType.isNoetherianRing k (x.right.obj.left ⊗[k] MvPolynomial (Fin n) k)
  refine isWeakEquivalence_desc_pointSpace (D := jointOver (polynomialPoint π) x.right.obj) ρ _ hρ
    (jointIdeal π x) (fun z hz => ?_) (toThickenings π x)
    (fun j => (Ideal.Quotient.mk_surjective (I := jointIdeal π x ^ (j + 1)) :))
    (fun j => ⟨j + 1, fun z hz =>
      ((Ideal.Quotient.eq_zero_iff_mem (I := jointIdeal π x ^ (j + 1))).2 hz :)⟩)
    (fun N => ⟨N, fun z hz => Ideal.pow_le_pow_right N.le_succ
      ((Ideal.Quotient.eq_zero_iff_mem (I := jointIdeal π x ^ (N + 1))).1 hz :)⟩)
    hc _ fun j => hc.fac _ j
  refine (AlgHom.congr_fun (jointPointOver_eq π x) z).symm.trans ?_
  exact (congrArg (reductionHom A x.right.obj) (RingHom.mem_ker.1 hz)).trans (map_zero _)

omit [IsReduced A] in
/-- The points over the completion of the polynomials. -/
theorem isWeakEquivalence_desc_generators (hρ : ∀ x, ρ x = 0 → IsNilpotent x)
    {c : Cocone ((generatorsOver π).rightOp ⋙ reducedPointSpace ρ)} (hc : IsColimit c) :
    HigherCat.IsWeakEquivalence (hc.desc
      (completionCocone (reducedPointSpace ρ) (toGenerators π))) := by
  have : IsNoetherianRing (polynomialOver (polynomialPoint π)).left :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) k))
  refine isWeakEquivalence_desc_pointSpace (D := polynomialOver (polynomialPoint π)) ρ _ hρ
    (RingHom.ker π) (fun z hz => ?_) (toGenerators π)
    (fun j => (Ideal.Quotient.mk_surjective (I := RingHom.ker π ^ (j + 1)) :))
    (fun j => ⟨j + 1, fun z hz =>
      ((Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker π ^ (j + 1))).2 hz :)⟩)
    (fun N => ⟨N, fun z hz => Ideal.pow_le_pow_right N.le_succ
      ((Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker π ^ (N + 1))).1 hz :)⟩)
    hc _ fun j => hc.fac _ j
  exact (congrArg R₁.obj.hom.hom (RingHom.mem_ker.1 hz)).trans (map_zero _)

variable (hπ : Function.Surjective π)

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The inclusions in the thickenings commute with the projections. -/
theorem toUnderThickening_proj {m l : ℕ} (h : m ⟶ l) (x : UnderIndex R₁) :
    (toUnderThickening π hπ l).app x ≫ ((underThickenings π hπ).map h.op).app x =
      (toUnderThickening π hπ m).app x :=
  underHom_ext (Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun b => by
    show Ideal.Quotient.mk _ (Algebra.TensorProduct.map _ (AlgHom.id k _) (b ⊗ₜ 1)) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl)))

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The maps from the thickenings of `π` commute with the projections. -/
theorem fromGeneratorTower_proj {m l : ℕ} (h : m ⟶ l) (x : UnderIndex R₁) :
    (fromGeneratorTower π hπ l).app x ≫ ((underThickenings π hπ).map h.op).app x =
      (generatorTower π hπ).map h.op ≫ (fromGeneratorTower π hπ m).app x :=
  underHom_ext (Over.OverMorphism.ext (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k
    (AlgHom.ext fun p => by
      show Ideal.Quotient.mk _ (Algebra.TensorProduct.map _ (AlgHom.id k _)
        ((1 : underAlg x) ⊗ₜ p)) = Ideal.Quotient.mk _ ((1 : underAlg x) ⊗ₜ p)
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl))))

variable (P : (Over A)ᵒᵖ ⥤ SSet.{u})

/-- The values on the thickenings, as a sequence. -/
noncomputable abbrev thickeningPoints : ℕ ⥤ (UnderIndex R₁)ᵒᵖ ⥤ SSet.{u} :=
  (underThickenings π hπ).rightOp ⋙ Functor.opHom _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (underSpace R₁ P)

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The values of the colimit of the points over the thickenings are Kan complexes. -/
theorem kanComplex_thickeningPoints (hK : ∀ B, SSet.KanComplex (P.obj B))
    {c : Cocone (thickeningPoints π hπ P)} (hc : IsColimit c) (a : (UnderIndex R₁)ᵒᵖ) :
    SSet.KanComplex (c.pt.obj a) := by
  have : ∀ m, SSet.KanComplex ((thickeningPoints π hπ P ⋙
      (evaluation (UnderIndex R₁)ᵒᵖ SSet.{u}).obj a).obj m) :=
    fun m => hK _
  exact CobordismProgram.SphereGamma.kanComplex_pt
    (isColimitOfPreserves ((evaluation (UnderIndex R₁)ᵒᵖ SSet.{u}).obj a) hc)

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- **The points over the thickenings are, in the limit, pairs of points.** -/
theorem isWeakEquivalence_pair
    (hgen : ∀ {c : Cocone ((generatorsOver π).rightOp ⋙ P)} (hc : IsColimit c),
      HigherCat.IsWeakEquivalence (hc.desc (completionCocone P (toGenerators π))))
    (hthick : ∀ (x : UnderIndex R₁)
      {c : Cocone ((Prod.sectL ℕᵒᵖ x ⋙ thickeningsOver π).rightOp ⋙ P)}
      (hc : IsColimit c),
      HigherCat.IsWeakEquivalence (hc.desc (completionCocone P (toThickenings π x))))
    (hjoint : ∀ B, HigherCat.IsWeakEquivalence
      (lift (P.map (toJointLeft (polynomialPoint π) B).op)
        (P.map (toJointRight (polynomialPoint π) B).op)))
    {d : Cocone ((generatorTower π hπ).rightOp ⋙ underSpace R₁ P)} (hd : IsColimit d)
    {c : Cocone (thickeningPoints π hπ P)} (hc : IsColimit c) (a : (UnderIndex R₁)ᵒᵖ)
    (f : c.pt.obj a ⟶ (tensorConst (underSpace R₁ P) d.pt).obj a)
    (hf : ∀ m, (c.ι.app m).app a ≫ f =
      (pairLeg (toUnderThickening π hπ) (fromGeneratorTower π hπ) d m).app a) :
    HigherCat.IsWeakEquivalence f := by
  let hev := isColimitOfPreserves ((evaluation (UnderIndex R₁)ᵒᵖ SSet.{u}).obj a) hc
  let eP : d.pt ⟶ P.obj (op (polynomialOver (polynomialPoint π))) :=
    hd.desc (completionCocone P (toGenerators π))
  have hP : HigherCat.IsWeakEquivalence eP := hgen hd
  refine
    (HigherCat.IsWeakEquivalence.tensor_left ((underSpace R₁ P).obj a) hP).of_comp_right ?_
  have e : f ≫ ((underSpace R₁ P).obj a ◁ eP) =
      hev.desc (completionCocone P (toThickenings π a.unop)) ≫
        lift (P.map (toJointLeft (polynomialPoint π) a.unop.right.obj).op)
          (P.map
            (toJointRight (polynomialPoint π) a.unop.right.obj).op) := by
    refine hev.hom_ext fun m => ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf m)).trans ?_)
    refine Eq.trans ?_ (hev.fac_assoc (completionCocone P (toThickenings π a.unop)) m _).symm
    refine (lift_whiskerLeft _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    refine congrArg₂ CartesianMonoidalCategory.lift ?_ ?_
    · refine Eq.trans ?_ (P.map_comp _ _)
      exact congrArg P.map (congrArg Quiver.Hom.op
        (Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (hd.fac (completionCocone P (toGenerators π)) m)).trans ?_)
      refine (P.map_comp _ _).symm.trans
        (Eq.trans ?_ (P.map_comp _ _))
      exact congrArg P.map (congrArg Quiver.Hom.op
        (Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))))
  exact (congrArg HigherCat.IsWeakEquivalence e).mpr
    ((hthick a.unop hev).comp (hjoint _))

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- There is a point over some thickening of `π`. -/
theorem exists_vertex_generatorTower (hK : ∀ B, SSet.KanComplex (P.obj B))
    (hgen : ∀ {c : Cocone ((generatorsOver π).rightOp ⋙ P)} (hc : IsColimit c),
      HigherCat.IsWeakEquivalence (hc.desc (completionCocone P (toGenerators π))))
    (hne : Nonempty ((P.obj (op (polynomialOver (polynomialPoint π)))) _⦋0⦌))
    {d : Cocone ((generatorTower π hπ).rightOp ⋙ underSpace R₁ P)} (hd : IsColimit d)
    [SSet.KanComplex d.pt] :
    ∃ m, Nonempty (((underSpace R₁ P).obj (op ((generatorTower π hπ).obj (op m)))) _⦋0⦌) := by
  obtain ⟨x₀⟩ := hne
  have : SSet.KanComplex (P.obj (op (polynomialOver (polynomialPoint π)))) :=
    hK _
  have hP : HigherCat.IsWeakEquivalence (hd.desc (completionCocone P (toGenerators π))) :=
    hgen hd
  obtain ⟨g, -, -⟩ := HigherCat.IsWeakEquivalence.exists_homotopyInverse
    (X := d.pt) (Y := P.obj (op (polynomialOver (polynomialPoint π)))) hP
  obtain ⟨m, x, -⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) hd)
    (g.app (op ⦋0⦌) x₀)
  exact ⟨m, ⟨x⟩⟩

omit [Algebra ℚ k] [IsNoetherianRing k] in
include hπ in
/-- The cone space of a functor with the three properties of the points is contractible. -/
theorem isContractible_coneSpace_of_completions (hK : ∀ B, SSet.KanComplex (P.obj B))
    (hgen : ∀ {c : Cocone ((generatorsOver π).rightOp ⋙ P)} (hc : IsColimit c),
      HigherCat.IsWeakEquivalence (hc.desc (completionCocone P (toGenerators π))))
    (hthick : ∀ (x : UnderIndex R₁)
      {c : Cocone ((Prod.sectL ℕᵒᵖ x ⋙ thickeningsOver π).rightOp ⋙ P)}
      (hc : IsColimit c),
      HigherCat.IsWeakEquivalence (hc.desc (completionCocone P (toThickenings π x))))
    (hjoint : ∀ B, HigherCat.IsWeakEquivalence
      (lift (P.map (toJointLeft (polynomialPoint π) B).op)
        (P.map (toJointRight (polynomialPoint π) B).op)))
    (hne : Nonempty ((P.obj (op (polynomialOver (polynomialPoint π)))) _⦋0⦌)) :
    SSet.IsContractible (coneSpace (underSpace R₁ P) : SSet.{u + 1}) := by
  have : ∀ a, SSet.KanComplex ((underSpace R₁ P).obj a) := fun a =>
    hK _
  let d := colimit.cocone ((generatorTower π hπ).rightOp ⋙ underSpace R₁ P)
  let c := colimit.cocone (thickeningPoints π hπ P)
  have : ∀ m, SSet.KanComplex (((generatorTower π hπ).rightOp ⋙ underSpace R₁ P).obj m) :=
    fun m => hK _
  have : SSet.KanComplex d.pt :=
    CobordismProgram.SphereGamma.kanComplex_pt
      (A := (generatorTower π hπ).rightOp ⋙ underSpace R₁ P) (c := d) (colimit.isColimit _)
  have : ∀ a, SSet.KanComplex (c.pt.obj a) :=
    kanComplex_thickeningPoints π hπ P hK (colimit.isColimit _)
  let pc := pairCocone (toUnderThickening π hπ) (fromGeneratorTower π hπ)
    (toUnderThickening_proj π hπ) (fromGeneratorTower_proj π hπ) d
  let φ : c.pt ⟶ tensorConst (underSpace R₁ P) d.pt := colimit.desc _ pc
  have hφι : ∀ m a, (c.ι.app m).app a ≫ φ.app a =
      (pairLeg (toUnderThickening π hπ) (fromGeneratorTower π hπ) d m).app a := fun m a =>
    congrArg (fun t => NatTrans.app t a) (colimit.ι_desc pc m)
  have hφ : ∀ a, InfinityCat.IsHomotopyEquivalence (φ.app a) := fun a => by
    have : SSet.KanComplex ((tensorConst (underSpace R₁ P) d.pt).obj a) :=
      HigherCat.kanComplex_tensor ((underSpace R₁ P).obj a) d.pt
    exact InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence
      (isWeakEquivalence_pair π hπ P hgen hthick hjoint (colimit.isColimit _)
        (colimit.isColimit _) a _ fun m => hφι m a)
  obtain ⟨m₀, ⟨x⟩⟩ :=
    exists_vertex_generatorTower π hπ P hK hgen hne (d := d) (colimit.isColimit _)
  exact isContractible_coneSpace (T := fun m => (underThickenings π hπ).obj (op m))
    (toUnderThickening π hπ) (fromGeneratorTower π hπ) (fun m => 𝟙 _) φ (colimit.isColimit _)
    (colimit.isColimit _) hφ
    (fun m a => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (hφι m (op a))).trans
      ((lift_fst _ _).trans (Category.id_comp _).symm)))
    (fun m a => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (hφι m (op a))).trans
      ((lift_snd _ _).trans (Category.id_comp _).symm)))
    x

/-- **The cone space of the points with given reduction is contractible.** -/
theorem isContractible_coneSpace_pointSpace (hρ : ∀ x, ρ x = 0 → IsNilpotent x)
    (hρ' : Function.Surjective ρ) (R : Index A) :
    SSet.IsContractible (coneSpace (underPointSpace ρ R) : SSet.{u + 1}) := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 R.property.1
  exact isContractible_coneSpace_of_completions π hπ (reducedPointSpace ρ)
    (fun B => kanComplex_pointSpace ρ _ B) (fun hc => isWeakEquivalence_desc_generators ρ π hρ hc)
    (fun x _ hc => isWeakEquivalence_desc_thickenings ρ π hρ x hc)
    (fun B => isWeakEquivalence_pointSpace_joint ρ _ _ B)
    (nonempty_pointSpace_polynomial ρ _ _ hρ')

end ReducedPoints
