import Canon.LanglandsStatement.GradedVec.Sanity
import Canon.LanglandsStatement.Satake.Fusion.Product.Sanity
import Canon.Lemmas.RefinedNotions.SatakeTorus.Comparison
import Canon.Lemmas.RefinedNotions.SatakeTorus.FusionExchange
import Canon.Lemmas.RefinedNotions.SatakeTorus.FusionSections

/-!
# Tests for the commutativity constraint of fusion on the D-modules of a torus

* The constraint takes the convolution `a ⋆ b` of two elements to `b ⋆ a`, at all points and without
  a sign, and no other isomorphism does (`fusionConstraint_mul`, `eq_fusionConstraint_iff`).
* It does not depend on the curve, and applied twice it is the identity (`fusionConstraint_eq`,
  `fusionConstraint_trans`).
* It is the symmetry of a symmetric monoidal category, so natural and compatible with the
  associativity of convolution (`exists_symmetricCategory`).
* On the convolution of a delta module with itself it is the identity (`fusionConstraint_delta`).
* Over two equal points of a curve it exchanges the factors of the sections of the fusion product,
  which determines it, and it is the limit of the exchange over different points
  (`map_fusionValue`, `eq_fusionConstraint_of_sections`, `map_of_eq_exchange`).
* Convolution has another symmetry, with Koszul signs, and fusion does not give it
  (`exists_symmetricCategory_ne`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace
open LanglandsStatement StatementNotions.SatakeTorus
open scoped Classical

namespace RefinedNotions.TorusDModule.FusionTests

section Braided

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- If the exchange of two copies of an object is the identity, so is that of an isomorphic one. -/
theorem braiding_self_of_iso {X Y : C} (i : X ≅ Y) (h : (β_ Y Y).hom = 𝟙 _) :
    (β_ X X).hom = 𝟙 _ := by
  rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, h, Category.comp_id,
    Category.id_comp]

/-- If the exchange of two copies of the image of an object is the identity, so is that of two
copies of the object. -/
theorem braiding_self_of_map (F : C ⥤ D) [F.Braided] [F.Faithful] {X : C}
    (h : (β_ (F.obj X) (F.obj X)).hom = 𝟙 _) : (β_ X X).hom = 𝟙 _ :=
  F.map_injective <| by
    rw [Functor.map_braiding, h, Category.id_comp, Functor.Monoidal.δ_μ, F.map_id]

/-- If the exchange of two copies of an object is the identity, so is that of two copies of its
image. -/
theorem braiding_map_self (F : C ⥤ D) [F.Braided] {X : C} (h : (β_ X X).hom = 𝟙 _) :
    (β_ (F.obj X) (F.obj X)).hom = 𝟙 _ := by
  have e := F.map_braiding X X
  rw [h, F.map_id, ← cancel_epi (Functor.LaxMonoidal.μ F X X),
    ← cancel_mono (Functor.OplaxMonoidal.δ F X X)] at e
  simpa using e.symm

end Braided

/-- A symmetry is carried back along a fully faithful monoidal functor. -/
theorem exists_braiding_self_ne {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful] [SymmetricCategory D]
    {X : C} {Y : D} (i : F.obj X ≅ Y) (h : (β_ Y Y).hom ≠ 𝟙 _) :
    ∃ _ : SymmetricCategory C, (β_ X X).hom ≠ 𝟙 _ := by
  let b := SymmetricCategory.ofFullyFaithful F
  let _ : F.Braided :=
    { braided := fun A B => by
        simp +instances [b, SymmetricCategory.ofFullyFaithful, SymmetricCategory.ofFaithful,
          BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  exact ⟨b, fun e => h (braiding_self_of_iso i.symm (braiding_map_self F e))⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

section Curve

variable (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left]

/-- **The constraint takes `a ⋆ b` to `b ⋆ a`**, without a sign. -/
theorem fusionConstraint_mul (A B : TorusDModule k M) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p p' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)}
    (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x)
    (b : B.crystal.value R y) :
    Crystal.valueMap (fusionConstraint X A B).hom.1 R z
        (((convolution k M).product A B).mul h a b) =
      ((convolution k M).product B A).mul h' b a :=
  TorusDModule.fusionConstraint_mul X h h' a b

/-- **It is the only isomorphism that does.** -/
theorem eq_fusionConstraint_iff (A B : TorusDModule k M)
    (c : letI := convolutionMonoidal k M; A ⊗ B ≅ B ⊗ A) :
    c = fusionConstraint X A B ↔ ∀ {R : CommAlgCat.{u} k}
      {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
      {p p' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)}
      (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x)
      (b : B.crystal.value R y), Crystal.valueMap c.hom.1 R z
          (((convolution k M).product A B).mul h a b) =
        ((convolution k M).product B A).mul h' b a :=
  ⟨fun h => h ▸ TorusDModule.fusionConstraint_mul X, eq_fusionConstraint X⟩

/-- **It does not depend on the curve.** -/
theorem fusionConstraint_eq (Y : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 Y.hom]
    [IsSeparated Y.hom] [ConnectedSpace Y.left] (A B : TorusDModule k M) :
    fusionConstraint X A B = fusionConstraint Y A B :=
  eq_fusionConstraint Y (TorusDModule.fusionConstraint_mul X)

/-- **It is the symmetry of a symmetric monoidal category.** -/
theorem exists_symmetricCategory :
    letI := convolutionMonoidal k M
    ∃ _ : SymmetricCategory (TorusDModule k M), ∀ A B : TorusDModule k M,
      β_ A B = fusionConstraint X A B :=
  ⟨symmetricConvolution k M, braiding_eq_fusionConstraint X⟩

/-- **Applied twice it is the identity.** -/
theorem fusionConstraint_trans (A B : TorusDModule k M) :
    letI := convolutionMonoidal k M
    fusionConstraint X A B ≪≫ fusionConstraint X B A = Iso.refl (A ⊗ B) := by
  let := convolutionMonoidal k M
  obtain ⟨_, h⟩ := exists_symmetricCategory (M := M) X
  rw [← h, ← h]
  exact Iso.ext (SymmetricCategory.symmetry A B)

/-- **On the convolution of a delta module with itself it is the identity.** -/
theorem fusionConstraint_delta (y : TorusGrassmannianPoints k M) :
    letI := convolutionMonoidal k M
    fusionConstraint X (delta y) (delta y) = Iso.refl (delta y ⊗ delta y) := by
  obtain ⟨l, rfl⟩ := (cocharacterPoint_bijective k).2 y
  let := convolutionMonoidal k M
  let := symmetricConvolution k M
  let := LanglandsSatake.Torus.convolutionMonoidal k M
  let := LanglandsSatake.Torus.plainConvolutionSymmetric k M
  let := stalksBraided k M
  let := LanglandsSatake.Torus.toGradedVecConvolutionBraided k M
  rw [← braiding_eq_fusionConstraint]
  refine Iso.ext (braiding_self_of_map ((dModuleEquivalence k M).functor ⋙
    TorusSatakeCat.toGradedVec) (braiding_self_of_iso (TorusSatakeCat.toGradedVec.mapIso
      (stalksDeltaIso _) ≪≫ TorusSatakeCat.toGradedVecDeltaIso l)
        (GradedVecTests.braiding_character_self l)))

/-! ### Sections of the fusion product -/

attribute [local instance] zariskiTopologyPoints

/-- **The constraint exchanges the factors of the sections of the fusion product** over two equal
points of the curve, where their values are elements of the convolution. -/
theorem map_fusionValue (A B : TorusDModule k M) {V : Opens (PairPoint M X)}
    (s : (fusionProduct X (stalkFamily A) (stalkFamily B)).obj.obj
      (op ((Opens.map (exchangePoints M X)).obj V))) (y : (Opens.map (exchangePoints M X)).obj V) :
    ((deRhamCohomology k M).map (fusionConstraint X A B).hom).hom
        (pairToCohomology ((convolution k M).product A B) (fusionValue s y)) =
      pairToCohomology ((convolution k M).product B A)
        (fusionValue ((fusionProductExchange X _ _).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩) :=
  TorusDModule.map_fusionValue _ _ (TorusDModule.fusionConstraint_mul X) s y

/-- **The sections over two equal points determine the constraint.** -/
theorem eq_fusionConstraint_of_sections (A B : TorusDModule k M)
    (c : letI := convolutionMonoidal k M; A ⊗ B ≅ B ⊗ A)
    (hc : ∀ (V : Opens (PairPoint M X)) (s : (fusionProduct X (stalkFamily A)
      (stalkFamily B)).obj.obj (op ((Opens.map (exchangePoints M X)).obj V)))
      (y : (Opens.map (exchangePoints M X)).obj V), y.1.coordinate false = y.1.coordinate true →
        ((deRhamCohomology k M).map c.hom).hom
            (pairToCohomology ((convolution k M).product A B) (fusionValue s y)) =
          pairToCohomology ((convolution k M).product B A)
            (fusionValue ((fusionProductExchange X _ _).hom.hom.app (op V) s)
              ⟨y.1.exchange, y.2⟩)) : c = fusionConstraint X A B := by
  refine Iso.ext (eq_of_map_comp_pairToCohomology ((convolution k M).product A B)
    (DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => ?_))
  obtain ⟨y, hy, hyy⟩ := LanglandsSatake.exists_mem_closure_coordinate_eq (X := X) p.1 p.2
  have hp : DFinsupp.filter (fun p => y ∈ closure (pairStratum p.1 p.2)) (DirectSum.lof k _ _ p v) =
    (DirectSum.lof k _ _ p v : pairCohomology (stalkFamily A) (stalkFamily B)) :=
      DFinsupp.filter_single_pos _ _ hy
  have e := (hc ⊤ ⟨_, filter_mem_fusionSections (DirectSum.lof k _ _ p v) _⟩ ⟨y, trivial⟩ hyy).trans
    (map_fusionValue X A B (V := ⊤) _ _).symm
  exact (congrArg (((deRhamCohomology k M).map c.hom).hom ∘ₗ
      pairToCohomology ((convolution k M).product A B)) hp).symm.trans <| e.trans <|
    congrArg (((deRhamCohomology k M).map (fusionConstraint X A B).hom).hom ∘ₗ
      pairToCohomology ((convolution k M).product A B)) hp

/-- **The constraint is the limit of the exchange over different points of the curve**: if over
those the section `g` of the fusion product of `B` and `A` is the exchange of the section `f` of
that of `A` and `B`, then over two equal points it is the image of `f` under the constraint. -/
theorem map_of_eq_exchange {A B : TorusDModule k M}
    {f : PairPoint M X → pairCohomology (stalkFamily A) (stalkFamily B)}
    {g : PairPoint M X → pairCohomology (stalkFamily B) (stalkFamily A)}
    (hf : IsFusionProductSection _ _ f Set.univ) (hg : IsFusionProductSection _ _ g Set.univ)
    (h : ∀ y : PairPoint M X, y.coordinate false ≠ y.coordinate true →
      g y = exchangeFactors _ _ (f y.exchange)) (y : PairPoint M X) :
    ((deRhamCohomology k M).map (fusionConstraint X A B).hom).hom
        (pairToCohomology ((convolution k M).product A B) (f y.exchange)) =
      pairToCohomology ((convolution k M).product B A) (g y) :=
  (LinearMap.congr_fun
    (map_comp_pairToCohomology _ _ (TorusDModule.fusionConstraint_mul X)) _).trans
    (congrArg (pairToCohomology ((convolution k M).product B A))
      (Satake.FusionTests.eqOn_exchangeFactors isOpen_univ hf hg (fun y _ => h y)
        (Set.mem_univ y)).symm)

end Curve

/-- **Convolution has another symmetry**, with Koszul signs, and no curve gives it. -/
theorem exists_symmetricCategory_ne (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    letI := convolutionMonoidal k ℤ
    ∃ (_ : SymmetricCategory (TorusDModule k ℤ)) (A : TorusDModule k ℤ),
      ∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
        [ConnectedSpace X.left], β_ A A ≠ fusionConstraint X A A := by
  let := convolutionMonoidal k ℤ
  let := LanglandsSatake.Torus.convolutionMonoidal k ℤ
  let := LanglandsSatake.Torus.stalksMonoidal (k := k) (M := ℤ)
  let F₁ : (dModuleEquivalence k ℤ).functor.Monoidal :=
    letI := symmetricConvolution k ℤ
    letI := LanglandsSatake.Torus.plainConvolutionSymmetric k ℤ
    (stalksBraided k ℤ).toMonoidal
  obtain ⟨p, y, hy⟩ : ∃ (p : TorusGrassmannianPoints k ℤ →+ ℤ) (y : TorusGrassmannianPoints k ℤ),
      Odd (p y) := by
    refine ⟨(AddMonoidHom.eval (1 : ℤ)).comp (cocharacterEquiv k ℤ).symm.toAddMonoidHom,
      cocharacterEquiv k ℤ (AddMonoidHom.id ℤ), ?_⟩
    change Odd (((cocharacterEquiv k ℤ).symm (cocharacterEquiv k ℤ (AddMonoidHom.id ℤ))) 1)
    rw [AddEquiv.symm_apply_apply]
    exact odd_one
  let := koszulSymmetry (k := k) (Λ := TorusGrassmannianPoints k ℤ) p
  obtain ⟨b, hb⟩ := exists_braiding_self_ne
    ((dModuleEquivalence k ℤ).functor ⋙ LanglandsSatake.Torus.stalks k ℤ)
    ((LanglandsSatake.Torus.stalks k ℤ).mapIso (stalksDeltaIso y) ≪≫
      TorusSatakeCat.stalksDeltaIso y)
    (koszulHom_single_ne_id (k := k) (Λ := TorusGrassmannianPoints k ℤ) two_ne_zero p hy)
  exact ⟨b, delta y, fun X _ _ _ h => hb (congrArg Iso.hom (h.trans (fusionConstraint_delta X y)))⟩

end RefinedNotions.TorusDModule.FusionTests

end
