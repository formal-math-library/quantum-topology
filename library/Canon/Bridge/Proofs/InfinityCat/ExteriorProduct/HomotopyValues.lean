import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SquareOperations

/-!
# The values of an exterior product in homotopy categories

Let `bf : B ⟶ E` and `cf : C ⟶ E` be symmetric monoidal functors under `A`.  An exterior product
`P` out of the bar construction `B ×_A C` is, in the homotopy category of `E`, `bf b ⊗ cf c` on
objects `(b, c)` over `[0]`, naturally; and at an object `(b, a, c)` over `[1]` the values of its
two faces differ by the actions and the associator
`(bf b ⊗ bf a) ⊗ cf c ≅ bf b ⊗ (cf a ⊗ cf c)`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main definitions and results

* `InfinityCat.IsExteriorProduct.nonempty_operations`: the operations of an exterior product.
* `InfinityCat.IsExteriorProduct.Operations.valueIso`: the value over `[0]`.
* `InfinityCat.IsExteriorProduct.Operations.valueIso_natural`: it is natural.
* `InfinityCat.IsExteriorProduct.Operations.valueIso_face`: the two faces of an object over `[1]`.
-/

universe u w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

namespace Operators

variable {V : Type w} [Category.{v} V] {P : V ⥤ FinPtd.{u}} (hP : IsOperatorCategory P)

/-- The two bracketings of three operations: an operation `o` to an object, followed by two maps
that agree with the bracketings of operations to `b`, `a`, `c`. -/
theorem face_ext {s : V} {X X₀ X₁ b a a' c ba ac : Colours hP} {o : s ⟶ X.1}
    (ho : IsUniversalArrow P o) (k₀ : X ⟶ X₀) (k₁ : X ⟶ X₁) (φ₀ : X₀ ⟶ ba ⊗ c)
    (φ₁ : X₁ ⟶ b ⊗ ac) (μ₀ : ba ⟶ b ⊗ a) (μ₁ : ac ⟶ a' ⊗ c) (e : a ⟶ a')
    {ob : s ⟶ b.1} {oa : s ⟶ a.1} {oa' : s ⟶ a'.1} {oc : s ⟶ c.1} {oba : s ⟶ ba.1}
    {oac : s ⟶ ac.1} (H₀ : Disjoint (selection (x := ba) oba) (selection (x := c) oc))
    (H₁ : Disjoint (selection (x := b) ob) (selection (x := ac) oac))
    (Hba : Disjoint (selection (x := b) ob) (selection (x := a) oa))
    (Hac : Disjoint (selection (x := a') oa') (selection (x := c) oc))
    (h₀ : o ≫ k₀.1 ≫ φ₀.1 = combine hP (x := ba) (y := c) oba oc H₀)
    (h₁ : o ≫ k₁.1 ≫ φ₁.1 = combine hP (x := b) (y := ac) ob oac H₁)
    (hμ₀ : oba ≫ μ₀.1 = combine hP (x := b) (y := a) ob oa Hba)
    (hμ₁ : oac ≫ μ₁.1 = combine hP (x := a') (y := c) oa' oc Hac) (he : oa ≫ e.1 = oa') :
    k₁ ≫ φ₁ ≫ b ◁ μ₁ = k₀ ≫ φ₀ ≫ μ₀ ▷ c ≫ (α_ b a c).hom ≫ b ◁ (e ▷ c) := by
  refine colourHom_ext (f := o) ho ?_
  have H : Disjoint (selection (combine hP (x := b) (y := a) ob oa Hba))
      (selection (x := c) oc) := by
    rw [← hμ₀]
    exact (congrArg (Disjoint · _) (selection_comp_colourHom (x := ba) oba μ₀)).mpr H₀
  have hu := disjoint_union_left.1
    ((congrArg (Disjoint · _) (selection_combine hP (x := b) (y := a) ob oa Hba)).mp H)
  have hc₂ : Disjoint (selection (x := a) oa) (selection (x := c) oc) := hu.2
  calc o ≫ (k₁ ≫ φ₁ ≫ b ◁ μ₁).1
      = (o ≫ k₁.1 ≫ φ₁.1) ≫ (tensorMap hP (𝟙 b) μ₁).1 := by
        simp only [Category.assoc]; rfl
    _ = combine hP (x := b) (y := tensorColour hP a' c) (ob ≫ (𝟙 b : b ⟶ b).1) (oac ≫ μ₁.1)
          (by
            have e₀ := selection_comp_colourHom (x := b) (y := b) ob (𝟙 b)
            have e₁ := selection_comp_colourHom (x := ac) oac μ₁
            exact (congrArg₂ Disjoint e₀ e₁).mpr H₁) :=
        (congrArg (· ≫ _) h₁).trans (combine_tensorMap hP _ _ H₁ (𝟙 b) μ₁)
    _ = combine hP (x := b) (y := tensorColour hP a' c) ob
          (combine hP (x := a') (y := c) oa' oc Hac) (by
            rw [← hμ₁]
            exact (congrArg (Disjoint _) (selection_comp_colourHom (x := ac) oac μ₁)).mpr H₁) :=
        combine_congr hP (Category.comp_id _) hμ₁ _
    _ = combine hP (x := b) (y := tensorColour hP a c) ob
          (combine hP (x := a) (y := c) oa oc hc₂)
          ((congrArg (Disjoint _) (selection_combine hP (x := a) (y := c) oa oc hc₂)).mpr
            (disjoint_union_right.2 ⟨Hba, hu.1⟩)) ≫
          (tensorMap hP (𝟙 b) (tensorMap hP e (𝟙 c))).1 := by
        refine Eq.symm ((combine_tensorMap hP _ _ _ _ _).trans ?_)
        exact combine_congr hP (Category.comp_id _) ((combine_tensorMap hP _ _ _ _ _).trans
          (combine_congr hP he (Category.comp_id _) _)) _
    _ = combine hP (x := tensorColour hP b a) (y := c)
          (combine hP (x := b) (y := a) ob oa Hba) oc H ≫ (assocIso hP b a c).hom.1 ≫
          (tensorMap hP (𝟙 b) (tensorMap hP e (𝟙 c))).1 := by
        rw [← Category.assoc]
        exact congrArg (· ≫ _) (combine_assocIso hP _ _ _ Hba H).symm
    _ = (o ≫ k₀.1 ≫ φ₀.1) ≫ (tensorMap hP μ₀ (𝟙 c)).1 ≫ (assocIso hP b a c).hom.1 ≫
          (tensorMap hP (𝟙 b) (tensorMap hP e (𝟙 c))).1 := by
        rw [h₀, ← Category.assoc (combine hP oba oc H₀)]
        refine congrArg (· ≫ _) ((combine_tensorMap hP _ _ _ _ _).trans ?_).symm
        exact combine_congr hP hμ₀ (Category.comp_id _) _
    _ = _ := by simp only [Category.assoc]; rfl

/-- An isomorphism over `{*, 1}` lies over the identity. -/
theorem isHomLift_id_of_isIso {x y : V} (g : x ⟶ y) [IsIso g] (hx : P.obj x = FinPtd.of 1)
    (hy : P.obj y = FinPtd.of 1) : P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) g := by
  refine IsHomLift.of_fac P _ _ hx hy ?_
  let φ : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 := eqToHom hx.symm ≫ P.map g ≫ eqToHom hy
  let ψ : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 := eqToHom hy.symm ≫ P.map (inv g) ≫ eqToHom hx
  have h : φ ≫ ψ = 𝟙 _ := by simp [φ, ψ]
  refine Eq.symm (funext fun (j : Fin 1) => ?_)
  have hj : (φ j).bind ψ = some j := congrFun h j
  change φ j = some j
  rcases hk : φ j with _ | k
  · rw [hk] at hj; exact absurd hj (by simp)
  · exact congrArg some (Subsingleton.elim (α := Fin 1) k j)

open SymmetricMonoidalInfinityCategory in
/-- An operation followed by the image of the iso of a tensor triple is the combination of the
images of the operations of the triple. -/
theorem comp_map_tripleIso {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {x : C.total _⦋0⦌}
    {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
    {t : Edge x w.1} (h : C.IsTensorTriple r₀ r₁ t)
    {s : ((truncation 2).obj D.total).HomotopyCategory}
    (k : s ⟶ (ofSymMon hf).functor.obj (HomotopyCategory.mk x)) :
    ∃ H, (k ≫ (ofSymMon hf).op (x := colourAt C w) (opClass C t)) ≫
        ((colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
            (ofSymMon hf)).map (tripleIso h).hom ≫
          (tensorComparison (isOperatorCategory_homotopyIndex C)
            (isOperatorCategory_homotopyIndex D) (ofSymMon hf) (colourAt C a)
            (colourAt C b)).inv).1 =
      combine (isOperatorCategory_homotopyIndex D) (x := (ofSymMon hf).colour (colourAt C a))
        (y := (ofSymMon hf).colour (colourAt C b))
        (k ≫ (ofSymMon hf).op (x := colourAt C a) (opClass C r₀))
        (k ≫ (ofSymMon hf).op (x := colourAt C b) (opClass C r₁)) H := by
  have e := (Iso.eq_comp_inv _).2 (tripleIso_map hf h)
  have key := (congrArg (k ≫ ·) (opClass_tripleIso (a := (underlyingMap f hf.1).app _ a)
    (b := (underlyingMap f hf.1).app _ b) (w := (underlyingMap f hf.1).app _ w)
    (isTensorTriple_map hf h))).trans
    (comp_combine (isOperatorCategory_homotopyIndex D) k _ _ _)
  exact ⟨_, (Category.assoc _ _ _).trans ((congrArg
    (fun j => k ≫ (ofSymMon hf).op (x := colourAt C w) (opClass C t) ≫ j)
    (congrArg Subtype.val e).symm).trans key)⟩

end Operators

open Operators SymmetricMonoidalInfinityCategory

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}

namespace functorBar

/-- The component in `B` of an object of the bar construction over `s`. -/
noncomputable abbrev fibreFst {B' C' : SSet.{u}} {qB : B' ⟶ NDelta.{u} 1}
    {qC : C' ⟶ NDelta.{u} 1} (p : A ⟶ NDelta.{u} 1) (f : A ⟶ B') (g : A ⟶ C')
    (s : (NDelta.{u} 1) _⦋0⦌) :
    (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) s : SSet.{u}) ⟶
      fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p) s :=
  fibreMap (pullback.fst _ _) rfl s

/-- The component in `C` of an object of the bar construction over `s`. -/
noncomputable abbrev fibreSnd {B' C' : SSet.{u}} {qB : B' ⟶ NDelta.{u} 1}
    {qC : C' ⟶ NDelta.{u} 1} (p : A ⟶ NDelta.{u} 1) (f : A ⟶ B') (g : A ⟶ C')
    (s : (NDelta.{u} 1) _⦋0⦌) :
    (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) s : SSet.{u}) ⟶
      fibre (leftModuleOfFunctor.toAlgebra qC g ≫ p) s :=
  fibreMap (pullback.snd _ _)
    (by rw [barToBase, ← Category.assoc, ← Category.assoc, pullback.condition]) s

end functorBar

namespace IsExteriorProduct

open functorBar

variable {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}

/-- The image in `E` of the family of `B` of an object of the bar construction. -/
noncomputable abbrev fstFamily (bf : B.total ⟶ E.total) :
    functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶ E.total :=
  pullback.fst _ _ ≫ rightModuleOfFunctor.source (associativeMonoidal B.proj) f ≫
    pullback.fst B.proj (NDelta.cut 1) ≫ bf

/-- The image in `E` of the family of `C` of an object of the bar construction. -/
noncomputable abbrev sndFamily (cf : C.total ⟶ E.total) :
    functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶ E.total :=
  pullback.snd _ _ ≫ leftModuleOfFunctor.source (associativeMonoidal C.proj) g ≫
    pullback.fst C.proj (NDelta.cut 1) ≫ cf

/-- The operations out of the family of all entries of an object of the bar construction: to the
families of its two components and to its value, with their laws. -/
structure Operations (P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g
    ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    (p : A ⟶ NDelta.{u} 1) (bf : B.total ⟶ E.total) (cf : C.total ⟶ E.total) where
  /-- The family of all entries. -/
  family : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶ E.total
  /-- The operations to the family of the component in `B`. -/
  toFst : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map (fstFamily bf))
  /-- The operations to the family of the component in `C`. -/
  toSnd : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map (sndFamily cf))
  /-- The operations to the value. -/
  toValue : mapHomotopyCategory ((truncation 2).map family) ⟶
    mapHomotopyCategory ((truncation 2).map
      (P ≫ associativeUnderlying E.proj ≫ (underlying E.proj).ι))
  isUniversal_toFst : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toFst.app x)
  isUniversal_toSnd : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toSnd.app x)
  isUniversal_toValue : ∀ x, IsUniversalArrow (homotopyIndex E.proj) (toValue.app x)
  isHomLift_toFst : ∀ v : (fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
    (homotopyIndex E.proj).IsHomLift (FinPtd.rho.{u} 2 0) (toFst.app (HomotopyCategory.mk v.1))
  isHomLift_toSnd : ∀ v : (fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
    (homotopyIndex E.proj).IsHomLift (FinPtd.rho.{u} 2 1) (toSnd.app (HomotopyCategory.mk v.1))
  isHomLift_toValue : ∀ v : (fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
    (homotopyIndex E.proj).IsHomLift (FinPtd.fold.{u} 2) (toValue.app (HomotopyCategory.mk v.1))
  toFst_entry : ∀ x : (fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌,
    ∃ h, (toFst.app (HomotopyCategory.mk x.1) ≫ edgeClass E
        (((rightModuleOfFunctor.entryEdge ((fibreFst p f g _).app _ x)).map
          (pullback.fst B.proj (NDelta.cut 1))).map bf)) ≫ eqToHom h =
      toSnd.app (HomotopyCategory.mk x.1) ≫ edgeClass E
        (((leftModuleOfFunctor.entryEdge ((fibreSnd p f g _).app _ x)).map
          (pullback.fst C.proj (NDelta.cut 1))).map cf)

/-- An exterior product has a map to the squares over its sides with the same value. -/
theorem exists_squares
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC p P) :
    ∃ k : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
        exteriorSquares (associativeMonoidal E.proj),
      k ≫ exteriorSquares.sides (associativeMonoidal E.proj) =
          functorBar.sides _ _ f g hB hC ∧
        AreNaturallyEquivalent (k ≫ exteriorSquares.value (associativeMonoidal E.proj))
          (P ≫ (deltaUnderlying 1 (associativeMonoidal E.proj)).ι) := by
  obtain ⟨-, -, hhB, hhC, hfg, hPv⟩ := hP
  have hqE := isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal) E.proj
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration (associativeMonoidal E.proj)
  have ht := exteriorSquares.trivialFibrations_fst hqE hhB hhC hfg
  refine ⟨trivialFibrationSection ht ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, trivialFibrationSection_comp_assoc]
  · have hn := hPv.comp_left (trivialFibrationSection ht)
    rw [trivialFibrationSection_comp_assoc] at hn
    rw [Category.assoc]
    exact hn.symm

/-- A map to the squares over the sides of the bar construction lies over it. -/
theorem squares_comp_toBase
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC p P)
    {k : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
      exteriorSquares (associativeMonoidal E.proj)}
    (hks : k ≫ exteriorSquares.sides (associativeMonoidal E.proj) =
      functorBar.sides _ _ f g hB hC) :
    k ≫ pullback.snd _ _ ≫
        rightSelfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) =
      barToBase p (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) := by
  obtain ⟨-, hg, -, hhC, -, -⟩ := hP
  have h := congrArg (· ≫ snd _ _ ≫ arrowEnd _ 1 ≫ associativeMonoidal E.proj) hks
  simp only [exteriorSquares.sides, functorBar.sides, leftModuleOfFunctor.arrow, Category.assoc,
    lift_snd_assoc, reassoc_of% map_arrowEnd, hhC.1] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [rightSelfTensored.toBase, selfTensored.toBase, selfTensored.toOperad,
      Category.assoc]
  · simp only [barToBase]
    rw [pullback.condition_assoc]
    refine congrArg (pullback.snd _ _ ≫ ·) ?_
    change pullback.snd g _ ≫ selfTensored.toOperad _ ≫ associativeMonoidal C.proj = _
    rw [← pullback.condition_assoc, hg.1]
    rfl

/-- An exterior product has operations. -/
theorem nonempty_operations
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC p P)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf) :
    Nonempty (Operations P p bf cf) := by
  obtain ⟨k, hks, Hθ, hθ₀, hθ₁, hθi⟩ := exists_squares hP
  have hbase := squares_comp_toBase hP hks
  obtain ⟨-, -, -, -, hfg, -⟩ := hP
  let π := pullback.fst E.proj (NDelta.cut.{u} 1)
  let jθ := toPath Hθ ≫ exteriorSquares.fstArrow E
  have hside₁ : k ≫ exteriorSquares.sideFstArrow E = pullback.fst _ _ ≫
      rightModuleOfFunctor.arrow (associativeMonoidal B.proj) f ≫
        (ihom (Δ[1] : SSet.{u})).map hB ≫ exteriorSquares.fstArrow E := by
    have h := congrArg (· ≫ fst _ _ ≫ exteriorSquares.fstArrow E) hks
    simp only [functorBar.sides, Category.assoc, lift_fst_assoc] at h
    exact h
  have hside₂ : k ≫ exteriorSquares.sideSndArrow E = pullback.snd _ _ ≫
      leftModuleOfFunctor.arrow (associativeMonoidal C.proj) g ≫
        (ihom (Δ[1] : SSet.{u})).map hC ≫ exteriorSquares.fstArrow E := by
    have h := congrArg (· ≫ snd _ _ ≫ exteriorSquares.fstArrow E) hks
    simp only [functorBar.sides, Category.assoc, lift_snd_assoc] at h
    exact h
  have hB₀ : (k ≫ exteriorSquares.dropLastArrow E) ≫ arrowEnd E.total 0 =
      k ≫ exteriorSquares.family E := by
    rw [Category.assoc, exteriorSquares.dropLastArrow_zero]
  have hC₀ : (k ≫ exteriorSquares.dropFirstArrow E) ≫ arrowEnd E.total 0 =
      k ≫ exteriorSquares.family E := by
    rw [Category.assoc, exteriorSquares.dropFirstArrow_zero]
  have hV₀ : (k ≫ exteriorSquares.valueArrow E) ≫ arrowEnd E.total 0 =
      k ≫ exteriorSquares.family E := by
    rw [Category.assoc, exteriorSquares.valueArrow_zero]
  have hB₁ : (k ≫ exteriorSquares.dropLastArrow E) ≫ arrowEnd E.total 1 = fstFamily bf := by
    rw [Category.assoc, exteriorSquares.dropLastArrow_one, ← Category.assoc, hside₁]
    simp only [exteriorSquares.fstArrow, rightModuleOfFunctor.arrow, fstFamily,
      rightModuleOfFunctor.source, rightSelfTensored.source, Category.assoc, map_arrowEnd,
      reassoc_of% map_arrowEnd, hBb]
  have hC₁ : (k ≫ exteriorSquares.dropFirstArrow E) ≫ arrowEnd E.total 1 = sndFamily cf := by
    rw [Category.assoc, exteriorSquares.dropFirstArrow_one, ← Category.assoc, hside₂]
    simp only [exteriorSquares.fstArrow, leftModuleOfFunctor.arrow, sndFamily,
      leftModuleOfFunctor.source, selfTensored.source, Category.assoc, map_arrowEnd,
      reassoc_of% map_arrowEnd, hCc]
  have hθ₀' : jθ ≫ arrowEnd E.total 0 =
      (k ≫ exteriorSquares.valueArrow E) ≫ arrowEnd E.total 1 := by
    rw [Category.assoc k, exteriorSquares.valueArrow_one, ← reassoc_of% hθ₀]
    simp only [jθ, exteriorSquares.fstArrow, Category.assoc, map_arrowEnd,
      reassoc_of% toPath_arrowEnd_zero]
  have hθ₁' : jθ ≫ arrowEnd E.total 1 = P ≫ associativeUnderlying E.proj ≫
      (underlying E.proj).ι := by
    simp only [jθ, exteriorSquares.fstArrow, associativeUnderlying, Category.assoc, map_arrowEnd,
      reassoc_of% toPath_arrowEnd_one, reassoc_of% hθ₁, Subcomplex.lift_ι]
  have hvV : ∀ X, IsIso ((arrowTrans jθ hθ₀' hθ₁').app X) := by
    intro X
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq ?_ ((hθi x).map π)))
    refine Eq.trans ?_ ((arrowOf_edge _).trans
      (ihomEdge_ihomMap π ((toPath Hθ).app _ x))).symm
    refine congrArg (π.app _) (Eq.trans ?_ (ihomEdge_app (toPath Hθ) x).symm)
    rw [toPath, MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    rfl
  have huniv : ∀ (j : exteriorSquares (associativeMonoidal E.proj) ⟶
      (ihom (Δ[1] : SSet.{u})).obj E.total) {a b}
      (h₀ : (k ≫ j) ≫ arrowEnd E.total 0 = a) (h₁ : (k ≫ j) ≫ arrowEnd E.total 1 = b),
      (∀ x, IsCoCartesianEdge E.proj (arrowOf (j.app _ x)).edge) → ∀ X,
        IsUniversalArrow (homotopyIndex E.proj) ((arrowTrans (k ≫ j) h₀ h₁).app X) := by
    intro j a b h₀ h₁ hj X
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    exact isUniversalArrow_edgeClass E
      (e := Edge.mk (arrowOf ((k ≫ j).app _ x)).edge _ _) (hj (k.app _ x))
  have hlift : ∀ (j : exteriorSquares (associativeMonoidal E.proj) ⟶
      (ihom (Δ[1] : SSet.{u})).obj E.total) {a b}
      (h₀ : (k ≫ j) ≫ arrowEnd E.total 0 = a) (h₁ : (k ≫ j) ≫ arrowEnd E.total 1 = b)
      (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) x,
      E.proj.app _ (arrowOf (j.app _ (k.app _ x))).edge = ComposableArrows.mk₁ φ →
        (homotopyIndex E.proj).IsHomLift φ
          ((arrowTrans (k ≫ j) h₀ h₁).app (HomotopyCategory.mk x)) :=
    fun j a b h₀ h₁ φ x hx => isHomLift_homMk (projNerve E)
      (Edge.mk (arrowOf ((k ≫ j).app _ x)).edge _ _) φ hx
  have hv0 : ∀ v : (fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
      (rightSelfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj))).app _
          ((pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _
            (k.app _ v.1)) = NDelta.pt fun _ => ⦋0⦌ := fun v =>
    (congrArg (fun φ : _ ⟶ NDelta.{u} 1 => φ.app _ v.1) hbase).trans
      ((vertex_mem_fibre_iff _ _ _).1 v.2)
  refine ⟨⟨k ≫ exteriorSquares.family E, arrowTrans _ hB₀ hB₁, arrowTrans _ hC₀ hC₁,
    arrowTrans _ hV₀ rfl ≫ arrowTrans jθ hθ₀' hθ₁',
    huniv _ hB₀ hB₁ fun x => (exteriorSquares.isCoCartesianEdge_arrows x).1,
    huniv _ hC₀ hC₁ fun x => (exteriorSquares.isCoCartesianEdge_arrows x).2.1,
    fun X => ?_, fun v => hlift _ hB₀ hB₁ _ v.1 (exteriorSquares.proj_app_dropLastArrow (hv0 v)),
    fun v => hlift _ hC₀ hC₁ _ v.1 (exteriorSquares.proj_app_dropFirstArrow (hv0 v)),
    fun v => ?_, fun x => ?_⟩⟩
  · have := hvV X
    exact (huniv _ hV₀ rfl (fun x => (exteriorSquares.isCoCartesianEdge_arrows x).2.2) X).comp
      (isUniversalArrow_of_isIso _)
  · have hl := hlift _ hV₀ rfl _ v.1 (exteriorSquares.proj_app_valueArrow (hv0 v))
    have := hvV (HomotopyCategory.mk v.1)
    have hid := isHomLift_id_of_isIso (P := homotopyIndex E.proj)
      ((arrowTrans jθ hθ₀' hθ₁').app (HomotopyCategory.mk v.1))
      (IsHomLift.codomain_eq (homotopyIndex E.proj) (FinPtd.fold.{u} 2)
        ((arrowTrans (k ≫ exteriorSquares.valueArrow E) hV₀ rfl).app (HomotopyCategory.mk v.1)))
      (colourAt E ((P ≫ associativeUnderlying E.proj).app _ v.1)).2
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (homotopyIndex E.proj) _ _ _ _ _ _ _ hl _ hid
  · have hh : (pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f ≫
        f ≫ pullback.fst B.proj (NDelta.cut 1) ≫ bf :
          functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶ E.total) =
        pullback.snd _ _ ≫ leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g ≫
          g ≫ pullback.fst C.proj (NDelta.cut 1) ≫ cf := by
      rw [pullback.condition_assoc, ← hBb, ← hCc, reassoc_of% hfg]
    have a₁ := congrArg (fun φ : _ ⟶ E.total => φ.app _ x.1) hh
    let eB := ((rightModuleOfFunctor.entryEdge ((fibreFst p f g _).app _ x)).map
      (pullback.fst B.proj (NDelta.cut 1))).map bf
    let eC := ((leftModuleOfFunctor.entryEdge ((fibreSnd p f g _).app _ x)).map
      (pullback.fst C.proj (NDelta.cut 1))).map cf
    let eB' := Edge.mk eB.edge eB.src_eq (eB.tgt_eq.trans a₁)
    refine ⟨congrArg HomotopyCategory.mk a₁, ?_⟩
    have hr : edgeClass E eB ≫ eqToHom (congrArg HomotopyCategory.mk a₁) = edgeClass E eB' := by
      have := TwoCells.eqToHom_homMk_eqToHom (E := E.total) eB.toTruncated eB'.toTruncated rfl
        rfl (congrArg HomotopyCategory.mk a₁)
      rw [eqToHom_refl, Category.id_comp] at this
      exact this
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans ?_)
    refine exteriorSquares.homMk_square_entries (k.app _ x.1)
      (e₁ := Edge.mk (arrowOf ((k ≫ exteriorSquares.dropLastArrow E).app _ x.1)).edge _ _)
      (e₂ := eB') (e₃ := Edge.mk
        (arrowOf ((k ≫ exteriorSquares.dropFirstArrow E).app _ x.1)).edge _ _) (e₄ := eC)
      rfl ?_ rfl ?_
    · refine (congrArg (fun φ : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj)
        f g ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total => (arrowOf (φ.app _ x.1)).edge) hside₁).trans ?_
      refine ((arrowOf_edge _).trans (ihomEdge_ihomMap π _)).trans ?_
      refine (congrArg (π.app _) (ihomEdge_ihomMap hB _)).trans ?_
      refine (congrArg (fun φ : associativeMonoidalTotal B.proj ⟶ E.total => φ.app _ _)
        hBb).trans ?_
      exact congrArg (fun e => bf.app _ ((pullback.fst B.proj (NDelta.cut 1)).app _ e))
        (arrowOf_edge _).symm
    · refine (congrArg (fun φ : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj)
        f g ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total => (arrowOf (φ.app _ x.1)).edge) hside₂).trans ?_
      refine ((arrowOf_edge _).trans (ihomEdge_ihomMap π _)).trans ?_
      refine (congrArg (π.app _) (ihomEdge_ihomMap hC _)).trans ?_
      refine (congrArg (fun φ : associativeMonoidalTotal C.proj ⟶ E.total => φ.app _ _)
        hCc).trans ?_
      exact congrArg (fun e => cf.app _ ((pullback.fst C.proj (NDelta.cut 1)).app _ e))
        (arrowOf_edge _).symm

/-- The projection of the bar construction to `N(Δᵒᵖ)`. -/
noncomputable abbrev barProj (f : A ⟶ associativeMonoidalTotal B.proj)
    (g : A ⟶ associativeMonoidalTotal C.proj) (p : A ⟶ NDelta.{u} 1) :
    functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶ NDelta.{u} 1 :=
  barToBase p (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
    (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g)

/-- The values over `[0]`, as objects over `{*, 1}`. -/
noncomputable def valueColours
    (P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})) (p : A ⟶ NDelta.{u} 1) :
    ((truncation 2).obj
        (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex E) :=
  mapHomotopyCategory ((truncation 2).map ((fibre _ _).ι ≫ P)) ⋙ assocColours E

/-- The map of values of an edge of the bar construction. -/
noncomputable abbrev valueMap
    (P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    {x y : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌}
    (e : Edge x y) :
    (assocColours E).obj (HomotopyCategory.mk (P.app _ x)) ⟶
      (assocColours E).obj (HomotopyCategory.mk (P.app _ y)) :=
  (assocColours E).map (HomotopyCategory.homMk (e.map P).toTruncated)

theorem eqToHom_colour_val {D : SymmetricMonoidalInfinityCategory.{u}}
    {x y : Colours (isOperatorCategory_homotopyIndex D)} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by
  subst h; rfl

namespace Operations

variable (O : Operations P p bf cf) (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  (hf : IsMonoidalFunctor p (associativeMonoidal B.proj) f)
  (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g)

/-- The image in `E` of the component in `B` of an object over `[0]`. -/
noncomputable abbrev fstColour (v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
      SSet.{u}) _⦋0⦌) : Colours (isOperatorCategory_homotopyIndex E) :=
  (colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
      (ofSymMon hbf)).obj
    ((rightModuleOfFunctor.markedColours hf.1).obj
      (HomotopyCategory.mk ((fibreFst p f g _).app _ v)))

/-- The image in `E` of the component in `C` of an object over `[0]`. -/
noncomputable abbrev sndColour (v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
      SSet.{u}) _⦋0⦌) : Colours (isOperatorCategory_homotopyIndex E) :=
  (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
      (ofSymMon hcf)).obj
    ((leftModuleOfFunctor.markedColours hg.1).obj
      (HomotopyCategory.mk ((fibreSnd p f g _).app _ v)))

include O in
theorem disjoint_toFst_toSnd (v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
    SSet.{u}) _⦋0⦌) :
    Disjoint (selection (x := fstColour hbf hf v) (O.toFst.app (HomotopyCategory.mk v.1)))
      (selection (x := sndColour hcf hg v) (O.toSnd.app (HomotopyCategory.mk v.1))) := by
  rw [selection_of_isHomLift (x := fstColour hbf hf v) _ (O.isHomLift_toFst v),
    selection_of_isHomLift (x := sndColour hcf hg v) _ (O.isHomLift_toSnd v)]
  exact (disjoint_rho (i := (0 : Fin 2)) (j := 1) (by decide)).comp _

/-- The value over `[0]` is the tensor product of the two components. -/
noncomputable def valueIso (v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
      SSet.{u}) _⦋0⦌) :
    (valueColours P p).obj (HomotopyCategory.mk v) ≅ fstColour hbf hf v ⊗ sndColour hcf hg v :=
  descIso (x := (valueColours P p).obj (HomotopyCategory.mk v))
    (O.isUniversal_toValue (HomotopyCategory.mk v.1))
    (isUniversalArrow_combine (isOperatorCategory_homotopyIndex E)
      (disjoint_toFst_toSnd O hbf hcf hf hg v) (O.isUniversal_toFst _) (O.isUniversal_toSnd _))
    (by
      refine Eq.trans ?_ (selection_combine (isOperatorCategory_homotopyIndex E) _ _ _).symm
      rw [selection_of_isHomLift (x := (valueColours P p).obj (HomotopyCategory.mk v)) _
          (O.isHomLift_toValue v),
        selection_of_isHomLift (x := fstColour hbf hf v) _ (O.isHomLift_toFst v),
        selection_of_isHomLift (x := sndColour hcf hg v) _ (O.isHomLift_toSnd v),
        ← comp_union, ← fold_two])

theorem toValue_valueIso (v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
    SSet.{u}) _⦋0⦌) :
    O.toValue.app (HomotopyCategory.mk v.1) ≫ (valueIso O hbf hcf hf hg v).hom.1 =
      combine (isOperatorCategory_homotopyIndex E) (x := fstColour hbf hf v)
        (y := sndColour hcf hg v) (O.toFst.app (HomotopyCategory.mk v.1))
        (O.toSnd.app (HomotopyCategory.mk v.1)) (disjoint_toFst_toSnd O hbf hcf hf hg v) := by
  rw [valueIso]
  exact fac_descIso (P := homotopyIndex E.proj)
    (x := (valueColours P p).obj (HomotopyCategory.mk v))

/-- An edge to an object over `[0]`, then the operations to the components: the operation to
their tensor product through the value. -/
theorem toValue_valueMap_valueIso
    {x : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌}
    {v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌} (e : Edge x v.1) :
    ∃ H, O.toValue.app (HomotopyCategory.mk x) ≫ (valueMap P e).1 ≫
        (valueIso O hbf hcf hf hg v).hom.1 =
      combine (isOperatorCategory_homotopyIndex E) (x := fstColour hbf hf v)
        (y := sndColour hcf hg v)
        ((mapHomotopyCategory ((truncation 2).map O.family)).map
            (HomotopyCategory.homMk e.toTruncated) ≫ O.toFst.app (HomotopyCategory.mk v.1))
        ((mapHomotopyCategory ((truncation 2).map O.family)).map
            (HomotopyCategory.homMk e.toTruncated) ≫ O.toSnd.app (HomotopyCategory.mk v.1)) H := by
  have hn := O.toValue.naturality (HomotopyCategory.homMk e.toTruncated)
  refine ⟨_, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toValue_valueIso O hbf hcf hf hg v)).trans
      (comp_combine (isOperatorCategory_homotopyIndex E) _ _ _ _))))⟩

/-- The value over `[0]` is natural. -/
theorem valueIso_natural {v w : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) :
    SSet.{u}) _⦋0⦌} (u : Edge v w) :
    (valueColours P p).map (HomotopyCategory.homMk u.toTruncated) ≫
        (valueIso O hbf hcf hf hg w).hom =
      (valueIso O hbf hcf hf hg v).hom ≫
        ((colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
              (ofSymMon hbf)).map ((rightModuleOfFunctor.markedColours hf.1).map
              (HomotopyCategory.homMk (u.map (fibreFst p f g _)).toTruncated)) ⊗ₘ
          (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
              (ofSymMon hcf)).map ((leftModuleOfFunctor.markedColours hg.1).map
              (HomotopyCategory.homMk (u.map (fibreSnd p f g _)).toTruncated))) := by
  refine colourHom_ext (f := O.toValue.app (HomotopyCategory.mk v.1))
    (O.isUniversal_toValue _) ?_
  obtain ⟨H, hH⟩ := toValue_valueMap_valueIso O hbf hcf hf hg (u.map (fibre _ _).ι)
  refine hH.trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (toValue_valueIso O hbf hcf hf hg v)).symm.trans
    (Category.assoc _ _ _))
  refine Eq.trans ?_ (combine_tensorMap (isOperatorCategory_homotopyIndex E)
    (x := fstColour hbf hf v) (x' := fstColour hbf hf w) (y := sndColour hcf hg v)
    (y' := sndColour hcf hg w) _ _ (disjoint_toFst_toSnd O hbf hcf hf hg v) _ _).symm
  exact combine_congr _ (O.toFst.naturality (HomotopyCategory.homMk
      (u.map (fibre _ _).ι).toTruncated))
    (O.toSnd.naturality (HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated)) _

include O in
/-- The entries of the two components of an object over `[1]` have one image. -/
theorem entry_eq (y : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    (colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
        (ofSymMon hbf)).obj ((entryColours hf.1).obj
        (HomotopyCategory.mk (rightModuleOfFunctor.entry.app _ ((fibreFst p f g _).app _ y)))) =
      (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
        (ofSymMon hcf)).obj ((entryColours hg.1).obj
        (HomotopyCategory.mk (leftModuleOfFunctor.entry.app _ ((fibreSnd p f g _).app _ y)))) :=
  Subtype.ext (O.toFst_entry y).choose

/-- The two faces of an object over `[1]`: their values differ by the two actions and the
associator. -/
theorem valueIso_face (hp : IsCoCartesianFibration p)
    {y : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    (F : FacePair (barProj f g p) y v₀ v₁)
    (FB : FacePair (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f ≫ p)
      ((fibreFst p f g _).app _ y) ((fibreFst p f g _).app _ v₀) ((fibreFst p f g _).app _ v₁))
    (hFB₀ : FB.face₀.edge = (F.face₀.map (pullback.fst _ _)).edge)
    (hFB₁ : FB.face₁.edge = (F.face₁.map (pullback.fst _ _)).edge)
    (FC : FacePair (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g ≫ p)
      ((fibreSnd p f g _).app _ y) ((fibreSnd p f g _).app _ v₀) ((fibreSnd p f g _).app _ v₁))
    (hFC₀ : FC.face₀.edge = (F.face₀.map (pullback.snd _ _)).edge)
    (hFC₁ : FC.face₁.edge = (F.face₁.map (pullback.snd _ _)).edge) :
    let ΦB := colourFunctor (isOperatorCategory_homotopyIndex B)
      (isOperatorCategory_homotopyIndex E) (ofSymMon hbf)
    let ΦC := colourFunctor (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex E) (ofSymMon hcf)
    valueMap P F.face₁ ≫ (valueIso O hbf hcf hf hg v₁).hom ≫
        fstColour hbf hf v₁ ◁ (ΦC.map (leftModuleOfFunctor.actionIso hg hp FC).hom ≫
          Functor.OplaxMonoidal.δ ΦC _ _) =
      valueMap P F.face₀ ≫ (valueIso O hbf hcf hf hg v₀).hom ≫
        (ΦB.map (rightModuleOfFunctor.actionIso hf hp FB).hom ≫
          Functor.OplaxMonoidal.δ ΦB _ _) ▷ sndColour hcf hg v₀ ≫ (α_ _ _ _).hom ≫
        fstColour hbf hf v₁ ◁ (eqToHom (entry_eq O hbf hcf hf hg y) ▷ sndColour hcf hg v₀) := by
  intro ΦB ΦC
  obtain ⟨H₀, h₀⟩ := toValue_valueMap_valueIso O hbf hcf hf hg F.face₀
  obtain ⟨H₁, h₁⟩ := toValue_valueMap_valueIso O hbf hcf hf hg F.face₁
  obtain ⟨_, hμ₀⟩ := comp_map_tripleIso hbf
    (a := (associativeUnderlying B.proj).app _
      ((rightModuleOfFunctor.markedSource hf.1).app _ ((fibreFst p f g _).app _ v₁)))
    (b := (associativeUnderlying B.proj).app _ ((fibreMap f hf.1 (NDelta.corolla 1)).app _
      (rightModuleOfFunctor.entry.app _ ((fibreFst p f g _).app _ y))))
    (w := (associativeUnderlying B.proj).app _
      ((rightModuleOfFunctor.markedSource hf.1).app _ ((fibreFst p f g _).app _ v₀)))
    (rightModuleOfFunctor.isTensorTriple hf hp FB) (O.toFst.app (HomotopyCategory.mk y.1))
  obtain ⟨_, hμ₁⟩ := comp_map_tripleIso hcf
    (a := (associativeUnderlying C.proj).app _ ((fibreMap g hg.1 (NDelta.corolla 1)).app _
      (leftModuleOfFunctor.entry.app _ ((fibreSnd p f g _).app _ y))))
    (b := (associativeUnderlying C.proj).app _
      ((leftModuleOfFunctor.fibreSource hg.1 0).app _ ((fibreSnd p f g _).app _ v₀)))
    (w := (associativeUnderlying C.proj).app _
      ((leftModuleOfFunctor.fibreSource hg.1 0).app _ ((fibreSnd p f g _).app _ v₁)))
    (leftModuleOfFunctor.isTensorTriple hg hp FC) (O.toSnd.app (HomotopyCategory.mk y.1))
  have eB : ∀ {v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
      (e : Edge y.1 v.1) (e' : Edge ((fibreFst p f g _).app _ y).1 ((fibreFst p f g _).app _ v).1),
      e'.edge = (e.map (pullback.fst _ _)).edge →
        O.toFst.app (HomotopyCategory.mk y.1) ≫ (ofSymMon hbf).op
            (x := colourAt B ((associativeUnderlying B.proj).app _
              ((rightModuleOfFunctor.markedSource hf.1).app _ ((fibreFst p f g _).app _ v))))
            (opClass B ((e'.map (rightModuleOfFunctor.source (associativeMonoidal B.proj) f)).map
              (pullback.fst B.proj (NDelta.cut 1)))) =
          (mapHomotopyCategory ((truncation 2).map O.family)).map
              (HomotopyCategory.homMk e.toTruncated) ≫ O.toFst.app (HomotopyCategory.mk v.1) := by
    intro v e e' he
    obtain rfl : e' = e.map (pullback.fst _ _) := Edge.ext he
    exact (O.toFst.naturality (HomotopyCategory.homMk e.toTruncated)).symm
  have eC : ∀ {v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
      (e : Edge y.1 v.1) (e' : Edge ((fibreSnd p f g _).app _ y).1 ((fibreSnd p f g _).app _ v).1),
      e'.edge = (e.map (pullback.snd _ _)).edge →
        O.toSnd.app (HomotopyCategory.mk y.1) ≫ (ofSymMon hcf).op
            (x := colourAt C ((associativeUnderlying C.proj).app _
              ((leftModuleOfFunctor.fibreSource hg.1 0).app _ ((fibreSnd p f g _).app _ v))))
            (opClass C ((e'.map (leftModuleOfFunctor.source (associativeMonoidal C.proj) g)).map
              (pullback.fst C.proj (NDelta.cut 1)))) =
          (mapHomotopyCategory ((truncation 2).map O.family)).map
              (HomotopyCategory.homMk e.toTruncated) ≫ O.toSnd.app (HomotopyCategory.mk v.1) := by
    intro v e e' he
    obtain rfl : e' = e.map (pullback.snd _ _) := Edge.ext he
    exact (O.toSnd.naturality (HomotopyCategory.homMk e.toTruncated)).symm
  refine face_ext (isOperatorCategory_homotopyIndex E)
    (X := (assocColours E).obj (HomotopyCategory.mk (P.app _ y.1)))
    (oa := O.toFst.app (HomotopyCategory.mk y.1) ≫ (ofSymMon hbf).op
      (x := colourAt B ((associativeUnderlying B.proj).app _
        ((fibreMap f hf.1 (NDelta.corolla 1)).app _
          (rightModuleOfFunctor.entry.app _ ((fibreFst p f g _).app _ y)))))
      (opClass B ((rightModuleOfFunctor.entryEdge ((fibreFst p f g _).app _ y)).map
        (pullback.fst B.proj (NDelta.cut 1)))))
    (oa' := O.toSnd.app (HomotopyCategory.mk y.1) ≫ (ofSymMon hcf).op
      (x := colourAt C ((associativeUnderlying C.proj).app _
        ((fibreMap g hg.1 (NDelta.corolla 1)).app _
          (leftModuleOfFunctor.entry.app _ ((fibreSnd p f g _).app _ y)))))
      (opClass C ((leftModuleOfFunctor.entryEdge ((fibreSnd p f g _).app _ y)).map
        (pullback.fst C.proj (NDelta.cut 1)))))
    (O.isUniversal_toValue (HomotopyCategory.mk y.1)) _ _ _ _ _ _
    (eqToHom (entry_eq O hbf hcf hf hg y)) H₀ H₁ ?_ ?_ h₀ h₁ ?_ ?_ ?_
  · exact (congrArg (fun φ => Disjoint (selection φ) _) (eB F.face₁ FB.face₁ hFB₁)).mp ‹_›
  · exact (congrArg (fun φ => Disjoint _ (selection φ)) (eC F.face₀ FC.face₀ hFC₀)).mp ‹_›
  · exact ((congrArg (· ≫ _) (eB F.face₀ FB.face₀ hFB₀)).symm.trans hμ₀).trans
      (combine_congr _ (eB F.face₁ FB.face₁ hFB₁) rfl _)
  · exact ((congrArg (· ≫ _) (eC F.face₁ FC.face₁ hFC₁)).symm.trans hμ₁).trans
      (combine_congr _ rfl (eC F.face₀ FC.face₀ hFC₀) _)
  · refine (congrArg (_ ≫ ·) (eqToHom_colour_val _)).trans ?_
    exact (O.toFst_entry y).choose_spec

end Operations

/-- A face pair of the bar construction gives face pairs of its two components. -/
theorem exists_facePair_components (hp : IsCoCartesianFibration p)
    (hf : IsMonoidalFunctor p (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g)
    {y : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    (F : FacePair (barProj f g p) y v₀ v₁) :
    (∃ FB : FacePair (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f ≫ p)
        ((fibreFst p f g _).app _ y) ((fibreFst p f g _).app _ v₀) ((fibreFst p f g _).app _ v₁),
      FB.face₀.edge = (F.face₀.map (pullback.fst _ _)).edge ∧
        FB.face₁.edge = (F.face₁.map (pullback.fst _ _)).edge) ∧
      ∃ FC : FacePair (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g ≫ p)
          ((fibreSnd p f g _).app _ y) ((fibreSnd p f g _).app _ v₀) ((fibreSnd p f g _).app _ v₁),
        FC.face₀.edge = (F.face₀.map (pullback.snd _ _)).edge ∧
          FC.face₁.edge = (F.face₁.map (pullback.snd _ _)).edge := by
  have hB := (isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal)
    B.proj).isCoCartesianFibration
  have hC := (isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal)
    C.proj).isCoCartesianFibration
  exact ⟨⟨F.map (pullback.fst _ _) rfl
      fun e he => (functorBar.isCoCartesianEdge_components hp hB hC hf hg he).1, rfl, rfl⟩,
    ⟨F.map (pullback.snd _ _)
      (by rw [barProj, barToBase, ← Category.assoc, ← Category.assoc, pullback.condition])
      fun e he => (functorBar.isCoCartesianEdge_components hp hB hC hf hg he).2, rfl, rfl⟩⟩

end IsExteriorProduct

end InfinityCat
