import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace

section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite PointedTop

noncomputable section

namespace GammaSpaceDiagramSanity

/-- The constant functor at `S⁰ = Bool` on the trivial monoidal category. -/
abbrev boolR : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj Bool

/-- `S⁰` as a lax monoidal functor: unit `true`, product `&&`. -/
instance : boolR.LaxMonoidal where
  ε := ↾fun _ => true
  μ _ _ := ↾fun p => p.1 && p.2
  μ_natural_left _ _ := rfl
  μ_natural_right := fun _ {_ _} _ => rfl
  associativity _ _ _ := by ext ⟨⟨a, b⟩, c⟩; cases a <;> rfl
  left_unitality _ := rfl
  right_unitality _ := by ext ⟨a, b⟩; cases a <;> rfl

/-- The basepoints `false` of `S⁰`. -/
def boolPt : (Functor.const (Discrete PUnit.{1})).obj (𝟙_ Type) ⟶ boolR where
  app _ := ↾fun _ => false

/-- Characterisation in the easiest instance: over `S⁰`, the action of any `D`-spectrum is forced,
`σ(x, true) = x` (unit) and `σ(x, false) = ∗` (based in the second variable). -/
theorem σ_over_sphereZero (M : PointedDiagramSpectrum boolR boolPt)
    (x : M.X.obj ⟨PUnit.unit⟩) (b : Bool) :
    M.σ ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ (x, b) = if b then x else M.pt.app ⟨PUnit.unit⟩ PUnit.unit := by
  cases b
  · exact congrArg (fun φ => φ (show M.X.obj _ ⊗ 𝟙_ Type from
      ((x, PUnit.unit) : M.X.obj ⟨PUnit.unit⟩ × PUnit.{1})))
      (M.σ_pt_right ⟨PUnit.unit⟩ ⟨PUnit.unit⟩)
  · have h := congrArg (fun φ => φ (show M.X.obj _ ⊗ 𝟙_ Type from
      ((x, PUnit.unit) : M.X.obj ⟨PUnit.unit⟩ × PUnit.{1}))) (M.unit ⟨PUnit.unit⟩)
    rw [show (ρ_ (⟨PUnit.unit⟩ : Discrete PUnit.{1})).hom = 𝟙 _ from Subsingleton.elim _ _,
      M.X.map_id] at h
    exact h

/-- `S⁰` itself (action `&&`, basepoint `false`) is a `D`-spectrum over `S⁰`. -/
theorem sphereZero_isSpectrum : Nonempty (PointedDiagramSpectrum boolR boolPt) :=
  ⟨{ X := boolR
     σ _ _ := ↾fun p => p.1 && p.2
     σ_naturality_left _ _ := rfl
     σ_naturality_right := fun _ {_ _} _ => rfl
     unit _ := by ext ⟨a, b⟩; cases a <;> rfl
     assoc _ _ _ := by ext ⟨⟨a, b⟩, c⟩; cases a <;> rfl
     pt := boolPt
     σ_pt_left _ _ := rfl
     σ_pt_right _ _ := by ext ⟨a, b⟩; cases a <;> rfl }⟩

/-- The levelwise adjunction is levelwise: its hom-bijection at `d` is that of `|−| ⊣ Sing`. -/
theorem realizationAdj_homEquiv_app {D : Type} [Category D] (Y : DiagramSSet.{0} D)
    (X : D ⥤ Under (TopCat.of PUnit.{1}))
    (f : ((Functor.whiskeringRight D _ _).obj PointedSSet.toTop.{0}).obj Y ⟶ X) (d : D) :
    ((DiagramSSet.realizationAdj D).homEquiv Y X f).app d =
      pointedSSetTopAdj.homEquiv (Y.obj d) (X.obj d) (f.app d) := by
  simp only [Adjunction.homEquiv_unit]
  simp [DiagramSSet.realizationAdj]

/-- The counit of the levelwise adjunction at `X`, `d` is the pointed counit
`|Sing X(d)| → X(d)`. -/
theorem realizationAdj_counit_app {D : Type} [Category D] (X : D ⥤ Under (TopCat.of PUnit.{1}))
    (d : D) : ((DiagramSSet.realizationAdj D).counit.app X).app d =
      pointedSSetTopAdj.counit.app (X.obj d) := by
  simp [DiagramSSet.realizationAdj]

/-- Restriction along the identity `ν = 𝟙 R` leaves the action unchanged. -/
theorem restrict_id_σ {D : Type} [Category D] [MonoidalCategory D] {V : Type 1} [Category V]
    [CartesianMonoidalCategory V] {R : D ⥤ V} [R.LaxMonoidal]
    {r : (Functor.const D).obj (𝟙_ V) ⟶ R} (M : PointedDiagramSpectrum R r) (d e : D) :
    ((PointedDiagramSpectrum.restrict (𝟙 R) (Category.comp_id r)).obj M).σ d e = M.σ d e := by
  simp [PointedDiagramSpectrum.restrict]

/-- The spectrum-level `S` is levelwise `Sing`: `(SM)(d) = Sing M(d)`. -/
theorem singular_X {D : Type} [Category D] [MonoidalCategory D] {R : D ⥤ TopCat.{0}}
    [R.LaxMonoidal] {r : (Functor.const D).obj (𝟙_ TopCat.{0}) ⟶ R}
    (M : PointedDiagramSpectrum R r) :
    ((PointedDiagramSpectrum.singular R r).obj M).X = M.X ⋙ TopCat.toSSet := rfl

/-- Finite based sets enter `W` as discrete spaces. -/
theorem toFiniteCW_discrete (A : FinBasedSet) :
    DiscreteTopology (FinBasedSet.toFiniteCW.obj A).obj := ⟨rfl⟩

/-- `U_P X` has `n`-th space `X(Sⁿ)`. -/
theorem toPrespectrum_level (hS : ∀ n, IsFiniteCW ((MatrixGroupSpectrum.sphere ℝ).level n))
    (X : WSpace) (n : ℕ) :
    ((WSpace.toPrespectrum hS).obj X).X n =
      (ContinuousFunctorOn.toFunctor X).obj ⟨(MatrixGroupSpectrum.sphere ℝ).level n, hS n⟩ := rfl

/-- `P` is left adjoint to `U = U_F` (under the instance that `U` is a right adjoint). -/
theorem prolongationW_adj [WSpace.toGammaSpace.IsRightAdjoint] :
    Nonempty (GammaSpace.prolongationW ⊣ WSpace.toGammaSpace) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- `U_F` restricts a W-space along `F ⊆ W`: `(U X)(A)` is `X` at `A` as a discrete space. -/
theorem toGammaSpace_obj (X : WSpace) (A : FinBasedSet) :
    (WSpace.toGammaSpace.obj X).obj.obj A =
      TopCat.of (X.obj (FinBasedSet.toFiniteCW.obj A)).carrier := rfl

/-- `S⁰ = (ℝ⁰)⁺` (based at `∞`) and `1₊` as a discrete space are isomorphic objects of `W`. -/
def sphereZeroIso (hS : ∀ n, IsFiniteCW ((MatrixGroupSpectrum.sphere ℝ).level n)) :
    (⟨(MatrixGroupSpectrum.sphere ℝ).level 0, hS 0⟩ : FiniteCW.{0}) ≅
      FinBasedSet.toFiniteCW.obj (FinBasedSet.plus 1) :=
  let f : OnePoint (Fin 0 → ℝ) → Option (Fin 1) :=
    fun x => Option.elim x none fun _ => Option.some 0
  let g : Option (Fin 1) → OnePoint (Fin 0 → ℝ) :=
    fun a => Option.elim a OnePoint.infty fun _ => OnePoint.some (Fin.elim0 : Fin 0 → ℝ)
  have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option _))
  have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := inferInstance
  ObjectProperty.isoMk _
    { hom := ⟨⟨f, continuous_of_discreteTopology (α := OnePoint (Fin 0 → ℝ))⟩, rfl⟩
      inv := ⟨@ContinuousMap.mk _ _ ⊥ _ g continuous_bot, rfl⟩
      hom_inv_id := by
        refine Subtype.ext (ContinuousMap.ext fun x => ?_)
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg OnePoint.some (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
      inv_hom_id := by
        refine Subtype.ext (ContinuousMap.ext fun a => ?_)
        rcases a with _ | i
        · rfl
        · exact congrArg Option.some (Subsingleton.elim _ _) }

/-- `U_P` and `U_F` agree at level `0`: `(U_P X)₀ = X(S⁰) ≅ X(1₊) = (U_F X)(1₊)`, as
`S⁰ = (ℝ⁰)⁺` is `1₊` as a discrete space. -/
theorem toPrespectrum_zero_iso_toGammaSpace
    (hS : ∀ n, IsFiniteCW ((MatrixGroupSpectrum.sphere ℝ).level n)) (X : WSpace) :
    Nonempty (TopCat.of (((WSpace.toPrespectrum hS).obj X).X 0) ≅
      (WSpace.toGammaSpace.obj X).obj.obj (FinBasedSet.plus 1)) :=
  ⟨(Under.forget _).mapIso (toPointedTopCat.mapIso
    ((ContinuousFunctorOn.toFunctor X).mapIso (sphereZeroIso hS)))⟩

/-- Degenerate case: `K⁰ = S*(0₊, K)` is a point in every simplicial degree. -/
theorem powersSSet_zero (K : PointedSSet.{0}) (q : SimplexCategoryᵒᵖ) :
    Subsingleton
      (((GammaSpace.powersSSet.obj K).obj (op (show FinBasedSet.Skel from (0 : ℕ)))).obj q) :=
  ⟨fun f g => Subtype.ext (funext fun a => by
    obtain rfl : a = (FinBasedSet.plus 0).obj.point := Subsingleton.elim (α := Option (Fin 0)) _ _
    exact f.2.trans g.2.symm)⟩

/-- `K¹ = S*(1₊, K) ≅ K`: a based map `1₊ → K_q` is its value at the non-base point. -/
theorem powersSSet_one (K : PointedSSet.{0}) (q : SimplexCategoryᵒᵖ) :
    Function.Bijective fun f : ((GammaSpace.powersSSet.obj K).obj
      (op (show FinBasedSet.Skel from (1 : ℕ)))).obj q => f.1 (some 0) := by
  refine ⟨fun f g h => Subtype.ext (funext fun a => ?_), fun y =>
    ⟨⟨fun a => Option.elim (α := Fin 1) a (K.hom.app q PUnit.unit) (fun _ => y), rfl⟩, rfl⟩⟩
  have key : ∀ a : Option (Fin 1), f.1 a = g.1 a := fun a => match a with
    | none => f.2.trans g.2.symm
    | some i => by obtain rfl := Subsingleton.elim i 0; exact h
  exact key a

/-- `n₊` as a constant (discrete) pointed simplicial set, based at `∗`. -/
def plusSSet (n : ℕ) : PointedSSet.{0} :=
  Under.mk (Y := (Functor.const _).obj (FinBasedSet.plus n).obj.X)
    { app := fun _ => ↾fun _ => (FinBasedSet.plus n).obj.point }

/-- A based map `m₊ → n₊` as a morphism of the skeleton of `F`. -/
def skelHom {m n : ℕ} (f : {f : Option (Fin m) → Option (Fin n) // f none = none}) :
    (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨f.1, f.2⟩)

/-- The coend diagram `(m, n) ↦ Y(n₊) × Kᵐ` of `P^{S*}`. -/
abbrev coendDiagram (Y : GammaSSet) (K : PointedSSet.{0}) :
    FinBasedSet.Skelᵒᵖ ⥤ FinBasedSet.Skel ⥤ SSet.{0} :=
  (((Functor.whiskeringLeft₂ SSet.{0}).obj (GammaSpace.powersSSet.obj K)).obj
    (inducedFunctor FinBasedSet.plus ⋙ Y.obj ⋙ Under.forget _)).obj (curriedTensor SSet.{0}).flip

/-- The underlying simplicial set of `(P^{S*}Y)(K)` is the coend of `coendDiagram Y K`. -/
theorem simplicialProlongation_right (Y : GammaSSet) (K : PointedSSet.{0}) :
    ((GammaSpace.simplicialProlongation.obj Y).obj K).right = coend (coendDiagram Y K) := rfl

/-- Co-Yoneda: `(P^{S*}Y)(n₊) ≅ Y(n₊)` for the constant pointed simplicial set `n₊`. -/
theorem simplicialProlongation_plus (Y : GammaSSet) (n : ℕ) :
    Nonempty (((GammaSpace.simplicialProlongation.obj Y).obj (plusSSet n)).right ≅
      (Y.obj.obj (FinBasedSet.plus n)).right) := by
  rw [simplicialProlongation_right]
  refine ⟨{ hom := coend.desc (fun j => { app q := ↾fun p =>
      (Y.obj.map (skelHom p.2).hom).right.app q p.1, naturality := ?_ }) ?_
            inv := lift (𝟙 _) ({ app q := ↾fun _ => ⟨id, rfl⟩, naturality := fun _ _ _ => rfl } :
                _ ⟶ (GammaSpace.powersSSet.obj (plusSSet n)).obj
                  (op (show FinBasedSet.Skel from n))) ≫
              coend.ι (coendDiagram Y (plusSSet n)) (show FinBasedSet.Skel from n)
            hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · intro q q' f
    ext ⟨y, k⟩
    have hk : ((GammaSpace.powersSSet.obj (plusSSet n)).obj (op j)).map f k = k := rfl
    change (Y.obj.map (skelHom (((GammaSpace.powersSSet.obj (plusSSet n)).obj (op j)).map f
      k)).hom).right.app q' ((Y.obj.obj (FinBasedSet.plus j)).right.map f y) = _
    rw [hk]
    exact (Y.obj.map (skelHom k).hom).right.naturality_apply f y
  · intro i j g
    refine NatTrans.ext (funext fun q => ?_)
    ext ⟨y, k⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Under.Hom.right (Y.obj.map_comp g.hom (skelHom k).hom)) q) y
  · refine coend.hom_ext fun j => ?_
    rw [coend.ι_desc_assoc, Category.comp_id]
    refine NatTrans.ext (funext fun q => ?_)
    ext ⟨y, k⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coend.condition (coendDiagram Y (plusSSet n)) (skelHom k)) q)
      ((y, (⟨id, rfl⟩ : {f : Option (Fin n) → Option (Fin n) // f none = none})) : _)).symm
  · erw [Category.assoc, coend.ι_desc]
    refine NatTrans.ext (funext fun q => ?_)
    ext y
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Under.Hom.right (Y.obj.map_id (FinBasedSet.plus n))) q) y

/-- Degenerate case: `(P^{S*}Y)(∗)` is a point in every simplicial degree (`∗ = 0₊`). -/
theorem simplicialProlongation_point (Y : GammaSSet) (q : SimplexCategoryᵒᵖ) :
    Subsingleton (((GammaSpace.simplicialProlongation.obj Y).obj (plusSSet 0)).right.obj q) := by
  obtain ⟨e⟩ := simplicialProlongation_plus Y 0
  exact @Equiv.subsingleton _ _ (((evaluation _ _).obj q).mapIso e).toEquiv (Y.property q)

/-- `(P^{S*}Y)(1₊) ≅ Y(1₊)` (`1₊ = S⁰`). -/
theorem simplicialProlongation_one (Y : GammaSSet) :
    Nonempty (((GammaSpace.simplicialProlongation.obj Y).obj (plusSSet 1)).right ≅
      (Y.obj.obj (FinBasedSet.plus 1)).right) :=
  simplicialProlongation_plus Y 1

/-- For the trivial approximation `γ = id`, `ξ` is the counit `ρ : TSX → X`. -/
theorem cofibrantApproxOfSingular_id :
    GammaSpace.cofibrantApproxOfSingular (𝟭 _) (𝟙 _) = GammaSSet.realizationCounit := by
  simp [GammaSpace.cofibrantApproxOfSingular]

/-- For any `γ`, the component `ξ_X(A) : TCSX(A) → X(A)` is based: it sends the image of
`TCSX(0₊) = ∗` to the image of `X(0₊) = ∗`. -/
theorem cofibrantApproxOfSingular_based (C : GammaSSet ⥤ GammaSSet) (γ : C ⟶ 𝟭 _)
    (X : GammaSpace.{0}) (A : FinBasedSet) :
    ((GammaSpace.toUnder.obj ((GammaSpace.singular ⋙ C ⋙ GammaSSet.realization).obj X)).obj
      A).hom ≫ ((GammaSpace.cofibrantApproxOfSingular C γ).app X).hom.app A =
        ((GammaSpace.toUnder.obj X).obj A).hom :=
  Under.w ((GammaSpace.toUnder.map ((GammaSpace.cofibrantApproxOfSingular C γ).app X)).app A)

/-- `S` is based at the image of `X(0₊)`: the basepoint `q`-simplex of `(SX)(A) = Sing X(A)` is
the constant simplex at `X(0₊ → A)(∗)`. -/
theorem singular_basepoint (X : GammaSpace.{0}) (A : FinBasedSet) (q : SimplexCategoryᵒᵖ) :
    TopCat.toSSetObjEquiv (X.obj.obj A) q
        (((GammaSpace.singular.obj X).obj.obj A).hom.app q PUnit.unit) =
      ContinuousMap.const _ (X.obj.map (FinBasedSet.fromZero A) X.property.some.default) := by
  ext t
  rfl

/-- Characterisation: a q-cofibration lifts against every level acyclic fibration. -/
theorem qCofibration_lifts {A B X Y : GammaSpace.{0}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : GammaSpace.qCofibrations i) (hp : GammaSpace.levelEquivalences p)
    (hp' : GammaSpace.levelFibrations p) : HasLiftingProperty i p :=
  hi p ⟨hp', hp⟩

/-- Identities are level equivalences. -/
theorem levelEquivalences_id (X : GammaSpace.{0}) : GammaSpace.levelEquivalences (𝟙 X) := by
  intro A
  change TopCat.weakHomotopyEquivalences ((𝟙 X : X ⟶ X).hom.app A.1)
  refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩, fun n x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
  · induction a
    induction b
    exact hab
  · induction a
    rfl
  · revert hab
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl

/-- Exclusion: no map from `Γ¹` to a levelwise-subsingleton F-space is a level equivalence, since
`Γ¹(1₊) = F(1₊, 1₊)` is a discrete two-point space (`id` and the zero map), so `π₀` is not
injective at `1₊`. -/
theorem not_levelEquivalences_representable_one {Z : GammaSpace.{0}}
    (hZ : ∀ A, Subsingleton (Z.obj.obj A)) (f : GammaSpace.representable 1 ⟶ Z) :
    ¬ GammaSpace.levelEquivalences f := by
  intro h
  have h1 : TopCat.weakHomotopyEquivalences (f.hom.app (FinBasedSet.plus 1)) :=
    h ⟨FinBasedSet.plus 1, trivial⟩
  let a : (GammaSpace.representable.{0} 1).obj.obj (FinBasedSet.plus 1) :=
    ULift.up (𝟙 (FinBasedSet.plus 1))
  let b : (GammaSpace.representable.{0} 1).obj.obj (FinBasedSet.plus 1) :=
    ULift.up (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)
  have hab : ZerothHomotopy.mk a = ZerothHomotopy.mk b :=
    h1.1.1 (congrArg ZerothHomotopy.mk (@Subsingleton.elim _ (hZ _) _ _))
  obtain ⟨γ⟩ := Quotient.exact hab
  have : DiscreteTopology ((GammaSpace.representable.{0} 1).obj.obj (FinBasedSet.plus 1)) :=
    inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  have hγ := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [γ.source, γ.target] at hγ
  exact Option.some_ne_none (0 : Fin 1)
    (congrArg (fun x => x.down.hom.toFun (Option.some 0)) hγ)

/-- The additive monoid `ℕ` as a discrete monoidal category. -/
abbrev NatAdd : Type := Discrete (Multiplicative ℕ)

/-- The constant `S⁰ = Bool` over `ℕ`. -/
abbrev seqR : NatAdd ⥤ Type := (Functor.const _).obj Bool

/-- `S⁰` as a lax monoidal functor over `ℕ`: unit `true`, product `&&`. -/
instance : seqR.LaxMonoidal where
  ε := ↾fun _ => true
  μ _ _ := ↾fun p => p.1 && p.2
  μ_natural_left _ _ := rfl
  μ_natural_right := fun _ {_ _} _ => rfl
  associativity _ _ _ := by ext ⟨⟨a, b⟩, c⟩; cases a <;> rfl
  left_unitality _ := rfl
  right_unitality _ := by ext ⟨a, b⟩; cases a <;> rfl

/-- The basepoints `false` of `seqR`. -/
def seqPt : (Functor.const NatAdd).obj (𝟙_ Type) ⟶ seqR where
  app _ := ↾fun _ => false

/-- `S⁰` itself (action `&&`, basepoint `false`) as a `D`-spectrum over `seqR`. -/
def sphereSeq : PointedDiagramSpectrum seqR seqPt where
  X := seqR
  σ _ _ := ↾fun p => p.1 && p.2
  σ_naturality_left _ _ := rfl
  σ_naturality_right := fun _ {_ _} _ => rfl
  unit _ := by ext ⟨a, b⟩; cases a <;> rfl
  assoc _ _ _ := by ext ⟨⟨a, b⟩, c⟩; cases a <;> rfl
  pt := seqPt
  σ_pt_left _ _ := rfl
  σ_pt_right _ _ := by ext ⟨a, b⟩; cases a <;> rfl

/-- The doubling action `ℕ × S⁰ → ℕ` at level `e`: `(x, true) ↦ 2ᵉ x`, `(x, false) ↦ 0`. -/
def dbl (e : NatAdd) (p : ℕ × Bool) : ℕ :=
  if p.2 then p.1 * 2 ^ Multiplicative.toAdd e.as else 0

/-- `ℕ` at every level, based at `0`, with the doubling action `dbl`. -/
def doublingSeq : PointedDiagramSpectrum seqR seqPt where
  X := (Functor.const _).obj ℕ
  σ _ e := ↾dbl e
  σ_naturality_left _ _ := rfl
  σ_naturality_right := fun _ {_ _} g => by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom g); rfl
  unit _ := by
    ext ⟨a, b⟩
    show dbl _ (a, true) = a
    simp [dbl]
  assoc d e f := by
    ext ⟨⟨a, b⟩, c⟩
    show dbl f (dbl e (a, b), c) = dbl (e ⊗ f) (a, b && c)
    cases b <;> cases c <;> simp [dbl, pow_add, mul_assoc]
  pt := { app _ := ↾fun _ => (0 : ℕ) }
  σ_pt_left _ e := by ext ⟨a, b⟩; show dbl e (0, b) = 0; cases b <;> simp [dbl]
  σ_pt_right _ _ := rfl

/-- The unit `S⁰ → ℕ` at level `d`: `true ↦ 2ᵈ`, `false ↦ 0`. -/
def unitMap (d : NatAdd) (b : Bool) : ℕ := if b then 2 ^ Multiplicative.toAdd d.as else 0

/-- Inhabitant: the based map `S⁰ → doublingSeq`, `true ↦ 2ᵈ` at level `d`, commutes with the
actions (`2^{d+e} = 2ᵈ · 2ᵉ`). -/
theorem sphereSeq_hom_doublingSeq : Nonempty (PointedDiagramSpectrum.Hom sphereSeq doublingSeq) :=
  ⟨{ hom :=
      { app d := ↾unitMap d
        naturality := fun ⟨_⟩ ⟨_⟩ g => by obtain rfl := Discrete.eq_of_hom g; rfl }
     comm d e := by
      ext ⟨a, b⟩
      show unitMap (d ⊗ e) (a && b) = dbl e (unitMap d a, b)
      cases a <;> cases b <;> simp [unitMap, dbl, pow_add]
     pt_comm := rfl }⟩

/-- Two maps of finite based sets agreeing pointwise are equal. -/
theorem finHom_ext {A B : FinBasedSet} {f g : A ⟶ B} (h : ∀ x, f.hom.toFun x = g.hom.toFun x) :
    f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

/-- The point `a ∧ b` of `A ∧ B`. -/
def sm {A B : FinBasedSet} (a : A.obj.X) (b : B.obj.X) : (FinBasedSet.smash.obj (A, B)).obj.X :=
  Quot.mk _ (a, b)

theorem sm_pt_left {A B : FinBasedSet} (b : B.obj.X) :
    sm A.obj.point b = (FinBasedSet.smash.obj (A, B)).obj.point :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem sm_pt_right {A B : FinBasedSet} (a : A.obj.X) :
    sm a B.obj.point = (FinBasedSet.smash.obj (A, B)).obj.point :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- A function out of `A ∧ B` from a function of two arguments based in each argument. -/
def smLift {A B : FinBasedSet} {Z : Type} (z : Z) (f : A.obj.X → B.obj.X → Z)
    (h₁ : ∀ b, f A.obj.point b = z) (h₂ : ∀ a, f a B.obj.point = z) :
    (FinBasedSet.smash.obj (A, B)).obj.X → Z :=
  have key : ∀ p : A.obj.X × B.obj.X, (p.1 = A.obj.point ∨ p.2 = B.obj.point) → f p.1 p.2 = z :=
    fun p hp => hp.elim (fun e => by rw [e]; exact h₁ _) (fun e => by rw [e]; exact h₂ _)
  Quot.lift (fun p => f p.1 p.2) fun p q h => (key p h.1).trans (key q h.2).symm

/-- The associator `(a ∧ b) ∧ c ↦ a ∧ (b ∧ c)` of finite based sets. -/
def smAssocFun (A B C : FinBasedSet) :
    (FinBasedSet.smash.obj (FinBasedSet.smash.obj (A, B), C)).obj.X →
      (FinBasedSet.smash.obj (A, FinBasedSet.smash.obj (B, C))).obj.X :=
  smLift _ (fun x c => smLift _ (fun a b => sm a (sm b c)) (fun _ => sm_pt_left _)
      (fun a => by rw [sm_pt_left, sm_pt_right]) x)
    (fun _ => sm_pt_left _)
    (fun x => Quot.inductionOn x fun _ => by
      change sm _ (sm _ C.obj.point) = _
      rw [sm_pt_right, sm_pt_right])

/-- The inverse associator `a ∧ (b ∧ c) ↦ (a ∧ b) ∧ c`. -/
def smAssocInvFun (A B C : FinBasedSet) :
    (FinBasedSet.smash.obj (A, FinBasedSet.smash.obj (B, C))).obj.X →
      (FinBasedSet.smash.obj (FinBasedSet.smash.obj (A, B), C)).obj.X :=
  smLift _ (fun a y => smLift _ (fun b c => sm (sm a b) c)
      (fun c => by rw [sm_pt_right, sm_pt_left]) (fun _ => sm_pt_right _) y)
    (fun y => Quot.inductionOn y fun _ => by
      change sm (sm A.obj.point _) _ = _
      rw [sm_pt_left, sm_pt_left])
    (fun _ => sm_pt_right _)

/-- The left unitor `1₊ ∧ A → A`: `1 ∧ a ↦ a`. -/
def smLeftFun (A : FinBasedSet) :
    (FinBasedSet.smash.obj (FinBasedSet.plus 1, A)).obj.X → A.obj.X :=
  smLift A.obj.point (fun s a => Option.elim s A.obj.point fun _ => a) (fun _ => rfl)
    (fun s => by cases s <;> rfl)

/-- The right unitor `A ∧ 1₊ → A`: `a ∧ 1 ↦ a`. -/
def smRightFun (A : FinBasedSet) :
    (FinBasedSet.smash.obj (A, FinBasedSet.plus 1)).obj.X → A.obj.X :=
  smLift A.obj.point (fun a s => Option.elim s A.obj.point fun _ => a)
    (fun s => by cases s <;> rfl) (fun _ => rfl)

/-- The smash product of finite based sets, with unit `1₊` (MMSS Example 4.8). -/
instance smashMonoidal : MonoidalCategory FinBasedSet where
  tensorObj A B := FinBasedSet.smash.obj (A, B)
  whiskerLeft A _ _ g := FinBasedSet.smash.map (Prod.mkHom (𝟙 A) g)
  whiskerRight f B := FinBasedSet.smash.map (Prod.mkHom f (𝟙 B))
  tensorHom f g := FinBasedSet.smash.map (Prod.mkHom f g)
  tensorUnit := FinBasedSet.plus 1
  associator A B C :=
    { hom := ObjectProperty.homMk ⟨smAssocFun A B C, sm_pt_left _⟩
      inv := ObjectProperty.homMk ⟨smAssocInvFun A B C, sm_pt_right _⟩
      hom_inv_id := finHom_ext fun x => Quot.inductionOn x fun ⟨y, _⟩ =>
        Quot.inductionOn y fun _ => rfl
      inv_hom_id := finHom_ext fun x => Quot.inductionOn x fun ⟨_, y⟩ =>
        Quot.inductionOn y fun _ => rfl }
  leftUnitor A :=
    { hom := ObjectProperty.homMk ⟨smLeftFun A, rfl⟩
      inv := ObjectProperty.homMk ⟨fun a => sm (some 0) a, sm_pt_right _⟩
      hom_inv_id := finHom_ext fun x => Quot.inductionOn x fun ⟨s, a⟩ => by
        rcases s with _ | i
        · exact (sm_pt_right _).trans (sm_pt_left _).symm
        · obtain rfl := Subsingleton.elim i 0; rfl
      inv_hom_id := rfl }
  rightUnitor A :=
    { hom := ObjectProperty.homMk ⟨smRightFun A, rfl⟩
      inv := ObjectProperty.homMk ⟨fun a => sm a (some 0), sm_pt_left _⟩
      hom_inv_id := finHom_ext fun x => Quot.inductionOn x fun ⟨a, s⟩ => by
        rcases s with _ | i
        · exact (sm_pt_left _).trans (sm_pt_right _).symm
        · obtain rfl := Subsingleton.elim i 0; rfl
      inv_hom_id := rfl }
  tensorHom_def _ _ := finHom_ext fun x => Quot.inductionOn x fun _ => rfl
  id_tensorHom_id _ _ := finHom_ext fun x => Quot.inductionOn x fun _ => rfl
  tensorHom_comp_tensorHom _ _ _ _ := finHom_ext fun x => Quot.inductionOn x fun _ => rfl
  whiskerLeft_id _ _ := finHom_ext fun x => Quot.inductionOn x fun _ => rfl
  id_whiskerRight _ _ := finHom_ext fun x => Quot.inductionOn x fun _ => rfl
  associator_naturality _ _ _ := finHom_ext fun x => Quot.inductionOn x fun ⟨y, _⟩ =>
    Quot.inductionOn y fun _ => rfl
  leftUnitor_naturality f := finHom_ext fun x => Quot.inductionOn x fun ⟨s, _⟩ => by
    rcases s with _ | _
    · exact f.hom.map_point.symm
    · rfl
  rightUnitor_naturality f := finHom_ext fun x => Quot.inductionOn x fun ⟨_, s⟩ => by
    rcases s with _ | _
    · exact f.hom.map_point.symm
    · rfl
  pentagon _ _ _ _ := finHom_ext fun x => Quot.inductionOn x fun ⟨y, _⟩ =>
    Quot.inductionOn y fun ⟨z, _⟩ => Quot.inductionOn z fun _ => rfl
  triangle _ _ := finHom_ext fun x => Quot.inductionOn x fun ⟨y, _⟩ =>
    Quot.inductionOn y fun ⟨_, s⟩ => by
      rcases s with _ | _
      · exact (sm_pt_right _).trans (sm_pt_left _).symm
      · rfl

/-- `S_F(A)`: the finite based set `A` as a discrete (constant) simplicial set. -/
def sF : FinBasedSet ⥤ SSet.{0} where
  obj A := (Functor.const SimplexCategoryᵒᵖ).obj A.obj.X
  map f := (Functor.const SimplexCategoryᵒᵖ).map (↾f.hom.toFun)

/-- `S_F` is monoidal: `ε = 1 ∈ 1₊`, `μ(a, b) = a ∧ b`. -/
instance : sF.LaxMonoidal where
  ε := { app _ := ↾fun _ => (some 0 : Option (Fin 1)) }
  μ A B := { app _ := ↾fun p : A.obj.X × B.obj.X => sm p.1 p.2 }
  μ_natural_left _ _ := by ext; rfl
  μ_natural_right _ _ := by ext; rfl
  associativity _ _ _ := by ext; rfl
  left_unitality _ := by ext; rfl
  right_unitality _ := by ext; rfl

/-- The basepoints `∗ → S_F(A)`. -/
def sFPt : (Functor.const FinBasedSet).obj (𝟙_ SSet.{0}) ⟶ sF where
  app A := { app _ := ↾fun _ => A.obj.point }
  naturality _ _ f := by ext; exact f.hom.map_point.symm

/-- A based set as a discrete (constant) simplicial set. -/
def discSSet : Pointed.{0} ⥤ SSet.{0} where
  obj P := (Functor.const SimplexCategoryᵒᵖ).obj P.X
  map f := (Functor.const SimplexCategoryᵒᵖ).map (↾f.toFun)

/-- `α(b) : A → A ∧ B`, `a ↦ a ∧ b` (MMSS, proof of Lemma 4.9). -/
def alpha (A : FinBasedSet) {B : FinBasedSet} (b : B.obj.X) : A ⟶ A ⊗ B :=
  ObjectProperty.homMk ⟨fun a => sm a b, sm_pt_left b⟩

/-- The zero map `A → B`, constant at the basepoint. -/
def zeroHom (A B : FinBasedSet) : A ⟶ B := ObjectProperty.homMk ⟨fun _ => B.obj.point, rfl⟩

/-- `j_b : 1₊ → B`, `1 ↦ b`. -/
def pick {B : FinBasedSet} (b : B.obj.X) : FinBasedSet.plus 1 ⟶ B :=
  ObjectProperty.homMk ⟨fun s => Option.elim s B.obj.point fun _ => b, rfl⟩

theorem map_toFun_comp (Y : FinBasedSet ⥤ Pointed.{0}) {A B C : FinBasedSet} (f : A ⟶ B)
    (g : B ⟶ C) (y : (Y.obj A).X) :
    (Y.map g).toFun ((Y.map f).toFun y) = (Y.map (f ≫ g)).toFun y := by
  rw [CategoryTheory.Functor.map_comp]; rfl

theorem map_eq_map_map (Y : FinBasedSet ⥤ Pointed.{0}) {A B C : FinBasedSet} {l : A ⟶ C}
    {f : A ⟶ B} {g : B ⟶ C} (h : l = f ≫ g) (y : (Y.obj A).X) :
    (Y.map l).toFun y = (Y.map g).toFun ((Y.map f).toFun y) := by
  rw [map_toFun_comp, h]

theorem map_map_eq (Y : FinBasedSet ⥤ Pointed.{0}) {A B B' C : FinBasedSet} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') (y : (Y.obj A).X) :
    (Y.map g).toFun ((Y.map f).toFun y) = (Y.map g').toFun ((Y.map f').toFun y) := by
  rw [map_toFun_comp, map_toFun_comp, h]

theorem map_map_id (Y : FinBasedSet ⥤ Pointed.{0}) {A B : FinBasedSet} {f : A ⟶ B}
    {g : B ⟶ A} (h : f ≫ g = 𝟙 A) (y : (Y.obj A).X) : (Y.map g).toFun ((Y.map f).toFun y) = y := by
  rw [map_toFun_comp, h, CategoryTheory.Functor.map_id]; rfl

theorem map_map_map_eq (Y : FinBasedSet ⥤ Pointed.{0}) {A B C E : FinBasedSet} {f : A ⟶ B}
    {g : B ⟶ C} {k : C ⟶ E} {l : A ⟶ E} (h : f ≫ g ≫ k = l) (y : (Y.obj A).X) :
    (Y.map k).toFun ((Y.map g).toFun ((Y.map f).toFun y)) = (Y.map l).toFun y := by
  simp only [map_toFun_comp, Category.assoc, h]

/-- MMSS Lemma 4.9 (existence) over `S_F`: a based functor `Y : F → S*` (discrete), killed by zero
maps, is an F-spectrum with `σ(y, b) = Y(α(b))(y)`. -/
def ofPointed (Y : FinBasedSet ⥤ Pointed.{0})
    (hY : ∀ (A B : FinBasedSet) (y : (Y.obj A).X),
      (Y.map (zeroHom A B)).toFun y = (Y.obj B).point) :
    PointedDiagramSpectrum sF sFPt where
  X := Y ⋙ discSSet
  σ A B := { app _ := ↾fun p : (Y.obj A).X × B.obj.X => (Y.map (alpha A p.2)).toFun p.1 }
  σ_naturality_left {A A'} f B := by
    ext q ⟨y, b⟩
    change (Y.map (alpha A' b)).toFun ((Y.map f).toFun y) =
      (Y.map (f ▷ B)).toFun ((Y.map (alpha A b)).toFun y)
    exact map_map_eq Y (g := alpha A' b) (g' := f ▷ B) (f' := alpha A b)
      (finHom_ext fun _ => rfl) y
  σ_naturality_right A {B B'} g := by
    ext q ⟨y, b⟩
    change (Y.map (alpha A (g.hom.toFun b))).toFun y =
      (Y.map (A ◁ g)).toFun ((Y.map (alpha A b)).toFun y)
    exact map_eq_map_map Y (l := alpha A (g.hom.toFun b)) (f := alpha A b) (g := A ◁ g)
      (finHom_ext fun _ => rfl) y
  unit A := by
    ext q ⟨y, _⟩
    change (Y.map (ρ_ A).hom).toFun ((Y.map (alpha A (some 0 : Option (Fin 1)))).toFun y) = y
    exact map_map_id Y (f := alpha A (some 0 : Option (Fin 1))) (g := (ρ_ A).hom)
      (finHom_ext fun _ => rfl) y
  assoc A B C := by
    ext q ⟨⟨y, b⟩, c⟩
    change (Y.map (α_ A B C).hom).toFun ((Y.map (alpha (A ⊗ B) c)).toFun
      ((Y.map (alpha A b)).toFun y)) = (Y.map (alpha A (sm b c))).toFun y
    exact map_map_map_eq Y (f := alpha A b) (g := alpha (A ⊗ B) c) (k := (α_ A B C).hom)
      (l := alpha A (sm b c)) (finHom_ext fun _ => rfl) y
  pt :=
    { app A := { app _ := ↾fun _ => (Y.obj A).point }
      naturality _ _ f := by ext; exact (Y.map f).map_point.symm }
  σ_pt_left A B := by
    ext q ⟨_, b⟩
    exact (Y.map (alpha A b)).map_point
  σ_pt_right A B := by
    ext q ⟨y, _⟩
    exact (congrArg (fun φ => (Y.map φ).toFun y)
      (finHom_ext fun a => sm_pt_right a : alpha A B.obj.point = zeroHom A _)).trans (hY _ _ y)

/-- MMSS Lemma 4.9 (uniqueness) over `S_F`: the action of any F-spectrum of ssets is forced,
`σ(x, b) = X(α(b))(x)`, by naturality in `B` along `j_b : 1₊ → B` and the unit law. -/
theorem σ_app_eq (M : PointedDiagramSpectrum sF sFPt) (A B : FinBasedSet) (q : SimplexCategoryᵒᵖ)
    (x : (M.X.obj A).obj q) (b : B.obj.X) :
    (M.σ A B).app q (x, b) = (M.X.map (alpha A b)).app q x := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (M.σ_naturality_right A (pick b)) q)
    (show (M.X.obj A ⊗ sF.obj (𝟙_ FinBasedSet)).obj q from (x, (some 0 : Option (Fin 1))))
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (M.unit A) q)
    (show (M.X.obj A ⊗ 𝟙_ SSet).obj q from (x, PUnit.unit))
  have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app (M.X.mapIso (ρ_ A)).hom_inv_id q)
    ((M.σ A (𝟙_ _)).app q
      (show (M.X.obj A ⊗ sF.obj (𝟙_ FinBasedSet)).obj q from (x, (some 0 : Option (Fin 1)))))
  rw [show alpha A b = (ρ_ A).inv ≫ A ◁ pick b from finHom_ext fun _ => rfl,
    CategoryTheory.Functor.map_comp]
  refine h1.trans ?_
  exact congrArg (fun z => (M.X.map (A ◁ pick b)).app q z)
    (h3.symm.trans (congrArg (fun z => (M.X.map (ρ_ A).inv).app q z) h2))

/-- The sphere F-spectrum of simplicial sets `S_F` over itself: `X = S_F` (each finite based set
`A` as a discrete simplicial set), `σ(a, b) = a ∧ b`.

The clauses with content, and what each does here. The action `σ : X(A) × S_F(B) → X(A ∧ B)`
is the smash `a ∧ b` (not a projection: it identifies `A ∨ B` with the basepoint); its naturality
in both arguments runs over all based maps of `F` (permutations, folds, zero maps), not only
identities; `unit` is tested over `S⁰ = 1₊ = {∗, 1}` and `assoc` over the associator of `∧`; the
basepoint clauses `σ(∗, b) = ∗` and `σ(x, ∗) = ∗` are the quotient relation of `A ∧ B` (the
second forces every F-spectrum over `S_F` to be reduced, `F_spectrum_reduced`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.8,
pp. 13–14, and §19, p. 55. -/
def sphereF : PointedDiagramSpectrum sF sFPt :=
  ofPointed (ObjectProperty.ι _) fun _ _ _ => rfl

/-- MMSS Lemma 4.9 at `D = F`, uniqueness: two F-spectra of ssets over `S_F` with the same
underlying based F-sset are equal. -/
theorem eq_of_X_eq (M N : PointedDiagramSpectrum sF sFPt) (hX : M.X = N.X) (hpt : M.pt ≍ N.pt) :
    M = N := by
  have hM := σ_app_eq M
  have hN := σ_app_eq N
  rcases M with ⟨⟨X, σ, _, _, _, _⟩, pt, _, _⟩
  rcases N with ⟨⟨X', σ', _, _, _, _⟩, pt', _, _⟩
  obtain rfl : X = X' := hX
  obtain rfl : pt = pt' := eq_of_heq hpt
  obtain rfl : σ = σ' := funext fun A => funext fun B => NatTrans.ext (funext fun q => by
    ext ⟨x, b⟩
    exact (hM A B q x b).trans (hN A B q x b).symm)
  rfl

/-- MMSS Lemma 4.9 (p. 14), specialised to `sphereF`: its D-spectrum structure is the only one
on the based F-sset `S_F`. -/
theorem sphereF_unique (M : PointedDiagramSpectrum sF sFPt) (hX : M.X = sphereF.X)
    (hpt : M.pt ≍ sphereF.pt) : M = sphereF :=
  eq_of_X_eq M sphereF hX hpt

/-- Every F-spectrum of ssets over `S_F` is reduced: `X(0₊)` is a point in each degree
(`x = X(ρ)(σ(x, 1)) = X(ρ)(σ(x, ∗)) = ∗`, as `α(1) = α(∗)` on `0₊`). -/
theorem F_spectrum_reduced (M : PointedDiagramSpectrum sF sFPt) (q : SimplexCategoryᵒᵖ) :
    Subsingleton ((M.X.obj (FinBasedSet.plus 0)).obj q) := by
  suffices h : ∀ x, x = (M.pt.app (FinBasedSet.plus 0)).app q PUnit.unit from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (M.unit (FinBasedSet.plus 0)) q)
    (show (M.X.obj (FinBasedSet.plus 0) ⊗ 𝟙_ SSet).obj q from (x, PUnit.unit))
  have h5 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (M.σ_pt_right (FinBasedSet.plus 0) (FinBasedSet.plus 1)) q)
    (show (M.X.obj (FinBasedSet.plus 0) ⊗ 𝟙_ SSet).obj q from (x, PUnit.unit))
  have h6 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (M.pt.naturality (ρ_ (FinBasedSet.plus 0)).hom) q) PUnit.unit
  have e : (M.σ _ (𝟙_ FinBasedSet)).app q
      (show (M.X.obj (FinBasedSet.plus 0) ⊗ sF.obj (𝟙_ FinBasedSet)).obj q from
        (x, (some 0 : Option (Fin 1)))) =
      (M.σ _ (𝟙_ FinBasedSet)).app q
        (show (M.X.obj (FinBasedSet.plus 0) ⊗ sF.obj (𝟙_ FinBasedSet)).obj q from
          (x, (none : Option (Fin 1)))) := by
    rw [σ_app_eq, σ_app_eq]
    exact congrArg (fun φ => (M.X.map φ).app q x)
      (finHom_ext fun a => by
        obtain rfl : a = none := Subsingleton.elim (α := Option (Fin 0)) _ _
        exact (sm_pt_left _).trans (sm_pt_left _).symm)
  exact h2.symm.trans ((congrArg (fun z => (M.X.map (ρ_ _).hom).app q z) (e.trans h5)).trans
    h6.symm)

/-- The nearest degenerate model does not qualify: the constant F-sset at `S⁰ = {false, true}`
(the levels of the `S⁰`-test model `boolR` above, all maps identities) carries no structure of
F-spectrum over `S_F`, since it is not reduced. -/
theorem const_sphereZero_not_F_spectrum :
    ¬ ∃ M : PointedDiagramSpectrum sF sFPt,
      M.X = (Functor.const FinBasedSet).obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool) := by
  rintro ⟨M, h⟩
  have hs := F_spectrum_reduced M (Opposite.op (SimplexCategory.mk 0))
  rw [h] at hs
  exact Bool.noConfusion (@Subsingleton.elim Bool hs true false)

/-- `sphereF` is not the trivial F-spectrum: its level `1₊` has the two points `∗ ≠ 1`. -/
theorem sphereF_level_one_nontrivial (q : SimplexCategoryᵒᵖ) :
    ¬ Subsingleton ((sphereF.X.obj (FinBasedSet.plus 1)).obj q) := fun h =>
  Option.some_ne_none (0 : Fin 1) (@Subsingleton.elim _ h _ _)

/-- `S_F ∧ 2₊ = S_F ∨ S_F`: the F-sset `A ↦ A ∧ 2₊` as an F-spectrum over `S_F`. -/
def wedgeF : PointedDiagramSpectrum sF sFPt :=
  ofPointed (MonoidalCategory.tensorRight (FinBasedSet.plus 2) ⋙ ObjectProperty.ι _)
    fun _ _ y => Quot.inductionOn y fun _ => sm_pt_left _

/-- MMSS Lemma 4.9 at `D = F`, morphisms: every based natural map of underlying F-ssets is a map
of F-spectra over `S_F` (it commutes with `σ = X(α(−))`). -/
def homOfNatTrans {M N : PointedDiagramSpectrum sF sFPt} (f : M.X ⟶ N.X) (hf : M.pt ≫ f = N.pt) :
    PointedDiagramSpectrum.Hom M N where
  hom := f
  comm A B := by
    ext q ⟨x, b⟩
    exact (congrArg (fun z => (f.app (A ⊗ B)).app q z) (σ_app_eq M A B q x b)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (alpha A b)) q) x).trans
        (σ_app_eq N A B q ((f.app A).app q x) b).symm)
  pt_comm := hf

/-- The inclusion of the first wedge summand `S_F → S_F ∨ S_F = S_F ∧ 2₊`, `a ↦ a ∧ 1`.

The clauses with content: `hom` is a natural map of F-ssets that is neither an identity (source
and target differ) nor constant (`1 ↦ 1 ∧ 1 ≠ ∗` at level `1₊`, see `wedgeIncl_ne_zero`); `comm`
is `(a ∧ b) ∧ 1 = (a ∧ 1) ∧ b` in `(A ∧ B) ∧ 2₊`, over all `A`, `B`; `pt_comm` is `∗ ∧ 1 = ∗`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Lemma 4.9 and its
proof, p. 14. -/
def wedgeIncl : PointedDiagramSpectrum.Hom sphereF wedgeF where
  hom :=
    { app A :=
        { app _ := ↾fun a : A.obj.X => sm (B := FinBasedSet.plus 2) a (some 0)
          naturality _ _ _ := rfl }
      naturality _ _ _ := by ext; rfl }
  comm _ _ := by ext; rfl
  pt_comm := by ext; exact sm_pt_left _

/-- MMSS Lemma 4.9 at the term's parameters: maps of F-spectra `sphereF → wedgeF` are exactly the
based natural maps of the underlying F-ssets. -/
theorem sphereF_wedgeF_homs_bijective :
    Function.Bijective fun φ : PointedDiagramSpectrum.Hom sphereF wedgeF =>
      (⟨φ.hom, φ.pt_comm⟩ : {f : sphereF.X ⟶ wedgeF.X // sphereF.pt ≫ f = wedgeF.pt}) :=
  ⟨fun _ _ h => PointedDiagramSpectrum.Hom.ext (congrArg Subtype.val h),
    fun f => ⟨homOfNatTrans f.1 f.2, rfl⟩⟩

/-- The nearest degenerate map `sphereF → wedgeF`: the zero map, constant at the basepoint. -/
def wedgeZero : PointedDiagramSpectrum.Hom sphereF wedgeF :=
  homOfNatTrans
    { app A :=
        { app _ := ↾fun _ => (FinBasedSet.smash.obj (A, FinBasedSet.plus 2)).obj.point
          naturality _ _ _ := rfl }
      naturality _ _ f := by
        ext q x
        exact (sm_pt_right (B := FinBasedSet.plus 2) (f.hom.toFun _)).symm }
    (by ext; rfl)

/-- Separation: `wedgeIncl` is not the zero map; at level `1₊` it sends `1` to `1 ∧ 1 ≠ ∗`. -/
theorem wedgeIncl_ne_zero : wedgeIncl ≠ wedgeZero := fun h => by
  have e := congrArg (fun φ : PointedDiagramSpectrum.Hom sphereF wedgeF =>
    (φ.hom.app (FinBasedSet.plus 1)).app (Opposite.op (SimplexCategory.mk 0))
      (some 0 : Option (Fin 1))) h
  have e' := congrArg (smLift (A := FinBasedSet.plus 1) (B := FinBasedSet.plus 2) false
    (fun a k => a.isSome && k.isSome) (fun _ => rfl) (fun a => Bool.and_false _)) e
  exact Bool.noConfusion e'

/-- `S_F` as a based F-sset, `A ↦ A` as a discrete simplicial set based at `0`;
`0₊` goes to the point. -/
def sFBased : BasedDiagramSSet.{0} FinBasedSet (some (FinBasedSet.plus 0)) :=
  ⟨Functor.toUnder sF (𝟙_ SSet.{0}) sFPt.app fun g => by
      rw [← sFPt.naturality g]
      exact Category.id_comp _,
    fun b hb q => by
      obtain rfl := Option.some.inj hb
      exact (inferInstance : Subsingleton (Option (Fin 0)))⟩

/-- `sFBased` is not the trivial F-sset: its level `1₊` has the two points `∗ ≠ 1`. -/
theorem sFBased_level_one_nontrivial (q : SimplexCategoryᵒᵖ) :
    ¬ Subsingleton ((sFBased.obj.obj (FinBasedSet.plus 1)).right.obj q) := fun h =>
  Option.some_ne_none (0 : Fin 1) (@Subsingleton.elim _ h _ _)

/-- A based F-sset carries `0₊` to the point: the constant F-sset at `S⁰ = {false, true}` (based at
`false`, all maps identities) is a functor `F → S*` but not an F-sset, its level `0₊` having the
two points `false ≠ true`. -/
theorem const_sphereZero_not_basedDiagramSSet :
    ¬ ∃ Y : BasedDiagramSSet.{0} FinBasedSet (some (FinBasedSet.plus 0)),
      Y.obj = (Functor.const FinBasedSet).obj
        (Under.mk (X := 𝟙_ SSet.{0}) (Y := (Functor.const SimplexCategoryᵒᵖ).obj Bool)
          { app _ := ↾fun _ => false }) := by
  rintro ⟨Y, h⟩
  have hs := Y.property (FinBasedSet.plus 0) rfl (Opposite.op (SimplexCategory.mk 0))
  rw [h] at hs
  exact Bool.noConfusion (@Subsingleton.elim Bool hs true false)

/-- For `D = F` based at `0₊`, the based `D`-ssets are the F-ssets `GammaSSet`. -/
theorem basedDiagramSSet_F_eq_GammaSSet :
    BasedDiagramSSet.{0} FinBasedSet (some (FinBasedSet.plus 0)) = GammaSSet := by
  show ObjectProperty.FullSubcategory _ = ObjectProperty.FullSubcategory _
  congr 1
  funext Y
  exact propext ⟨fun h => h _ rfl, fun h b hb => by
    obtain rfl := Option.some.inj hb
    exact h⟩

/-- With `D` given as an unbased category (`base = none`, its base object adjoined) no condition is
imposed: every functor `D → S*` is a `D`-sset. -/
theorem basedDiagramSSet_none_obj {D : Type} [Category D] (Y : DiagramSSet.{0} D) :
    ∃ Y' : BasedDiagramSSet.{0} D none, Y'.obj = Y :=
  ⟨⟨Y, fun _ hb => (Option.not_mem_none _ hb).elim⟩, rfl⟩

end GammaSpaceDiagramSanity

namespace GammaSpaceDiagramSanity

/-- The condition of `BasedDiagramSSet` at `D = F` based at `0₊` is the condition of `GammaSSet`:
`Y(b)` is a point for every base object `b ∈ some 0₊` iff `Y(0₊)` is a point. -/
theorem GammaSSet.iff_based (Y : FinBasedSet ⥤ PointedSSet.{0}) :
    (∀ b ∈ (some (FinBasedSet.plus 0) : Option FinBasedSet),
        ∀ q, Subsingleton ((Y.obj b).right.obj q)) ↔
      ∀ q, Subsingleton ((Y.obj (FinBasedSet.plus 0)).right.obj q) :=
  ⟨fun h => h _ rfl, fun h b hb => by
    obtain rfl := Option.some.inj hb
    exact h⟩

/-- An F-sset carries `0₊` to the point: the constant functor `F → S*` at `S⁰ = {false, true}`
(based at `false`, all maps identities), a term of `DiagramSSet FinBasedSet`, underlies no
`GammaSSet`, its level `0₊` having the two points `false ≠ true`. -/
theorem const_sphereZero_not_gammaSSet :
    ¬ ∃ Y : GammaSSet,
      Y.obj = (Functor.const FinBasedSet).obj
        (Under.mk (X := 𝟙_ SSet.{0}) (Y := (Functor.const SimplexCategoryᵒᵖ).obj Bool)
          { app _ := ↾fun _ => false }) := by
  rintro ⟨Y, h⟩
  have hs := Y.property (Opposite.op (SimplexCategory.mk 0))
  rw [h] at hs
  exact Bool.noConfusion (@Subsingleton.elim Bool hs true false)

/-- A sound F-sset: `S_F` (`A ↦ A` as a discrete simplicial set) is a `GammaSSet`, and it is not
the trivial one: its level `1₊` has the two points `∗ ≠ 1`. -/
theorem sFBased_gammaSSet_level_one_nontrivial :
    ∃ Y : GammaSSet, Y.obj = sFBased.obj ∧
      ∀ q, ¬ Subsingleton ((Y.obj.obj (FinBasedSet.plus 1)).right.obj q) :=
  ⟨⟨sFBased.obj, sFBased.property _ rfl⟩, rfl, sFBased_level_one_nontrivial⟩

end GammaSpaceDiagramSanity

end
end
