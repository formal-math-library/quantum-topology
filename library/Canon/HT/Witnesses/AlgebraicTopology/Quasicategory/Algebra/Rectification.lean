import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Algebra.Homology.ModelCategory.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Lattice



universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification

/-- For monomorphisms `f` and `g` of simplicial sets, the pushout-product `P.ι` is again a
monomorphism. Indeed, replacing `f` and `g` by the inclusions of their ranges identifies it with
the inclusion of the subcomplex `(range f × L₂) ∪ (L₁ × range g)`. -/
theorem mono_pushoutObjObj_ι {K₁ L₁ K₂ L₂ : SSet.{u}} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
    [Mono f] [Mono g] (P : (curriedTensor SSet.{u}).PushoutObjObj f g) :
    Mono P.ι := by
  -- a monomorphism is isomorphic, as an arrow, to the inclusion of its range
  let rangeIso {K L : SSet.{u}} (h : K ⟶ L) [Mono h] :
      Arrow.mk h ≅ Arrow.mk (SSet.Subcomplex.range h).ι :=
    Arrow.isoMk (asIso (SSet.Subcomplex.toRange h)) (Iso.refl _)
  -- the pushout-product of the two range inclusions
  let std := SSet.Subcomplex.unionProd.pushoutObjObj (SSet.Subcomplex.range f)
    (SSet.Subcomplex.range g)
  have monoStd : (monomorphisms SSet.{u}) std.ι :=
    (inferInstance : Mono (SSet.Subcomplex.unionProd (SSet.Subcomplex.range f)
      (SSet.Subcomplex.range g)).ι)
  -- the intermediate square, in which only `f` has been replaced
  let mid := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (SSet.Subcomplex.range f).ι g
  let second : Arrow.mk mid.ι ≅ Arrow.mk std.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_right
      (f₁ := Arrow.mk (SSet.Subcomplex.range f).ι) (f₂ := Arrow.mk g)
      (f₂' := Arrow.mk (SSet.Subcomplex.range g).ι) mid std (rangeIso g)
  let first : Arrow.mk P.ι ≅ Arrow.mk mid.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_left
      (f₁ := Arrow.mk f) (f₁' := Arrow.mk (SSet.Subcomplex.range f).ι)
      (f₂ := Arrow.mk g) P mid (rangeIso f)
  refine ((monomorphisms SSet.{u}).arrow_mk_iso_iff first).2 ?_
  exact ((monomorphisms SSet.{u}).arrow_mk_iso_iff second).2 monoStd

/-- Supplies the field `monoidalModel` for `SSet`: a model structure on simplicial sets whose
cofibrations are the monomorphisms and whose fibrations are the Kan fibrations is automatically
monoidal with respect to the cartesian product. -/
theorem monoidalModelCategory_sSet (Q : ModelCategory SSet.{u})
    (cofQ : @cofibrations _ _ Q.categoryWithCofibrations = monomorphisms SSet.{u})
    (fibQ : @fibrations _ _ Q.categoryWithFibrations =
      SSet.modelCategoryQuillen.J.rlp) :
    @MonoidalModelCategory SSet.{u} _ _ Q := by
  let _ := Q
  have cof_iff {K L : SSet.{u}} (h : K ⟶ L) : Cofibration h ↔ Mono h := by
    rw [cofibration_iff, cofQ]
  have triv_eq : trivialCofibrations SSet.{u} = SSet.anodyneExtensions :=
    calc trivialCofibrations SSet.{u}
      _ = (fibrations SSet.{u}).llp := by rw [fibrations_llp]
      _ = SSet.modelCategoryQuillen.J.rlp.llp := by rw [fibQ]
      _ = SSet.anodyneExtensions := by rw [SSet.anodyneExtensions_eq_llp_rlp]
  have anodyne_iff {K L : SSet.{u}} (h : K ⟶ L) :
      SSet.anodyneExtensions h ↔ Cofibration h ∧ WeakEquivalence h := by
    rw [← triv_eq, mem_trivialCofibrations_iff]
  refine ⟨fun K₁ L₁ K₂ L₂ p q hp hq ↦ ?_⟩
  have monop : Mono p := (cof_iff p).1 hp
  have monoq : Mono q := (cof_iff q).1 hq
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) p q
  have monoP : Mono P.ι := mono_pushoutObjObj_ι P
  refine ⟨(cof_iff _).2 monoP, fun hw ↦ ((anodyne_iff _).1 ?_).2⟩
  rcases hw with wp | wq
  · exact SSet.anodyneExtensions_pushoutObjObjι' P ((anodyne_iff p).2 ⟨hp, wp⟩)
  · exact SSet.anodyneExtensions_pushoutObjObjι P ((anodyne_iff q).2 ⟨hq, wq⟩)

/-- Supplies the field `isCofibrant_unit` for `SSet`: when the cofibrations are the monomorphisms,
the cartesian unit `Δ[0]` is cofibrant, since the map `∅ ⟶ Δ[0]` is injective in each degree. -/
theorem isCofibrant_unit_sSet (Q : ModelCategory SSet.{u})
    (cofQ : @cofibrations _ _ Q.categoryWithCofibrations = monomorphisms SSet.{u}) :
    @IsCofibrant SSet.{u} _ Q.categoryWithCofibrations _ (𝟙_ SSet.{u}) := by
  let _ := Q
  have degreewise : ∀ d : SimplexCategoryᵒᵖ, Mono ((initial.to (𝟙_ SSet.{u})).app d) := by
    intro d
    have noSimplex := (Types.initial_iff_empty _).1
      ⟨IsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) _
        initialIsInitial⟩
    exact (mono_iff_injective _).2 fun x ↦ (noSimplex.false x).elim
  rw [isCofibrant_iff, cofibration_iff]
  rw [cofQ]
  exact NatTrans.mono_of_mono_app _

section InterpolatingModel

open CochainComplex.Plus.modelCategoryQuillen

/-- An abelian group `A`, regarded as a bounded below cochain complex `A[0]` supported in
degree `0`. -/
noncomputable def singleZ (A : ModuleCat.{0} ℤ) :
    CochainComplex.Plus (ModuleCat.{0} ℤ) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj A,
    0, inferInstance⟩

/-- All bounded below complexes are cofibrant for the injective model structure. -/
theorem isCofibrant_plus (K : CochainComplex.Plus (ModuleCat.{0} ℤ)) :
    IsCofibrant K := by
  rw [isCofibrant_iff]
  rw [CochainComplex.Plus.modelCategoryQuillen.cofibration_iff]
  infer_instance

/-- **Model** (`InterpolatingObj`): take for `M` the bounded below cochain complexes of abelian
groups, with the injective model structure of Quillen (Quillen, Homotopical algebra, §I.1,
Example B). Then `(0, ℤ[0], (ℤ/2)[0])` is an object of `M^⊗`
(Lurie, Higher Algebra, Construction 4.1.7.12), its two entries being cofibrant. -/
noncomputable def interpolatingObjComplexes : InterpolatingObj
    (CochainComplex.Plus (ModuleCat.{0} ℤ)) where
  i := 0
  n := 2
  obj := ![singleZ (ModuleCat.of ℤ ℤ),
    singleZ (ModuleCat.of ℤ (ZMod 2))]
  isCofibrant := fun _ ↦ isCofibrant_plus _
  isFibrant := fun h01 ↦ absurd h01 (by decide)

end InterpolatingModel

noncomputable section Degenerate

open Simplicial SimplicialCategory MonoidalOpposite CartesianMonoidalCategory

attribute [local instance high] FunctorToTypes.monoidalClosed

/-- The terminal category, with a single object and only its identity; it serves as the
degenerate parameter below. -/
abbrev Pt : Type :=
  Discrete PUnit.{1}

/-- The only morphism between two given objects of `Pt`. -/
def pHom (a b : Pt) : a ⟶ b :=
  Discrete.eqToHom (Subsingleton.elim _ _)

instance : SymmetricCategory Pt where
  braiding _ _ := ⟨pHom _ _, pHom _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

def ptAdj (G : Pt ⥤ Pt) : G ⊣ 𝟭 Pt :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        ⟨fun _ ↦ pHom _ _, fun _ ↦ pHom _ _,
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

instance : MonoidalClosed Pt where
  closed _ := ⟨𝟭 _, ptAdj _⟩

instance (X Y : Ptᴹᵒᵖ) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ ↦ Quiver.Hom.unmop_inj (Subsingleton.elim _ _)⟩

/-- The only morphism between two given objects of `Ptᴹᵒᵖ`. -/
def mopHom (a b : Ptᴹᵒᵖ) : a ⟶ b :=
  (pHom a.unmop b.unmop).mop

def ptAdjMop (G : Ptᴹᵒᵖ ⥤ Ptᴹᵒᵖ) : G ⊣ 𝟭 Ptᴹᵒᵖ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        ⟨fun _ ↦ mopHom _ _, fun _ ↦ mopHom _ _,
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

instance : MonoidalClosed Ptᴹᵒᵖ where
  closed _ := ⟨𝟭 _, ptAdjMop _⟩

instance : CategoryWithWeakEquivalences Pt := ⟨⊤⟩
instance : CategoryWithCofibrations Pt := ⟨⊤⟩
instance : CategoryWithFibrations Pt := ⟨⊤⟩

def ptCone {K : Type} [SmallCategory K] (G : K ⥤ Pt) :
    LimitCone G where
  cone :=
    ⟨⟨⟨⟩⟩, fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  isLimit :=
    ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

def ptCocone {K : Type} [SmallCategory K] (G : K ⥤ Pt) :
    ColimitCocone G where
  cocone :=
    ⟨⟨⟨⟩⟩, fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  isColimit :=
    ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance : HasFiniteLimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCone F⟩⟩⟩⟩
instance : HasFiniteColimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCocone F⟩⟩⟩⟩

def ptLift {a b c d : Pt} (f : a ⟶ b) (g : c ⟶ d)
    (s : CommSq (pHom a c) f g (pHom b d)) :
    s.LiftStruct where
  l := pHom _ _
  fac_left := Subsingleton.elim _ _
  fac_right := Subsingleton.elim _ _

instance {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    obtain rfl := Subsingleton.elim f (pHom _ _)
    obtain rfl := Subsingleton.elim g (pHom _ _)
    exact ⟨⟨ptLift i p sq⟩⟩

def ptFact (L R : MorphismProperty Pt)
    (hL : ∀ x : Pt, L (𝟙 x)) (hR : ∀ x : Pt, R (𝟙 x))
    {a b : Pt} (f : a ⟶ b) : L.MapFactorizationData R f where
  Z := b
  i := f
  p := 𝟙 b
  hi := by
    obtain rfl : a = b := Subsingleton.elim _ _
    rw [show f = 𝟙 _ from Subsingleton.elim _ _]
    exact hL _
  hp := hR _

instance : (trivialCofibrations Pt).HasFactorization (fibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ trivial) f⟩⟩

instance : (cofibrations Pt).HasFactorization (trivialFibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ trivial) (fun _ ↦ ⟨trivial, trivial⟩) f⟩⟩

instance : ModelCategory Pt where
  cm2 := by
    change (⊤ : MorphismProperty Pt).HasTwoOutOfThreeProperty
    exact { comp_mem := fun _ _ _ _ ↦ trivial, of_postcomp := fun _ _ _ _ ↦ trivial
            of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ by constructor⟩
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩

instance : EnrichedCategory SSet.{0} Pt where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

def isTerminal_eHom (a b : Pt) :
    IsTerminal (a ⟶[SSet.{0}] b) :=
  isTerminalTensorUnit

theorem eHom_ext {K : SSet.{0}} {a b : Pt} (s t : K ⟶ (a ⟶[SSet.{0}] b)) :
    s = t :=
  (isTerminal_eHom a b).hom_ext s t

instance : SimplicialCategory Pt where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ pHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ eHom_ext _ _⟩
  homEquiv_id _ := eHom_ext _ _
  homEquiv_comp _ _ := eHom_ext _ _

theorem cofibration_pt {a b : Pt} (f : a ⟶ b) : Cofibration f := ⟨trivial⟩
theorem weakEquivalence_pt {a b : Pt} (f : a ⟶ b) : WeakEquivalence f := ⟨trivial⟩

instance : MonoidalModelCategory Pt :=
  ⟨fun _ _ _ _ _ _ _ _ ↦ ⟨cofibration_pt _, fun _ ↦ weakEquivalence_pt _⟩⟩

theorem isCofibrant_pt (a : Pt) : IsCofibrant a :=
  cofibration_pt _

def isTerminal_ihom (K : SSet.{0}) {S : SSet.{0}} (hS : IsTerminal S) :
    IsTerminal ((ihom K).obj S) :=
  IsTerminal.isTerminalObj (ihom K) S hS

def ptTensor (K : SSet.{0}) (a : Pt) :
    EnrichedTensor SSet.{0} K a where
  obj := a
  unit := toUnit _
  isIso_comparison b :=
    isIso_of_isTerminal (isTerminal_eHom a b) (isTerminal_ihom K (isTerminal_eHom a b)) _

def ptCotensor (K : SSet.{0}) (a : Pt) :
    EnrichedCotensor SSet.{0} K a where
  obj := a
  counit := toUnit _
  isIso_comparison b :=
    isIso_of_isTerminal (isTerminal_eHom b a) (isTerminal_ihom K (isTerminal_eHom b a)) _

instance : SimpliciallyPowered Pt where
  nonempty_tensor v m := ⟨ptTensor v m⟩
  nonempty_cotensor v n := ⟨ptCotensor v n⟩

def isTerminal_pullback {K L S : SSet.{0}} (f : K ⟶ S) (g : L ⟶ S)
    (hK : IsTerminal K) (hL : IsTerminal L) (hS : IsTerminal S) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ pullback.lift (hK.from T) (hL.from T) (hS.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hK.hom_ext _ _) (hL.hom_ext _ _))

theorem isIso_sm7 {a b c d : Pt} (f : a ⟶ b) (g : c ⟶ d) :
    IsIso (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor Pt) f g).π := by
  refine isIso_of_isTerminal (isTerminal_eHom b c) ?_ _
  exact isTerminal_pullback _ _ (isTerminal_eHom a c) (isTerminal_eHom b d) (isTerminal_eHom a d)

instance : SimplicialModelCategory Pt where
  sm7 := fun _ _ _ _ i p _ _ ↦ by
    have := isIso_sm7 i p
    exact ⟨MorphismProperty.rlp_of_isIso _ _, fun _ ↦ MorphismProperty.rlp_of_isIso _ _⟩

def ptWeaklyCompatible :
    WeaklyCompatibleSymmetric Pt :=
  { tensorHom := fun _ _ _ _ ↦ toUnit _
    eHomEquiv_tensorHom := fun _ _ ↦ eHom_ext _ _
    tensorHom_comp := fun _ _ _ _ _ _ ↦ eHom_ext _ _
    associator_naturality := fun _ _ _ _ _ _ ↦ eHom_ext _ _
    leftUnitor_naturality := fun _ _ ↦ eHom_ext _ _
    rightUnitor_naturality := fun _ _ ↦ eHom_ext _ _
    braiding_naturality := fun _ _ _ _ ↦ eHom_ext _ _ }

def ptCompatible :
    CompatibleClosedMonoidal Pt :=
  { toWeaklyCompatibleMonoidal :=
      ptWeaklyCompatible.toWeaklyCompatibleMonoidal
    isIso_evRight := fun _ _ _ ↦
      isIso_of_isTerminal (isTerminal_eHom _ _) (isTerminal_eHom _ _) _
    isIso_evLeft := fun _ _ _ ↦
      isIso_of_isTerminal (isTerminal_eHom _ _) (isTerminal_eHom _ _) _ }

/-- Degenerate witness: `Pt` carries the structure of a simplicial monoidal model category. Its
mapping spaces are all `Δ[0]`, and each morphism belongs to all three distinguished classes
(cofibrations, fibrations, weak equivalences). -/
def ptSimplicialMonoidalModel :
    SimplicialMonoidalModelCategory Pt where
  monoidalModel := inferInstance
  isCofibrant_unit :=
    isCofibrant_pt _
  simplicialModel := inferInstance
  compatible := ptCompatible

/-- Degenerate witness: the simplicial monoidal model structure on `Pt` is symmetric. -/
def ptSymmetricMonoidalModel :
    SimplicialSymmetricMonoidalModelCategory Pt where
  toSimplicialMonoidalModelCategory :=
    ptSimplicialMonoidalModel
  isSymmetric :=
    ⟨ptWeaklyCompatible, rfl⟩

instance factor_subsingleton (x y : InterpolatingObj Pt)
    (β : FinPointed.of x.n ⟶ FinPointed.of y.n) (k : Fin y.n) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((x.factor y β k).obj d) := by
  unfold InterpolatingObj.factor
  split
  exacts [(inferInstance : Subsingleton PUnit), (inferInstance : Subsingleton ((_ : Pt) ⟶ _))]

def factorElem (x y : InterpolatingObj Pt)
    (β : FinPointed.of x.n ⟶ FinPointed.of y.n) (k : Fin y.n) (d : SimplexCategoryᵒᵖ) :
    (x.factor y β k).obj d := by
  unfold InterpolatingObj.factor
  split
  · exact PUnit.unit
  · exact pHom _ _

theorem mapSpace_ext {v w : InterpolatingObj Pt}
    {d : SimplexCategoryᵒᵖ} (p q : (v.mapSpace w).obj d)
    (hpq : p.1.1 = q.1.1) : p = q := by
  obtain ⟨⟨γ, hγ⟩, s⟩ := p
  obtain ⟨⟨δ, hδ⟩, t⟩ := q
  obtain rfl : γ = δ := hpq
  refine Sigma.ext rfl ?_
  exact heq_of_eq (funext fun _ ↦ Subsingleton.elim _ _)

theorem mapSpace_hom_ext {T : SSet.{0}} {v w : InterpolatingObj Pt}
    (φ ψ : T ⟶ v.mapSpace w)
    (hφψ : ∀ d t, (φ.app d t).1.1 = (ψ.app d t).1.1) : φ = ψ := by
  ext d t
  have ht := hφψ d t
  exact mapSpace_ext _ _ ht

def mapId (v : InterpolatingObj Pt) :
    𝟙_ SSet.{0} ⟶ v.mapSpace v where
  app d := ↾fun _ ↦ ⟨⟨𝟙 (FinPointed.of v.n), le_rfl⟩, fun k ↦ factorElem _ _ _ k d⟩
  naturality _ _ _ := by
    ext
    exact mapSpace_ext _ _ rfl

def mapComp (u v w : InterpolatingObj Pt) :
    u.mapSpace v ⊗ v.mapSpace w ⟶ u.mapSpace w where
  app d := ↾fun z ↦
    ⟨⟨z.1.1.1 ≫ z.2.1.1, le_trans z.1.1.2 z.2.1.2⟩, fun k ↦ factorElem _ _ _ k d⟩
  naturality _ _ _ := by
    ext
    exact mapSpace_ext _ _ rfl

instance ptInterpolatingEnriched :
    EnrichedCategory SSet.{0} (InterpolatingObj Pt) :=
  { Hom := fun v w ↦ v.mapSpace w
    id := mapId
    comp := mapComp
    id_comp := fun _ _ ↦ mapSpace_hom_ext _ _ (fun _ _ ↦ Category.id_comp _)
    comp_id := fun _ _ ↦ mapSpace_hom_ext _ _ (fun _ _ ↦ Category.comp_id _)
    assoc := fun _ _ _ _ ↦ mapSpace_hom_ext _ _ (fun _ _ ↦ Category.assoc _ _ _) }

/-- The single object that `Pt` has. -/
abbrev ptObj : Pt :=
  ⟨⟨⟩⟩

/-- The `n`-simplices of `Mul^{Assoc}` for `Pt`: an ordering of `I` together with a point. -/
abbrev AMul (ι : Type) [Finite ι] (d : SimplexCategoryᵒᵖ) : Type :=
  (assocMul (fun _ : ι ↦ ptObj) ptObj).obj d

instance (X Y : Pt) (n : SimplexCategoryᵒᵖ) : Subsingleton ((sHom X Y).obj n) :=
  (inferInstance : Subsingleton PUnit)

theorem amul_ext {ι : Type} [Finite ι] {d : SimplexCategoryᵒᵖ}
    (p q : AMul ι d) (hpq : p.1.1 = q.1.1) : p = q := by
  obtain ⟨⟨o, ho⟩, s⟩ := p
  obtain ⟨⟨o', ho'⟩, t⟩ := q
  obtain rfl : o = o' := hpq
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The element of `AMul` given by an ordering, written as a list. -/
def ord {ι : Type} [Finite ι] {d : SimplexCategoryᵒᵖ} (o : List ι)
    (ho : o.Nodup ∧ ∀ k, k ∈ o) : AMul ι d :=
  ⟨⟨o, ho⟩, PUnit.unit⟩

/-- Substitution of orderings by blocks: each `j` in `l` is replaced by the block `φ j`. -/
def subst {κ : Type} {B : κ → Type} (o : List κ) (blk : ∀ k, List (B k)) :
    List (Σ k, B k) :=
  o.flatMap fun k ↦ (blk k).map (Sigma.mk k)

theorem subst_nodup {κ : Type} {B : κ → Type} (o : List κ) (blk : ∀ k, List (B k))
    (ho : o.Nodup) (hblk : ∀ k, (blk k).Nodup) :
    (subst o blk).Nodup := by
  refine List.nodup_flatMap.2 ⟨?_, ?_⟩
  · exact fun k _ ↦ (hblk k).map sigma_mk_injective
  · refine ho.imp fun hne ↦ ?_
    intro p hp hp'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, -, hfst⟩ := List.mem_map.1 hp'
    exact hne (congrArg Sigma.fst hfst).symm

theorem mem_subst {κ : Type} {B : κ → Type} (o : List κ) (blk : ∀ k, List (B k))
    (ho : ∀ k, k ∈ o) (hblk : ∀ k b, b ∈ blk k) (p : Σ k, B k) :
    p ∈ subst o blk := by
  obtain ⟨k, b⟩ := p
  exact List.mem_flatMap.2 ⟨k, ho k, List.mem_map.2 ⟨b, hblk k b, rfl⟩⟩

theorem flatMap_single {X Y : Type} (o : List X) (g : X → Y) :
    o.flatMap (fun x ↦ [g x]) = o.map g := by
  induction o with
  | nil => rfl
  | cons y ys hys => simp [List.flatMap_cons, hys]

theorem subst_assoc {L : Type} {κ : L → Type} {B : ∀ c, κ c → Type}
    (o : List L) (mid : ∀ c, List (κ c)) (blk : ∀ c k, List (B c k)) :
    subst o (fun c ↦ subst (mid c) (blk c)) =
      (subst (subst o mid) fun p ↦ blk p.1 p.2).map (Equiv.sigmaAssoc B) := by
  simp only [Function.comp_def, subst, List.map_map, List.flatMap_map, List.flatMap_assoc,
    List.map_flatMap]
  rfl

theorem subst_relabel_outer {κ κ' : Type} {B : κ → Type} (ρ : κ' ≃ κ)
    (o : List κ) (blk : ∀ k, List (B k)) :
    subst (o.map ρ.symm) (fun k' ↦ blk (ρ k')) =
      (subst o blk).map (Equiv.sigmaCongrLeft ρ).symm := by
  have onBlock : ∀ (k' : κ') (k : κ), ρ k' = k →
      (blk (ρ k')).map (Sigma.mk k') =
        (blk k).map ((Equiv.sigmaCongrLeft ρ).symm ∘ Sigma.mk k) := by
    intro k' k hk
    subst hk
    exact List.map_congr_left fun b _ ↦ ((Equiv.sigmaCongrLeft ρ).symm_apply_apply ⟨k', b⟩).symm
  simp only [List.map_map, subst, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun k _ ↦ onBlock _ _ (ρ.apply_symm_apply k)

theorem subst_relabel_inner {κ : Type} {B B' : κ → Type} (ρ : ∀ k, B' k ≃ B k)
    (o : List κ) (blk : ∀ k, List (B k)) :
    subst o (fun k ↦ (blk k).map (ρ k).symm) =
      (subst o blk).map (Equiv.sigmaCongrRight ρ).symm := by
  simp only [List.map_map, subst, List.map_flatMap]
  rfl

/-- Orderings form a colored operad with one color: the associative operad. -/
def assocStr (d : SimplexCategoryᵒᵖ) :
    ColoredOperad.Structure PUnit.{1}
      fun (ι : Type) [Finite ι] _ _ ↦ AMul ι d where
  relabel ρ o := ord (o.1.1.map ρ.symm) ⟨o.1.2.1.map ρ.symm.injective,
    fun b ↦ List.mem_map.2 ⟨ρ b, o.1.2.2 _, ρ.symm_apply_apply b⟩⟩
  id _ :=
    ord [PUnit.unit]
      ⟨List.nodup_singleton _,
        fun _ ↦ List.mem_singleton.2 rfl⟩
  comp blk o :=
    ord (subst o.1.1 fun k ↦ (blk k).1.1)
      ⟨subst_nodup _ _ o.1.2.1 fun k ↦ (blk k).1.2.1,
        mem_subst _ _ o.1.2.2 fun k ↦ (blk k).1.2.2⟩
  relabel_refl _ := by
    refine amul_ext _ _ ?_
    simp [ord]
  relabel_trans _ _ _ := by
    refine amul_ext _ _ ?_
    simp [ord, Function.comp_def]
  id_comp o :=
    amul_ext _ _ <| (flatMap_single o.1.1 _).trans rfl
  comp_id _ := by
    refine amul_ext _ _ ?_
    simp [ord, subst]
  comp_assoc blk mid o :=
    amul_ext _ _ <|
      subst_assoc o.1.1 (fun c ↦ (mid c).1.1) fun c k ↦ (blk c k).1.1
  comp_relabel_outer ρ blk o :=
    amul_ext _ _ <| subst_relabel_outer ρ o.1.1 fun k ↦ (blk k).1.1
  comp_relabel_inner ρ blk o :=
    amul_ext _ _ <| subst_relabel_inner ρ o.1.1 fun k ↦ (blk k).1.1

/-- The simplicial colored operad `A°` of `Pt`, which is the associative operad on a single
color. -/
def ptAssocSimplicial :
    SimplicialColoredOperad.{0, 0} where
  Color := PUnit.{1}
  Mul ι _ _ _ :=
    assocMul (fun _ : ι ↦ ptObj) ptObj
  level := assocStr
  map_relabel _ _ _ :=
    amul_ext _ _ rfl
  map_id _ _ := amul_ext _ _ rfl
  map_comp _ _ _ := amul_ext _ _ rfl

theorem isFibrant_pt (a : Pt) :
    IsFibrant a := by
  refine ⟨?_⟩
  constructor

end Degenerate

noncomputable section DiscreteSets

open Simplicial SimplicialCategory MonoidalOpposite CartesianMonoidalCategory Opposite

attribute [local instance high] FunctorToTypes.monoidalClosed

/-- The internal hom functor of `Typeᴹᵒᵖ`, right adjoint to tensoring with `A` on the left. -/
def mopIhom (S : Typeᴹᵒᵖ) :
    Typeᴹᵒᵖ ⥤ Typeᴹᵒᵖ where
  obj T := mop ((ihom S.unmop).obj T.unmop)
  map u := ((ihom S.unmop).map u.unmop).mop

def mopAdj (S : Typeᴹᵒᵖ) :
    tensorLeft S ⊣ mopIhom S :=
  Adjunction.mkOfHomEquiv
    { homEquiv T U :=
        { toFun g := (MonoidalClosed.curry ((β_ _ _).hom ≫ g.unmop)).mop
          invFun h := ((β_ _ _).inv ≫ MonoidalClosed.uncurry h.unmop).mop
          left_inv g := by
            apply Quiver.Hom.unmop_inj
            change (β_ _ _).inv ≫
              MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
            simp
          right_inv h := by
            apply Quiver.Hom.unmop_inj
            change MonoidalClosed.curry
              ((β_ _ _).hom ≫ (β_ _ _).inv ≫ _) = _
            rw [Iso.hom_inv_id_assoc]
            exact MonoidalClosed.curry_uncurry
              (A := S.unmop) (X := T.unmop) (Y := U.unmop) _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply Quiver.Hom.unmop_inj
        rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        apply Quiver.Hom.unmop_inj
        rfl }

instance : MonoidalClosed Typeᴹᵒᵖ where
  closed A := ⟨mopIhom A, mopAdj A⟩

instance : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩
instance : CategoryWithCofibrations Type := ⟨⊤⟩
instance : CategoryWithFibrations Type := ⟨⊤⟩

theorem cofibration_type {S T : Type} (g : S ⟶ T) :
    Cofibration g :=
  ⟨trivial⟩

theorem fibration_type {S T : Type} (g : S ⟶ T) :
    Fibration g :=
  ⟨trivial⟩

theorem weakEquivalence_type_iff {S T : Type} (g : S ⟶ T) :
    WeakEquivalence g ↔ IsIso g := by
  constructor
  · exact fun hg ↦ hg.1
  · exact fun hg ↦ ⟨hg⟩

theorem trivialCofibration_id (S : Type) :
    trivialCofibrations Type (𝟙 S) := by
  refine ⟨trivial, ?_⟩
  exact (isomorphisms Type).id_mem S

theorem trivialFibration_id (S : Type) :
    trivialFibrations Type (𝟙 S) := by
  refine ⟨trivial, ?_⟩
  exact (isomorphisms Type).id_mem S

/-- The factorization `f = 𝟙 ≫ f`, whose first map is a trivial cofibration and whose second is a
fibration. -/
def factTrivCof {S T : Type} (g : S ⟶ T) :
    (trivialCofibrations Type).MapFactorizationData (fibrations Type) g where
  Z := S
  i := 𝟙 S
  p := g
  hi := trivialCofibration_id S
  hp := trivial

/-- The factorization `f = f ≫ 𝟙`, whose first map is a cofibration and whose second is a trivial
fibration. -/
def factCof {S T : Type} (g : S ⟶ T) :
    (cofibrations Type).MapFactorizationData (trivialFibrations Type) g where
  Z := T
  i := g
  p := 𝟙 T
  hi := trivial
  hp := trivialFibration_id T

instance : ModelCategory Type where
  cm2 := by change (isomorphisms Type).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (isomorphisms Type).IsStableUnderRetracts; infer_instance
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.1
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.1
    infer_instance
  cm5a := ⟨fun f ↦ ⟨factTrivCof f⟩⟩
  cm5b := ⟨fun f ↦ ⟨factCof f⟩⟩

/-- A type `S` regarded as a discrete (constant) simplicial set. -/
abbrev disc (X : Type) : SSet.{0} :=
  (Functor.const _).obj X

/-- The map of discrete simplicial sets that a function induces. -/
def discMap {X Y : Type} (g : X → Y) :
    disc X ⟶ disc Y where
  app _ := ↾g

instance : EnrichedCategory SSet.{0} Type where
  Hom X Y := disc (X ⟶ Y)
  id X := { app _ := ↾fun _ ↦ 𝟙 X }
  comp X Y Z := { app _ := ↾fun p ↦ p.1 ≫ p.2 }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

theorem disc_ext {P : SSet.{0}} {X : Type} (s t : P ⟶ disc X)
    (hst : ∀ k (p : P.obj k), s.app k p = t.app k p) :
    s = t := by
  ext k p
  exact hst k p

instance : SimplicialCategory Type where
  homEquiv :=
    { toFun f := { app _ := ↾fun _ ↦ f }
      invFun g := g.app (Opposite.op ⦋0⦌) PUnit.unit
      left_inv _ := rfl
      right_inv g := by
        ext n ⟨⟩
        exact (ConcreteCategory.congr_hom (g.naturality
          (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit).symm }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- The tensor product of maps, as a map between the discrete mapping spaces. -/
def typeWeaklyCompatible :
    WeaklyCompatibleSymmetric Type :=
  { tensorHom := fun S S' T T' ↦ { app _ := ↾fun z ↦ z.1 ⊗ₘ z.2 }
    eHomEquiv_tensorHom := fun _ _ ↦ rfl
    tensorHom_comp := fun _ _ _ _ _ _ ↦ rfl
    associator_naturality := fun _ _ _ _ _ _ ↦ rfl
    leftUnitor_naturality := fun _ _ ↦ rfl
    rightUnitor_naturality := fun _ _ ↦ rfl
    braiding_naturality := fun _ _ _ _ ↦ rfl }

theorem isIso_evRight (S T U : Type) :
    IsIso (typeWeaklyCompatible.evRight S T U) := by
  refine ⟨{ app _ := ↾fun g ↦ MonoidalClosed.curry g }, ?_, ?_⟩
  · ext d τ
    change MonoidalClosed.curry ((𝟙 T ⊗ₘ τ) ≫ (ihom.ev T).app S) = τ
    rewrite [id_tensorHom, ← MonoidalClosed.uncurry_eq]
    rw [MonoidalClosed.curry_uncurry]
  · ext d g
    change (𝟙 T ⊗ₘ MonoidalClosed.curry g) ≫ (ihom.ev T).app S = g
    rewrite [id_tensorHom, ← MonoidalClosed.uncurry_eq]
    rw [MonoidalClosed.uncurry_curry]

theorem isIso_evLeft (S T U : Type) :
    IsIso (typeWeaklyCompatible.evLeft S T U) := by
  refine ⟨{ app _ := ↾fun g ↦ MonoidalClosed.curry ((β_ T U).hom ≫ g) }, ?_, ?_⟩
  · ext d τ
    change MonoidalClosed.curry ((β_ T U).hom ≫ (τ ⊗ₘ 𝟙 T) ≫
      (β_ T _).inv ≫ MonoidalClosed.uncurry (𝟙 _)) = τ
    ext x
    rfl
  · ext d g
    change (MonoidalClosed.curry ((β_ T U).hom ≫ g) ⊗ₘ 𝟙 T) ≫
      (β_ T _).inv ≫ MonoidalClosed.uncurry (𝟙 _) = g
    ext ⟨x, y⟩
    rfl

theorem disc_app_map {P : SSet.{0}} {X : Type} (s : P ⟶ disc X)
    {k k' : SimplexCategoryᵒᵖ} (u : k ⟶ k') (p : P.obj k) :
    s.app k' (P.map u p) = s.app k p := by
  have square := ConcreteCategory.congr_hom (s.naturality u) p
  exact square

/-- A map `Δ[N] ⟶ disc S` takes the same value on all simplices, namely the element that
corresponds to it under the Yoneda lemma. -/
theorem stdSimplex_disc_app {r : ℕ} {X : Type} (s : Δ[r] ⟶ disc X)
    {k : SimplexCategoryᵒᵖ} (p : Δ[r].obj k) :
    s.app k p = SSet.yonedaEquiv s := by
  have hs := SSet.yonedaEquiv.symm_apply_apply s
  conv_lhs => rw [← hs]
  rfl

theorem stdSimplex_disc_const {r : ℕ} {X : Type} (s : Δ[r] ⟶ disc X)
    {k : SimplexCategoryᵒᵖ} (p : Δ[r].obj k)
    (k' : SimplexCategoryᵒᵖ) (q : Δ[r].obj k') : s.app k p = s.app k' q :=
  (stdSimplex_disc_app s p).trans (stdSimplex_disc_app s q).symm

/-- The property of a simplicial set `P` that two maps `Δ[N] ⟶ P` agree as soon as they agree on
a single vertex. -/
def DiscLike (A : SSet.{0}) : Prop :=
  ∀ (r : ℕ) (s t : Δ[r] ⟶ A) (x : Δ[r] _⦋0⦌),
    s.app _ x = t.app _ x → s = t

theorem discLike_disc (X : Type) :
    DiscLike (disc X) := by
  intro r s t x hx
  ext k p
  have hs := stdSimplex_disc_const s p _ x
  have ht := stdSimplex_disc_const t p _ x
  exact hs.trans (hx.trans ht.symm)

theorem discLike_pullback {A B C : SSet.{0}} (hA : DiscLike A) (hB : DiscLike B)
    (f : A ⟶ C) (g : B ⟶ C) :
    DiscLike (pullback f g) := by
  intro r s t x hx
  refine pullback.hom_ext (hA r _ _ x ?_) (hB r _ _ x ?_)
  · simp only [NatTrans.comp_app_apply, hx]
  · simp only [NatTrans.comp_app_apply, hx]

theorem horn_vertex_ext {m : ℕ} {j : Fin (m + 1)}
    (x y : (Λ[m, j] : SSet.{0}) _⦋0⦌) (hxy : x.1 0 = y.1 0) :
    x = y :=
  Subtype.ext <| SSet.stdSimplex.obj₀Equiv.injective hxy

theorem horn_const_mem {m : ℕ} (j : Fin (m + 2)) :
    SSet.stdSimplex.const (m + 1) j (op ⦋0⦌) ∈
      (SSet.horn.{0} (m + 1) j).obj (op ⦋0⦌) := by
  rewrite [SSet.mem_horn_iff_notMem_range]
  obtain ⟨k, hk⟩ := exists_ne j
  refine ⟨k, hk, ?_⟩
  rintro ⟨z, hz⟩
  exact hk hz.symm

/-- The vertex `j` belongs to the horn `Λ[m + 1, j]`; this is that vertex. -/
def hornVertex {m : ℕ} (j : Fin (m + 2)) :
    (Λ[m + 1, j] : SSet.{0}) _⦋0⦌ :=
  ⟨_, horn_const_mem j⟩

/-- A map from a horn to a discrete simplicial set takes a single value, namely the one at the
vertex `j`. -/
theorem horn_disc_const {m : ℕ} {j : Fin (m + 2)} {X : Type}
    (φ : (Λ[m + 1, j] : SSet.{0}) ⟶ disc X) {r : ℕ}
    (σ : (Λ[m + 1, j] : SSet.{0}) _⦋r⦌) :
    φ.app _ σ = φ.app _ (hornVertex j) := by
  -- the two ends of an edge of the horn have the same value
  have ends (ε : (Λ[m + 1, j] : SSet.{0}) _⦋1⦌) (y z : (Λ[m + 1, j] : SSet.{0}) _⦋0⦌)
      (hy : (Λ[m + 1, j] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ε = y)
      (hz : (Λ[m + 1, j] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ε = z) :
      φ.app (op ⦋0⦌) y = φ.app (op ⦋0⦌) z := by
    subst hy hz
    exact (disc_app_map φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ε).trans
      (disc_app_map φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ε).symm
  -- every vertex of the horn is `j` or is joined to `j` by an edge
  have vertex (x : (Λ[m + 1, j] : SSet.{0}) _⦋0⦌) :
      φ.app (op ⦋0⦌) x = φ.app (op ⦋0⦌) (hornVertex j) := by
    obtain ⟨a, ha⟩ : ∃ a : Fin (m + 2), a = x.1 0 := ⟨x.1 0, rfl⟩
    by_cases hx : a = j
    · rw [horn_vertex_ext x (hornVertex j) (ha.symm.trans hx)]
    · have big : 2 ≤ m + 1 := by
        by_contra hsmall
        obtain ⟨k, hk, hkx⟩ := (SSet.mem_horn_iff_notMem_range x.1 j).1 x.2
        have hka : k = a := by omega
        exact hkx ⟨0, ha.symm.trans hka.symm⟩
      rcases le_total j a with hja | haj
      · have few : Finset.card {j, j, a} ≤ m + 1 := by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self j {a})]
          exact Finset.card_le_two.trans big
        exact (ends (SSet.horn.edge (m + 1) j j a hja few) (hornVertex j) x
          (horn_vertex_ext _ _ (show j = j from rfl)) (horn_vertex_ext _ _ ha)).symm
      · have few : Finset.card {j, a, j} ≤ m + 1 := by
          rw [Finset.insert_eq_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]
          exact Finset.card_le_two.trans big
        exact ends (SSet.horn.edge (m + 1) j a j haj few) x (hornVertex j)
          (horn_vertex_ext _ _ ha) (horn_vertex_ext _ _ (show j = j from rfl))
  have down := disc_app_map φ (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op σ
  exact down.symm.trans (vertex _)

/-- A map from a discrete simplicial set to a `DiscLike` one lifts against all horn inclusions,
i.e. it is a Kan fibration. -/
theorem rlp_J_of_discLike {S : Type} {A : SSet.{0}}
    (g : disc S ⟶ A) (hA : DiscLike A) :
    SSet.modelCategoryQuillen.J.rlp g := by
  intro U V w hw
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hw
  obtain ⟨m, ⟨j⟩⟩ := hw
  constructor
  intro top bot sq
  -- take the constant lift whose value is that of `top` on the vertex `j`
  let c : S := top.app (op ⦋0⦌) (hornVertex j)
  let diag : Δ[m + 1] ⟶ disc S :=
    (SSet.yonedaEquiv (X := disc S) (n := ⦋m + 1⦌)).symm c
  have hdiag : ∀ {d : SimplexCategoryᵒᵖ} (x : Δ[m + 1].obj d), diag.app d x = c := fun x ↦
    (stdSimplex_disc_app diag x).trans
      ((SSet.yonedaEquiv (X := disc S) (n := ⦋m + 1⦌)).apply_symm_apply c)
  refine ⟨⟨⟨diag, ?_, ?_⟩⟩⟩
  · ext d σ
    obtain ⟨⟨r⟩⟩ := d
    change diag.app _ σ.1 = top.app _ σ
    rw [hdiag, horn_disc_const]
  · refine hA (m + 1) _ _ (hornVertex j).1 ?_
    change g.app _ (diag.app _ (hornVertex j).1) =
      bot.app _ ((Λ[m + 1, j]).ι.app _ (hornVertex j))
    rw [hdiag, ← NatTrans.comp_app_apply]
    exact ConcreteCategory.congr_hom
      (congrArg (fun θ ↦ NatTrans.app θ (op ⦋0⦌)) sq.w) _

/-- The morphism `⦋0⦌ ⟶ c` of `SimplexCategoryᵒᵖ` opposite to the constant map. -/
def toZero (c : SimplexCategoryᵒᵖ) :
    op ⦋0⦌ ⟶ c :=
  (SimplexCategory.const c.unop ⦋0⦌ 0).op

theorem toZero_comp {c c' : SimplexCategoryᵒᵖ} (v : c ⟶ c') :
    toZero c ≫ v = toZero c' := by
  apply Quiver.Hom.unop_inj
  ext : 3
  exact @Subsingleton.elim (Fin 1) _ _ _

variable {K : SSet.{0}} {S : Type}

/-- The components of an `r`-simplex of `[K, disc S]` do not depend on the index map into a
given level. -/
theorem ihom_disc_app {r : ℕ}
    (ω : ((ihom K).obj (disc S)).obj (op ⦋r⦌))
    {c : SimplexCategoryᵒᵖ} (a b : op ⦋r⦌ ⟶ c) (x : K.obj c) :
    ω.app c a x = ω.app c b x := by
  have natural {c₁ c₂ : SimplexCategoryᵒᵖ} (v : op ⦋r⦌ ⟶ c₁) (w : c₁ ⟶ c₂)
      (y : K.obj c₁) : ω.app c₂ (v ≫ w) (K.map w y) = ω.app c₁ v y :=
    ConcreteCategory.congr_hom (ω.naturality w v) y
  have atZero : toZero (op ⦋0⦌) = 𝟙 (op ⦋0⦌) := by
    apply Quiver.Hom.unop_inj
    ext : 3
    exact @Subsingleton.elim (Fin 1) _ _ _
  -- over a vertex `p`, the values of `ω` form a map `Δ[r] ⟶ disc S`, which is constant
  have onVertex (p : K _⦋0⦌) (v w : op ⦋r⦌ ⟶ op ⦋0⦌) :
      ω.app _ v p = ω.app _ w p := by
    let Φ : Δ[r] ⟶ disc S :=
      { app e := ↾fun σ ↦
          ω.app e (SSet.stdSimplex.objEquiv σ).op (K.map (toZero e) p)
        naturality e e' h := by
          ext σ
          change ω.app e' ((SSet.stdSimplex.objEquiv σ).op ≫ h) (K.map (toZero e') p) =
            ω.app e (SSet.stdSimplex.objEquiv σ).op (K.map (toZero e) p)
          rw [← toZero_comp h, Functor.map_comp_apply, natural] }
    have value : ∀ q : op ⦋r⦌ ⟶ op ⦋0⦌,
        Φ.app _ (SSet.stdSimplex.objEquiv.symm q.unop) = ω.app _ q p := by
      intro q
      change ω.app _ _ (K.map (toZero _) p) = _
      rw [atZero, Functor.map_id_apply]
      rfl
    rw [← value v, ← value w]
    exact stdSimplex_disc_const Φ _ _ _
  let low : c ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ c.unop 0).op
  rw [← natural a low x, ← natural b low x]
  exact onVertex _ _ _

/-- The set of connected components of a simplicial set, defined as its colimit as a functor. -/
abbrev pi0 (A : SSet.{0}) :
    Type :=
  colimit A

/-- The class in `π₀ A` of a simplex of `A`. -/
noncomputable abbrev cls (A : SSet.{0})
    {c : SimplexCategoryᵒᵖ} (x : A.obj c) :
    pi0 A :=
  colimit.ι A c x

theorem cls_map (A : SSet.{0})
    {c c' : SimplexCategoryᵒᵖ} (v : c ⟶ c') (x : A.obj c) :
    cls A (A.map v x) = cls A x :=
  colimit.w_apply A v x

/-- A chosen morphism `a ⟶ b` of `SimplexCategoryᵒᵖ`, opposite to the constant map at `0`. -/
def fromC (a b : SimplexCategoryᵒᵖ) :
    a ⟶ b :=
  (SimplexCategory.const b.unop a.unop 0).op

/-- The map `K ⟶ disc S` obtained from an `r`-simplex of `[K, disc S]` by evaluation at the chosen
index maps. -/
def ofIhom {r : ℕ}
    (ω : ((ihom K).obj (disc S)).obj (op ⦋r⦌)) :
    K ⟶ disc S where
  app c := ↾fun y ↦ ω.app c (fromC _ c) y
  naturality c c' v := by
    ext y
    change ω.app c' (fromC _ c') (K.map v y) = ω.app c (fromC _ c) y
    refine (ihom_disc_app ω (fromC _ c') (fromC _ c ≫ v) _).trans ?_
    exact ConcreteCategory.congr_hom (ω.naturality v (fromC _ c)) y

/-- The function `π₀ K → S` induced by a map `K ⟶ disc S`. -/
noncomputable abbrev descPi0 (φ : K ⟶ disc S) :
    pi0 K → S :=
  colimit.desc K ⟨S, φ⟩

theorem descPi0_cls (φ : K ⟶ disc S)
    {c : SimplexCategoryᵒᵖ} (x : K.obj c) :
    descPi0 φ (cls K x) = φ.app c x :=
  colimit.ι_desc_apply (F := K) (⟨S, φ⟩ : Cocone K) c x

theorem pi0_induction {C : pi0 K → Prop}
    (h : ∀ c (x : K.obj c), C (cls K x)) (z : pi0 K) :
    C z := by
  obtain ⟨c, y, rfl⟩ :=
    Types.jointly_surjective_of_isColimit (colimit.isColimit K) z
  exact h c y

variable (K) in
/-- The unit of the tensor, `K ⟶ Map(A, π₀ K × A)`: a simplex `σ` goes to the function
`a ↦ ([σ], a)`. -/
noncomputable def tensorUnitD (A : Type) :
    K ⟶ (A ⟶[SSet.{0}] (pi0 K ⊗ A : Type)) where
  app _ := ↾fun σ ↦ ↾fun a ↦ (cls K σ, a)
  naturality _ _ v := by
    ext σ
    change (↾fun a ↦ (cls K (K.map v σ), a) : A ⟶ pi0 K ⊗ A) = ↾fun a ↦ (cls K σ, a)
    rw [cls_map]

theorem tensorComparison_apply (A B : Type) {r : ℕ}
    (g : ((pi0 K ⊗ A : Type) ⟶[SSet.{0}] B).obj (op ⦋r⦌))
    {c : SimplexCategoryᵒᵖ} (v : op ⦋r⦌ ⟶ c) (σ : K.obj c) (a : A) :
    (show A ⟶ B from
      ((tensorComparison SSet.{0} (tensorUnitD K A) B).app _ g).app c v σ) a =
      (show (pi0 K ⊗ A : Type) ⟶ B from g) (cls K σ, a) :=
  rfl

theorem isIso_tensorComparisonD (A B : Type) :
    IsIso (tensorComparison SSet.{0} (tensorUnitD K A) B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨r⟩⟩
  rw [isIso_iff_bijective]
  constructor
  -- injectivity: the classes of simplices exhaust `π₀ K`
  · intro g g' hg
    refine ConcreteCategory.hom_ext (C := Type) (show (pi0 K ⊗ A : Type) ⟶ B from g)
      (show (pi0 K ⊗ A : Type) ⟶ B from g') ?_
    rintro ⟨z, a⟩
    induction z using pi0_induction with
    | h c σ =>
      exact congrArg
        (fun ω ↦ (show A ⟶ B from
          (ω : ((ihom K).obj (A ⟶[SSet.{0}] B)).obj _).app c (fromC _ c) σ) a) hg
  -- surjectivity: the associated map `K ⟶ disc (A ⟶ B)` factors through `π₀ K`
  · intro ω
    refine ⟨(↾fun z : pi0 K × A ↦
      (show A ⟶ B from descPi0 (ofIhom (S := A ⟶ B) ω) z.1) z.2 :
        (pi0 K ⊗ A : Type) ⟶ B), ?_⟩
    apply Functor.HomObj.ext
    funext c v
    ext σ
    refine ConcreteCategory.hom_ext (C := Type) (Y := B)
      (show A ⟶ B from _) (show A ⟶ B from _) fun a ↦ ?_
    change (show A ⟶ B from descPi0 (ofIhom (S := A ⟶ B) ω) (cls K σ)) a = _
    rw [descPi0_cls]
    change (show A ⟶ B from ω.app c (fromC _ c) σ) a = (show A ⟶ B from ω.app c v σ) a
    rw [ihom_disc_app (S := A ⟶ B) ω (fromC _ c) v]

variable (K) in
/-- The counit of the cotensor, `K ⟶ Map(B^{π₀ K}, B)`: a simplex `σ` goes to evaluation at its
class, `g ↦ g [σ]`. -/
noncomputable def cotensorCounitD (B : Type) :
    K ⟶ ((pi0 K ⟶ B : Type) ⟶[SSet.{0}] B) where
  app _ := ↾fun σ ↦ ↾fun g ↦ g (cls K σ)
  naturality _ _ v := by
    ext σ
    change (↾fun g ↦ g (cls K (K.map v σ)) : (pi0 K ⟶ B) ⟶ B) = ↾fun g ↦ g (cls K σ)
    rw [cls_map]

theorem isIso_cotensorComparisonD (A B : Type) :
    IsIso (cotensorComparison SSet.{0} (cotensorCounitD K B) A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨r⟩⟩
  rw [isIso_iff_bijective]
  constructor
  -- injectivity: evaluate at each `a` and at the class of each simplex
  · intro g g' hg
    refine ConcreteCategory.hom_ext (C := Type) (show A ⟶ (pi0 K ⟶ B : Type) from g)
      (show A ⟶ (pi0 K ⟶ B : Type) from g') fun a ↦ ?_
    refine ConcreteCategory.hom_ext (C := Type) (Y := B)
      (show (pi0 K ⟶ B : Type) from _) (show (pi0 K ⟶ B : Type) from _) fun z ↦ ?_
    induction z using pi0_induction with
    | h c σ =>
      exact congrArg
        (fun ω ↦ (show A ⟶ B from
          (ω : ((ihom K).obj (A ⟶[SSet.{0}] B)).obj _).app c (fromC _ c) σ) a) hg
  -- surjectivity: factor through `π₀ K`, then swap the two arguments
  · intro ω
    refine ⟨(↾fun a : A ↦ (↾fun z : pi0 K ↦
      (show A ⟶ B from descPi0 (ofIhom (S := A ⟶ B) ω) z) a : (pi0 K ⟶ B : Type)) :
        A ⟶ (pi0 K ⟶ B : Type)), ?_⟩
    apply Functor.HomObj.ext
    funext c v
    ext σ
    refine ConcreteCategory.hom_ext (C := Type) (Y := B)
      (show A ⟶ B from _) (show A ⟶ B from _) fun a ↦ ?_
    change (show A ⟶ B from descPi0 (ofIhom (S := A ⟶ B) ω) (cls K σ)) a = _
    rw [descPi0_cls]
    change (show A ⟶ B from ω.app c (fromC _ c) σ) a = (show A ⟶ B from ω.app c v σ) a
    rw [ihom_disc_app (S := A ⟶ B) ω (fromC _ c) v]

/-- The tensor of a set `T` by a simplicial set `L` is `π₀ L × T`. -/
noncomputable def tensorD (L : SSet.{0}) (T : Type) :
    EnrichedTensor SSet.{0} L T where
  obj := pi0 L ⊗ T
  unit := tensorUnitD L T
  isIso_comparison := isIso_tensorComparisonD T

/-- The cotensor of a set `T` by a simplicial set `L` is the set of functions `π₀ L → T`. -/
noncomputable def cotensorD (L : SSet.{0}) (T : Type) :
    EnrichedCotensor SSet.{0} L T where
  obj := (pi0 L ⟶ T : Type)
  counit := cotensorCounitD L T
  isIso_comparison R := isIso_cotensorComparisonD R T

instance : SimpliciallyPowered Type where
  nonempty_tensor K X := ⟨tensorD K X⟩
  nonempty_cotensor K Y := ⟨cotensorD K Y⟩

theorem isIso_π_of_isIso_left {A B C E : Type}
    (j : A ⟶ B) (q : C ⟶ E) [IsIso j] :
    IsIso (Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) j q).π := by
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) j q
  have isoFst := sq.isPullback.isIso_fst_of_isIso
  have isoComp : IsIso (sq.π ≫ sq.fst) := by
    rw [sq.π_fst]
    infer_instance
  exact IsIso.of_isIso_comp_right sq.π sq.fst

theorem isIso_π_of_isIso_right {A B C E : Type}
    (j : A ⟶ B) (q : C ⟶ E) [IsIso q] :
    IsIso (Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) j q).π := by
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) j q
  have isoSnd := sq.isPullback.isIso_snd_of_isIso
  have isoComp : IsIso (sq.π ≫ sq.snd) := by
    rw [sq.π_snd]
    infer_instance
  exact IsIso.of_isIso_comp_right sq.π sq.snd

instance : SimplicialModelCategory Type where
  sm7 A B X Y i p _ _ := by
    refine ⟨rlp_J_of_discLike (S := B ⟶ X) _
      (discLike_pullback (discLike_disc _) (discLike_disc _) _ _), fun h ↦ ?_⟩
    rcases h with hi | hp
    · have : IsIso i := hi.1
      have := isIso_π_of_isIso_left i p
      exact MorphismProperty.rlp_of_isIso _ _
    · have : IsIso p := hp.1
      have := isIso_π_of_isIso_right i p
      exact MorphismProperty.rlp_of_isIso _ _

theorem isIso_ι_of_isIso {A B C E : Type} (f : A ⟶ B) (g : C ⟶ E)
    (hfg : IsIso f ∨ IsIso g) :
    IsIso (Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) f g).ι := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) f g
  rcases hfg with hf | hg
  · have isoInr := sq.isPushout.isIso_inr_of_isIso
    have isoComp : IsIso (sq.inr ≫ sq.ι) := by
      rw [sq.inr_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left sq.inr sq.ι
  · have isoInl := sq.isPushout.isIso_inl_of_isIso
    have isoComp : IsIso (sq.inl ≫ sq.ι) := by
      rw [sq.inl_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left sq.inl sq.ι

instance : MonoidalModelCategory Type :=
  ⟨fun _ _ _ _ f₁ f₂ _ _ ↦ ⟨cofibration_type _, fun h ↦
    ⟨isIso_ι_of_isIso f₁ f₂ (h.imp (fun h ↦ h.1) (fun h ↦ h.1))⟩⟩⟩

/-- The cartesian product of sets is compatible with the discrete simplicial enrichment,
internal homs included. -/
def typeCompatible :
    CompatibleClosedMonoidal Type where
  toWeaklyCompatibleMonoidal :=
    typeWeaklyCompatible.toWeaklyCompatibleMonoidal
  isIso_evRight := isIso_evRight
  isIso_evLeft := isIso_evLeft

/-- **Model** (`SimplicialMonoidalModelCategory`): the category of sets, with bijections as weak
equivalences and every map both a cofibration and a fibration, enriched by discrete simplicial
sets and monoidal under the cartesian product
(Lurie, Higher Algebra, Definition 4.1.7.8). -/
def typeMonoidalModel :
    SimplicialMonoidalModelCategory Type where
  monoidalModel := inferInstance
  isCofibrant_unit :=
    cofibration_type _
  simplicialModel := inferInstance
  compatible := typeCompatible

/-- **Model** (`SimplicialSymmetricMonoidalModelCategory`): the category of sets, where the weak
equivalences are the bijections, the simplicial enrichment is discrete and the symmetric monoidal
structure is the cartesian one (Lurie, Higher Algebra, Definition 4.1.7.8). -/
def typeSymmetricMonoidalModel :
    SimplicialSymmetricMonoidalModelCategory Type where
  toSimplicialMonoidalModelCategory :=
    typeMonoidalModel
  isSymmetric :=
    ⟨typeWeaklyCompatible, rfl⟩

end DiscreteSets

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed SimplicialCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

/-- The object `⟨k⟩` of `Fin∗`, seen as a `0`-simplex of the nerve `N(Fin∗)`. -/
abbrev finPointedNerveVertex (k : ℕ) :
    finPointedNerve.{0} _⦋0⦌ :=
  ULift.up <| ComposableArrows.mk₀ (FinPointed.of k)

/-- The inert map `ρⁱ : ⟨k⟩ → ⟨1⟩`, seen as a `1`-simplex of the nerve `N(Fin∗)`. -/
abbrev finPointedInertEdge (k : ℕ) (i : Fin k) :
    finPointedNerve.{0} _⦋1⦌ :=
  ULift.up <| ComposableArrows.mk₁ (FinPointed.proj k i)

namespace NerveTools

section Arrows
variable {C : Type} [Category.{0} C]

theorem arrow_conj {a b a' b' : C} (r : a ⟶ b)
    (ha : a' = a) (hb : b = b') :
    Arrow.mk (eqToHom ha ≫ r ≫ eqToHom hb) = Arrow.mk r := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem arrow_comp {a₀ a₁ a₂ b₀ b₁ b₂ : C}
    (p : a₀ ⟶ a₁) (q : a₁ ⟶ a₂) (p' : b₀ ⟶ b₁) (q' : b₁ ⟶ b₂)
    (hp : Arrow.mk p = Arrow.mk p') (hq : Arrow.mk q = Arrow.mk q') :
    Arrow.mk (p ≫ q) = Arrow.mk (p' ≫ q') := by
  obtain ⟨rfl, rfl, ep⟩ := (Arrow.mk_eq_mk_iff _ _).1 hp
  obtain ⟨_, rfl, eq⟩ := (Arrow.mk_eq_mk_iff _ _).1 hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ep eq
  rw [ep, eq]

theorem arrow_map {B : Type} [Category.{0} B] (F : C ⥤ B)
    {a b a' b' : C} {p : a ⟶ b} {p' : a' ⟶ b'}
    (hp : Arrow.mk p = Arrow.mk p') :
    Arrow.mk (F.map p) = Arrow.mk (F.map p') := by
  obtain ⟨rfl, rfl, ep⟩ := (Arrow.mk_eq_mk_iff _ _).1 hp
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ep
  rw [ep]

theorem arrow_eq {a b : C} {p p' : a ⟶ b}
    (hp : Arrow.mk p = Arrow.mk p') :
    p = p' :=
  (Arrow.mk_inj a b).1 hp

end Arrows

/-- The strict, 1-categorical notion of an `F`-coCartesian morphism `p : a ⟶ b`: maps out of `a`
whose image factors through `F.map p` factor uniquely through `p`, compatibly with `F`. -/
def IsStrongCocart {C B : Type}
    [Category.{0} C] [Category.{0} B] (F : C ⥤ B)
    {a b : C} (p : a ⟶ b) : Prop :=
  ∀ {c : C} (q : a ⟶ c) (γ : F.obj b ⟶ F.obj c),
    F.map p ≫ γ = F.map q →
      ∃! r : b ⟶ c, p ≫ r = q ∧ F.map r = γ

theorem IsStrongCocart.of_arrow {C B : Type}
    [Category.{0} C] [Category.{0} B] {F : C ⥤ B}
    {a b a' b' : C} {p : a ⟶ b} {p' : a' ⟶ b'}
    (hp : IsStrongCocart F p) (same : Arrow.mk p' = Arrow.mk p) :
    IsStrongCocart F p' := by
  obtain ⟨rfl, rfl, ep⟩ := (Arrow.mk_eq_mk_iff _ _).1 same
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ep
  rwa [ep]

section Horn
variable {C B : Type} [Category.{0} C] [Category.{0} B] {n : ℕ}
variable {D E : Type} [Category.{0} D] [Category.{0} E]

/-- A map `α : ⦋m⦌ ⟶ ⦋n + 2⦌` whose image avoids some nonzero vertex, as an `m`-simplex of the
horn `Λ[n+2, 0]`. -/
def hs {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n + 2⦌)
    (miss : ∃ x, x ≠ 0 ∧ ∀ i, α.toOrderHom i ≠ x) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌ :=
  ⟨stdSimplex.objMk α.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨x, hx, away⟩ := miss
    exact ⟨x, hx, fun ⟨i, e⟩ ↦ away i e⟩⟩

variable (τ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve C)

/-- For a simplex `s` of the horn, the arrow of `C` that `τ s` assigns to `i ≤ i'`. -/
def ar {m : ℕ} (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i i' : Fin (m + 1)) (hi : i ≤ i') :
    Arrow C :=
  Arrow.mk <| (τ.app _ s).map (homOfLE hi)

theorem ar_map {m m' : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (α : ⦋m'⦌ ⟶ ⦋m⦌)
    (i i' : Fin (m' + 1)) (hi : i ≤ i') :
    ar τ ((Λ[n + 2, 0] : SSet.{0}).map α.op s) i i' hi =
      ar τ s (α.toOrderHom i) (α.toOrderHom i') (α.toOrderHom.monotone hi) := by
  unfold ar
  rw [NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {m m' : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (s' : (Λ[n + 2, 0] : SSet.{0}) _⦋m'⦌)
    (i i' : Fin (m + 1)) (hi : i ≤ i')
    (j j' : Fin (m' + 1)) (hj : j ≤ j')
    (src : s.1 i = s'.1 j) (tgt : s.1 i' = s'.1 j') :
    ar τ s i i' hi = ar τ s' j j' hj := by
  -- both arrows are read off from the same edge of the horn
  have sameEdge : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i i' hi).op s =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe j j' hj).op s' :=
    Subtype.ext (DFunLike.ext _ _ fun r ↦ by
      fin_cases r
      · exact src
      · exact tgt)
  have left := ar_map τ s (SimplexCategory.mkOfLe i i' hi) 0 1 (Fin.zero_le _)
  have right := ar_map τ s' (SimplexCategory.mkOfLe j j' hj) 0 1 (Fin.zero_le _)
  rw [sameEdge] at left
  exact left.symm.trans right

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.ext_iff] at hv

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_two] at hv
  simp at hv

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_two] at hv
  simp at hv

/-- A choice of nonzero vertex of `Λ[n+2, 0]` other than `v`; it also differs from every
`u ≤ v` with `u ≠ 1`. -/
def jOf (v : Fin (n + 3)) :
    Fin (n + 3) :=
  if v = 1 then 2 else 1

theorem jOf_ne_zero (v : Fin (n + 3)) :
    jOf v ≠ 0 := by
  unfold jOf
  split
  · exact two_ne_zero'
  · exact one_ne_zero'

theorem jOf_ne (v : Fin (n + 3)) :
    jOf v ≠ v := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv, hv]
    exact one_ne_two'.symm
  · rw [jOf, if_neg hv]
    exact Ne.symm hv

/-- Vertex number `j` of an `n`-simplex `s`. -/
def vtx {A : SSet.{u}} {n : ℕ} (s : A _⦋n⦌) (j : Fin (n + 1)) :
    A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

/-- The vertex `v` of the horn `Λ[n+2, 0]`. -/
def hornVtx (v : Fin (n + 3)) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v)
    ⟨jOf v, jOf_ne_zero v, fun _ ↦ (jOf_ne v).symm⟩

/-- The value of `τ` at the vertex `v`, an object of `C`. -/
def V (v : Fin (n + 3)) : C :=
  (τ.app _ (hornVtx v)).obj 0

theorem obj_eq {m : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    (τ.app _ s).obj i = V τ (s.1 i) := by
  have same := ar_eq_of τ s (hornVtx (s.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left same

/-- The `1`-simplex of the horn from `u` to `v`, available when a nonzero vertex is missed. -/
def edg (u v : Fin (n + 3)) (huv : u ≤ v)
    (miss : ∃ x, x ≠ 0 ∧ x ≠ u ∧ x ≠ v) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe u v huv)
    (by
      obtain ⟨x, hx, xu, xv⟩ := miss
      exact ⟨x, hx, fun r ↦ by fin_cases r; exacts [xu.symm, xv.symm]⟩)

/-- The value of `τ` on the edge from `u` to `v`, as a morphism `V u ⟶ V v`. -/
def A (u v : Fin (n + 3)) (huv : u ≤ v)
    (miss : ∃ x, x ≠ 0 ∧ x ≠ u ∧ x ≠ v) :
    V τ u ⟶ V τ v :=
  eqToHom (obj_eq τ (edg u v huv miss) 0).symm ≫
    (τ.app _ (edg u v huv miss)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq τ (edg u v huv miss) 1)

theorem ar_eq_A {m : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i i' : Fin (m + 1)) (hi : i ≤ i')
    (miss : ∃ x, x ≠ 0 ∧ x ≠ s.1 i ∧ x ≠ s.1 i') :
    ar τ s i i' hi =
      Arrow.mk (A τ (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) miss) := by
  have same := ar_eq_of τ s
    (edg (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) miss) i i' hi
    0 1 (Fin.zero_le 1) rfl rfl
  exact same.trans (arrow_conj _ _ _).symm

theorem A_self (v : Fin (n + 3))
    (miss : ∃ x, x ≠ 0 ∧ x ≠ v ∧ x ≠ v) :
    A τ v v le_rfl miss = 𝟙 _ := by
  have same := ar_eq_A τ (hornVtx v) 0 0 le_rfl miss
  refine arrow_eq ?_
  exact same.symm.trans (congrArg Arrow.mk ((τ.app _ (hornVtx v)).map_id 0))

theorem A_comp (u v w : Fin (n + 3))
    (huv : u ≤ v) (hvw : v ≤ w) (x : Fin (n + 3))
    (hx : x ≠ 0) (xu : x ≠ u) (xv : x ≠ v) (xw : x ≠ w) :
    A τ u v huv ⟨x, hx, xu, xv⟩ ≫ A τ v w hvw ⟨x, hx, xv, xw⟩ =
      A τ u w (huv.trans hvw) ⟨x, hx, xu, xw⟩ := by
  -- the triangle on `u`, `v`, `w` lies in the horn since it misses `x`
  let tri := hs (SimplexCategory.mkOfLeComp u v w huv hvw) ⟨x, hx, fun r ↦ by
    fin_cases r; exacts [xu.symm, xv.symm, xw.symm]⟩
  have split := congrArg Arrow.mk ((τ.app _ tri).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  have euv := ar_eq_A τ tri 0 1 (by decide) ⟨x, hx, xu, xv⟩
  have evw := ar_eq_A τ tri 1 2 (by decide) ⟨x, hx, xv, xw⟩
  have euw := ar_eq_A τ tri 0 2 (by decide) ⟨x, hx, xu, xw⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ euv.symm evw.symm).trans (split.symm.trans euw)

theorem jOf_ne_of {u v : Fin (n + 3)}
    (hu : u ≠ 1) (huv : u ≤ v) :
    jOf v ≠ u := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv]
    intro h
    subst hv
    have small : u.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using huv
    have vals := congrArg Fin.val h
    rw [Fin.val_two] at vals
    omega
  · rw [jOf, if_neg hv]
    exact Ne.symm hu

theorem eq_zero_of_le_one {u : Fin (n + 3)}
    (hu : u ≠ 1) (small : u ≤ 1) :
    u = 0 := by
  have ne : u.val ≠ 1 := fun e ↦ hu (Fin.ext (by simpa using e))
  have le : u.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using small
  apply Fin.ext
  rw [Fin.val_zero]
  omega

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A morphism of `D` which is strongly coCartesian for `P` gives a coCartesian edge for the map
of nerves induced by `P`. -/
theorem isCocartesianEdge_nerveMap {a b : D} (p : a ⟶ b)
    (hp : IsStrongCocart P p) :
    IsCocartesianEdge (nerveMap P)
      (ComposableArrows.mk₁ p : (nerve D) _⦋1⦌) := by
  intro n τ ω hτ sq
  rcases yonedaEquiv.symm.surjective ω with ⟨G, rfl⟩
  -- by commutativity of the square, `P` sends the data of `τ` to the data of `G`
  have overG {m : ℕ} (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
      (i i' : Fin (m + 1)) (hi : i ≤ i') :
      Arrow.mk (P.map (ar τ s i i' hi).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply s.1 hi))) :=
    congrArg (fun χ ↦
      Arrow.mk ((χ.app _ s : ComposableArrows E _).map (homOfLE hi))) sq.w
  have objG (u : Fin (n + 3)) : P.obj (V τ u) = G.obj u :=
    congrArg Arrow.left (overG (hornVtx u) 0 0 le_rfl)
  have overA (u v : Fin (n + 3)) (huv : u ≤ v)
      (miss : ∃ x, x ≠ 0 ∧ x ≠ u ∧ x ≠ v) :
      Arrow.mk (P.map (A τ u v huv miss)) = Arrow.mk (G.map (homOfLE huv)) :=
    (arrow_map P (ar_eq_A τ (edg u v huv miss) 0 1 (Fin.zero_le 1) miss).symm).trans
      (overG (edg u v huv miss) 0 1 (Fin.zero_le 1))
  -- the edges which are used below all miss some nonzero vertex
  have miss01 : ∃ x, x ≠ 0 ∧ x ≠ (0 : Fin (n + 3)) ∧ x ≠ 1 := by
    refine ⟨2, ?_, ?_, one_ne_two'.symm⟩ <;> exact two_ne_zero'
  have miss0 (v : Fin (n + 3)) : ∃ x, x ≠ 0 ∧ x ≠ (0 : Fin (n + 3)) ∧ x ≠ v :=
    ⟨jOf v, jOf_ne_zero v, jOf_ne_zero v, jOf_ne v⟩
  have missOf {u v : Fin (n + 3)} (hu : u ≠ 1) (huv : u ≤ v) :
      ∃ x, x ≠ 0 ∧ x ≠ u ∧ x ≠ v :=
    ⟨jOf v, jOf_ne_zero v, jOf_ne_of hu huv, jOf_ne v⟩
  -- `τ` sends the edge from `0` to `1` to `p`
  have strong : IsStrongCocart P (A τ 0 1 (Fin.zero_le 1) miss01) := by
    have isEdge : horn.edge (n + 2) 0 0 1 (Fin.zero_le _)
        (by
          rw [Finset.insert_eq_of_mem <| Finset.mem_insert_self _ _]
          exact Finset.card_le_two.trans (by omega)) =
        edg 0 1 (Fin.zero_le 1) miss01 :=
      Subtype.ext (DFunLike.ext _ _ fun r ↦ by
        fin_cases r <;> rfl)
    have edgeA (u v : Fin (n + 3)) (huv : u ≤ v)
        (miss : ∃ x, x ≠ 0 ∧ x ≠ u ∧ x ≠ v) :
        ar τ (edg u v huv miss) 0 1 (Fin.zero_le 1) = Arrow.mk (A τ u v huv miss) :=
      ar_eq_A τ (edg u v huv miss) 0 1 (Fin.zero_le 1) miss
    have same : Arrow.mk (A τ 0 1 (Fin.zero_le 1) miss01) = Arrow.mk p := by
      refine (edgeA 0 1 (Fin.zero_le 1) miss01).symm.trans ?_
      unfold ar
      rw [← isEdge, hτ]
      rfl
    exact @IsStrongCocart.of_arrow _ _ _ _ _ _ _ _ _ _ _ @hp same
  let base (v : Fin (n + 3)) (hv : 1 ≤ v) :
      P.obj (V τ 1) ⟶ P.obj (V τ v) :=
    eqToHom (objG 1) ≫ G.map (homOfLE hv) ≫ eqToHom (objG v).symm
  -- hence there is exactly one candidate for each arrow starting at the vertex `1`
  have uniq (v : Fin (n + 3)) (hv : 1 ≤ v) :
      ∃! r : V τ 1 ⟶ V τ v,
        A τ 0 1 (Fin.zero_le 1) miss01 ≫ r = A τ 0 v (Fin.zero_le v) (miss0 v) ∧
          P.map r = base v hv := by
    refine strong _ _ (arrow_eq ?_)
    refine Eq.trans ?_ (overA 0 v (Fin.zero_le v) (miss0 v)).symm
    refine (arrow_comp _ _ _ _ (overA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    exact congrArg Arrow.mk <| (G.map_comp _ _).symm
  choose R hR using uniq
  -- the arrows of the simplex to be constructed
  let T (u v : Fin (n + 3)) (huv : u ≤ v) : V τ u ⟶ V τ v :=
    if hu : u = 1 then eqToHom (congrArg (V τ) hu) ≫ R v (hu ▸ huv)
    else A τ u v huv (missOf hu huv)
  have T_one (v : Fin (n + 3)) (hv : 1 ≤ v) : T 1 v hv = R v hv := by
    simp only [T, eqToHom_refl, dif_pos rfl, Category.id_comp]
  have T_ne (u v : Fin (n + 3)) (huv : u ≤ v) (hu : u ≠ 1) :
      T u v huv = A τ u v huv (missOf hu huv) := by
    simp only [T, dif_neg hu]
  have T_horn (u v : Fin (n + 3)) (huv : u ≤ v) (x : Fin (n + 3))
      (hx : x ≠ 0) (xu : x ≠ u) (xv : x ≠ v) :
      T u v huv = A τ u v huv ⟨x, hx, xu, xv⟩ := by
    rcases eq_or_ne u 1 with rfl | hu
    · rw [T_one]
      exact ((hR v huv).2 _
        ⟨A_comp τ 0 1 v (Fin.zero_le 1) huv x hx hx xu xv,
          arrow_eq ((overA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [T_ne u v huv hu]
  have overT (u v : Fin (n + 3)) (huv : u ≤ v) :
      Arrow.mk (P.map (T u v huv)) = Arrow.mk (G.map (homOfLE huv)) := by
    rcases eq_or_ne u 1 with rfl | hu
    · rw [T_one]
      exact (congrArg Arrow.mk (hR v huv).1.2).trans (arrow_conj _ _ _)
    · rw [T_ne u v huv hu]
      exact overA _ _ _ _
  have fromZero (v w : Fin (n + 3)) (hvw : v ≤ w) :
      A τ 0 v (Fin.zero_le v) (miss0 v) ≫ T v w hvw =
        A τ 0 w (Fin.zero_le w) (miss0 w) := by
    rcases eq_or_ne v 1 with rfl | hv
    · rw [T_one]
      exact (hR w hvw).1.1
    · rw [T_ne v w hvw hv]
      exact A_comp τ 0 v w _ hvw (jOf w)
        (jOf_ne_zero w) (jOf_ne_zero w) (jOf_ne_of hv hvw) (jOf_ne w)
  -- identities and composites
  have T_id (u : Fin (n + 3)) : T u u le_rfl = 𝟙 (V τ u) := by
    rcases eq_or_ne u 1 with rfl | hu
    · rw [T_one]
      refine Eq.symm ((hR 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩)
      simp only [base]
      erw [G.map_id]
      simp
    · rw [T_ne u u le_rfl hu]
      exact A_self τ u _
  have T_comp (u v w : Fin (n + 3)) (huv : u ≤ v) (hvw : v ≤ w) :
      T u w (huv.trans hvw) = T u v huv ≫ T v w hvw := by
    rcases eq_or_ne u 1 with rfl | hu
    · rw [T_one, T_one]
      refine Eq.symm ((hR w (huv.trans hvw)).2 _ ⟨?_, ?_⟩)
      · rw [← Category.assoc, (hR v huv).1.1]
        exact fromZero v w hvw
      · refine arrow_eq ?_
        rw [Functor.map_comp]
        refine (arrow_comp _ _ (G.map (homOfLE huv)) _ ?_ (overT v w hvw)).trans ?_
        · rw [← T_one v huv]
          exact overT 1 v huv
        · refine (congrArg Arrow.mk (G.map_comp _ _).symm).trans ?_
          exact (arrow_conj _ _ _).symm
    · rcases eq_or_ne v 1 with rfl | hv
      · have u0 := eq_zero_of_le_one hu huv
        subst u0
        rw [T_ne 0 w _ hu, T_ne 0 1 _ hu, T_one]
        exact (hR w hvw).1.1.symm
      · rw [T_ne u v huv hu, T_ne v w hvw hv, T_ne u w _ hu]
        exact (A_comp τ u v w huv hvw (jOf w) (jOf_ne_zero w)
          (jOf_ne_of hu (huv.trans hvw)) (jOf_ne_of hv hvw) (jOf_ne w)).symm
  let F : ComposableArrows D (n + 2) :=
    { obj := V τ
      map := fun {u v} r ↦ T u v (leOfHom r)
      map_id := fun u ↦ T_id u
      map_comp := fun {u v w} r r' ↦ T_comp u v w (leOfHom r) (leOfHom r') }
  refine CommSq.HasLift.mk'
    ⟨(SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm F, ?_, ?_⟩
  · -- on the horn, the new simplex agrees with `τ`
    ext k s
    rcases k with ⟨⟨m⟩⟩
    rcases (mem_horn_iff_notMem_range _ _).1 s.2 with ⟨x, hx, out⟩
    change (_ : ComposableArrows D m) = _
    refine CategoryTheory.Functor.ext (fun i ↦ (obj_eq τ s i).symm) (fun i i' r ↦ ?_)
    have avoid : ∀ i, x ≠ s.1 i := fun i e ↦ out ⟨i, e.symm⟩
    have same := (congrArg Arrow.mk (T_horn (s.1 i) (s.1 i')
      (stdSimplex.monotone_apply s.1 (leOfHom r)) x hx (avoid i) (avoid i'))).trans
        (ar_eq_A τ s i i' (leOfHom r) ⟨x, hx, avoid i, avoid i'⟩).symm
    obtain ⟨_, _, conj⟩ := (Arrow.mk_eq_mk_iff _ _).1 same
    exact conj
  · -- its image under `P` is `G`
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun u ↦ objG u) (fun u v r ↦ ?_)
    obtain ⟨_, _, conj⟩ := (Arrow.mk_eq_mk_iff _ _).1 (overT u v (leOfHom r))
    exact conj

end Lift

section Transfer

/-- The comparison map from a simplicial set to its `ULift`. -/
def up (K : SSet.{0}) :
    K ⟶ uliftFunctor.{0}.obj K where
  app _ := TypeCat.ofHom ULift.up

/-- The comparison map from the `ULift` of a simplicial set to the simplicial set itself. -/
def down (K : SSet.{0}) :
    uliftFunctor.{0}.obj K ⟶ K where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (K : SSet.{0}) :
    up K ≫ down K = 𝟙 K :=
  rfl

theorem down_up (K : SSet.{0}) :
    down K ≫ up K = 𝟙 _ :=
  rfl

theorem isCocartesianEdge_comp_up {K L : SSet.{0}}
    (q : K ⟶ L) (ε : K _⦋1⦌)
    (hε : IsCocartesianEdge q ε) :
    IsCocartesianEdge (q ≫ up L) ε := by
  intro n ρ ω hρ sq
  have lowered : ρ ≫ q = Λ[n + 2, 0].ι ≫ ω ≫ down L := by
    rw [← Category.assoc, ← sq.w]
    simp only [Category.assoc, up_down, Category.comp_id]
  obtain ⟨⟨lift⟩⟩ := hε n ρ (ω ≫ down L) hρ ⟨lowered⟩
  refine CommSq.HasLift.mk' ⟨lift.l, lift.fac_left, ?_⟩
  rw [← Category.assoc, lift.fac_right, Category.assoc, down_up, Category.comp_id]

end Transfer

section NerveExt
variable {D : Type} [Category.{0} D]

/-- Two maps into the nerve of a category are equal as soon as they agree on edges. -/
theorem nerve_hom_ext {K : SSet.{0}} {p q : K ⟶ nerve D}
    (edges : ∀ ε : K _⦋1⦌, p.app _ ε = q.app _ ε) :
    p = q := by
  -- agreement on vertices follows, by taking a face of the degenerate edge
  have vertices (v : K _⦋0⦌) : p.app _ v = q.app _ v := by
    have face := congrArg ((nerve D).δ 0) (edges (K.σ 0 v))
    simp only [SimplicialObject.δ] at face
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at face
    rwa [← SimplicialObject.δ, show (0 : Fin 2) = Fin.castSucc 0 from rfl,
      SSet.δ_comp_σ_self_apply] at face
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d => ?_
  apply (Nerve.strictSegal D |>.spineInjective)
  cases d with
  | zero =>
    exact Path.ext₀ (congrArg
      (fun y ↦ ((Nerve.strictSegal D).spineEquiv 0 y).vertex 0) (vertices x))
  | succ d =>
    refine Path.ext' fun i ↦ ?_
    change (nerve D).map _ (p.app _ x) = (nerve D).map _ (q.app _ x)
    rewrite [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact edges _

/-- Two maps `Δ[d] ⟶ N(D)` are equal as soon as they agree on a subcomplex through which the
spine factors. -/
theorem nerve_simplex_ext {d : ℕ}
    {p q : Δ[d] ⟶ nerve D}
    (T : (Δ[d] : SSet.{0}).Subcomplex)
    (hspine : ∀ r : Fin d,
      stdSimplex.objMk (SimplexCategory.mkOfSucc r).toOrderHom ∈ T.obj _)
    (origin : stdSimplex.obj₀Equiv.symm 0 ∈ T.obj (op ⦋0⦌))
    (agree : T.ι ≫ p = T.ι ≫ q) :
    p = q := by
  have onT {k : ℕ} (t : (Δ[d] : SSet.{0}) _⦋k⦌) (ht : t ∈ T.obj (op ⦋k⦌)) :
      p.app _ t = q.app _ t :=
    congrArg (fun χ ↦ χ.app _ ⟨t, ht⟩) agree
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D |>.spineInjective)
  cases d with
  | zero =>
    refine Path.ext₀ ?_
    change (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (p.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (q.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (onT _ ?_)
    convert origin using 1
    refine stdSimplex.obj₀Equiv.injective (Fin.ext ?_)
    simp
  | succ d =>
    refine Path.ext' fun i ↦ ?_
    change (nerve D).map (SimplexCategory.mkOfSucc i).op
        (p.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op
        (q.app _ (SSet.yonedaEquiv (𝟙 _)))
    rewrite [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact onT _ (hspine i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ}
    (i v : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm v ∈
      (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  -- there are at least three vertices, so `i` and `v` do not exhaust them
  have spare : ∃ x : Fin (n + 3), x ≠ i ∧ x ≠ v := by
    by_contra full
    push Not at full
    have at0 := full ⟨0, by omega⟩
    have at1 := full ⟨1, by omega⟩
    have at2 := full ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at at0 at1 at2
    omega
  obtain ⟨x, xi, xv⟩ := spare
  refine ⟨x, xi, ?_⟩
  rintro ⟨r, hr⟩
  refine xv ?_
  rw [← hr]
  rfl

theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)}
    (pos : 0 < i) (below : i < Fin.last (n + 2))
    (r : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc r).toOrderHom ∈
      (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have ends : ∀ x,
      x ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc r).toOrderHom) →
        x = r.castSucc ∨ x = r.succ := by
    rintro x ⟨s, rfl⟩
    fin_cases s
    exacts [Or.inl rfl, Or.inr rfl]
  by_contra full
  push Not at full
  have near : ∀ x : Fin (n + 3), x ≠ i → (x : ℕ) = r ∨ (x : ℕ) = r + 1 := by
    intro x xi
    rcases ends x (full x xi) with e | e <;> simp [e]
  have ipos : (0 : ℕ) < i := pos
  have ibelow : (i : ℕ) < n + 2 := below
  -- the extreme vertices differ from `i`, so both would be ends of the edge
  have atZero : (0 : ℕ) = r ∨ (0 : ℕ) = r + 1 := by
    refine near ⟨0, by omega⟩ fun e ↦ ?_
    have e' : (0 : ℕ) = i := congrArg Fin.val e
    omega
  have atLast : n + 2 = (r : ℕ) ∨ n + 2 = (r : ℕ) + 1 := by
    refine near ⟨n + 2, by omega⟩ fun e ↦ ?_
    have e' : n + 2 = (i : ℕ) := congrArg Fin.val e
    omega
  omega

/-- The map of nerves induced by a functor is an inner fibration, once its target has been
replaced by its `ULift` in `SSet.{0}`. -/
theorem innerFibrations_nerveMap {D E : Type}
    [Category.{0} D] [Category.{0} E]
    (F : D ⥤ E) :
    innerFibrations
      (nerveMap F ≫ up (nerve E)) := by
  rintro _ _ _ ⟨i, pos, below⟩
  refine ⟨fun {ξ ω} square ↦ ?_⟩
  obtain ⟨filler, hfill⟩ := Quasicategory.hornFilling pos below ξ
  have lies : filler ≫ nerveMap F = ω ≫ down _ := by
    refine nerve_simplex_ext _
      (spine_mem_horn pos below) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hfill, ← Category.assoc, ← square.w, Category.assoc,
      Category.assoc, up_down, Category.comp_id]
  refine CommSq.HasLift.mk' ⟨filler, hfill.symm, ?_⟩
  rw [← Category.assoc, lies, Category.assoc, down_up, Category.comp_id]

end Inner

section Sub
variable {D : Type} [Category.{0} D] {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex}
  (φ : (S : SSet.{0}) ⟶ nerve D)

/-- A map `α : ⦋m⦌ ⟶ ⦋d⦌` whose simplex belongs to `S`, as an `m`-simplex of `S`. -/
def ss {m : ℕ} (α : ⦋m⦌ ⟶ ⦋d⦌)
    (mem : stdSimplex.objMk α.toOrderHom ∈ S.obj (op ⦋m⦌)) :
    (S : SSet.{0}) _⦋m⦌ :=
  ⟨_, mem⟩

/-- For a simplex `s` of the subcomplex, the arrow of `D` that `φ s` assigns to `i ≤ i'`. -/
def sAr {m : ℕ} (s : (S : SSet.{0}) _⦋m⦌)
    (i i' : Fin (m + 1)) (hi : i ≤ i') :
    Arrow D :=
  Arrow.mk <| (φ.app _ s).map (homOfLE hi)

theorem sAr_eq_of {m m' : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌) (s' : (S : SSet.{0}) _⦋m'⦌)
    (i i' : Fin (m + 1)) (hi : i ≤ i')
    (j j' : Fin (m' + 1)) (hj : j ≤ j')
    (src : s.1 i = s'.1 j) (tgt : s.1 i' = s'.1 j') :
    sAr φ s i i' hi = sAr φ s' j j' hj := by
  -- an arrow only depends on the edge of `S` below it
  have onEdge {k : ℕ} (t : (S : SSet.{0}) _⦋k⦌)
      (u v : Fin (k + 1)) (huv : u ≤ v) :
      sAr φ ((S : SSet.{0}).map (SimplexCategory.mkOfLe u v huv).op t) 0 1 (Fin.zero_le _) =
        sAr φ t u v huv := by
    unfold sAr
    rw [NatTrans.naturality_apply]
    rfl
  have common : (S : SSet.{0}).map (SimplexCategory.mkOfLe i i' hi).op s =
      (S : SSet.{0}).map (SimplexCategory.mkOfLe j j' hj).op s' :=
    Subtype.ext (DFunLike.ext _ _ fun r ↦ by
      fin_cases r
      · exact src
      · exact tgt)
  rw [← onEdge s, ← onEdge s', common]

variable (hV : ∀ a : Fin (d + 1),
  stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).toOrderHom ∈ S.obj (op ⦋0⦌))

/-- The value of `φ` at the vertex `v`, an object of `D`. -/
def sV (v : Fin (d + 1)) : D :=
  (φ.app _ (ss _ (hV v))).obj 0

theorem sObj_eq {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    (φ.app _ s).obj i = sV φ hV (s.1 i) := by
  have same := sAr_eq_of φ s (ss _ (hV (s.1 i))) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left same

/-- The map that `φ` assigns to the edge from `v` to `w`, conjugated so that it runs from `sV v`
to `sV w`. -/
def sA (v w : Fin (d + 1)) (hvw : v ≤ w)
    (edge : stdSimplex.objMk (SimplexCategory.mkOfLe v w hvw).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sV φ hV v ⟶ sV φ hV w :=
  eqToHom (sObj_eq φ hV (ss _ edge) 0).symm ≫
    (φ.app _ (ss _ edge)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (sObj_eq φ hV (ss _ edge) 1)

theorem sAr_eq_A {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌) (i i' : Fin (m + 1)) (hi : i ≤ i')
    (edge : stdSimplex.objMk
      (SimplexCategory.mkOfLe (s.1 i) (s.1 i')
        (stdSimplex.monotone_apply s.1 hi)).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sAr φ s i i' hi = Arrow.mk (sA φ hV (s.1 i) (s.1 i') _ edge) := by
  have onEdge := sAr_eq_of φ s (ss _ edge) i i' hi 0 1 (Fin.zero_le 1) rfl rfl
  refine onEdge.trans ?_
  exact (arrow_conj _ _ _).symm

theorem sA_self (v : Fin (d + 1))
    (edge : stdSimplex.objMk (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sA φ hV v v le_rfl edge = 𝟙 _ := by
  have viaVertex := sAr_eq_A φ hV (ss _ (hV v)) 0 0 le_rfl edge
  refine arrow_eq (viaVertex.symm.trans ?_)
  exact congrArg Arrow.mk ((φ.app _ (ss _ (hV v))).map_id 0)

theorem sA_comp (u v w : Fin (d + 1))
    (huv : u ≤ v) (hvw : v ≤ w)
    (triangle : stdSimplex.objMk
      (SimplexCategory.mkOfLeComp u v w huv hvw).toOrderHom ∈
      S.obj (op ⦋2⦌)) (e₁ e₂ e₃) :
    sA φ hV u v huv e₁ ≫ sA φ hV v w hvw e₂ =
      sA φ hV u w (huv.trans hvw) e₃ := by
  let τ := ss _ triangle
  have functorial := congrArg Arrow.mk ((φ.app _ τ).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  have side₁ := sAr_eq_A φ hV τ 0 1 (by decide) e₁
  have side₂ := sAr_eq_A φ hV τ 1 2 (by decide) e₂
  have side₃ := sAr_eq_A φ hV τ 0 2 (by decide) e₃
  refine arrow_eq ((arrow_comp _ _ _ _ side₁.symm side₂.symm).trans ?_)
  exact functorial.symm.trans side₃

theorem sA_congr {v v' w w' : Fin (d + 1)}
    (hv : v = v') (hw : w = w') (hvw edge hvw' edge') :
    Arrow.mk (sA φ hV v w hvw edge) =
      Arrow.mk (sA φ hV v' w' hvw' edge') := by
  subst hv
  subst hw
  rfl

theorem mem_face {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌) (i i' : Fin (m + 1)) (hi : i ≤ i') :
    stdSimplex.objMk
      (SimplexCategory.mkOfLe (s.1 i) (s.1 i')
        (stdSimplex.monotone_apply s.1 hi)).toOrderHom ∈
      S.obj (op ⦋1⦌) := by
  have restricted := ((S : SSet.{0}).map (SimplexCategory.mkOfLe i i' hi).op s).2
  convert restricted using 1
  refine DFunLike.ext _ _ fun r ↦ ?_
  fin_cases r <;> rfl

end Sub

section Realize
variable {D E : Type} [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ}
    {A B : ComposableArrows D m}
    (arrows : ∀ i j (hij : i ≤ j),
      Arrow.mk (A.map (homOfLE hij)) = Arrow.mk (B.map (homOfLE hij))) :
    A = B := by
  refine CategoryTheory.Functor.ext
    (fun i ↦ congrArg Arrow.left (arrows i i le_rfl)) (fun i j r ↦ ?_)
  obtain ⟨_, _, conj⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrows i j (leOfHom r))
  exact conj

theorem arrow_idx {m : ℕ} (A : ComposableArrows D m)
    {i i' j j' : Fin (m + 1)} (hi : i = i') (hj : j = j')
    (le : i ≤ j) (le' : i' ≤ j') :
    Arrow.mk (A.map (homOfLE le)) =
      Arrow.mk (A.map (homOfLE le')) := by
  subst hi
  subst hj
  rfl

theorem arrow_comp_eqToHom {U V V' : D}
    (r : U ⟶ V) (e : V = V') :
    Arrow.mk (r ≫ eqToHom e) = Arrow.mk r := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]

theorem realize {d : ℕ}
    {S : (Δ[d] : SSet.{0}).Subcomplex}
    (ψ : (S : SSet.{0}) ⟶ nerve D) (verts)
    (A : ComposableArrows D d)
    (arrows : ∀ i j hij edge,
      Arrow.mk (A.map (homOfLE hij)) = Arrow.mk (sA ψ verts i j hij edge)) :
    S.ι ≫ SSet.yonedaEquiv.symm A = ψ := by
  ext ⟨r⟩ s
  obtain ⟨m⟩ := r
  change (_ : ComposableArrows D m) = _
  refine composable_ext fun i j hij ↦ ?_
  have onFace := arrows _ _ _ (mem_face s i j hij)
  exact onFace.trans (sAr_eq_A ψ verts s i j hij _).symm

theorem realize_base (Q : D ⥤ E) {m : ℕ}
    (A : ComposableArrows D m) (B : ComposableArrows E m)
    (arrows : ∀ i j (hij : i ≤ j),
      Arrow.mk (Q.map (A.map (homOfLE hij))) = Arrow.mk (B.map (homOfLE hij))) :
    SSet.yonedaEquiv.symm A ≫ nerveMap Q =
      SSet.yonedaEquiv.symm B := by
  apply SSet.yonedaEquiv.injective
  simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (_ : ComposableArrows E m) = _
  exact composable_ext arrows

theorem realize_delta {k : ℕ}
    (A : ComposableArrows D (k + 2)) (B : ComposableArrows D (k + 1))
    (arrows : ∀ (i j : Fin (k + 2)) (hij : i ≤ j),
      Arrow.mk (A.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 hij))) =
        Arrow.mk (B.map (homOfLE hij))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫
        (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 2⦌)).symm A =
      (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 1⦌)).symm B := by
  apply SSet.yonedaEquiv.injective
  simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (_ : ComposableArrows D (k + 1)) = _
  refine composable_ext fun i j hij ↦ ?_
  refine Eq.trans ?_ (arrows i j hij)
  exact arrow_idx A (Fin.succAbove_last_apply i) (Fin.succAbove_last_apply j) _ _

end Realize

section RelLim
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- The family `p i : x ⟶ X i` makes `x` a product of the `X i` relative to `P`: whenever the
image under `P` of a family `y ⟶ X i` factors through some `b : P y ⟶ P x`, the family itself
factors through exactly one lift of `b`. -/
def IsRelProd {n : ℕ} {x : D} {X : Fin n → D}
    (p : ∀ i, x ⟶ X i) : Prop :=
  ∀ (y : D) (b : P.obj y ⟶ P.obj x) (q : ∀ i, y ⟶ X i),
    (∀ i, P.map (q i) = b ≫ P.map (p i)) →
      ∃! r : y ⟶ x, P.map r = b ∧ ∀ i, r ≫ p i = q i

theorem mem_bd {k e : ℕ}
    (α : ⦋e⦌ ⟶ ⦋k + 1⦌) (v : Fin (k + 2))
    (avoid : ∀ r, α.toOrderHom r ≠ v) :
    stdSimplex.objMk α.toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋e⦌) := by
  refine (mem_boundary_iff_notMem_range _).2 ⟨v, ?_⟩
  rintro ⟨r, hr⟩
  exact avoid r hr

theorem mem_hn {k e : ℕ}
    (α : ⦋e⦌ ⟶ ⦋k + 2⦌) (v : Fin (k + 3))
    (notLast : v ≠ Fin.last _) (avoid : ∀ r, α.toOrderHom r ≠ v) :
    stdSimplex.objMk α.toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋e⦌) := by
  refine (mem_horn_iff_notMem_range _ _).2 ⟨v, notLast, ?_⟩
  rintro ⟨r, hr⟩
  exact avoid r hr

theorem hVB (k : ℕ) (v : Fin (k + 2)) :
    stdSimplex.objMk
      (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ v).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) := by
  by_cases hv : v = 0
  · -- the vertex `0` avoids the last one
    refine mem_bd (k := k) _ (Fin.last _) fun r hr ↦ ?_
    change v = _ at hr
    subst hv
    exact absurd hr (by simp [Fin.ext_iff])
  · -- every other vertex avoids `0`
    refine mem_bd (k := k) _ 0 fun r hr ↦ ?_
    change v = _ at hr
    exact hv hr

theorem hVH (k : ℕ) (v : Fin (k + 3)) :
    stdSimplex.objMk
      (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ v).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) := by
  by_cases hv : v = 0
  · -- the vertex `0` lies on the face opposite to `1`
    refine mem_hn (k := k) _ 1 (by simp [Fin.ext_iff]) fun r hr ↦ ?_
    change v = _ at hr
    subst hv
    exact absurd hr (by simp [Fin.ext_iff])
  · -- every other vertex lies on the face opposite to `0`
    refine mem_hn (k := k) _ 0 (by simp [Fin.ext_iff]) fun r hr ↦ ?_
    change v = _ at hr
    exact hv hr

theorem hmBself {k : ℕ} (v : Fin (k + 2)) :
    stdSimplex.objMk
      (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) := by
  by_cases hv : v = 0
  · refine mem_bd (k := k) _ (Fin.last _) fun r hr ↦ ?_
    fin_cases r <;>
      (change v = _ at hr; subst hv; exact absurd hr (by simp [Fin.ext_iff]))
  · refine mem_bd (k := k) _ 0 fun r hr ↦ ?_
    fin_cases r <;> (change v = _ at hr; exact hv hr)

theorem hmHself {k : ℕ} (v : Fin (k + 3)) :
    stdSimplex.objMk
      (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := by
  by_cases hv : v = 0
  · refine mem_hn (k := k) _ 1 (by simp [Fin.ext_iff]) fun r hr ↦ ?_
    fin_cases r <;>
      (change v = _ at hr; subst hv; exact absurd hr (by simp [Fin.ext_iff]))
  · refine mem_hn (k := k) _ 0 (by simp [Fin.ext_iff]) fun r hr ↦ ?_
    fin_cases r <;> (change v = _ at hr; exact hv hr)

/-- The combinatorial heart of `isDiscreteRelativeLimit_nerve`. Given arrows in `D` on a boundary
and on finitely many last horns, lying over prescribed composable chains in `E`, one can complete
them compatibly to chains in `D`: the universal property of a relative product cone provides the
arrows that are missing. -/
theorem relLim_core
    {N d : ℕ} {z : D} {Z : Fin N → D} {p : ∀ i, z ⟶ Z i}
    (isProd : IsRelProd P p)
    (θ : (∂Δ[d + 1] : SSet.{0}) ⟶ nerve D)
    (κ : Fin N → ((Λ[d + 2, Fin.last (d + 2)] : SSet.{0}) ⟶ nerve D))
    (B : ComposableArrows E (d + 1))
    (H : Fin N → ComposableArrows E (d + 2))
    (tip : sV θ (hVB d) (Fin.last _) = z)
    (spoke : ∀ i le edge,
      Arrow.mk (sA (κ i) (hVH d)
        (Fin.last (d + 1)).castSucc (Fin.last (d + 2)) le edge) = Arrow.mk (p i))
    (glue : ∀ i (a b : Fin (d + 2)) ab edge ab' edge',
      Arrow.mk (sA (κ i) (hVH d) a.castSucc b.castSucc ab' edge') =
        Arrow.mk (sA θ (hVB d) a b ab edge))
    (overB : ∀ a b ab edge,
      Arrow.mk (P.map (sA θ (hVB d) a b ab edge)) = Arrow.mk (B.map (homOfLE ab)))
    (overH : ∀ i a b ab edge,
      Arrow.mk (P.map (sA (κ i) (hVH d) a b ab edge)) =
        Arrow.mk ((H i).map (homOfLE ab)))
    (overFace : ∀ i (a b : Fin (d + 2)) (ab : a ≤ b) (ab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((H i).map (homOfLE ab')) = Arrow.mk (B.map (homOfLE ab))) :
    ∃ A : ComposableArrows D (d + 1),
      (∀ (a b : Fin (d + 2)) (ab : a ≤ b) edge,
        Arrow.mk (A.map (homOfLE ab)) = Arrow.mk (sA θ (hVB d) a b ab edge)) ∧
      (∀ (a b : Fin (d + 2)) (ab : a ≤ b),
        Arrow.mk (P.map (A.map (homOfLE ab))) = Arrow.mk (B.map (homOfLE ab))) ∧
      ∀ i, ∃ C : ComposableArrows D (d + 2),
        (∀ (a b : Fin (d + 3)) (ab : a ≤ b) edge,
          Arrow.mk (C.map (homOfLE ab)) = Arrow.mk (sA (κ i) (hVH d) a b ab edge)) ∧
        (∀ (a b : Fin (d + 3)) (ab : a ≤ b),
          Arrow.mk (P.map (C.map (homOfLE ab))) = Arrow.mk ((H i).map (homOfLE ab))) ∧
        ∀ (a b : Fin (d + 2)) (ab : a ≤ b),
          Arrow.mk (C.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 ab))) =
            Arrow.mk (A.map (homOfLE ab)) := by
  set pen := Fin.last (d + 1)
  set V := sV θ (hVB d)
  -- how the last two vertices of the big simplex sit in the order
  have penNe : pen.castSucc ≠ Fin.last (d + 2) := Fin.castSucc_ne_last _
  have zeroNePen : (0 : Fin (d + 3)) ≠ pen.castSucc := by
    intro eq
    simp [Fin.ext_iff, pen] at eq
  have zeroNeLast : (0 : Fin (d + 3)) ≠ Fin.last _ := by
    intro eq
    simp [Fin.ext_iff] at eq
  have castNe : ∀ {a b : Fin (d + 2)}, a ≠ b → a.castSucc ≠ b.castSucc :=
    fun ne eq ↦ ne (Fin.castSucc_injective _ eq)
  have castUp : ∀ a : Fin (d + 2), a.castSucc ≤ pen.castSucc :=
    fun a ↦ Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a)
  have belowPen : ∀ a : Fin (d + 2), a ≠ pen → a < pen :=
    fun a ne ↦ lt_of_le_of_ne (Fin.le_last a) ne
  have belowCast : ∀ a : Fin (d + 3),
      a ≠ Fin.last _ → a ≠ pen.castSucc → a < pen.castSucc := by
    intro a neLast nePen
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 neLast
    exact lt_of_le_of_ne (castUp s) nePen
  have notLast : ∀ a : Fin (d + 3), a ≤ pen.castSucc → a ≠ Fin.last _ := by
    intro a below eq
    subst eq
    exact penNe (le_antisymm (Fin.le_last _) below)
  -- a simplex missing the vertex `u` belongs to the boundary, and to the horn if `u` is not last
  have edgeB : ∀ (a b : Fin (d + 2)) (ab : a ≤ b) (u : Fin (d + 2)), u ≠ a → u ≠ b →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b ab).toOrderHom ∈
        (boundary.{0} (d + 1)).obj (op ⦋1⦌) := by
    intro a b ab u ua ub
    refine mem_bd _ u fun r ↦ ?_
    fin_cases r
    exacts [ua.symm, ub.symm]
  have edgeH : ∀ (a b : Fin (d + 3)) (ab : a ≤ b) (u : Fin (d + 3)),
      u ≠ Fin.last _ → u ≠ a → u ≠ b →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b ab).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro a b ab u ul ua ub
    refine mem_hn _ u ul fun r ↦ ?_
    fin_cases r
    exacts [ua.symm, ub.symm]
  have triB : ∀ (a b c : Fin (d + 2)) (ab : a ≤ b) (bc : b ≤ c), c ≠ pen →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c ab bc).toOrderHom ∈
        (boundary.{0} (d + 1)).obj (op ⦋2⦌) := by
    intro a b c ab bc cPen
    have bLt : b < pen := lt_of_le_of_lt bc (belowPen c cPen)
    refine mem_bd _ pen fun r ↦ ?_
    fin_cases r
    exacts [(lt_of_le_of_lt ab bLt).ne, bLt.ne, cPen]
  have triH : ∀ (a b c : Fin (d + 3)) (ab : a ≤ b) (bc : b ≤ c) (u : Fin (d + 3)),
      u ≠ Fin.last _ → u ≠ a → u ≠ b → u ≠ c →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c ab bc).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋2⦌) := by
    intro a b c ab bc u ul ua ub uc
    refine mem_hn _ u ul fun r ↦ ?_
    fin_cases r
    exacts [ua.symm, ub.symm, uc.symm]
  -- the particular edges on which the given data will be evaluated
  have lowB : ∀ (a b : Fin (d + 2)) (ab : a ≤ b), b ≠ pen →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b ab).toOrderHom ∈
        (boundary.{0} (d + 1)).obj (op ⦋1⦌) := by
    intro a b ab bPen
    exact edgeB a b ab pen (lt_of_le_of_lt ab (belowPen b bPen)).ne' bPen.symm
  have lastH : ∀ a : Fin (d + 3),
      stdSimplex.objMk
        (SimplexCategory.mkOfLe a (Fin.last _) (Fin.le_last _)).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro a
    by_cases aPen : a = pen.castSucc
    · exact edgeH a _ _ 0 zeroNeLast (fun eq ↦ zeroNePen (eq.trans aPen)) zeroNeLast
    · exact edgeH a _ _ pen.castSucc penNe (Ne.symm aPen) penNe
  have lowH : ∀ (a b : Fin (d + 3)) (ab : a ≤ b), b ≠ pen.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b ab).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro a b ab bPen
    by_cases bLast : b = Fin.last _
    · subst bLast
      exact lastH a
    · have bLt := belowCast b bLast bPen
      exact edgeH a b ab pen.castSucc penNe (lt_of_le_of_lt ab bLt).ne' bLt.ne'
  have castH : ∀ (a b : Fin (d + 2)) (ab : a.castSucc ≤ b.castSucc) (u : Fin (d + 2)),
      u ≠ a → u ≠ b →
      stdSimplex.objMk
        (SimplexCategory.mkOfLe a.castSucc b.castSucc ab).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro a b ab u ua ub
    exact edgeH _ _ ab u.castSucc (Fin.castSucc_ne_last _) (castNe ua) (castNe ub)
  -- in a horn, the arrows to the last vertex are compatible with the edges missing some `u`
  have slide : ∀ i (a b u : Fin (d + 2)) (ab : a.castSucc ≤ b.castSucc)
      (ua : u ≠ a) (ub : u ≠ b),
      sA (κ i) (hVH d) a.castSucc b.castSucc ab (castH a b ab u ua ub) ≫
          sA (κ i) (hVH d) b.castSucc (Fin.last _) (Fin.le_last _) (lastH _) =
        sA (κ i) (hVH d) a.castSucc (Fin.last _) (Fin.le_last _) (lastH _) := by
    intro i a b u ab ua ub
    exact sA_comp (κ i) (hVH d) a.castSucc b.castSucc (Fin.last _) ab (Fin.le_last _)
      (triH _ _ _ ab (Fin.le_last _) u.castSucc (Fin.castSucc_ne_last _)
        (castNe ua) (castNe ub) (Fin.castSucc_ne_last _))
      (castH a b ab u ua ub) (lastH _) (lastH _)
  -- equalities between the objects involved
  have objP : ∀ a, P.obj (V a) = B.obj a := by
    intro a
    have loop := overB a a le_rfl (hmBself a)
    exact congrArg Arrow.left loop
  have objH : ∀ i a, V a = sV (κ i) (hVH d) a.castSucc := by
    intro i a
    have loop := glue i a a le_rfl (hmBself a) le_rfl (hmHself _)
    exact (congrArg Arrow.left loop).symm
  have objLast : ∀ i, sV (κ i) (hVH d) (Fin.last _) = Z i :=
    fun i ↦ congrArg Arrow.right (spoke i (Fin.le_last _) (lastH _))
  have objPen : ∀ i, sV (κ i) (hVH d) pen.castSucc = z :=
    fun i ↦ congrArg Arrow.left (spoke i (Fin.le_last _) (lastH _))
  -- every vertex has a cone over `Z`, and the relative product factors it through `z`
  let leg : ∀ a i, V a ⟶ Z i := fun a i ↦
    eqToHom (objH i a) ≫
      sA (κ i) (hVH d) a.castSucc (Fin.last _) (Fin.le_last _) (lastH _) ≫
        eqToHom (objLast i)
  let base : ∀ a, P.obj (V a) ⟶ P.obj z := fun a ↦
    eqToHom (objP a) ≫
      B.map (homOfLE (Fin.le_last a)) ≫
        eqToHom ((objP pen).symm.trans (congrArg P.obj tip))
  have leg_mk : ∀ a i, Arrow.mk (leg a i) =
      Arrow.mk (sA (κ i) (hVH d) a.castSucc (Fin.last _) (Fin.le_last _) (lastH _)) :=
    fun a i ↦ arrow_conj _ _ _
  have base_mk : ∀ a, Arrow.mk (base a) = Arrow.mk (B.map (homOfLE (Fin.le_last a))) :=
    fun a ↦ arrow_conj _ _ _
  have legBase : ∀ a i, P.map (leg a i) = base a ≫ P.map (p i) := by
    intro a i
    have spread := (arrow_map P (leg_mk a i)).trans
      (overH i a.castSucc (Fin.last _) (Fin.le_last _) (lastH _))
    have through := congrArg Arrow.mk ((H i).map_comp
      (homOfLE (castUp a)) (homOfLE (Fin.le_last pen.castSucc)))
    have front : Arrow.mk ((H i).map (homOfLE (castUp a))) = Arrow.mk (base a) :=
      (overFace i a pen (Fin.le_last a) (castUp a)).trans (base_mk a).symm
    have back : Arrow.mk ((H i).map (homOfLE (Fin.le_last pen.castSucc))) =
        Arrow.mk (P.map (p i)) :=
      (overH i pen.castSucc (Fin.last _) (Fin.le_last _) (lastH _)).symm.trans
        (arrow_map P (spoke i (Fin.le_last _) (lastH _)))
    exact arrow_eq (spread.trans (through.trans (arrow_comp _ _ _ _ front back)))
  choose fill fillSpec using fun a ↦ isProd (V a) (base a) (leg a) (legBase a)
  -- by uniqueness, `fill` agrees with any arrow to the last vertex already given by `θ`
  have fill_old : ∀ a edge,
      fill a = sA θ (hVB d) a pen (Fin.le_last a) edge ≫ eqToHom tip := by
    intro a edge
    obtain ⟨u, missed⟩ := (mem_boundary_iff_notMem_range _).1 edge
    obtain ⟨ua, uPen⟩ : u ≠ a ∧ u ≠ pen :=
      ⟨fun eq ↦ missed ⟨0, eq.symm⟩, fun eq ↦ missed ⟨1, eq.symm⟩⟩
    have strip := arrow_comp_eqToHom (sA θ (hVB d) a pen (Fin.le_last a) edge) tip
    refine ((fillSpec a).2 _ ⟨?_, fun i ↦ ?_⟩).symm
    · have image := (arrow_map P strip).trans (overB a pen (Fin.le_last a) edge)
      exact arrow_eq (image.trans (base_mk a).symm)
    · have lower := glue i a pen (Fin.le_last a) edge (castUp a)
        (castH a pen (castUp a) u ua uPen)
      have both := arrow_comp _ _ _ _ (strip.trans lower.symm)
        (spoke i (Fin.le_last _) (lastH _)).symm
      refine arrow_eq (both.trans ?_)
      exact (congrArg Arrow.mk (slide i a pen u (castUp a) ua uPen)).trans (leg_mk a i).symm
  -- uniqueness also makes `fill` compatible with the edges of `θ` below the last vertex
  have fill_slide : ∀ (a b : Fin (d + 2)) (ab : a ≤ b) (bPen : b ≠ pen),
      sA θ (hVB d) a b ab (lowB a b ab bPen) ≫ fill b = fill a := by
    intro a b ab bPen
    have aPen : a ≠ pen := (lt_of_le_of_lt ab (belowPen b bPen)).ne
    have lifted : a.castSucc ≤ b.castSucc := Fin.castSucc_le_castSucc_iff.2 ab
    refine (fillSpec a).2 _ ⟨?_, fun i ↦ ?_⟩
    · rw [P.map_comp, (fillSpec b).1.1]
      have joined := congrArg Arrow.mk
        (B.map_comp (homOfLE ab) (homOfLE (Fin.le_last b)))
      have both := arrow_comp _ _ _ _ (overB a b ab (lowB a b ab bPen)) (base_mk b)
      exact arrow_eq (both.trans (joined.symm.trans (base_mk a).symm))
    · rw [Category.assoc, (fillSpec b).1.2 i]
      have lower := glue i a b ab (lowB a b ab bPen) lifted
        (castH a b lifted pen aPen.symm bPen.symm)
      have both := arrow_comp _ _ _ _ lower.symm (leg_mk b i)
      refine arrow_eq (both.trans ?_)
      exact (congrArg Arrow.mk (slide i a b pen lifted aPen.symm bPen.symm)).trans
        (leg_mk a i).symm
  -- the arrows of the chain that completes `θ`
  let step : ∀ a b : Fin (d + 2), a ≤ b → (V a ⟶ V b) := fun a b ab ↦
    if isPen : b = pen then
      fill a ≫ eqToHom (tip.symm.trans (congrArg V isPen.symm))
    else
      sA θ (hVB d) a b ab (lowB a b ab isPen)
  have step_pen : ∀ a ab, Arrow.mk (step a pen ab) = Arrow.mk (fill a) := by
    intro a ab
    simp only [step]
    rw [dif_pos trivial]
    exact arrow_comp_eqToHom _ _
  have step_low : ∀ a b ab (bPen : b ≠ pen),
      step a b ab = sA θ (hVB d) a b ab (lowB a b ab bPen) := by
    intro a b ab bPen
    simp only [step]
    rw [dif_neg bPen]
  have step_old : ∀ (a b : Fin (d + 2)) (ab : a ≤ b) edge,
      Arrow.mk (step a b ab) = Arrow.mk (sA θ (hVB d) a b ab edge) := by
    intro a b ab edge
    by_cases bPen : b = pen
    · subst bPen
      refine (step_pen _ _).trans ?_
      exact (congrArg Arrow.mk (fill_old a edge)).trans (arrow_comp_eqToHom _ _)
    · rw [step_low a b ab bPen]
  have step_id : ∀ a, step a a le_rfl = 𝟙 _ := by
    intro a
    refine arrow_eq ((step_old a a le_rfl (hmBself a)).trans ?_)
    exact congrArg Arrow.mk (sA_self _ _ _ _)
  have step_comp : ∀ a b c (ab : a ≤ b) (bc : b ≤ c),
      step a c (ab.trans bc) = step a b ab ≫ step b c bc := by
    intro a b c ab bc
    by_cases cPen : c = pen
    · subst cPen
      by_cases bPen : b = pen
      · subst bPen
        rw [step_id, Category.comp_id]
      · have both := arrow_comp _ _ _ _
          (congrArg Arrow.mk (step_low a b ab bPen)).symm (step_pen b bc).symm
        refine arrow_eq ((step_pen a _).trans ?_)
        exact (congrArg Arrow.mk (fill_slide a b ab bPen).symm).trans both
    · have bPen : b ≠ pen := (lt_of_le_of_lt bc (belowPen c cPen)).ne
      rw [step_low a c _ cPen, step_low a b ab bPen, step_low b c bc cPen]
      exact (sA_comp _ _ _ _ _ ab bc (triB a b c ab bc cPen) _ _ _).symm
  have step_base : ∀ (a b : Fin (d + 2)) (ab : a ≤ b),
      Arrow.mk (P.map (step a b ab)) = Arrow.mk (B.map (homOfLE ab)) := by
    intro a b ab
    by_cases bPen : b = pen
    · subst bPen
      refine (arrow_map P (step_pen _ _)).trans ?_
      exact (congrArg Arrow.mk (fillSpec a).1.1).trans (base_mk a)
    · rw [step_low a b ab bPen]
      exact overB _ _ _ _
  let A : ComposableArrows D (d + 1) :=
    { obj := V
      map := fun g ↦ step _ _ (leOfHom g)
      map_id := step_id
      map_comp := fun g g' ↦ step_comp _ _ _ (leOfHom g) (leOfHom g') }
  refine ⟨A, step_old, step_base, fun i ↦ ?_⟩
  -- the arrows of the chain that completes `κ i`; its face opposite to the last vertex is `A`
  let W := sV (κ i) (hVH d)
  let jump : ∀ a b : Fin (d + 3), a ≤ b → (W a ⟶ W b) := fun a b ab ↦
    if isPen : b = pen.castSucc then
      eqToHom ((congrArg W
          (Fin.castSucc_castPred a (notLast a (isPen ▸ ab)))).symm.trans (objH i _).symm) ≫
        fill (a.castPred (notLast a (isPen ▸ ab))) ≫
          eqToHom ((objPen i).symm.trans (congrArg W isPen.symm))
    else
      sA (κ i) (hVH d) a b ab (lowH a b ab isPen)
  have jump_pen : ∀ a ab, Arrow.mk (jump a pen.castSucc ab) =
      Arrow.mk (fill (a.castPred (notLast a ab))) := by
    intro a ab
    simp only [jump]
    rw [dif_pos trivial]
    exact arrow_conj _ _ _
  have jump_low : ∀ a b ab (bPen : b ≠ pen.castSucc),
      jump a b ab = sA (κ i) (hVH d) a b ab (lowH a b ab bPen) := by
    intro a b ab bPen
    simp only [jump]
    rw [dif_neg bPen]
  have jump_cast : ∀ (a b : Fin (d + 2)) (ab : a ≤ b) (ab' : a.castSucc ≤ b.castSucc),
      Arrow.mk (jump a.castSucc b.castSucc ab') = Arrow.mk (step a b ab) := by
    intro a b ab ab'
    by_cases bPen : b = pen
    · subst bPen
      refine (jump_pen _ _).trans (Eq.trans ?_ (step_pen a ab).symm)
      rw [Fin.castPred_castSucc]
    · rw [jump_low _ _ _ (castNe bPen), step_low a b ab bPen]
      exact glue i a b ab _ ab' _
  have jump_id : ∀ a, jump a a le_rfl = 𝟙 _ := by
    intro a
    by_cases aLast : a = Fin.last _
    · rw [jump_low a a le_rfl (fun eq ↦ penNe (eq.symm.trans aLast))]
      exact sA_self _ _ _ _
    · obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 aLast
      refine arrow_eq ((jump_cast s s le_rfl le_rfl).trans ?_)
      exact (congrArg Arrow.mk (step_id s)).trans
        (congrArg (fun U ↦ Arrow.mk (𝟙 U)) (objH i s))
  have jump_comp : ∀ a b c (ab : a ≤ b) (bc : b ≤ c),
      jump a c (ab.trans bc) = jump a b ab ≫ jump b c bc := by
    intro a b c ab bc
    by_cases cLast : c = Fin.last _
    · subst cLast
      by_cases bLast : b = Fin.last _
      · subst bLast
        rw [jump_id, Category.comp_id]
      · rw [jump_low a _ _ penNe.symm, jump_low b _ bc penNe.symm]
        by_cases bPen : b = pen.castSucc
        · subst bPen
          have back := Fin.castSucc_castPred a (notLast a ab)
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _ (jump_pen a ab) (spoke i _ _)).trans ?_
          refine (congrArg Arrow.mk
            ((fillSpec (a.castPred (notLast a ab))).1.2 i)).trans ?_
          refine (leg_mk (a.castPred (notLast a ab)) i).trans ?_
          exact sA_congr (κ i) (hVH d) back rfl _ _ _ _
        · have bLt := belowCast b bLast bPen
          rw [jump_low a b ab bPen]
          exact (sA_comp _ _ _ _ _ ab bc (triH _ _ _ _ _ pen.castSucc penNe
            (lt_of_le_of_lt ab bLt).ne' bLt.ne' penNe) _ _ _).symm
    · -- none of the three vertices is the last one, so `step_comp` applies
      have cLt : c < Fin.last (d + 2) := lt_of_le_of_ne (Fin.le_last c) cLast
      have bLast : b ≠ Fin.last (d + 2) := (lt_of_le_of_lt bc cLt).ne
      have aLast : a ≠ Fin.last (d + 2) := (lt_of_le_of_lt (ab.trans bc) cLt).ne
      obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.2 aLast
      obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 bLast
      obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 cLast
      have qs : q ≤ s := Fin.castSucc_le_castSucc_iff.1 ab
      have st : s ≤ t := Fin.castSucc_le_castSucc_iff.1 bc
      have whole := (jump_cast q t (qs.trans st) (ab.trans bc)).trans
        (congrArg Arrow.mk (step_comp q s t qs st))
      refine arrow_eq (whole.trans ?_)
      exact arrow_comp _ _ _ _ (jump_cast q s qs ab).symm (jump_cast s t st bc).symm
  let C : ComposableArrows D (d + 2) :=
    { obj := W
      map := fun g ↦ jump _ _ (leOfHom g)
      map_id := jump_id
      map_comp := fun g g' ↦ jump_comp _ _ _ (leOfHom g) (leOfHom g') }
  refine ⟨C, fun a b ab edge ↦ ?_, fun a b ab ↦ ?_, fun a b ab ↦ jump_cast a b ab _⟩
  · change Arrow.mk (jump a b ab) = _
    by_cases bPen : b = pen.castSucc
    · subst bPen
      obtain ⟨u, uLast, missed⟩ := (mem_horn_iff_notMem_range _ _).1 edge
      obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 (notLast a ab)
      obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 uLast
      have inB := edgeB s pen (Fin.le_last s) t
        (fun eq ↦ missed
          ⟨0, (congrArg Fin.castSucc eq.symm : s.castSucc = t.castSucc)⟩)
        (fun eq ↦ missed
          ⟨1, (congrArg Fin.castSucc eq.symm : pen.castSucc = t.castSucc)⟩)
      refine (jump_cast s pen (Fin.le_last s) ab).trans ?_
      exact (step_old s pen _ inB).trans (glue i s pen _ inB _ edge).symm
    · rw [jump_low a b ab bPen]
  · change Arrow.mk (P.map (jump a b ab)) = _
    by_cases bPen : b = pen.castSucc
    · subst bPen
      obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 (notLast a ab)
      refine (arrow_map P (jump_cast s pen (Fin.le_last s) ab)).trans ?_
      exact (step_base s pen (Fin.le_last s)).trans
        (overFace i s pen (Fin.le_last s) ab).symm
    · rw [jump_low a b ab bPen]
      exact overH _ _ _ _ _

theorem up_cancel {A B : SSet.{0}} {p q : A ⟶ B} (same : p ≫ up B = q ≫ up B) : p = q := by
  have back : ∀ r : A ⟶ B, (r ≫ up B) ≫ down B = r := fun r ↦ by
    rw [Category.assoc, up_down, Category.comp_id]
  rw [← back p, same, back q]

set_option maxHeartbeats 1000000 in
/-- The nerve of a product cone relative to `P` is a `p`-limit cone. -/
theorem isDiscreteRelativeLimit_nerve {r : ℕ} {c : D} {F : Fin r → D} (leg : ∀ i, c ⟶ F i)
    (isProd : IsRelProd P leg) :
    IsDiscreteRelativeLimit (nerveMap P ≫ up (nerve E))
      (ComposableArrows.mk₀ c) (fun i ↦ ComposableArrows.mk₁ (leg i)) := by
  intro d θ κ bot₀ bot θLast κEdge κFace sq₀ sq botFace
  -- the simplices downstairs come from chains of arrows `B` and `T i` of `E`
  obtain ⟨B, rfl⟩ : ∃ B, SSet.yonedaEquiv.symm B ≫ up (nerve E) = bot₀ := by
    refine ⟨SSet.yonedaEquiv (bot₀ ≫ down _), ?_⟩
    rw [Equiv.symm_apply_apply, Category.assoc]
    rw [down_up, Category.comp_id]
  have chains : ∀ i, ∃ T, SSet.yonedaEquiv.symm T ≫ up (nerve E) = bot i := by
    intro i
    refine ⟨SSet.yonedaEquiv (bot i ≫ down _), ?_⟩
    rw [Equiv.symm_apply_apply, Category.assoc]
    rw [down_up, Category.comp_id]
  choose T hT using chains
  obtain rfl : bot = fun i ↦ SSet.yonedaEquiv.symm (T i) ≫ up (nerve E) :=
    funext fun i ↦ (hT i).symm
  -- the three compatibilities, before the change of universe
  have overθ : ∂Δ[d + 1].ι ≫ SSet.yonedaEquiv.symm B = θ ≫ nerveMap P := by
    refine up_cancel ?_
    simpa only [Category.assoc] using sq₀
  have overκ : ∀ i, Λ[d + 2, Fin.last (d + 2)].ι ≫ SSet.yonedaEquiv.symm (T i) =
      κ i ≫ nerveMap P := by
    intro i
    refine up_cancel ?_
    simpa only [Category.assoc] using sq i
  have face : ∀ i, stdSimplex.δ (Fin.last (d + 2)) ≫ SSet.yonedaEquiv.symm (T i) =
      SSet.yonedaEquiv.symm B := by
    intro i
    refine up_cancel ?_
    simpa only [Category.assoc] using botFace i
  -- `θ` ends at `c`, and the last edge of `κ i` is `leg i`
  have tip : sV θ (hVB d) (Fin.last _) = c :=
    congrArg (fun s : ComposableArrows D 0 ↦ s.obj 0) (θLast _
      (stdSimplex.obj₀Equiv.injective (by
        rw [Equiv.apply_symm_apply]
        rfl)))
  have spoke : ∀ i le edge, Arrow.mk (sA (κ i) (hVH d) (Fin.last (d + 1)).castSucc
      (Fin.last (d + 2)) le edge) = Arrow.mk (leg i) := by
    intro i le edge
    have isLeg : (κ i).app _ (ss _ edge) = ComposableArrows.mk₁ (leg i) := by
      refine Eq.trans ?_ (κEdge i)
      congr 1
      refine Subtype.ext (DFunLike.ext _ _ fun l ↦ ?_)
      fin_cases l <;> rfl
    refine (sAr_eq_A (κ i) (hVH d) (ss _ edge) 0 1 (Fin.zero_le 1) edge).symm.trans ?_
    exact congrArg (fun s : ComposableArrows D 1 ↦
      Arrow.mk (s.map (homOfLE (Fin.zero_le 1)))) isLeg
  -- the last face of `κ i` is `θ`
  have glue : ∀ i (a b : Fin (d + 2)) ab edge ab' edge',
      Arrow.mk (sA (κ i) (hVH d) a.castSucc b.castSucc ab' edge') =
        Arrow.mk (sA θ (hVB d) a b ab edge) := by
    intro i a b ab edge ab' edge'
    have onFace : (stdSimplex.δ (Fin.last (d + 2))).app _ (ss _ edge).1 =
        stdSimplex.objMk
          (SimplexCategory.mkOfLe a.castSucc b.castSucc ab').toOrderHom := by
      refine DFunLike.ext _ _ fun l ↦ ?_
      fin_cases l <;> exact Fin.succAbove_last_apply _
    refine (sAr_eq_A (κ i) (hVH d) (ss _ edge') 0 1 (Fin.zero_le 1) edge').symm.trans ?_
    refine Eq.trans ?_ (sAr_eq_A θ (hVB d) (ss _ edge) 0 1 (Fin.zero_le 1) edge)
    exact congrArg (fun s : ComposableArrows D 1 ↦
      Arrow.mk (s.map (homOfLE (Fin.zero_le 1))))
        (κFace i _ (ss _ edge) (ss _ edge') onFace.symm)
  -- `P` sends the edges of `θ` and `κ i` to those of `B` and `T i`
  have imageθ : ∀ a b ab edge, Arrow.mk (P.map (sA θ (hVB d) a b ab edge)) =
      Arrow.mk (B.map (homOfLE ab)) := by
    intro a b ab edge
    refine (arrow_map P
      (sAr_eq_A θ (hVB d) (ss _ edge) 0 1 (Fin.zero_le 1) edge).symm).trans ?_
    exact congrArg (fun t : (∂Δ[d + 1] : SSet.{0}) ⟶ nerve E ↦
      Arrow.mk ((t.app _ (ss _ edge) : ComposableArrows E 1).map
        (homOfLE (Fin.zero_le 1)))) overθ.symm
  have imageκ : ∀ i a b ab edge, Arrow.mk (P.map (sA (κ i) (hVH d) a b ab edge)) =
      Arrow.mk ((T i).map (homOfLE ab)) := by
    intro i a b ab edge
    refine (arrow_map P
      (sAr_eq_A (κ i) (hVH d) (ss _ edge) 0 1 (Fin.zero_le 1) edge).symm).trans ?_
    exact congrArg (fun t : (Λ[d + 2, Fin.last (d + 2)] : SSet.{0}) ⟶ nerve E ↦
      Arrow.mk ((t.app _ (ss _ edge) : ComposableArrows E 1).map
        (homOfLE (Fin.zero_le 1)))) (overκ i).symm
  have glueBase : ∀ i (a b : Fin (d + 2)) (ab : a ≤ b) (ab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((T i).map (homOfLE ab')) = Arrow.mk (B.map (homOfLE ab)) := by
    intro i a b ab ab'
    have sameFace := congrArg SSet.yonedaEquiv (face i)
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at sameFace
    exact (arrow_idx (T i) (Fin.succAbove_last_apply a).symm
      (Fin.succAbove_last_apply b).symm ab' _).trans
        (congrArg (fun s : ComposableArrows E (d + 1) ↦ Arrow.mk (s.map (homOfLE ab)))
          sameFace)
  -- complete the chains, and turn them back into simplices
  obtain ⟨A, oldA, baseA, fills⟩ :=
    relLim_core P isProd θ κ B T tip spoke glue imageθ imageκ glueBase
  refine ⟨SSet.yonedaEquiv.symm A, realize θ (hVB d) A oldA, ?_, fun i ↦ ?_⟩
  · rw [← Category.assoc, realize_base P A B baseA]
  · obtain ⟨C, oldC, baseC, faceC⟩ := fills i
    refine ⟨SSet.yonedaEquiv.symm C, realize (κ i) (hVH d) C oldC, ?_,
      realize_delta C A faceC⟩
    rw [← Category.assoc, realize_base P C (T i) baseC]

end RelLim

end NerveTools

namespace ThinTools

/-- Vertex number `j` of an `n`-simplex `s`. -/
def vtx {A : SSet.{u}} {n : ℕ} (s : A _⦋n⦌) (j : Fin (n + 1)) :
    A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

theorem vtx_app {S T : SSet.{u}} (p : S ⟶ T) {n : ℕ} (s : S _⦋n⦌) (j : Fin (n + 1)) :
    p.app _ (vtx s j) = vtx (p.app _ s) j :=
  NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {l n : ℕ} (t : ⦋l⦌ ⟶ ⦋n⦌) (s : S _⦋n⦌) (j : Fin (l + 1)) :
    vtx (S.map t.op s) j = vtx s (t.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) : vtx s j = s := by
  have j0 : j = 0 := Fin.fin_one_eq_zero j
  subst j0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge that stays at the vertex `v`. -/
def degEdge {A : SSet.{u}} (v : A _⦋0⦌) : A _⦋1⦌ :=
  A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) : vtx (degEdge v) j = v :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) v j).trans (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {n : ℕ} (s : S _⦋n⦌) (j : Fin (n + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- We call `Z` *separated* when a map into `Z` is determined by its values on vertices. -/
def Sep (Z : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ Z), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {Z : SSet.{u}} (sepZ : Sep Z) {n : ℕ} {s t : Z _⦋n⦌}
    (same : ∀ j, vtx s j = vtx t j) : s = t := by
  refine yonedaEquiv.symm.injective (sepZ _ _ fun v ↦ ?_)
  obtain ⟨j, rfl⟩ : ∃ j, stdSimplex.obj₀Equiv.symm j = v :=
    ⟨_, stdSimplex.obj₀Equiv.symm_apply_apply v⟩
  exact same j

/-- A separated simplicial set `Z` is *thin* over a transitive relation `R` on its vertices when
maps into `Z` are the same as functions on vertices that take the two ends of every edge to a
pair related by `R`. -/
structure Thin (Z : SSet.{u}) where
  /-- The relation on vertices, which is transitive. -/
  R : Z _⦋0⦌ → Z _⦋0⦌ → Prop
  sep : Sep Z
  rel (edge : Z _⦋1⦌) : R (vtx edge 0) (vtx edge 1)
  trans {v w z : Z _⦋0⦌} : R v w → R w z → R v z
  /-- The map of simplicial sets with prescribed values on vertices. -/
  lift {A : SSet.{u}} (ψ : A _⦋0⦌ → Z _⦋0⦌)
    (hψ : ∀ edge : A _⦋1⦌, R (ψ (vtx edge 0)) (ψ (vtx edge 1))) : A ⟶ Z
  lift_app {A : SSet.{u}} (ψ : A _⦋0⦌ → Z _⦋0⦌)
    (hψ : ∀ edge : A _⦋1⦌, R (ψ (vtx edge 0)) (ψ (vtx edge 1))) (v : A _⦋0⦌) :
    (lift ψ hψ).app _ v = ψ v

theorem Thin.refl {Z : SSet.{u}} (thin : Thin Z) (v : Z _⦋0⦌) : thin.R v v := by
  simpa only [vtx_degEdge] using thin.rel (degEdge v)

theorem Thin.rel_app {S Z : SSet.{u}} (thin : Thin Z) (p : S ⟶ Z) (edge : S _⦋1⦌) :
    thin.R (p.app _ (vtx edge 0)) (p.app _ (vtx edge 1)) := by
  simpa only [vtx_app] using thin.rel (p.app _ edge)

theorem nerve_vtx {W : Type u} [Preorder W] {n : ℕ} (s : (nerve W) _⦋n⦌) (j : Fin (n + 1)) :
    nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {W : Type u} [Preorder W] {n : ℕ} {s t : (nerve W) _⦋n⦌}
    (same : ∀ j, s.obj j = t.obj j) : s = t :=
  _root_.CategoryTheory.Functor.ext same fun _ _ _ ↦ Subsingleton.elim _ _

/-- A function on vertices that increases along edges sends each `n`-simplex to a chain. -/
def nerveLiftApp {W : Type u} [Preorder W] {S : SSet.{u}} (ψ : S _⦋0⦌ → W)
    (hψ : ∀ edge : S _⦋1⦌, ψ (vtx edge 0) ≤ ψ (vtx edge 1)) (n : ℕ) (s : S _⦋n⦌) :
    (nerve W) _⦋n⦌ :=
  Monotone.functor (f := fun j : Fin (n + 1) ↦ ψ (vtx s j)) (fun a b ab ↦ by
    have below := hψ (S.map (SimplexCategory.mkOfLe a b ab).op s)
    rw [vtx_map, vtx_map] at below
    exact below)

/-- The nerve of a preorder is thin over the order relation. -/
def thinNerve (W : Type u) [Preorder W] : Thin (nerve W) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q same := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine nerve_ext fun j ↦ ?_
    rw [← nerve_vtx, ← nerve_vtx]
    rw [← vtx_app, ← vtx_app, same]
  rel edge := leOfHom (edge.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} ψ hψ :=
    { app m := ↾fun s ↦ nerveLiftApp (fun v ↦ nerveEquiv (ψ v)) hψ m.unop.len s
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ t
        refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
        refine nerve_ext fun j ↦ ?_
        change nerveEquiv (ψ (vtx (S.map t.unop.op s) j)) = nerveEquiv (ψ (vtx s _))
        rw [vtx_map]
        rfl }
  lift_app ψ hψ v := by
    apply nerveEquiv.injective
    change nerveEquiv (ψ (vtx v 0)) = _
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

theorem comp_app_apply {S T U : SSet.{u}} (p : S ⟶ T) (q : T ⟶ U) {m : SimplexCategoryᵒᵖ}
    (s : S.obj m) : (p ≫ q).app _ s = q.app _ (p.app _ s) :=
  rfl

theorem const_app_zero {S T : SSet.{u}} (w : T _⦋0⦌) (v : S _⦋0⦌) :
    (const w : S ⟶ T).app _ v = w :=
  vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (s : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ v = s := by
  obtain rfl := eq_pt v
  exact (yonedaEquiv_symm_app_vtx s 0).trans (vtx_zero s 0)

theorem yonedaEquiv_symm_comp' {S T : SSet.{u}} {n : ℕ} (s : S _⦋n⦌) (p : S ⟶ T) :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin over the total relation. -/
def thinPoint : Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app ψ _ v := Eq.trans (eq_pt _) (eq_pt (ψ v)).symm

theorem pullback_cond_app {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B) {m : SimplexCategoryᵒᵖ}
    (s : (pullback p q).obj m) :
    p.app _ ((pullback.fst p q).app _ s) = q.app _ ((pullback.snd p q).app _ s) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) m
  exact ConcreteCategory.congr_hom square s

theorem pullback_ext' {S T B : SSet.{u}} {f : S ⟶ B} {g : T ⟶ B} {n : ℕ}
    {s t : (pullback f g) _⦋n⦌}
    (eqFst : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (eqSnd : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eqFst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eqSnd]

/-- Two vertices that agree in the base give a vertex of the pullback. -/
def pullbackVertex {S T B : SSet.{u}} {f : S ⟶ B} {g : T ⟶ B} (v : S _⦋0⦌) (w : T _⦋0⦌)
    (agree : f.app _ v = g.app _ w) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (yonedaEquiv.symm w) (by
    rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', agree]))

theorem pullbackVertex_fst {S T B : SSet.{u}} {f : S ⟶ B} {g : T ⟶ B} (v : S _⦋0⦌)
    (w : T _⦋0⦌) (agree : f.app _ v = g.app _ w) :
    (pullback.fst f g).app _ (pullbackVertex v w agree) = v := by
  rw [pullbackVertex, ← yonedaEquiv_comp]
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S T B : SSet.{u}} {f : S ⟶ B} {g : T ⟶ B} (v : S _⦋0⦌)
    (w : T _⦋0⦌) (agree : f.app _ v = g.app _ w) :
    (pullback.snd f g).app _ (pullbackVertex v w agree) = w := by
  rw [pullbackVertex, ← yonedaEquiv_comp]
  rw [pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated base is thin: two of its vertices are
related when both of their components are. -/
def thinPullback {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B) (thinS : Thin S)
    (thinT : Thin T) (sepB : Sep B) : Thin (pullback p q) where
  R v w := thinS.R ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w) ∧
    thinT.R ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w)
  sep U a b same := pullback.hom_ext
    (thinS.sep _ _ fun v ↦ by simp only [comp_app_apply, same])
    (thinT.sep _ _ fun v ↦ by simp only [comp_app_apply, same])
  rel edge := ⟨thinS.rel_app (pullback.fst p q) edge, thinT.rel_app (pullback.snd p q) edge⟩
  trans vw wz := ⟨thinS.trans vw.1 wz.1, thinT.trans vw.2 wz.2⟩
  lift ψ hψ := pullback.lift
    (thinS.lift (fun v ↦ (pullback.fst p q).app _ (ψ v)) fun edge ↦ (hψ edge).1)
    (thinT.lift (fun v ↦ (pullback.snd p q).app _ (ψ v)) fun edge ↦ (hψ edge).2)
    (sepB _ _ fun v ↦ by
      simp only [comp_app_apply, thinS.lift_app, thinT.lift_app, pullback_cond_app])
  lift_app ψ hψ v := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst]
      exact thinS.lift_app _ _ v
    · rw [← comp_app_apply, pullback.lift_snd]
      exact thinT.lift_app _ _ v

theorem sep_tensor {S T : SSet.{u}} (sepS : Sep S) (sepT : Sep T) : Sep (S ⊗ T) := by
  intro U p q same
  refine CartesianMonoidalCategory.hom_ext _ _ (sepS _ _ fun v ↦ ?_) (sepT _ _ fun v ↦ ?_)
  all_goals simp only [comp_app_apply, same]

/-- The simplex of `K ⊗ A` whose two components are `s` and `t`. -/
abbrev pair {K A : SSet.{u}} {n : ℕ} (s : K _⦋n⦌) (t : A _⦋n⦌) :
    (K ⊗ A) _⦋n⦌ :=
  (s, t)

theorem vtx_pair {S T : SSet.{u}} {n : ℕ} (s : S _⦋n⦌) (t : T _⦋n⦌) (j : Fin (n + 1)) :
    vtx (pair s t) j = pair (vtx s j) (vtx t j) :=
  rfl

theorem whiskerLeft_app_pair {S T U : SSet.{u}} (p : T ⟶ U) {n : ℕ} (s : S _⦋n⦌)
    (t : T _⦋n⦌) : (S ◁ p).app _ (pair s t) = pair s (p.app _ t) :=
  rfl

/-- A presentation of `W` as the exponential `Z^L`, by a natural bijection between maps into `W`
and maps `L ⊗ - ⟶ Z`. -/
structure ExpData (W L Z : SSet.{u}) where
  /-- Transposition of maps into `W`. -/
  Φ {A : SSet.{u}} : (A ⟶ W) ≃ (L ⊗ A ⟶ Z)
  nat {A B : SSet.{u}} (p : A ⟶ B) (q : B ⟶ W) : Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {W L Z : SSet.{u}} (D : ExpData W L Z)
variable {Y K Q : SSet.{u}} (E : ExpData Y K Q)

/-- Evaluation of a vertex of the exponential `Z^L` at a vertex of `L`. -/
def ev (l : L _⦋0⦌) (w : W _⦋0⦌) : Z _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair l pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ W) (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ p).app _ (pair l s) = D.ev l (p.app _ s) := by
  have transposed := D.nat (yonedaEquiv.symm s) p
  rw [yonedaEquiv_symm_comp'] at transposed
  rw [ev, transposed, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (sepZ : Sep Z) {v w : W _⦋0⦌} (same : ∀ l, D.ev l v = D.ev l w) :
    v = w := by
  refine yonedaEquiv.symm.injective (D.Φ.injective (sepZ _ _ fun x ↦ ?_))
  have eta : x = pair x.1 x.2 := rfl
  rw [eta, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, same]

theorem rel_ev (thinZ : Thin Z) (w : W _⦋0⦌) (edge : L _⦋1⦌) :
    thinZ.R (D.ev (vtx edge 0) w) (D.ev (vtx edge 1) w) := by
  have related := thinZ.rel_app (D.Φ (yonedaEquiv.symm w)) (pair edge (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at related
  exact related

/-- The exponential `Z^L` is thin whenever `Z` is: two of its vertices are related when their
values at every vertex of `L` are. -/
def thin (thinZ : Thin Z) : Thin W where
  R v w := ∀ l, thinZ.R (D.ev l v) (D.ev l w)
  sep S p q same := by
    refine D.Φ.injective (thinZ.sep _ _ fun x ↦ ?_)
    have eta : x = pair x.1 x.2 := rfl
    rw [eta, D.Φ_app, D.Φ_app, same]
  rel edge l := by
    have related := thinZ.rel_app (D.Φ (𝟙 W)) (pair (degEdge l) edge)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at related
    exact related
  trans vw wz l := thinZ.trans (vw l) (wz l)
  lift {S} θ hθ := D.Φ.symm (thinZ.lift (fun x : (L ⊗ S) _⦋0⦌ ↦ D.ev x.1 (θ x.2)) fun edge ↦
    thinZ.trans (hθ edge.2 (vtx edge.1 0)) (D.rel_ev thinZ (θ (vtx edge.2 1)) edge.1))
  lift_app θ hθ s := D.ext₀ thinZ.sep fun l ↦ by
    rw [← D.Φ_app, Equiv.apply_symm_apply, thinZ.lift_app]

/-- The vertex of `Z^L` that corresponds to a map `L ⟶ Z`. -/
def vert (p : L ⟶ Z) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ p))

theorem ev_vert (p : L ⟶ Z) (l : L _⦋0⦌) :
    D.ev l (D.vert p) = p.app _ l := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom L Z` is an exponential `Z^L`, by currying. -/
def expIhom (L Z : SSet.{u}) : ExpData ((ihom L).obj Z) L Z where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat p q := uncurry_natural_left p q

/-- The simplicial hom `sHom L Z` is an exponential `Z^L` as well. -/
def expSHom (L Z : SSet.{u}) : ExpData (sHom L Z) L Z where
  Φ {S} := (Functor.functorHomEquiv L Z S).trans (Functor.homObjEquiv L Z S)
  nat _ _ := rfl

theorem expIhom_ev {L Z : SSet.{u}} (l : L _⦋0⦌) (w : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z).ev l w = ((ihom.ev L).app Z).app _ (pair l w) := by
  rw [ExpData.ev]
  change (uncurry (yonedaEquiv.symm w)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L Z : SSet.{u}} (l : L _⦋0⦌) (w : ((ihom L).obj Z) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app Z).app _ w = (expIhom L Z).ev l w := by
  rw [expIhom_ev]
  change ((ihom.ev L).app Z).app _ (pair ((const l).app _ w) w) = _
  rw [const_app_zero]

/-- Two related vertices `v` and `w` of a thin simplicial set are joined by an edge, given here as
a map out of `Δ[1]`. -/
def edgeMap {Z : SSet.{u}} (thinZ : Thin Z) {v w : Z _⦋0⦌} (vw : thinZ.R v w) : Δ[1] ⟶ Z :=
  thinZ.lift (fun x ↦ if stdSimplex.obj₀Equiv x = 0 then v else w) fun edge ↦ by
    have ordered : stdSimplex.obj₀Equiv (vtx edge 0) ≤ stdSimplex.obj₀Equiv (vtx edge 1) :=
      stdSimplex.monotone_apply edge (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx edge 0) = a at *
    generalize stdSimplex.obj₀Equiv (vtx edge 1) = b at *
    fin_cases a <;> fin_cases b <;> simp_all [thinZ.refl]

theorem edgeMap_zero {Z : SSet.{u}} (thinZ : Thin Z) {v w : Z _⦋0⦌} (vw : thinZ.R v w) :
    (edgeMap thinZ vw).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, thinZ.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {Z : SSet.{u}} (thinZ : Thin Z) {v w : Z _⦋0⦌} (vw : thinZ.R v w) :
    (edgeMap thinZ vw).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  rw [edgeMap, thinZ.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex `v` related to every vertex `w` is initial: the mapping
space from `v` to `w` is a point. -/
theorem isHomInitial_of_thin {Z : SSet.{u}} (thinZ : Thin Z) (v : Z _⦋0⦌)
    (below : ∀ w, thinZ.R v w) : IsHomInitial Z v := by
  intro w
  let D := expIhom Δ[1] Z
  let ends : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
  let base : Δ[0] ⟶ Z ⊗ Z := lift (const v) (const w)
  change trivialFibrations (toUnit (pullback ends base))
  have ends_app (z : ((ihom Δ[1]).obj Z) _⦋0⦌) : ends.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z) (D.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext (lift_const_ev_app _ z) (lift_const_ev_app _ z)
  have base_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ o = pair v w :=
    Prod.ext (const_app_zero (S := Δ[0]) v o) (const_app_zero (S := Δ[0]) w o)
  -- a vertex of the mapping space has `v` and `w` as its endpoints
  have both (p : (pullback ends base) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ p))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ p)) = pair v w :=
    (ends_app _).symm.trans ((pullback_cond_app ends base p).trans (base_app _))
  have source (p : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ p) = v := by
    have eqPair := both p
    exact congrArg Prod.fst eqPair
  have target (p : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ p) = w := by
    have eqPair := both p
    exact congrArg Prod.snd eqPair
  have single (p q : (pullback ends base) _⦋0⦌) : p = q := by
    refine pullback_ext' (D.ext₀ thinZ.sep fun x ↦ ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · exact (source p).trans (source q).symm
    · exact (target p).trans (target q).symm
  -- the mapping space is inhabited by the edge from `v` to `w`
  have starts : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert (edgeMap thinZ (below w))) = v := by
    rw [D.ev_vert, edgeMap_zero]
  have stops : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert (edgeMap thinZ (below w))) = w := by
    rw [D.ev_vert, edgeMap_one]
  let centre : (pullback ends base) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap thinZ (below w))) pt (by
      rw [ends_app, base_app, starts, stops])
  have thinMap : Thin (pullback ends base) :=
    thinPullback _ _ (D.thin thinZ) thinPoint (sep_tensor thinZ.sep thinZ.sep)
  have terminal : IsTerminal (pullback ends base) := IsTerminal.ofUniqueHom
    (fun S ↦ thinMap.lift (fun _ ↦ centre) fun _ ↦ thinMap.refl _)
    fun S p ↦ thinMap.sep _ _ fun s ↦ single _ _
  have isoUnit : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨terminal.from _, terminal.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {W L Z S : SSet.{u}} (D : ExpData W L Z) (p : L ⊗ S ⟶ Z)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    D.ev l ((D.Φ.symm p).app _ s) = p.app _ (pair l s) := by
  have value := D.Φ_app (D.Φ.symm p) l s
  rw [Equiv.apply_symm_apply] at value
  exact value.symm

theorem expIhom_ev_map {L Z U : SSet.{u}} (p : Z ⟶ U) (l : L _⦋0⦌)
    (w : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L U).ev l (((ihom L).map p).app _ w) = p.app _ ((expIhom L Z).ev l w) := by
  rw [expIhom_ev, expIhom_ev]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (ihom.ev_naturality L p) _) (pair (A := (ihom L).obj Z) l w)

theorem evS_evVertex (Z : SSet.{u}) (j : Fin 2) (w : (sHom Δ[1] Z) _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt ((Z.evVertex j).app _ w) =
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm j) w := by
  have moved : (expSHom Δ[0] Z).ev pt ((Z.evVertex j).app _ w) = (expSHom Δ[1] Z).ev
    ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) w := rfl
  rw [moved, const_app_zero]

theorem evS_toE (Z : SSet.{u}) (v : Z _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨t, through⟩ : ∃ t : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = Z.map t v := ⟨_, rfl⟩
  have isId : t = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [through, isId, Functor.map_id_apply]

theorem vtx_yonedaEquiv {S : SSet.{u}} {n : ℕ} (p : Δ[n] ⟶ S) (j : Fin (n + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx (yonedaEquiv p) j, Equiv.symm_apply_apply]

/-- An edge starts at its face `δ 1`. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (edge : S _⦋1⦌) : S.δ 1 edge = vtx edge 0 := by
  change S.map (SimplexCategory.δ 1).op edge = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- An edge stops at its face `δ 0`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (edge : S _⦋1⦌) : S.δ 0 edge = vtx edge 1 := by
  change S.map (SimplexCategory.δ 0).op edge = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem Thin.rel_map {S Z : SSet.{u}} (thinS : Thin S) (thinZ : Thin Z) (p : S ⟶ Z)
    {v w : S _⦋0⦌} (vw : thinS.R v w) : thinZ.R (p.app _ v) (p.app _ w) := by
  have image := thinZ.rel_app p (yonedaEquiv (edgeMap thinS vw))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at image
  exact image

/-- In a thin simplicial set, a vertex `v` to which every vertex `w` is related is final: the
mapping space from `w` to `v` is a point. -/
theorem isHomTerminal_of_thin {Z : SSet.{u}} (thinZ : Thin Z) (v : Z _⦋0⦌)
    (above : ∀ w, thinZ.R w v) : IsHomTerminal Z v := by
  intro w
  let D := expIhom Δ[1] Z
  let ends : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
  let base : Δ[0] ⟶ Z ⊗ Z := lift (const w) (const v)
  change trivialFibrations (toUnit (pullback ends base))
  have ends_app (z : ((ihom Δ[1]).obj Z) _⦋0⦌) : ends.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z) (D.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext (lift_const_ev_app _ z) (lift_const_ev_app _ z)
  have base_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ o = pair w v :=
    Prod.ext (const_app_zero (S := Δ[0]) w o) (const_app_zero (S := Δ[0]) v o)
  -- a vertex of the mapping space has `w` and `v` as its endpoints
  have both (p : (pullback ends base) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ p))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ p)) = pair w v :=
    (ends_app _).symm.trans ((pullback_cond_app ends base p).trans (base_app _))
  have source (p : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ p) = w := by
    have eqPair := both p
    exact congrArg Prod.fst eqPair
  have target (p : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ p) = v := by
    have eqPair := both p
    exact congrArg Prod.snd eqPair
  have single (p q : (pullback ends base) _⦋0⦌) : p = q := by
    refine pullback_ext' (D.ext₀ thinZ.sep fun x ↦ ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · exact (source p).trans (source q).symm
    · exact (target p).trans (target q).symm
  -- the mapping space is inhabited by the edge from `w` to `v`
  have starts : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert (edgeMap thinZ (above w))) = w := by
    rw [D.ev_vert, edgeMap_zero]
  have stops : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert (edgeMap thinZ (above w))) = v := by
    rw [D.ev_vert, edgeMap_one]
  let centre : (pullback ends base) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap thinZ (above w))) pt (by
      rw [ends_app, base_app, starts, stops])
  have thinMap : Thin (pullback ends base) :=
    thinPullback _ _ (D.thin thinZ) thinPoint (sep_tensor thinZ.sep thinZ.sep)
  have terminal : IsTerminal (pullback ends base) := IsTerminal.ofUniqueHom
    (fun S ↦ thinMap.lift (fun _ ↦ centre) fun _ ↦ thinMap.refl _)
    fun S p ↦ thinMap.sep _ _ fun s ↦ single _ _
  have isoUnit : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨terminal.from _, terminal.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

end ThinTools

namespace Model

open NerveTools ThinTools

/-- An object of `Bool^{×,Fin∗}` consists of a finite pointed set `⟨n⟩` and a truth value for each
of its `n` non-base points. -/
structure Obj where
  /-- How many non-base points the pointed set `⟨n⟩` has. -/
  n : ℕ
  /-- The tuple of truth values, indexed by the non-base points. -/
  c : Fin n → Bool

/-- Where a based map sends a non-base point, with `none` standing for the base point. -/
abbrev ap {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) (i : Fin m) :
    Option (Fin n) :=
  f.hom.toFun (some i)

theorem ap_comp {l m n : ℕ} (f : FinPointed.of l ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of n) (i : Fin l) :
    ap (f ≫ g) i = g.hom.toFun (ap f i) :=
  rfl

theorem ap_none {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    f.hom.toFun none = none :=
  f.hom.map_point

/-- A based map `f` lifts to a morphism `a ⟶ b` when, for each `k`, the entry `b_k` is implied by
the conjunction of the entries `aᵢ` with `f(i) = k`. -/
def Good (a b : Obj) (f : FinPointed.of a.n ⟶ FinPointed.of b.n) : Prop :=
  ∀ k, (∀ i, ap f i = some k → a.c i = true) → b.c k = true

instance : Category Obj where
  Hom x y := {α : FinPointed.of x.n ⟶ FinPointed.of y.n // Good x y α}
  id x := ⟨𝟙 _, fun j h => h j rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun k h => g.2 k fun j hj => f.2 j fun i hi =>
    h i (by rw [ap_comp, hi]; exact hj)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor `q : Bool^{×,Fin∗} ⥤ Fin∗` that forgets the truth values. -/
def P : Obj ⥤ FinPointed where
  obj a := FinPointed.of a.n
  map p := p.1

/-- The functor `π` that sends a tuple `(cᵢ)` to the conjunction `⋀ cᵢ`, its product in `Bool`. -/
def Pr : Obj ⥤ Bool where
  obj a := decide (∀ i, a.c i = true)
  map {a b} p := homOfLE (by
    rw [Bool.le_iff_imp]
    intro ha
    simp only [decide_eq_true_eq] at ha ⊢
    exact fun k ↦ p.2 k fun i _ ↦ ha i)

/-- The pushforward `f_! a` of `a` along `f`. Its entry at `k` is the conjunction of the `aᵢ` with
`f(i) = k`. -/
def pushObj (a : Obj) {m : ℕ} (f : FinPointed.of a.n ⟶ FinPointed.of m) : Obj where
  n := m
  c k := decide (∀ i, ap f i = some k → a.c i = true)

/-- The coCartesian morphism `a ⟶ f_! a` over `f`. -/
def pushHom (a : Obj) {m : ℕ} (f : FinPointed.of a.n ⟶ FinPointed.of m) :
    a ⟶ pushObj a f :=
  ⟨f, fun _ hk ↦ decide_eq_true hk⟩

theorem isStrongCocart_pushHom (a : Obj) {m : ℕ}
    (f : FinPointed.of a.n ⟶ FinPointed.of m) : IsStrongCocart P (pushHom a f) := by
  intro b p h hp
  refine ⟨⟨h, fun k hk ↦ p.2 k fun i hi ↦ ?_⟩, ⟨Subtype.ext hp, rfl⟩,
    fun p' hp' ↦ Subtype.ext hp'.2⟩
  have factor : (P.map p).hom.toFun (some i) = h.hom.toFun (ap f i) := by
    rw [← hp]
    rfl
  change (P.map p).hom.toFun (some i) = some k at hi
  rw [factor] at hi
  cases hf : ap f i with
  | none =>
    rw [hf] at hi
    have impossible : (none : Option (Fin b.n)) = some k := h.hom.map_point.symm.trans hi
    exact absurd impossible (by simp)
  | some j =>
    rw [hf] at hi
    exact of_decide_eq_true (hk j hi) i hf

/-- The nerve of `Obj`, which is `Bool^{×,Fin∗}` as a simplicial set. -/
abbrev total : SSet.{0} :=
  nerve Obj

/-- The map `q : Bool^{×,Fin∗} ⟶ N(Fin∗)` that `P` induces on nerves. -/
abbrev proj : total ⟶ finPointedNerve.{0} :=
  nerveMap P ≫ up (nerve FinPointed)

/-- The product map `π : Bool^{×,Fin∗} ⟶ N(Bool)`. -/
abbrev product : total ⟶ nerve Bool :=
  nerveMap Pr

/-- Regards a chain of composable arrows in `Fin∗` as a simplex of the lifted nerve `N(Fin∗)`. -/
def fpSimplex {d : ℕ} (chain : ComposableArrows FinPointed d) :
    finPointedNerve.{0} _⦋d⦌ :=
  ULift.up chain

/-- A morphism of `Obj`, viewed as an edge of the nerve. -/
abbrev edge {a b : Obj} (p : a ⟶ b) : total _⦋1⦌ :=
  ComposableArrows.mk₁ p

theorem proj_edge {a b : Obj} (p : a ⟶ b) :
    proj.app _ (edge p) = ULift.up (ComposableArrows.mk₁ (P.map p)) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  simp
  rfl

theorem pr_push_le {a b : Obj} (p : a ⟶ b) :
    Pr.obj (pushObj a (P.map p)) ≤ Pr.obj b := by
  obtain ⟨u, -, -⟩ := isStrongCocart_pushHom a (P.map p) p (𝟙 _) (Category.comp_id _)
  exact leOfHom (Pr.map u)

theorem horn_edge_eq :
    horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) = (horn₂₀.ι₀₁).app _
      (yonedaEquiv (𝟙 Δ[1])) :=
  Subtype.ext (by decide)

/-- If the edge `p` is coCartesian, then its target and the transport of its source along `q(p)`
have the same conjunction `⋀`. -/
theorem pr_target {a b : Obj} (p : a ⟶ b) (cocart : IsCocartesianEdge proj (edge p)) :
    Pr.obj b = Pr.obj (pushObj a (P.map p)) := by
  suffices below : Pr.obj b ≤ Pr.obj (pushObj a (P.map p)) from
    le_antisymm below (pr_push_le p)
  let transport := pushHom a (P.map p)
  -- `p` and `transport` have the same source, so together they form a horn `Λ[2, 0]`.
  have sameSource : stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge p) =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge transport) := by
    iterate 2 rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ <| ComposableArrows.ext₀ rfl
  let corner : (Λ[2, 0] : SSet.{0}) ⟶ total := horn₂₀.isPushout.desc _ _ sameSource
  let base : Δ[2] ⟶ finPointedNerve.{0} :=
    yonedaEquiv.symm (ULift.up (ComposableArrows.mk₂ (P.map p) (𝟙 (P.obj b))))
  have baseFace : ∀ j, stdSimplex.δ j ≫ base =
      SSet.yonedaEquiv.symm ((finPointedNerve.{0}).δ j
        (ULift.up (ComposableArrows.mk₂ (P.map p) (𝟙 (P.obj b))))) :=
    fun j ↦ stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have square : CommSq corner Λ[2, 0].ι proj base := by
    refine ⟨?_⟩
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, baseFace,
        yonedaEquiv_symm_comp', proj_edge]
      exact congrArg (fun t : ComposableArrows FinPointed 1 ↦
        SSet.yonedaEquiv.symm (fpSimplex t)) (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, baseFace,
        yonedaEquiv_symm_comp', proj_edge]
      refine congrArg (fun t : ComposableArrows FinPointed 1 ↦
        SSet.yonedaEquiv.symm (fpSimplex t)) (Eq.trans (nerve.δ₁_mk₂_eq _ _) ?_).symm
      rw [Category.comp_id]
      rfl
  have cornerEdge :
      corner.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = edge p := by
    rw [horn_edge_eq, ← comp_app_apply horn₂₀.ι₀₁ corner,
      horn₂₀.isPushout.inl_desc, yonedaEquiv_symm_app_id]
  -- The filler is a triangle whose last edge compares the two targets.
  obtain ⟨⟨filler⟩⟩ := cocart 0 corner base cornerEdge square
  let triangle : ComposableArrows Obj 2 := SSet.yonedaEquiv filler.l
  have filler_eq : filler.l = SSet.yonedaEquiv.symm triangle :=
    (Equiv.symm_apply_apply _ _).symm
  have face₂ : stdSimplex.δ 2 ≫ filler.l = SSet.yonedaEquiv.symm (edge p) := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, filler.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ sameSource
  have face₁ : stdSimplex.δ 1 ≫ filler.l = SSet.yonedaEquiv.symm (edge transport) := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, filler.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ sameSource
  rw [filler_eq, stdSimplex.δ_comp_yonedaEquiv_symm] at face₂ face₁
  have middle : Pr.obj b = Pr.obj (triangle.obj 1) := by
    have ends := congrArg (fun t : ComposableArrows Obj 1 ↦ Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective face₂)
    exact ends.symm
  have last : Pr.obj (pushObj a (P.map p)) = Pr.obj (triangle.obj 2) := by
    have ends := congrArg (fun t : ComposableArrows Obj 1 ↦ Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective face₁)
    exact ends.symm
  rw [middle, last]
  exact leOfHom (Pr.map (triangle.map' 1 2))

theorem cocartesianLift (v : total _⦋0⦌) (below : finPointedNerve.{0} _⦋1⦌)
    (starts : (finPointedNerve.{0} : SSet.{0}).δ 1 below = proj.app _ v) :
    ∃ lifted : total _⦋1⦌,
      total.δ 1 lifted = v ∧ proj.app _ lifted = below ∧ IsCocartesianEdge proj lifted := by
  obtain ⟨source, rfl⟩ := ComposableArrows.mk₀_surjective v
  obtain ⟨chain⟩ := below
  obtain ⟨s, t, φ, rfl⟩ := ComposableArrows.mk₁_surjective chain
  have sourceEq : s = P.obj source :=
    congrArg (fun z : finPointedNerve.{0} _⦋0⦌ ↦ z.down.obj 0) starts
  subst sourceEq
  refine ⟨edge (pushHom source (m := t) φ), ComposableArrows.ext₀ rfl, proj_edge _, ?_⟩
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
    (isStrongCocart_pushHom source φ))

theorem isCategoricalEquivalence_of_isIso {S T : SSet.{0}} (p : S ⟶ T) [IsIso p] :
    IsCategoricalEquivalence p := fun Z ↦ by
  let whisker : _ ≅ _ :=
    ⟨eHomWhiskerLeft SSet Z p, eHomWhiskerLeft SSet Z (inv p), by
      rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id p, eHomWhiskerLeft_id], by
      rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id p, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (hoFunctor.mapIso whisker)).isEquivalence_functor

theorem pi_vertex_ext {J : Type} {F : J → SSet.{0}} {a b : (∏ᶜ F) _⦋0⦌}
    (coords : ∀ j, (Pi.π F j).app _ a = (Pi.π F j).app _ b) : a = b := by
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun j ↦ ?_)
  rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', coords]

/-- Thinness passes to products: the relation on vertices is taken factor by factor. -/
def thinPi {J : Type} (F : J → SSet.{0}) (thin : ∀ j, Thin (F j)) : Thin (∏ᶜ F) where
  R a b := ∀ j, (thin j).R ((Pi.π F j).app _ a) ((Pi.π F j).app _ b)
  sep S p q agree := Pi.hom_ext _ _ fun j ↦ (thin j).sep _ _ fun s ↦ by
    rw [comp_app_apply, comp_app_apply, agree]
  rel arr j := (thin j).rel_app (Pi.π F j) arr
  trans ab bc j := (thin j).trans (ab j) (bc j)
  lift φ mono := Pi.lift fun j ↦
    (thin j).lift (fun s ↦ (Pi.π F j).app _ (φ s)) fun arr ↦ mono arr j
  lift_app φ mono s := pi_vertex_ext fun j ↦ by
    rw [← comp_app_apply, Pi.lift_π, (thin j).lift_app]

/-- Coordinate number `k` of an object, with the value `⊤` when `k` is out of range. -/
def Obj.val (a : Obj) (k : ℕ) : Bool :=
  if inside : k < a.n then a.c ⟨k, inside⟩ else true

theorem obj_eq_of_n (a : Obj) {n : ℕ} (size : a.n = n) :
    (⟨n, fun k ↦ a.val k⟩ : Obj) = a := by
  rcases a with ⟨m, c⟩
  subst size
  congr 1
  funext j
  simp [Obj.val, j.isLt]

theorem val_le_of_arrow {a b : Obj} {n : ℕ} (p : a ⟶ b)
    (vertical : Arrow.mk (P.map p) = Arrow.mk (𝟙 (FinPointed.of n))) (k : ℕ) :
    a.val k ≤ b.val k := by
  obtain ⟨sizeA, sizeB, isId⟩ := (Arrow.mk_eq_mk_iff _ _).1 vertical
  obtain ⟨na, ca⟩ := a
  obtain ⟨nb, cb⟩ := b
  change na = n at sizeA
  change nb = n at sizeB
  subst sizeA sizeB
  simp only [Category.id_comp] at isId
  have good := p.2
  change P.map p = 𝟙 _ at isId
  rw [show p.1 = 𝟙 _ from isId] at good
  unfold Obj.val
  split_ifs with inside
  · rw [Bool.le_iff_imp]
    intro holds
    exact good ⟨k, inside⟩ fun j hj ↦ by
      have j_eq : j = ⟨k, inside⟩ := Option.some_injective _ hj
      rw [j_eq]
      exact holds
  · exact le_rfl

/-- The truth value `b` as a vertex of `N(Bool)`. -/
def nv (b : Bool) : (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm b

theorem thinNerve_R_iff {O : Type} [Preorder O] (x y : O) :
    (thinNerve O).R (nerveEquiv.symm x) (nerveEquiv.symm y) ↔ x ≤ y := by
  change nerveEquiv (nerveEquiv.symm x) ≤ nerveEquiv (nerveEquiv.symm y) ↔ x ≤ y
  rw [Equiv.apply_symm_apply _ x, Equiv.apply_symm_apply _ y]

/-- The type of `m`-tuples of truth values, carrying the pointwise order. -/
def Tup (m : ℕ) : Type :=
  Fin m → Bool

instance (n : ℕ) : PartialOrder (Tup n) := inferInstanceAs (PartialOrder (Fin n → Bool))

variable (n : ℕ)

/-- `C^{×,⟨m⟩}`, the fibre of `q` over `⟨m⟩`. -/
abbrev Fib (m : ℕ) : SSet.{0} :=
  fiber proj (finPointedNerveVertex m)

/-- The `m`-fold power `Cᵐ` of `C = N(Bool)`. -/
abbrev Pow (m : ℕ) : SSet.{0} :=
  ∏ᶜ fun _ : ULift.{0} (Fin m) ↦ nerve Bool

/-- The `j`-th coordinate projection `Cᵐ ⟶ C`. -/
abbrev powπ (m : ℕ) (j : ULift.{0} (Fin m)) : Pow m ⟶ nerve Bool :=
  Pi.π (fun _ : ULift.{0} (Fin m) ↦ nerve Bool) j

/-- The power `Cᵐ` is thin, being a product of thin simplicial sets. -/
def thinPow (m : ℕ) : Thin (Pow m) :=
  thinPi _ fun _ ↦ thinNerve Bool

variable {n}

/-- The object of `Bool^{×,Fin∗}` underlying a vertex of the fibre. -/
def fibObj (x : (Fib n) _⦋0⦌) : Obj :=
  ((pullback.fst _ _ : Fib n ⟶ total).app _ x).obj 0

theorem fibObj_n (x : (Fib n) _⦋0⦌) : (fibObj x).n = n := by
  have compat := pullback_cond_app proj (const (finPointedNerveVertex n)) x
  exact congrArg (fun z : finPointedNerve.{0} _⦋0⦌ ↦ z.down.obj 0) compat

theorem fib_edge (arr : (Fib n) _⦋1⦌) :
    Arrow.mk (P.map ((pullback.fst _ _ : Fib n ⟶ total).app _ arr).hom) =
      Arrow.mk (𝟙 (FinPointed.of n)) :=
  have compat := pullback_cond_app proj (const (finPointedNerveVertex n)) arr
  (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ ↦ Arrow.mk z.down.hom) compat).trans rfl

-- Below, `vtx` is the vertex of a simplex with which thin simplicial sets are defined.
export ThinTools (vtx)

theorem fibObj_vtx (arr : (Fib n) _⦋1⦌) (j : Fin 2) :
    fibObj (vtx arr j) = ((pullback.fst _ _ : Fib n ⟶ total).app _ arr).obj j := by
  rw [fibObj, vtx_app]
  rfl

/-- The vertex of `Cⁿ` with coordinates `(cⱼ)`. -/
def powVertex (c : Fin n → Bool) : (Pow n) _⦋0⦌ :=
  SSet.yonedaEquiv (Pi.lift fun j : ULift.{0} (Fin n) ↦ SSet.yonedaEquiv.symm (nv (c j.down)))

theorem powVertex_π (c : Fin n → Bool) (j : ULift.{0} (Fin n)) :
    (powπ n j).app _ (powVertex c) = nv (c j.down) := by
  unfold powVertex
  rw [← yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]

theorem segal_mono (arr : (Fib n) _⦋1⦌) :
    (thinPow n).R (powVertex fun k ↦ (fibObj (vtx arr 0)).val k)
      (powVertex fun k ↦ (fibObj (vtx arr 1)).val k) := fun j ↦ by
  change (thinNerve Bool).R ((powπ n j).app _ _) ((powπ n j).app _ _)
  rw [powVertex_π, powVertex_π]
  unfold nv
  rw [thinNerve_R_iff, fibObj_vtx, fibObj_vtx]
  exact val_le_of_arrow _ (fib_edge arr) _

/-- The Segal map `C^{×,⟨m⟩} ⟶ Cᵐ`, sending `x` to its coordinates `(xₖ)`. -/
def segal (m : ℕ) : Fib m ⟶ Pow m :=
  (thinPow m).lift (fun x ↦ powVertex fun k ↦ (fibObj x).val k) segal_mono

theorem segal_app (x : (Fib n) _⦋0⦌) (j : ULift.{0} (Fin n)) :
    (powπ n j).app _ ((segal n).app _ x) = nv ((fibObj x).val j.down) := by
  unfold segal
  rw [Thin.lift_app, powVertex_π]

/-- The functor of posets and categories behind `Cᵐ ⟶ C^{×,⟨m⟩}`: a tuple is sent to the object
over `⟨m⟩` that it defines. -/
def incl (m : ℕ) : Tup m ⥤ Obj where
  obj t := ⟨m, t⟩
  map {s t} st := ⟨𝟙 _, fun j above ↦ by
    have entry := (show ∀ k, s k ≤ t k from leOfHom st) j
    rw [Bool.le_iff_imp] at entry
    exact entry (above j rfl)⟩
  map_id _ := rfl
  map_comp := fun _ _ ↦ Subtype.ext (Category.id_comp _).symm

/-- The coordinates of a vertex of `Cⁿ`, as a tuple of truth values. -/
def tupOf (x : (Pow n) _⦋0⦌) : Tup n :=
  fun k ↦ nerveEquiv ((powπ n ⟨k⟩).app _ x)

theorem powToNerve_mono (arr : (Pow n) _⦋1⦌) :
    (thinNerve (Tup n)).R (nerveEquiv.symm (tupOf (vtx arr 0)))
      (nerveEquiv.symm (tupOf (vtx arr 1))) :=
  (thinNerve_R_iff _ _).2 fun k ↦ (thinNerve Bool).rel_app (powπ n ⟨k⟩) arr

/-- The comparison `Cᵐ ⟶ N(Fin m → Bool)` from the power to the nerve of the poset of tuples. -/
def powToNerve (m : ℕ) : Pow m ⟶ nerve (Tup m) :=
  (thinNerve _).lift (fun x ↦ nerveEquiv.symm (tupOf x)) powToNerve_mono

/-- The resulting map `Cᵐ ⟶ C^{×,Fin∗}` into the total space. -/
def powToTotal (m : ℕ) : Pow m ⟶ total :=
  powToNerve m ≫ nerveMap (incl m)

theorem powToTotal_proj (m : ℕ) :
    powToTotal m ≫ proj =
      stdSimplex.isTerminalObj₀.from _ ≫ const (finPointedNerveVertex m) := by
  -- Maps into the lifted nerve may be compared after lowering the universe.
  have cancel_down : ∀ {S : SSet.{0}} (p q : S ⟶ finPointedNerve.{0}),
      p ≫ down (nerve FinPointed) = q ≫ down _ → p = q := fun p q lowered ↦ by
    simpa only [Category.assoc, down_up, Category.comp_id] using congrArg (· ≫ up _) lowered
  exact cancel_down _ _ (nerve_hom_ext fun _ ↦ rfl)

/-- The map `Cᵐ ⟶ C^{×,⟨m⟩}` inverse to the Segal map. -/
def segalInv (m : ℕ) : Pow m ⟶ Fib m :=
  pullback.lift (powToTotal m) (stdSimplex.isTerminalObj₀.from _) (powToTotal_proj m)

theorem powToTotal_obj (x : (Pow n) _⦋0⦌) :
    ((powToTotal n).app _ x).obj 0 = ⟨n, fun k ↦ nerveEquiv ((powπ n ⟨k⟩).app _ x)⟩ := by
  have value : (powToNerve n).app _ x = nerveEquiv.symm (tupOf x) :=
    (thinNerve (Tup n)).lift_app _ powToNerve_mono x
  change (incl n).obj (nerveEquiv ((powToNerve n).app _ x)) = _
  rw [value, Equiv.apply_symm_apply]
  rfl

theorem fibObj_segalInv (x : (Pow n) _⦋0⦌) :
    fibObj ((segalInv n).app _ x) = ⟨n, fun k ↦ nerveEquiv ((powπ n ⟨k⟩).app _ x)⟩ := by
  unfold fibObj
  rw [← comp_app_apply, segalInv, pullback.lift_fst, powToTotal_obj]

theorem segal_powToTotal_obj (x : (Fib n) _⦋0⦌) :
    ((powToTotal n).app _ ((segal n).app _ x)).obj 0 = fibObj x := by
  have coords : (fun k : Fin n ↦ nerveEquiv ((powπ n ⟨k⟩).app _ ((segal n).app _ x))) =
      fun k : Fin n ↦ (fibObj x).val k := funext fun k ↦ by
    rw [segal_app x ⟨k⟩, nv, Equiv.apply_symm_apply]
  rw [powToTotal_obj, coords]
  exact obj_eq_of_n _ (fibObj_n x)

theorem ca1_ext {p q : ComposableArrows Obj 1} (source : p.obj 0 = q.obj 0)
    (target : p.obj 1 = q.obj 1)
    (image : Arrow.mk (P.map p.hom) = Arrow.mk (P.map q.hom)) : p = q := by
  obtain ⟨a, b, u, rfl⟩ := ComposableArrows.mk₁_surjective p
  obtain ⟨a', b', v, rfl⟩ := ComposableArrows.mk₁_surjective q
  change a = a' at source
  change b = b' at target
  subst source target
  have uv : u = v := Subtype.ext (arrow_eq (p := P.map u) (p' := P.map v) image)
  rw [uv]

instance isIso_segal :
    IsIso (segal n) := by
  have vertices : ∀ (arr : (Fib n) _⦋1⦌) (j : Fin 2),
      ((segal n ≫ powToTotal n).app _ arr).obj j = fibObj (vtx arr j) := by
    intro arr j
    rw [← segal_powToTotal_obj]
    change _ = ((segal n ≫ powToTotal n).app _ (vtx arr j)).obj 0
    rw [vtx_app]
    rfl
  refine ⟨segalInv n, ?_, ?_⟩
  · refine pullback.hom_ext ?onTotal (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.id_comp, segalInv, pullback.lift_fst]
    refine nerve_hom_ext fun arr ↦ ca1_ext ?_ ?_ ?_
    · rw [vertices, fibObj_vtx]
    · rw [vertices, fibObj_vtx]
    · exact Eq.trans (b := Arrow.mk (𝟙 (FinPointed.of n))) rfl (fib_edge arr).symm
  · refine (thinPow n).sep _ _ fun x ↦ pi_vertex_ext fun k ↦ ?_
    rw [comp_app_apply (segalInv n) (segal n), segal_app, fibObj_segalInv]
    change nv (Obj.val ⟨n, _⟩ k.down) = _
    rw [Obj.val, dif_pos k.down.isLt]
    refine nerveEquiv.symm_apply_apply _

theorem pr_push_proj (a : Obj) {m : ℕ} (f : FinPointed.of a.n ⟶ FinPointed.of m) (k : Fin n)
    (isProj : Arrow.mk f = Arrow.mk (FinPointed.proj n k)) :
    Pr.obj (pushObj a f) = a.val k := by
  obtain ⟨sourceEq, targetEq, mapEq⟩ := (Arrow.mk_eq_mk_iff _ _).1 isProj
  obtain ⟨na, c⟩ := a
  change na = n at sourceEq
  change m = 1 at targetEq
  subst sourceEq targetEq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at mapEq
  subst mapEq
  have projAp : ∀ l, ap (FinPointed.proj na k) l = if l = k then some 0 else none :=
    fun _ ↦ rfl
  change decide (∀ j : Fin 1,
      decide (∀ l, ap (FinPointed.proj na k) l = some j → c l = true) = true) =
    if inside : (k : ℕ) < na then c ⟨k, inside⟩ else true
  rw [dif_pos k.isLt]
  simp only [projAp, Fin.forall_fin_one, Fin.eta]
  cases entry : c k <;> simp [entry]

theorem product_δ_zero {a b : Obj} (u : a ⟶ b) :
    product.app _ (total.δ 0 (edge u)) = nv (Pr.obj b) :=
  ComposableArrows.ext₀ rfl

theorem inert_target (k : Fin n) (a : Obj) (arr : total _⦋1⦌)
    (source : total.δ 1 arr = ComposableArrows.mk₀ a)
    (inert : proj.app _ arr = finPointedInertEdge n k)
    (cocart : IsCocartesianEdge proj arr) :
    product.app _ (total.δ 0 arr) = nv (a.val k) := by
  obtain ⟨a', b, u, rfl⟩ := ComposableArrows.mk₁_surjective arr
  have sameSource : a' = a := congrArg (fun z : ComposableArrows Obj 0 ↦ z.obj 0) source
  subst sameSource
  rw [product_δ_zero, pr_target u cocart]
  refine congrArg nv (pr_push_proj _ _ k ?_)
  exact congrArg (fun z : finPointedNerve.{0} _⦋1⦌ ↦ Arrow.mk z.down.hom)
    ((proj_edge u).symm.trans inert)

theorem segal_inert (k : Fin n) (x : (Fib n) _⦋0⦌) (arr : total _⦋1⦌)
    (source : total.δ 1 arr =
      (pullback.fst proj (const (X := Δ[0]) (finPointedNerveVertex n))).app _ x)
    (inert : proj.app _ arr = finPointedInertEdge n k)
    (cocart : IsCocartesianEdge proj arr) :
    (nerve Bool).VertexIso ((segal n ≫ Pi.π _ ⟨k⟩).app _ x)
      (product.app _ (total.δ 0 arr)) := by
  rw [inert_target k (fibObj x) arr (source.trans (ComposableArrows.ext₀ rfl)) inert cocart,
    comp_app_apply]
  erw [segal_app]
  exact ⟨Iso.refl _⟩

theorem stdSimplex_one_mono (arr : (Δ[1] : SSet.{0}) _⦋1⦌) :
    stdSimplex.obj₀Equiv (vtx arr 0) ≤ stdSimplex.obj₀Equiv (vtx arr 1) :=
  OrderHom.monotone (stdSimplex.asOrderHom arr) (Fin.zero_le _)

/-- The poset `Cⁿ × [1]` on which the transport homotopy is defined. -/
def TrIdx (m : ℕ) : Type :=
  Tup m × Fin 2

instance (n : ℕ) : PartialOrder (TrIdx n) := inferInstanceAs (PartialOrder (Tup n × Fin 2))

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel.Model

open NerveTools ThinTools

variable {n : ℕ}

/-- Object part of the transport homotopy: at time `0` the tuple `v` is sent to `(⟨n⟩, v)`, and at
time `1` to its pushforward `ρᵏ_! (⟨n⟩, v)`. -/
def trObj (k : Fin n) : TrIdx n → Obj
  | Prod.mk v ⟨0, _⟩ => ⟨n, v⟩
  | Prod.mk v ⟨_ + 1, _⟩ => pushObj ⟨n, v⟩ (FinPointed.proj n k)

theorem good01 (k : Fin n) {v w : Tup n} (vw : v ≤ w) :
    Good ⟨n, v⟩ (pushObj ⟨n, w⟩ (FinPointed.proj n k)) (FinPointed.proj n k) :=
  fun _ above ↦ decide_eq_true fun l hit ↦ Bool.le_iff_imp.1 (vw l) (above l hit)

theorem good11 (k : Fin n) {v w : Tup n} (vw : v ≤ w) :
    Good (pushObj ⟨n, v⟩ (FinPointed.proj n k)) (pushObj ⟨n, w⟩ (FinPointed.proj n k)) (𝟙 _) :=
  fun j above ↦ decide_eq_true fun l hit ↦
    Bool.le_iff_imp.1 (vw l) (of_decide_eq_true (above j rfl) l hit)

/-- Morphism part of the transport homotopy. -/
def trHom (k : Fin n) : ∀ a b : TrIdx n, a ≤ b → (trObj k a ⟶ trObj k b)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, ab => (incl n).map (homOfLE ab.1)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨_ + 1, _⟩, ab => ⟨FinPointed.proj n k, good01 k ab.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, ab =>
    absurd (Fin.le_def.1 ab.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, ab => ⟨𝟙 _, good11 k ab.1⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel.Model

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

variable {n : ℕ}

/-- Transport along `ρᵏ`, as a functor `Cⁿ × [1] ⥤ C^{×,Fin∗}`. -/
def trFun (k : Fin n) : TrIdx n ⥤ Obj where
  obj := trObj k
  map ab := trHom k _ _ (leOfHom ab)
  map_id a := by
    rcases a with ⟨v, ⟨_ | _, _⟩⟩ <;> rfl
  map_comp {a b c} ab bc := by
    rcases a with ⟨v, ⟨_ | _, _⟩⟩ <;> rcases b with ⟨w, ⟨_ | _, _⟩⟩ <;>
      rcases c with ⟨z, ⟨_ | _, _⟩⟩
    all_goals first
      | refine Subtype.ext (Category.id_comp _).symm
      | refine Subtype.ext (Category.comp_id _).symm
      | exact absurd (Fin.le_def.1 (leOfHom ab).2) (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom bc).2) (Nat.not_succ_le_zero _)

/-- The element `(segal x, t)` of `Cⁿ × [1]` attached to a vertex `(x, t)`. -/
def trVertex (xt : (Fib n ⊗ Δ[1]) _⦋0⦌) : TrIdx n :=
  (tupOf ((segal n).app _ xt.1), stdSimplex.obj₀Equiv xt.2)

theorem tr_mono (arr : (Fib n ⊗ Δ[1]) _⦋1⦌) :
    (thinNerve (TrIdx n)).R (nerveEquiv.symm (trVertex (vtx arr 0)))
      (nerveEquiv.symm (trVertex (vtx arr 1))) := by
  refine (thinNerve_R_iff _ _).2 ⟨fun k ↦ ?_, stdSimplex_one_mono arr.2⟩
  have coord := (thinNerve Bool).rel_app (powπ n ⟨k⟩) ((segal n).app _ arr.1)
  rw [← vtx_app, ← vtx_app] at coord
  exact coord

/-- The transport homotopy `C^{×,⟨n⟩} × Δ¹ ⟶ C^{×,Fin∗}` along `ρᵏ`. -/
noncomputable def transport (n : ℕ) (k : Fin n) : Fib n ⊗ Δ[1] ⟶ total :=
  (thinNerve (TrIdx n)).lift (fun xt ↦ nerveEquiv.symm (trVertex xt)) tr_mono ≫
    nerveMap (trFun k)

theorem segal_powToTotal :
    segal n ≫ powToTotal n = pullback.fst _ _ := by
  have vertices : ∀ (arr : (Fib n) _⦋1⦌) (j : Fin 2),
      ((segal n ≫ powToTotal n).app _ arr).obj j = fibObj (vtx arr j) := by
    intro arr j
    rw [← segal_powToTotal_obj (vtx arr j)]
    change _ = ((segal n ≫ powToTotal n).app _ (vtx arr j)).obj 0
    rw [vtx_app]
    rfl
  refine nerve_hom_ext fun arr ↦ ca1_ext ?_ ?_ ?_
  · exact (vertices arr 0).trans (fibObj_vtx arr 0)
  · exact (vertices arr 1).trans (fibObj_vtx arr 1)
  · exact Eq.trans (b := Arrow.mk (𝟙 (FinPointed.of n))) rfl (fib_edge arr).symm

/-- The inclusion of `Cᵐ` at time `0`. -/
def trι₀ (m : ℕ) : Tup m ⥤ TrIdx m :=
  (show Monotone fun v : Tup m ↦ ((v, 0) : TrIdx m) from fun _ _ vw ↦ ⟨vw, le_rfl⟩).functor

theorem transport_zero (k : Fin n) :
    lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport n k =
      pullback.fst _ _ := by
  have atZero : lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (thinNerve (TrIdx n)).lift (fun xt ↦ nerveEquiv.symm (trVertex xt)) tr_mono =
      segal n ≫ powToNerve n ≫ nerveMap (trι₀ n) := by
    refine (thinNerve (TrIdx n)).sep _ _ fun x ↦ ?_
    apply nerveEquiv.injective
    have powValue : (powToNerve n).app _ ((segal n).app _ x) =
        nerveEquiv.symm (tupOf ((segal n).app _ x)) :=
      (thinNerve (Tup n)).lift_app _ powToNerve_mono ((segal n).app _ x)
    have liftValue := (thinNerve (TrIdx n)).lift_app
      (fun xt ↦ nerveEquiv.symm (trVertex xt)) tr_mono
      ((lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 0))).app _ x)
    rw [comp_app_apply, liftValue, Equiv.apply_symm_apply, comp_app_apply, comp_app_apply,
      powValue]
    change (tupOf ((segal n).app _ x), stdSimplex.obj₀Equiv ((const _).app _ x)) =
      (trι₀ n).obj (nerveEquiv (nerveEquiv.symm (tupOf ((segal n).app _ x))))
    rw [const_app_zero]
    iterate 2 rw [Equiv.apply_symm_apply]
    rfl
  rw [transport, ← Category.assoc, atZero]
  exact segal_powToTotal

theorem ca1_ext' {E : Type} [Category.{0} E] {p q : ComposableArrows E 1}
    (arrows : Arrow.mk p.hom = Arrow.mk q.hom) : p = q := by
  obtain ⟨source, target, mapEq⟩ := (Arrow.mk_eq_mk_iff _ _).1 arrows
  exact ComposableArrows.ext₁ source target mapEq

theorem trFun_P_arrow (k : Fin n) (a b : TrIdx n) (ab : a ≤ b) :
    Arrow.mk (P.map ((trFun k).map (homOfLE ab))) =
      Arrow.mk ((ComposableArrows.mk₁ (FinPointed.proj n k)).map (homOfLE ab.2)) := by
  have loop : ∀ (r : Fin 2) (rr : r ≤ r), homOfLE rr = 𝟙 r := fun _ _ ↦ rfl
  obtain ⟨v, s⟩ := a
  obtain ⟨w, t⟩ := b
  fin_cases s <;> fin_cases t
  · exact congrArg Arrow.mk (by rw [loop, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 ab.2) (Nat.not_succ_le_zero _)
  · exact congrArg Arrow.mk (by rw [loop, CategoryTheory.Functor.map_id]; rfl)

theorem transport_proj (k : Fin n) :
    transport n k ≫ proj = snd _ _ ≫ SSet.yonedaEquiv.symm (finPointedInertEdge n k) := by
  -- Maps into the lifted nerve may be compared after lowering the universe.
  have cancel_down : ∀ {S : SSet.{0}} (p q : S ⟶ finPointedNerve.{0}),
      p ≫ down (nerve FinPointed) = q ≫ down _ → p = q := fun p q lowered ↦ by
    simpa only [Category.assoc, down_up, Category.comp_id] using congrArg (· ≫ up _) lowered
  refine cancel_down _ _ (nerve_hom_ext fun arr ↦ ca1_ext' ?_)
  exact trFun_P_arrow k _ _ ((thinNerve_R_iff _ _).1 (tr_mono arr))

theorem transport_cocartesian (k : Fin n) (y : (Fib n) _⦋0⦌) :
    IsCocartesianEdge proj (SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ transport n k)) := by
  have ends (t : Fin 2) : trVertex (vtx (SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]))) t) =
      (tupOf ((segal n).app _ y), t) := by
    rw [vtx_yonedaEquiv]
    exact Prod.ext (congrArg (fun z ↦ tupOf ((segal n).app _ z))
      (const_app_zero (S := Δ[1]) y (stdSimplex.obj₀Equiv.symm t)))
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply t)
  have isPush : SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ transport n k) =
      edge (pushHom ⟨n, tupOf ((segal n).app _ y)⟩ (FinPointed.proj n k)) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_ext ?_ ?_ ?_
    · change trObj k (trVertex (vtx (SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]))) 0)) = _
      rw [ends]
      rfl
    · change trObj k (trVertex (vtx (SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]))) 1)) = _
      rw [ends]
      rfl
    · exact (trFun_P_arrow k _ _ ((thinNerve_R_iff _ _).1 (tr_mono _))).trans rfl
  rw [isPush]
  exact isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ _ (isStrongCocart_pushHom _ _))

theorem segal_transport (k : Fin n) :
    segal n ≫ Pi.π _ ⟨k⟩ =
      lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport n k ≫ product := by
  refine (thinNerve Bool).sep _ _ fun x ↦ ?_
  apply nerveEquiv.injective
  have atOne : trVertex ((lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 1))).app _ x) =
      (tupOf ((segal n).app _ x), 1) :=
    Prod.ext rfl <|
      (congrArg stdSimplex.obj₀Equiv (const_app_zero (S := Fib n) _ x)).trans <|
        stdSimplex.obj₀Equiv.apply_symm_apply 1
  have liftValue := (thinNerve (TrIdx n)).lift_app
    (fun xt ↦ nerveEquiv.symm (trVertex xt)) tr_mono
    ((lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 1))).app _ x)
  change nerveEquiv ((powπ n ⟨k⟩).app _ ((segal n).app _ x)) = Pr.obj (trObj k (nerveEquiv
    (((thinNerve (TrIdx n)).lift (fun xt ↦ nerveEquiv.symm (trVertex xt)) tr_mono).app _
      ((lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 1))).app _ x))))
  rw [liftValue, Equiv.apply_symm_apply, atOne]
  change _ = Pr.obj (pushObj ⟨n, tupOf ((segal n).app _ x)⟩ (FinPointed.proj n k))
  rw [pr_push_proj _ _ k rfl, Obj.val, dif_pos k.isLt]
  rfl

theorem pr_obj_of_n_one (a : Obj) (single : a.n = 1) : Pr.obj a = a.val 0 := by
  obtain ⟨m, c⟩ := a
  change m = 1 at single
  subst single
  change decide (∀ j, c j = true) = if inside : 0 < 1 then c ⟨0, inside⟩ else true
  rw [dif_pos Nat.one_pos]
  cases entry : c 0 <;> simp [Fin.forall_fin_one, entry]

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel.Model

open NerveTools ThinTools

/-- What is needed to build a transport square over a based map `α : ⟨n⟩ ⟶ ⟨m⟩` with parameters in
a preorder `J`: a monotone family `s` of `n`-tuples and a monotone family `t` of `m`-tuples, such
that `α` underlies a morphism `s a ⟶ t b` whenever `a ≤ b`. -/
structure TrData (J : Type) [Preorder J] where
  /-- The length of the source tuples. -/
  n : ℕ
  /-- The length of the target tuples. -/
  m : ℕ
  /-- The based map over which the square lies. -/
  (α : FinPointed.of n ⟶ FinPointed.of m)
  /-- The family of tuples over `⟨n⟩`. -/
  s : J → Tup n
  /-- The family of tuples over `⟨m⟩`. -/
  t : J → Tup m
  s_mono : Monotone s
  t_mono : Monotone t
  good : ∀ a b, a ≤ b → Good ⟨n, s a⟩ ⟨m, t b⟩ α

variable {J : Type} [Preorder J] (sq : TrData J)

/-- The product `K × [1]`, which indexes a transport square. -/
def GIdx (K : Type) : Type :=
  K × Fin 2

instance (I : Type) [Preorder I] : Preorder (GIdx I) := inferInstanceAs (Preorder (I × Fin 2))

/-- Object part of the transport square: `(⟨n⟩, s a)` at `(a, 0)` and `(⟨m⟩, t a)` at `(a, 1)`. -/
def gObj : GIdx J → Obj
  | Prod.mk a ⟨0, _⟩ => ⟨sq.n, sq.s a⟩
  | Prod.mk a ⟨_ + 1, _⟩ => ⟨sq.m, sq.t a⟩

/-- Morphism part of the transport square. -/
def gHom : ∀ x y : GIdx J, x ≤ y → (gObj sq x ⟶ gObj sq y)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, xy => (incl sq.n).map (homOfLE (sq.s_mono xy.1))
  | Prod.mk a ⟨0, _⟩, Prod.mk b ⟨_ + 1, _⟩, xy => ⟨sq.α, sq.good a b xy.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, xy =>
    absurd (Fin.le_def.1 xy.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, xy => (incl sq.m).map (homOfLE (sq.t_mono xy.1))

/-- The functor `J × [1] ⥤ Bool^{×,Fin∗}` given by a transport square. -/
def gFun : GIdx J ⥤ Obj where
  obj := gObj sq
  map xy := gHom sq _ _ (leOfHom xy)
  map_id x := by
    rcases x with ⟨a, ⟨_ | _, _⟩⟩ <;> rfl
  map_comp {x y z} xy yz := by
    rcases x with ⟨a, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨b, ⟨_ | _, _⟩⟩ <;>
      rcases z with ⟨c, ⟨_ | _, _⟩⟩
    all_goals first
      | refine Subtype.ext (Category.id_comp _).symm
      | refine Subtype.ext (Category.comp_id _).symm
      | exact absurd (Fin.le_def.1 (leOfHom xy).2) (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom yz).2) (Nat.not_succ_le_zero _)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel.Model

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

variable {I : Type} [Preorder I] (d : TrData I)

/-- If the target of a morphism lies below the transport of its source, then the morphism is
strongly coCartesian. -/
theorem isStrongCocart_of_le {a b : Obj} (u : a ⟶ b)
    (below : ∀ j, b.c j = true → ∀ l, ap u.1 l = some j → a.c l = true) :
    IsStrongCocart P u := by
  intro z v γ factor
  refine ⟨⟨γ, fun k holds ↦ v.2 k fun l hit ↦ ?_⟩, ⟨Subtype.ext factor, rfl⟩,
    fun _ other ↦ Subtype.ext other.2⟩
  have through : (P.map v).hom.toFun (some l) = γ.hom.toFun (ap u.1 l) := by
    rw [← factor]
    rfl
  change (P.map v).hom.toFun (some l) = some k at hit
  rw [through] at hit
  cases step : ap u.1 l with
  | none =>
    rw [step] at hit
    have impossible : (none : Option (Fin z.n)) = some k := γ.hom.map_point.symm.trans hit
    cases impossible
  | some j =>
    rw [step] at hit
    exact below j (holds j hit) l step

/-- The element `(φ a, t)` of `I × [1]` attached to a vertex `(a, t)`. -/
def gVertex {A : SSet.{0}} (φ : A ⟶ nerve I) (xt : (A ⊗ Δ[1]) _⦋0⦌) : GIdx I :=
  (nerveEquiv (φ.app _ xt.1), stdSimplex.obj₀Equiv xt.2)

theorem g_mono {A : SSet.{0}} (φ : A ⟶ nerve I) (arr : (A ⊗ Δ[1]) _⦋1⦌) :
    (thinNerve (GIdx I)).R (nerveEquiv.symm (gVertex φ (vtx arr 0)))
      (nerveEquiv.symm (gVertex φ (vtx arr 1))) := by
  refine (thinNerve_R_iff _ _).2 ⟨?_, stdSimplex_one_mono arr.2⟩
  exact (thinNerve I).rel_app φ arr.1

/-- Every map `φ : A ⟶ N(I)` pulls a transport square back to a homotopy
`A × Δ[1] ⟶ Bool^{×,Fin∗}`. -/
def gTransport {A : SSet.{0}}
    (φ : A ⟶ nerve I) : A ⊗ Δ[1] ⟶ total :=
  (thinNerve (GIdx I)).lift (fun xt ↦ nerveEquiv.symm (gVertex φ xt)) (g_mono φ) ≫
    nerveMap (gFun d)

/-- The inclusion of `I` into `I × [1]` at height `t`. -/
def gι (t : Fin 2) : I ⥤ GIdx I :=
  (show Monotone fun a : I ↦ ((a, t) : GIdx I) from fun _ _ ab ↦ ⟨ab, le_rfl⟩).functor

variable {A : SSet.{0}} (φ : A ⟶ nerve I)

theorem gTransport_end (t : Fin 2) :
    lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm t)) ≫ gTransport d φ =
      φ ≫ nerveMap (gι t ⋙ gFun d) := by
  -- Both sides factor through the thin nerve of `I × [1]`, where vertices decide equality.
  have atHeight : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm t)) ≫
      (thinNerve (GIdx I)).lift (fun xt ↦ nerveEquiv.symm (gVertex φ xt)) (g_mono φ) =
      φ ≫ nerveMap (gι t) := by
    refine (thinNerve (GIdx I)).sep _ _ fun x ↦ ?_
    apply nerveEquiv.injective
    have liftValue := (thinNerve (GIdx I)).lift_app (fun xt ↦ nerveEquiv.symm (gVertex φ xt))
      (g_mono φ) ((lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm t))).app _ x)
    rw [comp_app_apply, liftValue, Equiv.apply_symm_apply, comp_app_apply]
    change (nerveEquiv (φ.app _ x), stdSimplex.obj₀Equiv ((const _).app _ x)) =
      (gι t).obj (nerveEquiv (φ.app _ x))
    rw [const_app_zero]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [gTransport, ← Category.assoc, atHeight, Category.assoc]
  rfl

theorem gFun_P_arrow (x y : GIdx I) (xy : x ≤ y) :
    Arrow.mk (P.map ((gFun d).map (homOfLE xy))) =
      Arrow.mk ((ComposableArrows.mk₁ d.α).map (homOfLE xy.2)) := by
  have loop : ∀ (r : Fin 2) (rr : r ≤ r), homOfLE rr = 𝟙 r := fun _ _ ↦ rfl
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  fin_cases s <;> fin_cases t
  · exact congrArg Arrow.mk (by rw [loop, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 xy.2) (Nat.not_succ_le_zero _)
  · exact congrArg Arrow.mk (by rw [loop, CategoryTheory.Functor.map_id]; rfl)

theorem gTransport_proj :
    gTransport d φ ≫ proj = snd _ _ ≫
      SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ d.α)) := by
  -- Composing with `down` loses no information about maps into the lifted nerve.
  have cancel_down : ∀ {S : SSet.{0}} (p q : S ⟶ finPointedNerve.{0}),
      p ≫ down (nerve FinPointed) = q ≫ down _ → p = q := by
    intro S p q lowered
    simpa only [Category.assoc, down_up, Category.comp_id] using congrArg (· ≫ up _) lowered
  refine cancel_down _ _ (nerve_hom_ext fun arr ↦ ca1_ext' ?_)
  exact gFun_P_arrow d _ _ ((thinNerve_R_iff _ _).1 (g_mono φ arr))

theorem gTransport_cocartesian
    (vert : ∀ a : I, IsStrongCocart P
      ((gFun d).map (homOfLE (show ((a, 0) : GIdx I) ≤ (a, 1) from ⟨le_rfl, Fin.zero_le _⟩))))
    (x : A _⦋0⦌) :
    IsCocartesianEdge proj
      (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ gTransport d φ)) := by
  have ends (t : Fin 2) : gVertex φ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) t) =
      (nerveEquiv (φ.app _ x), t) := by
    have stays : (const x : Δ[1] ⟶ A).app _ (stdSimplex.obj₀Equiv.symm t) = x :=
      const_app_zero _ _
    rw [vtx_yonedaEquiv]
    exact Prod.ext (congrArg (fun y : A _⦋0⦌ ↦ nerveEquiv (φ.app _ y)) stays)
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply t)
  -- Over `x` the homotopy runs along the vertical edge of the square at `φ x`.
  have isVertical : SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ gTransport d φ) =
      edge ((gFun d).map (homOfLE (show ((nerveEquiv (φ.app _ x), 0) : GIdx I) ≤
        (nerveEquiv (φ.app _ x), 1) from ⟨le_rfl, Fin.zero_le _⟩))) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_ext ?_ ?_ ?_
    · change gObj d (gVertex φ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) 0)) = _
      rw [ends]
      rfl
    · change gObj d (gVertex φ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) 1)) = _
      rw [ends]
      rfl
    · exact (gFun_P_arrow d _ _ ((thinNerve_R_iff _ _).1 (g_mono φ _))).trans rfl
  rw [isVertical]
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (vert _))

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

theorem and_mono {p q r s : Bool} (pq : p ≤ q) (rs : r ≤ s) : (p && r) ≤ (q && s) := by
  cases p <;> cases q <;> cases r <;> cases s <;> revert pq rs <;> decide

instance boolMonoidal :
    MonoidalCategory Bool where
  tensorObj x y := x && y
  whiskerLeft x _ _ g := homOfLE (and_mono le_rfl (leOfHom g))
  whiskerRight g z := homOfLE (and_mono (leOfHom g) le_rfl)
  tensorHom g k := homOfLE (and_mono (leOfHom g) (leOfHom k))
  tensorUnit := true
  associator x y z := eqToIso (Bool.and_assoc x y z)
  leftUnitor x := eqToIso (Bool.true_and x)
  rightUnitor x := eqToIso (Bool.and_true x)
  tensorHom_def := fun _ _ ↦ Subsingleton.elim _ _
  id_tensorHom_id := fun _ _ ↦ Subsingleton.elim _ _
  tensorHom_comp_tensorHom := fun _ _ _ _ ↦ Subsingleton.elim _ _
  whiskerLeft_id := fun _ _ ↦ Subsingleton.elim _ _
  id_whiskerRight := fun _ _ ↦ Subsingleton.elim _ _
  associator_naturality := fun _ _ _ ↦ Subsingleton.elim _ _
  leftUnitor_naturality := fun _ ↦ Subsingleton.elim _ _
  rightUnitor_naturality := fun _ ↦ Subsingleton.elim _ _
  pentagon := fun _ _ _ _ ↦ Subsingleton.elim _ _
  triangle := fun _ _ ↦ Subsingleton.elim _ _

instance boolSymmetric :
    SymmetricCategory Bool where
  braiding x y := eqToIso (Bool.and_comm x y)
  braiding_naturality_right := fun _ _ _ _ ↦ Subsingleton.elim _ _
  braiding_naturality_left := fun _ _ ↦ Subsingleton.elim _ _
  hexagon_forward := fun _ _ _ ↦ Subsingleton.elim _ _
  hexagon_reverse := fun _ _ _ ↦ Subsingleton.elim _ _
  symmetry := fun _ _ ↦ Subsingleton.elim _ _

instance : CategoryWithWeakEquivalences Bool := ⟨isomorphisms Bool⟩
instance : CategoryWithCofibrations Bool := ⟨⊤⟩
instance : CategoryWithFibrations Bool := ⟨⊤⟩

theorem cofibration_bool {x y : Bool} (g : x ⟶ y) : Cofibration g := ⟨trivial⟩

/-- The factorization of `g` as the identity of its source (a trivial cofibration) followed by
`g` itself (a fibration). -/
def boolFactTrivCof {x y : Bool} (g : x ⟶ y) :
    (trivialCofibrations Bool).MapFactorizationData (fibrations Bool) g where
  Z := x
  i := 𝟙 x
  p := g
  hi := ⟨trivial, (isomorphisms Bool).id_mem x⟩
  hp := trivial

/-- The factorization of `g` as `g` itself (a cofibration) followed by the identity of its target
(a trivial fibration). -/
def boolFactCof {x y : Bool} (g : x ⟶ y) :
    (cofibrations Bool).MapFactorizationData (trivialFibrations Bool) g where
  Z := y
  i := g
  p := 𝟙 y
  hi := trivial
  hp := ⟨trivial, (isomorphisms Bool).id_mem y⟩

/-- `Bool` with its trivial model structure: all maps are both cofibrations and fibrations, and
only the isomorphisms are weak equivalences. -/
instance boolModelCategory :
    ModelCategory Bool where
  cm2 := by
    change (isomorphisms Bool).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (isomorphisms Bool).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a j q _ hj _ := by
    have : IsIso j := hj.1
    infer_instance
  cm4b j q _ _ hq := by
    have : IsIso q := hq.1
    infer_instance
  cm5a := ⟨fun g ↦ ⟨boolFactTrivCof g⟩⟩
  cm5b := ⟨fun g ↦ ⟨boolFactCof g⟩⟩

theorem bool_isIso_ι_of_isIso {x y z w : Bool} (g : x ⟶ y) (k : z ⟶ w)
    (either : IsIso g ∨ IsIso k) :
    IsIso (Functor.PushoutObjObj.ofHasPushout (curriedTensor Bool) g k).ι := by
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor Bool) g k
  obtain isoG | isoK := either
  · have := po.isPushout.isIso_inr_of_isIso
    have : IsIso (po.inr ≫ po.ι) := by
      rw [po.inr_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left po.inr po.ι
  · have := po.isPushout.isIso_inl_of_isIso
    have : IsIso (po.inl ≫ po.ι) := by
      rw [po.inl_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left po.inl po.ι

instance boolMonoidalModel : MonoidalModelCategory Bool := ⟨fun _ _ _ _ g k _ _ ↦
  ⟨cofibration_bool _, fun triv ↦
    ⟨bool_isIso_ι_of_isIso g k (triv.imp (fun w ↦ w.1) (fun w ↦ w.1))⟩⟩⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

/-- An object over `⟨1⟩` is determined by its product. -/
theorem obj_one_ext {a b : Obj} (lenA : a.n = 1) (lenB : b.n = 1)
    (same : Pr.obj a = Pr.obj b) : a = b := by
  obtain ⟨k, s⟩ := a
  obtain ⟨l, t⟩ := b
  change k = 1 at lenA
  change l = 1 at lenB
  subst lenA lenB
  have prS := pr_obj_of_n_one ⟨1, s⟩ rfl
  have prT := pr_obj_of_n_one ⟨1, t⟩ rfl
  have entry : s 0 = t 0 := by
    have values := prS.symm.trans (same.trans prT)
    simpa [Obj.val] using values
  have tuples : s = t := by
    funext i
    fin_cases i
    exact entry
  rw [tuples]

theorem proj_ap (m : ℕ) (j l : Fin m) :
    ap (FinPointed.proj m j) l = if l = j then some 0 else none := rfl

theorem proj_comp_ap {m n : ℕ} (γ : FinPointed.of m ⟶ FinPointed.of n) (i : Fin n) (x : Fin m)
    (hit : ap (γ ≫ FinPointed.proj n i) x = some 0) : ap γ x = some i := by
  rw [ap_comp] at hit
  cases step : ap γ x with
  | none =>
    rw [step, ap_none] at hit
    exact absurd hit (by simp)
  | some j =>
    rw [step] at hit
    change (if j = i then some (0 : Fin 1) else none) = some 0 at hit
    split_ifs at hit with ji
    exact congrArg some ji

/-- Relative to `Fin∗`, the object `a` is the product of its components `aₖ`, with projections
the legs `ρᵏ : a ⟶ aₖ`. -/
theorem relProd (a : Obj) :
    IsRelProd P (fun k : Fin a.n ↦ pushHom a (FinPointed.proj a.n k)) := by
  intro y β g over
  have legs : ∀ k, (g k).1 = β ≫ FinPointed.proj a.n k := over
  have isGood : Good y a β := by
    intro j holds
    have pushed := (g j).2 ⟨0, Nat.one_pos⟩ (fun l hit ↦ holds l (proj_comp_ap β j l
      ((congrArg (fun γ ↦ ap γ l) (legs j)).symm.trans hit)))
    exact of_decide_eq_true pushed j (by rw [proj_ap, if_pos rfl]; rfl)
  refine ⟨⟨β, isGood⟩, ⟨rfl, fun k ↦ Subtype.ext (legs k).symm⟩, ?_⟩
  rintro f ⟨under, -⟩
  exact Subtype.ext under

theorem isCocartesianFibration_proj :
    IsCocartesianFibration proj :=
  ⟨innerFibrations_nerveMap _, fun x g start ↦ cocartesianLift x g start⟩

theorem isInfinityOperad_proj :
    IsInfinityOperad proj := by
  refine ⟨innerFibrations_nerveMap _, fun x g _ start ↦ cocartesianLift x g start, ?_, ?_⟩
  · -- coCartesian edges over the `ρᵏ` exhibit their source as a relative product
    intro m x e overM legs
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
    have len : a.n = m := congrArg (fun v : finPointedNerve.{0} _⦋0⦌ ↦ v.down.obj 0) overM
    subst len
    have isPush : e = fun k ↦ edge (pushHom a (FinPointed.proj a.n k)) := by
      funext k
      obtain ⟨source, over, cocart⟩ := legs k
      obtain ⟨b, z, u, isEdge⟩ := ComposableArrows.mk₁_surjective (e k)
      rw [isEdge] at source over cocart ⊢
      have ba : b = a := congrArg (fun v : ComposableArrows Obj 0 ↦ v.obj 0) source
      subst ba
      have over' := (proj_edge u).symm.trans over
      have arrows : Arrow.mk (P.map u) = Arrow.mk (FinPointed.proj b.n k) :=
        congrArg (fun v : finPointedNerve.{0} _⦋1⦌ ↦ Arrow.mk v.down.hom) over'
      have lenZ : z.n = 1 :=
        congrArg (fun v : finPointedNerve.{0} _⦋1⦌ ↦ v.down.obj 1) over
      have target : z = pushObj b (FinPointed.proj b.n k) := by
        refine obj_one_ext lenZ rfl ?_
        rw [pr_target u cocart, pr_push_proj b (P.map u) k arrows, pr_push_proj b _ k rfl]
      exact ca1_ext rfl target (arrows.trans rfl)
    rw [isPush]
    exact isDiscreteRelativeLimit_nerve P _ (relProd a)
  · -- every family of objects over `⟨1⟩` comes from an object over `⟨m⟩`
    intro m c overOne
    let b : Obj := ⟨m, fun k ↦ Pr.obj ((c k).obj 0)⟩
    refine ⟨ComposableArrows.mk₀ b, fun k ↦ edge (pushHom b (FinPointed.proj m k)), rfl,
      fun k ↦ ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ ?_, proj_edge _,
        isCocartesianEdge_comp_up _ _
          (isCocartesianEdge_nerveMap _ _ (isStrongCocart_pushHom _ _))⟩⟩
    have single : ((c k).obj 0).n = 1 :=
      congrArg (fun v : finPointedNerve.{0} _⦋0⦌ ↦ v.down.obj 0) (overOne k)
    refine obj_one_ext rfl single ?_
    change Pr.obj (pushObj b (FinPointed.proj m k)) = _
    rw [pr_push_proj b _ k rfl, Obj.val, dif_pos k.isLt]

theorem isSymmetricMonoidal_proj :
    IsSymmetricMonoidalInfinityCategory proj := by
  refine ⟨?_, isInfinityOperad_proj⟩
  exact isCocartesianFibration_proj

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

/-- The comparison map from `N(Bool¹)` to the fibre `C^{×,⟨1⟩}`. -/
def tupToFib :
    nerve (Tup 1) ⟶ Fib 1 :=
  pullback.lift (nerveMap (incl 1))
    (stdSimplex.isTerminalObj₀.from _) (by
      have cancel_down : ∀ {S : SSet.{0}} (p q : S ⟶ finPointedNerve.{0}),
          p ≫ down (nerve FinPointed) = q ≫ down _ → p = q := by
        intro S p q lowered
        simpa only [Category.assoc, down_up, Category.comp_id] using congrArg (· ≫ up _) lowered
      exact cancel_down _ _ (nerve_hom_ext fun arr ↦ rfl))

/-- The comparison map from the fibre `C^{×,⟨1⟩}` back to `N(Bool¹)`. -/
abbrev fibToTup : Fib 1 ⟶ nerve (Tup 1) :=
  segal 1 ≫ powToNerve 1

theorem tupToFib_fst :
    tupToFib ≫ pullback.fst _ _ = nerveMap (incl 1) :=
  pullback.lift_fst _ _ _

theorem fibToTup_fst :
    fibToTup ≫ nerveMap (incl 1) = pullback.fst _ _ := by
  change (segal 1 ≫ powToNerve 1) ≫ nerveMap (incl 1) = _
  rw [Category.assoc]
  exact segal_powToTotal

theorem tupToFib_fibToTup : tupToFib ≫ fibToTup = 𝟙 _ := by
  refine (thinNerve (Tup 1)).sep _ _ fun x ↦ ?_
  apply nerveEquiv.injective
  have underlying : fibObj (tupToFib.app _ x) = ⟨1, x.obj 0⟩ := by
    rw [fibObj]
    rw [← comp_app_apply, tupToFib_fst]
    rfl
  have powValue : (powToNerve 1).app _ ((segal 1).app _ (tupToFib.app _ x)) =
      nerveEquiv.symm (tupOf ((segal 1).app _ (tupToFib.app _ x))) := by
    exact (thinNerve (Tup 1)).lift_app _ powToNerve_mono _
  rw [comp_app_apply, comp_app_apply, powValue, Equiv.apply_symm_apply]
  change _ = x.obj 0
  funext k
  rw [tupOf, segal_app, nv, Equiv.apply_symm_apply, underlying, Obj.val, dif_pos k.isLt]

instance : IsIso tupToFib :=
  ⟨⟨fibToTup, tupToFib_fibToTup, pullback.hom_ext (by
    rw [Category.assoc, tupToFib_fst, Category.id_comp]; exact fibToTup_fst)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

/-- The poset of pairs of one-entry tuples of truth values. -/
def TT : Type := Tup 1 × Tup 1

instance : PartialOrder TT := inferInstanceAs (PartialOrder (Tup 1 × Tup 1))

/-- The pair of one-entry tuples underlying a vertex of `C^{×,⟨1⟩} × C^{×,⟨1⟩}`, that is
`(x, y) ↦ (π x, π y)`. -/
def pairVertex (xy : (Fib 1 ⊗ Fib 1) _⦋0⦌) : TT :=
  (nerveEquiv (fibToTup.app _ xy.1), nerveEquiv (fibToTup.app _ xy.2))

theorem fib_mono (arr : (Fib 1 ⊗ Fib 1) _⦋1⦌) :
    (thinNerve TT).R
      (nerveEquiv.symm (pairVertex (vtx arr 0))) (nerveEquiv.symm (pairVertex (vtx arr 1))) := by
  rw [thinNerve_R_iff]
  exact ⟨(thinNerve (Tup 1)).rel_app fibToTup arr.1, (thinNerve (Tup 1)).rel_app fibToTup arr.2⟩

/-- The map `C × C ⟶ N(Bool¹ × Bool¹)` determined by `pairVertex` on vertices. -/
def ψ :
    Fib 1 ⊗ Fib 1 ⟶ nerve TT :=
  (thinNerve TT).lift (fun w => nerveEquiv.symm (pairVertex w)) fib_mono

/-- Projection of a pair to its first entry, as a functor. -/
def fstFun : TT ⥤ Tup 1 := (show Monotone fun q : TT => q.1 from fun _ _ hq => hq.1).functor

/-- Projection of a pair to its second entry, as a functor. -/
def sndFun : TT ⥤ Tup 1 := (show Monotone fun q : TT => q.2 from fun _ _ hq => hq.2).functor

theorem ψ_fst : ψ ≫ nerveMap fstFun = fst _ _ ≫ fibToTup := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψ]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ψ_snd : ψ ≫ nerveMap sndFun = snd _ _ ≫ fibToTup := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψ]
  erw [(thinNerve TT).lift_app]
  rfl

/-- A pair of singletons `((a), (b))` regarded as the tuple `(a, b)` of length two. -/
def sPair (ab : TT) :
    Tup 2 :=
  ![ab.1 0, ab.2 0]

theorem sPair_mono : Monotone sPair := by
  refine fun p q hpq k => ?_
  fin_cases k
  · exact hpq.1 0
  · exact hpq.2 0

theorem bool_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha
  exact Bool.le_iff_imp.1 h rfl

/-- Transport data over `ρ¹ : ⟨2⟩ ⟶ ⟨1⟩`: the pair `(a, b)` is sent to `a`. -/
def d₀ : TrData TT where
  n := 2
  m := 1
  α := FinPointed.proj 2 0
  s := sPair
  t q := q.1
  s_mono := sPair_mono
  t_mono _ _ hq := hq.1
  good x y hxy k hk := by
    have hx := hk 0 (by fin_cases k; rfl)
    fin_cases k
    exact bool_true_of_le (hxy.1 0) hx

/-- Transport data over `ρ² : ⟨2⟩ ⟶ ⟨1⟩`: the pair `(a, b)` is sent to `b`. -/
def d₁ : TrData TT where
  n := 2
  m := 1
  α := FinPointed.proj 2 1
  s := sPair
  t q := q.2
  s_mono := sPair_mono
  t_mono _ _ hq := hq.2
  good x y hxy k hk := by
    have hx := hk 1 (by fin_cases k; rfl)
    fin_cases k
    exact bool_true_of_le (hxy.2 0) hx

/-- Transport data over the fold map `⟨2⟩ ⟶ ⟨1⟩`: the pair `(a, b)` is sent to `a ∧ b`. -/
def d₂ : TrData TT where
  n := 2
  m := 1
  α := FinPointed.ofPartial (n := 1) (m := 2) (fun _ ↦ some 0)
  s := sPair
  t q := fun _ => q.1 0 && q.2 0
  s_mono := sPair_mono
  t_mono _ _ hq _ := and_mono (hq.1 0) (hq.2 0)
  good x y hxy k hk := by
    have hx₁ := hk 0 (by fin_cases k; rfl)
    have hx₂ := hk 1 (by fin_cases k; rfl)
    have hy₁ := bool_true_of_le (hxy.1 0) hx₁
    have hy₂ := bool_true_of_le (hxy.2 0) hx₂
    change (y.1 0 && y.2 0) = true
    rw [hy₁, hy₂]
    rfl

theorem cocart₀ (v : TT) :
    IsStrongCocart P ((gFun d₀).map
      (homOfLE (show ((v, 0) : GIdx TT) ≤ (v, 1) from ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_le _ fun k holds l hit => ?_
  fin_cases k
  fin_cases l
  · exact holds
  · have miss : ap (FinPointed.proj 2 0) 1 = some 0 := hit
    rw [proj_ap] at miss
    simp at miss

theorem cocart₁ (v : TT) :
    IsStrongCocart P ((gFun d₁).map
      (homOfLE (show ((v, 0) : GIdx TT) ≤ (v, 1) from ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_le _ fun k holds l hit => ?_
  fin_cases k
  fin_cases l
  · have miss : ap (FinPointed.proj 2 1) 0 = some 0 := hit
    rw [proj_ap] at miss
    simp at miss
  · exact holds

theorem cocart₂ (v : TT) :
    IsStrongCocart P ((gFun d₂).map
      (homOfLE (show ((v, 0) : GIdx TT) ≤ (v, 1) from ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_le _ fun k holds l _ => ?_
  have both : (v.1 0 && v.2 0) = true := holds
  rw [Bool.and_eq_true] at both
  obtain ⟨left, right⟩ := both
  fin_cases l
  · exact left
  · exact right

/-- Conjunction `(a, b) ↦ a ∧ b` of truth-value singletons, as a functor. -/
def tensFun :
    TT ⥤ Tup 1 :=
  d₂.t_mono.functor

/-- The tensor functor `⊗ : C × C ⟶ C` belonging to `Bool^{×,Fin∗}`, with its three
coCartesian transports. -/
def tensorFunctor :
    TensorFunctor proj where
  pair :=
    ψ ≫ nerveMap (gι 0 ⋙ gFun d₀)
  tensor := ψ ≫ (nerveMap tensFun ≫ tupToFib)
  transport_fst :=
    ⟨gTransport d₀ ψ,
      gTransport_end d₀ ψ 0,
      by
        rw [gTransport_end]
        change ψ ≫ (nerveMap fstFun ≫ nerveMap (incl 1)) = _
        rw [← Category.assoc ψ, ψ_fst, Category.assoc, fibToTup_fst],
      gTransport_proj d₀ ψ,
      gTransport_cocartesian d₀ ψ cocart₀⟩
  transport_snd :=
    ⟨gTransport d₁ ψ,
      gTransport_end d₁ ψ 0,
      by
        rw [gTransport_end]
        change ψ ≫ (nerveMap sndFun ≫ nerveMap (incl 1)) = _
        rw [← Category.assoc ψ, ψ_snd, Category.assoc, fibToTup_fst],
      gTransport_proj d₁ ψ,
      gTransport_cocartesian d₁ ψ cocart₁⟩
  transport_tensor :=
    ⟨gTransport d₂ ψ,
      gTransport_end d₂ ψ 0,
      by
        rw [gTransport_end]
        change ψ ≫ (nerveMap tensFun ≫ nerveMap (incl 1)) = _
        rw [Category.assoc ψ, Category.assoc _ tupToFib, tupToFib_fst],
      gTransport_proj d₂ ψ,
      gTransport_cocartesian d₂ ψ cocart₂⟩

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open Simplicial

open Model NerveTools ThinTools

/-- Maps of simplicial sets preserve invertible edges. -/
theorem isInvertibleEdge_map {S T : SSet.{0}} {a : S _⦋1⦌}
    (invertible : S.IsInvertibleEdge a) (φ : S ⟶ T) :
    T.IsInvertibleEdge (φ.app _ a) := by
  obtain ⟨I⟩ := invertible
  exact ⟨(I.map φ).ofEq rfl⟩

/-- In the nerve of a category, an edge given by an isomorphism is invertible. -/
theorem isInvertibleEdge_nerve {D : Type} [Category.{0} D]
    (a : (nerve D) _⦋1⦌) (isoA : IsIso (a.map' 0 1)) :
    (nerve D).IsInvertibleEdge a := by
  let φ := a.map' 0 1
  have there : Nonempty (Edge.CompStruct (nerve.edgeMk φ) (nerve.edgeMk (inv φ))
      (nerve.edgeMk (𝟙 _))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id φ)
  have back : Nonempty (Edge.CompStruct (nerve.edgeMk (inv φ)) (nerve.edgeMk φ)
      (nerve.edgeMk (𝟙 _))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id φ)
  rw [nerve.edgeMk_id] at there back
  obtain ⟨σ⟩ := there
  obtain ⟨τ⟩ := back
  exact ⟨Edge.InvStruct.ofEq ⟨nerve.edgeMk (inv φ), σ, τ⟩ (ComposableArrows.mk₁_hom a)⟩

/-- The full subcategory of cofibrant objects of `Bool`; every object belongs to it. -/
abbrev BoolC : Type :=
  ObjectProperty.FullSubcategory fun b : Bool ↦ IsCofibrant b

/-- The functor taking a truth value `b` to the singleton `(b)`. -/
def constFun : Bool ⥤ Tup 1 :=
  (show Monotone fun b : Bool => (fun _ => b : Tup 1) from fun _ _ hb _ => hb).functor

/-- The functor taking a singleton `(b)` to its entry `b`. -/
def evalFun : Tup 1 ⥤ Bool := (show Monotone fun x : Tup 1 => x 0 from fun _ _ hx => hx 0).functor

/-- The functor `Bool^c ⥤ Bool¹` whose nerve is `N(Bool^c) ⟶ N(Bool¹)`. -/
def locFun :
    BoolC ⥤ Tup 1 :=
  ObjectProperty.ι _ ⋙ constFun

/-- The functor `Bool¹ ⥤ Bool^c` whose nerve is `N(Bool¹) ⟶ N(Bool^c)`. -/
def locInv :
    Tup 1 ⥤ BoolC :=
  ObjectProperty.lift _ evalFun (fun _ ↦ cofibration_bool _)

theorem locFun_locInv : locFun ⋙ locInv = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_
  exact (ObjectProperty.ι _).map_injective (Subsingleton.elim _ _)

theorem locInv_locFun : locInv ⋙ locFun = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => funext fun k => ?_)
    fun _ _ _ => Subsingleton.elim _ _
  fin_cases k
  rfl

instance : IsIso (nerveMap locFun) :=
  ⟨⟨nerveMap locInv, by
    change nerveMap (locFun ⋙ locInv) = _
    rw [locFun_locInv]
    rfl, by
    change nerveMap (locInv ⋙ locFun) = _
    rw [locInv_locFun]
    rfl⟩⟩

/-- The Segal isomorphism `loc : N(Bool^c) ⟶ C`, where `C = C^{×,⟨1⟩}`. -/
def loc :
    nerve BoolC ⟶ Fib 1 :=
  nerveMap locFun ≫ tupToFib

instance : IsIso loc := by
  unfold loc
  infer_instance

/-- A cofibrant object `c`, seen as a vertex of `N(Bool^c)`. -/
abbrev cv (c : BoolC) :
    (nerve BoolC) _⦋0⦌ :=
  ComposableArrows.mk₀ c

/-- The singleton `(t)`, seen as a vertex of `N(Bool¹)`. -/
abbrev tv (t : Bool) :
    (nerve (Tup 1)) _⦋0⦌ :=
  ComposableArrows.mk₀ (fun _ ↦ t : Tup 1)

theorem fibToTup_loc (c : BoolC) :
    fibToTup.app (op ⦋0⦌) (loc.app (op ⦋0⦌) (cv c)) = tv c.obj := by
  have collapse : loc ≫ fibToTup = nerveMap locFun := by
    unfold loc
    rw [Category.assoc, tupToFib_fibToTup, Category.comp_id]
  change (loc ≫ fibToTup).app (op ⦋0⦌) (cv c) = _
  rw [collapse]
  rfl

theorem loc_vertex (c : BoolC) :
    loc.app (op ⦋0⦌) (cv c) = tupToFib.app (op ⦋0⦌) (tv c.obj) := by
  rw [loc, comp_app_apply]
  refine congrArg (tupToFib.app _) ?_
  exact ComposableArrows.ext₀ rfl

theorem isLocalizationAt_loc :
    IsLocalizationAt
      (fun a : (nerve BoolC) _⦋1⦌ ↦ weakEquivalences Bool ((ObjectProperty.ι _).map a.hom))
      loc := by
  have invertible : ∀ a : (nerve BoolC) _⦋1⦌,
      weakEquivalences Bool ((ObjectProperty.ι _).map a.hom) →
        (nerve BoolC).IsInvertibleEdge a := by
    intro a weq
    have : IsIso ((ObjectProperty.ι _).map a.hom) := weq
    have isoA : IsIso a.hom := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    exact isInvertibleEdge_nerve a isoA
  refine ⟨fun a weq => isInvertibleEdge_map (invertible a weq) _, fun D _ => ?_⟩
  have isoPre : IsIso ((MonoidalClosed.pre loc).app D) := by
    refine ⟨⟨(MonoidalClosed.pre (inv loc)).app D, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id]
      rfl
  have isEquiv :
      Functor.IsEquivalence (hoFunctor.map ((MonoidalClosed.pre loc).app D)).toFunctor :=
    (Cat.equivOfIso
      (hoFunctor.mapIso (asIso ((MonoidalClosed.pre loc).app D)))).isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ a weq =>
    isInvertibleEdge_map (invertible a weq) _, fun _ => ?_⟩⟩
  apply Functor.EssSurj.mem_essImage

/-- The vertex `⊤` of `C`, which serves as the unit. -/
def unitV :
    (Fib 1) _⦋0⦌ :=
  tupToFib.app (op ⦋0⦌) (tv true)

/-- The morphism `() ⟶ (⊤)` lying over `⟨0⟩ → ⟨1⟩`; its edge is coCartesian. -/
def unitHom :
    (⟨0, Fin.elim0⟩ : Obj) ⟶ ⟨1, fun _ ↦ true⟩ :=
  ⟨FinPointed.ofPartial (m := 0) (n := 1) fun k => k.elim0, fun _ _ => rfl⟩

theorem tensor_vertex (c d : BoolC) :
    tensorFunctor.tensor.app (op ⦋0⦌)
        ((loc.app (op ⦋0⦌) (cv c), loc.app (op ⦋0⦌) (cv d)) : (Fib 1 ⊗ Fib 1) _⦋0⦌) =
      tupToFib.app (op ⦋0⦌) (tv (c.obj && d.obj)) := by
  have onVertices : ∀ w : (Fib 1 ⊗ Fib 1) _⦋0⦌,
      ψ.app (op ⦋0⦌) w = nerveEquiv.symm (pairVertex w) :=
    fun w ↦ (thinNerve TT).lift_app _ fib_mono _
  change tupToFib.app (op ⦋0⦌)
    ((nerveMap tensFun).app (op ⦋0⦌) (ψ.app (op ⦋0⦌) _)) = _
  congr 1
  rw [onVertices
    ((loc.app (op ⦋0⦌) (cv c), loc.app (op ⦋0⦌) (cv d)) : (Fib 1 ⊗ Fib 1) _⦋0⦌)]
  apply ComposableArrows.ext₀
  change tensFun.obj
    ((nerveEquiv (fibToTup.app (op ⦋0⦌) (loc.app (op ⦋0⦌) (cv c))),
      nerveEquiv (fibToTup.app (op ⦋0⦌) (loc.app (op ⦋0⦌) (cv d)))) :
      TT) = _
  rw [fibToTup_loc c, fibToTup_loc d]
  rfl

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolModel

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.PtUnderlying

open Simplicial BoolModel.NerveTools

section AssModel

/-- The object of `Assoc^⊗` corresponding to `⟨n⟩`. -/
abbrev assObj (n : ℕ) : Assoc := n

/-- If the fibre of a based map `γ` over each `j ≠ ∗` is the single point `pt j`, then `γ` lifts
to `Assoc^⊗` with the one-element orderings `[pt j]`. -/
def inertLift {k l : ℕ} (γ : FinPointed.of k ⟶ FinPointed.of l)
    (pt : Fin l → Fin k)
    (single : ∀ i j, γ.hom.toFun (some i) = some j ↔ i = pt j) :
    Ass.Hom k l where
  toFinPointed := γ
  fibre j := [pt j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by rw [List.mem_singleton, single]

/-- The lift of `ρʲ : ⟨m⟩ → ⟨1⟩` to `Assoc^⊗`; its only fibre is `[j]`. -/
def assLeg (m : ℕ) (j : Fin m) :
    Ass.Hom m 1 :=
  inertLift (FinPointed.proj m j) (fun _ ↦ j) fun b k ↦ by
    change (if b = j then some 0 else none) = some k ↔ b = j
    rw [Subsingleton.elim k 0]
    by_cases same : b = j <;> simp [same]

/-- For an inert based map, the fibres away from the basepoint are singletons, given by a
function `pt`. -/
theorem exists_inert_section {k l : ℕ}
    (γ : FinPointed.of k ⟶ FinPointed.of l) (isInert : FinPointed.inert γ) :
    ∃ pt : Fin l → Fin k,
      ∀ i j, γ.hom.toFun (some i) = some j ↔ i = pt j := by
  have lifts : ∀ j, ∃ i : Fin k, γ.hom.toFun (some i) = some j := by
    intro j
    obtain ⟨x, hit, -⟩ := isInert j
    cases x with
    | none => exact absurd (γ.hom.map_point.symm.trans hit) (by simp)
    | some b => exact ⟨b, hit⟩
  choose pt over using lifts
  refine ⟨pt, fun i j => ⟨fun hit => ?_, ?_⟩⟩
  · obtain ⟨_, -, unique⟩ := isInert j
    have first := unique (some i) hit
    have second := unique (some (pt j)) (over j)
    exact Option.some_injective _ (first.trans second.symm)
  · rintro rfl
    exact over j

theorem flatMap_inertLift {k l : ℕ}
    (γ : FinPointed.of k ⟶ FinPointed.of l) (pt : Fin l → Fin k)
    (single : ∀ i j, γ.hom.toFun (some i) = some j ↔ i = pt j)
    (xs : List (Fin k))
    (nonBase : ∀ i ∈ xs, γ.hom.toFun (some i) ≠ none) :
    (xs.filterMap fun i ↦ γ.hom.toFun (some i)).flatMap
      (fun j ↦ [pt j]) = xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨j, hit⟩ :=
      Option.ne_none_iff_exists'.1 (nonBase i (List.mem_cons_self ..))
    have headEq : pt j = i := ((single i j).1 hit).symm
    have tailEq := ih fun i' mem ↦ nonBase i' (List.mem_cons_of_mem _ mem)
    rw [List.filterMap_cons_some (f := fun i ↦ γ.hom.toFun (some i)) hit,
      List.flatMap_cons, tailEq, headEq]
    rfl

/-- Lifting an inert map to `Assoc^⊗` by singleton fibres gives a morphism that is strongly
coCartesian over `Fin∗`. -/
theorem isStrongCocart_inertLift {k l : ℕ}
    (γ : FinPointed.of k ⟶ FinPointed.of l) (pt : Fin l → Fin k)
    (single : ∀ i j, γ.hom.toFun (some i) = some j ↔ i = pt j) :
    IsStrongCocart Ass.toFinPointed
      (show assObj k ⟶ assObj l from inertLift γ pt single) := by
  intro z u δ factor
  have onPoints : ∀ a, u.toFinPointed.hom.toFun a = δ.hom.toFun (γ.hom.toFun a) := by
    intro a
    exact (congrArg (fun χ : FinPointed.of k ⟶ _ ↦ χ.hom.toFun a) factor).symm
  -- an element of a fibre of `u` is not sent to the base point by `γ`
  have nonBase : ∀ c, ∀ i ∈ u.fibre c, γ.hom.toFun (some i) ≠ none := by
    intro c i mem toBase
    have hit := (u.mem_fibre i c).1 mem
    rw [onPoints, toBase] at hit
    exact absurd (δ.hom.map_point.symm.trans hit) (by simp)
  let w : Ass.Hom l z :=
    { toFinPointed := δ
      fibre c := (u.fibre c).filterMap fun i ↦ γ.hom.toFun (some i)
      nodup c := (u.nodup c).filterMap fun i i' j atI atI' ↦ by
        have eqPt : i = pt j := (single i j).1 atI
        exact eqPt.trans ((single i' j).1 atI').symm
      mem_fibre j c := by
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨i, mem, toJ⟩
          have hit := (u.mem_fibre i c).1 mem
          rwa [onPoints, toJ] at hit
        · intro hit
          refine ⟨pt j, (u.mem_fibre _ _).2 ?_, (single _ _).2 rfl⟩
          rw [onPoints, (single (pt j) j).2 rfl, hit] }
  refine ⟨w, ⟨Ass.Hom.ext factor (funext fun c ↦
    flatMap_inertLift γ pt single _ (nonBase c)), rfl⟩, ?_⟩
  rintro v ⟨compEq, overδ⟩
  have fibres : ∀ c, (v.fibre c).flatMap (fun j ↦ [pt j]) = u.fibre c :=
    fun c ↦ congrArg (fun χ : Ass.Hom k z ↦ χ.fibre c) compEq
  refine Ass.Hom.ext overδ (funext fun c ↦ ?_)
  change v.fibre c = (u.fibre c).filterMap fun i ↦ γ.hom.toFun (some i)
  rw [← fibres c, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := v.fibre c)]
  exact List.filterMap_congr fun j _ ↦ Eq.symm ((single (pt j) j).2 rfl)

/-- Each leg `ρⁱ : ⟨n⟩ → ⟨1⟩` of `Assoc^⊗` is strongly coCartesian over `Fin∗`. -/
theorem isStrongCocart_assLeg (m : ℕ) (j : Fin m) :
    IsStrongCocart Ass.toFinPointed
      (show assObj m ⟶ assObj 1 from assLeg m j) :=
  isStrongCocart_inertLift (FinPointed.proj m j) (fun _ ↦ j) _

/-- The legs `ρⁱ` exhibit `⟨n⟩` as a product in `Assoc^⊗` relative to `Fin∗`: a family of maps to
`⟨1⟩` lying over the `β ≫ ρⁱ` comes from exactly one map to `⟨n⟩` over `β`. -/
theorem assRelProd {l k : ℕ}
    (γ : FinPointed.of k ⟶ FinPointed.of l)
    (comps : Fin l → Ass.Hom k 1)
    (over : ∀ j, (comps j).toFinPointed = γ ≫ FinPointed.proj l j) :
    ∃! f : Ass.Hom k l,
      f.toFinPointed = γ ∧ ∀ j,
        (show assObj k ⟶ assObj 1 from
          (show assObj k ⟶ assObj l from f) ≫
            (show assObj l ⟶ assObj 1 from assLeg l j)) = comps j := by
  let w : Ass.Hom k l :=
    { toFinPointed := γ
      fibre j := (comps j).fibre 0
      nodup j := (comps j).nodup 0
      mem_fibre i j := by
        rw [(comps j).mem_fibre, over]
        change (γ.hom.toFun (some i)).bind _ = _ ↔ _
        cases γ.hom.toFun (some i) with
        | none => simp
        | some b => by_cases same : b = j <;> simp [same] }
  refine ⟨w, ⟨rfl, fun j ↦
    Ass.Hom.ext (by exact (over j).symm) (funext fun c ↦ ?_)⟩, ?_⟩
  · rw [Subsingleton.elim c 0]
    exact List.flatMap_singleton _ _
  · rintro v ⟨overγ, legs⟩
    refine Ass.Hom.ext overγ (funext fun j ↦ ?_)
    have atLeg := congrArg (fun χ : Ass.Hom k 1 ↦ χ.fibre 0) (legs j)
    exact (List.flatMap_singleton _ _).symm.trans atLeg

end AssModel

section Monoidal

/-- The map `q : C^⊗ ⟶ N(Assoc^⊗)` for `C^⊗ = N(∫ const PUnit) ≅ N(Assoc^⊗)`: the nerve of the
identity functor, up to the universe lift. -/
abbrev assQ :
    nerve Assoc ⟶ assNerve.{0} :=
  up (nerve Assoc)

theorem assQ_comp :
    assQ ≫ assProj.{0} =
      nerveMap Ass.toFinPointed ≫ up (nerve FinPointed) :=
  rfl

theorem assQ_mk₁ {k l : ℕ}
    (f : assObj k ⟶ assObj l) :
    (assQ ≫ assProj.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f : (nerve Assoc) _⦋1⦌) =
      finStarEdge f.toFinPointed :=
  congrArg ULift.up <| ComposableArrows.ext₁ rfl rfl <| by
    simp
    rfl

/-- With respect to an identity map, all edges are coCartesian. -/
theorem isCocartesianEdge_id {K : SSet.{0}} (a : K _⦋1⦌) :
    IsCocartesianEdge (𝟙 K) a := by
  intro d σ τ _ sq
  exact CommSq.HasLift.mk' ⟨τ, by simpa using sq.w.symm, by simp⟩

/-- As `q` is an isomorphism, all edges of `N(Assoc^⊗)` are `q`-coCartesian. -/
theorem isCocartesianEdge_assQ (a : (nerve Assoc) _⦋1⦌) :
    IsCocartesianEdge assQ a := by
  have lifted :=
    isCocartesianEdge_comp_up (𝟙 (nerve Assoc)) a (isCocartesianEdge_id a)
  rwa [Category.id_comp] at lifted

/-- If an edge of `X` is coCartesian for `up X ≫ p`, then its image in `ULift X` is coCartesian
for `p`. -/
theorem isCocartesianEdge_of_up {K L : SSet.{0}}
    (f : uliftFunctor.{0}.obj K ⟶ L) (a : K _⦋1⦌)
    (cocart : IsCocartesianEdge (up K ≫ f) a) :
    IsCocartesianEdge f ((up K).app _ a) := by
  intro d σ τ starts sq
  obtain ⟨⟨fill⟩⟩ := cocart d (σ ≫ down K) τ
    (by
      change (down K).app _ (σ.app _ _) = a
      rw [starts]
      rfl)
    ⟨by
      rw [Category.assoc, ← Category.assoc (down K), down_up, Category.id_comp]
      exact sq.w⟩
  refine CommSq.HasLift.mk' ⟨fill.l ≫ up K, ?_, ?_⟩
  · rw [← Category.assoc, fill.fac_left, Category.assoc, down_up, Category.comp_id]
  · rw [Category.assoc]
    exact fill.fac_right

/-- The projection `N(Assoc^⊗) → N(Fin∗)` is an ∞-operad (HA 4.1.1.3). -/
theorem isInfinityOperad_assQ :
    IsInfinityOperad (assQ ≫ assProj.{0}) := by
  rw [assQ_comp]
  refine ⟨innerFibrations_nerveMap Ass.toFinPointed, ?_, ?_, ?_⟩
  -- coCartesian lifts of inert maps
  · intro vert arr isInert atVert
    obtain ⟨k, rfl⟩ := ComposableArrows.mk₀_surjective vert
    obtain ⟨arr⟩ := arr
    obtain ⟨k', l, γ, rfl⟩ := ComposableArrows.mk₁_surjective arr
    have same : k' = k :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) atVert
    subst same
    obtain ⟨pt, single⟩ := exists_inert_section γ isInert
    refine ⟨ComposableArrows.mk₁
      (show assObj k' ⟶ assObj l from inertLift γ pt single),
      ComposableArrows.ext₀ rfl, assQ_mk₁ _, ?_⟩
    exact isCocartesianEdge_comp_up _ _
      (isCocartesianEdge_nerveMap _ _ (isStrongCocart_inertLift γ pt single))
  -- coCartesian edges over the `ρⁱ` form a relative product
  · intro m vert legs atVert conds
    obtain ⟨k, rfl⟩ := ComposableArrows.mk₀_surjective vert
    have size : k = m :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) atVert
    subst size
    have legs_eq : legs = fun j ↦
        ComposableArrows.mk₁ (show assObj k ⟶ assObj 1 from assLeg k j) := by
      refine funext fun j ↦ ?_
      obtain ⟨source, image, -⟩ := conds j
      obtain ⟨b, c, f, isMk⟩ := ComposableArrows.mk₁_surjective (legs j)
      rw [isMk] at source image ⊢
      have sourceEq : b = k :=
        congrArg (fun t : ComposableArrows Assoc 0 ↦ t.obj 0) source
      subst sourceEq
      obtain rfl : c = assObj 1 :=
        congrArg (fun t : finPointedNerve.{0} _⦋1⦌ ↦ t.down.obj 1) image
      replace image := (assQ_mk₁ f).symm.trans image
      have onBase : f.toFinPointed = FinPointed.proj b j :=
        arrow_eq
          (congrArg (fun t : finPointedNerve.{0} _⦋1⦌ ↦ Arrow.mk t.down.hom) image)
      congr 1
      refine Ass.Hom.ext onBase (funext fun z ↦ ?_)
      have members : ∀ i, i ∈ f.fibre z ↔ i ∈ [j] := by
        intro i
        rw [f.mem_fibre, onBase, Subsingleton.elim z 0]
        exact ((assLeg b j).mem_fibre i 0).symm
      exact List.perm_singleton.1
        ((List.perm_ext_iff_of_nodup (f.nodup z) (List.nodup_singleton j)).2 members)
    rw [legs_eq]
    exact isDiscreteRelativeLimit_nerve _ _
      fun _ δ comps over ↦ assRelProd δ comps over
  -- every family of objects over `⟨1⟩` is the family of components of some object
  · intro k comps overOne
    refine ⟨ComposableArrows.mk₀ (assObj k), fun j ↦
      ComposableArrows.mk₁ (show assObj k ⟶ assObj 1 from assLeg k j),
      rfl, fun j ↦ ⟨ComposableArrows.ext₀ rfl, ?_, assQ_mk₁ _, ?_⟩⟩
    · exact ComposableArrows.ext₀
        (congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) (overOne j)).symm
    · exact isCocartesianEdge_comp_up _ _
        (isCocartesianEdge_nerveMap _ _ (isStrongCocart_assLeg k j))

/-- The isomorphism `q : N(Assoc^⊗) ≅ N(Assoc^⊗)` is a coCartesian fibration. -/
theorem isCocartesianFibration_assQ :
    IsCocartesianFibration assQ := by
  have inner := innerFibrations_nerveMap (𝟭 Assoc)
  refine ⟨?_, fun _ arr src ↦ ?_⟩
  · exact inner
  · exact ⟨arr.down, congrArg ULift.down src, rfl, isCocartesianEdge_assQ _⟩

/-- The map `q : N(Assoc^⊗) ⟶ N(Assoc^⊗)` is a monoidal ∞-category, namely the one given by the
discrete monoidal category with one object (`∫ const PUnit ≅ Assoc^⊗`). -/
theorem isMonoidal_assQ :
    IsMonoidalInfinityCategory assQ := by
  refine ⟨isCocartesianFibration_assQ, isInfinityOperad_assQ, fun _ isInert ↦ ?_⟩
  exact ⟨isInert.1, isCocartesianEdge_of_up _ _ isInert.2⟩

end Monoidal

section Underlying

/-- The `k`-simplex of `N(Assoc^⊗)` that is constant with value `a`. -/
abbrev constS (x : Assoc) (d : SimplexCategoryᵒᵖ) :
    (nerve Assoc).obj d :=
  (Functor.const _).obj x

/-- The map `A ⟶ N(Assoc^⊗)` that is constant with value `a`. -/
def objMap (K : SSet.{0}) (x : Assoc) :
    K ⟶ nerve Assoc where
  app d := TypeCat.ofHom fun _ ↦ constS x d
  naturality _ _ _ := rfl

theorem comp_objMap {K L : SSet.{0}} (f : K ⟶ L) (x : Assoc) :
    f ≫ objMap L x = objMap K x :=
  rfl

/-- The map from `A` to the fibre `C = C^⊗_⟨1⟩`; the simplices of this fibre are just the constant
ones at `⟨1⟩`. -/
def fibLift (K : SSet.{0}) :
    K ⟶ monoidalUnderlying assQ :=
  pullback.lift (objMap K (assObj 1))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      ext d x
      rfl)

/-- Maps that agree after composition with `up` are equal. -/
theorem up_cancel' {K L : SSet.{0}} {f g : K ⟶ L}
    (same : f ≫ up L = g ≫ up L) : f = g := by
  have lowered : (f ≫ up L) ≫ down L = (g ≫ up L) ≫ down L := by rw [same]
  simpa only [Category.assoc, up_down, Category.comp_id] using lowered

/-- The fibre `C = C^⊗_⟨1⟩` is a terminal simplicial set. -/
def isTerminal_fib :
    IsTerminal (monoidalUnderlying assQ) :=
  IsTerminal.ofUniqueHom fibLift fun K f ↦ by
    apply pullback.hom_ext
    · apply up_cancel'
      change f ≫ pullback.fst _ _ ≫ assQ = fibLift K ≫ pullback.fst _ _ ≫ assQ
      rw [pullback.condition,
        ← Category.assoc, ← Category.assoc]
      congr 1
      refine stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine stdSimplex.isTerminalObj₀.hom_ext _ _

theorem monoidalι_assQ :
    monoidalι assQ = objMap _ (assObj 1) := by
  have lifted : 𝟙 (monoidalUnderlying assQ) = fibLift _ :=
    isTerminal_fib.hom_ext _ _
  rw [← Category.id_comp (monoidalι assQ), lifted]
  exact pullback.lift_fst _ _ _

/-- Restricting `snd ≫ e` along `(𝟙, const v)` gives the constant map at the vertex `v` of the
edge `e`. -/
theorem const_edge {K : SSet.{0}} {x y : Assoc}
    (f : x ⟶ y) (i : Fin 2) :
    lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm i)) ≫
        snd K Δ[1] ≫ yonedaEquiv.symm (ComposableArrows.mk₁ f) =
      objMap K ((ComposableArrows.mk₁ f).obj i) := by
  ext d s
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  exact (ComposableArrows.mk₁ f).map_id i

/-- A map `g : ⟨m⟩ ⟶ ⟨1⟩` of `Assoc^⊗` gives a coCartesian transport from the constant map at
`⟨m⟩` to the constant map at `⟨1⟩`. -/
theorem transport {K : SSet.{0}} {k : ℕ} (f : Ass.Hom k 1) :
    IsCocartesianTransportOver assQ (assEdge f)
      (objMap K (assObj k)) (objMap K (assObj 1))
      (snd K Δ[1] ≫
        SSet.yonedaEquiv.symm
          (ComposableArrows.mk₁ (X₀ := assObj k) (X₁ := assObj 1) f)) := by
  refine ⟨const_edge _ 0, const_edge _ 1, ?_, fun _ ↦ ?_⟩
  · rw [Category.assoc]
    congr 1
  · exact isCocartesianEdge_assQ _

/-- The constant map `(x, y) ↦ ⟨2⟩` on `C × C`. -/
abbrev ptPair :
    monoidalUnderlying assQ ⊗ monoidalUnderlying assQ ⟶
      nerve Assoc :=
  objMap _ (assObj 2)

/-- Unit and tensor product for the monoidal ∞-category `N(Assoc^⊗) ⟶ N(Assoc^⊗)` of the discrete
monoidal category on a point. The unit is where `[] : ⟨0⟩ ⟶ ⟨1⟩` ends, the pair of `x` and `y` is
`⟨2⟩`, and `x ⊗ y` is the only point; the transports lie over the orderings `[0]`, `[1]` and
`[0, 1]`. -/
def ptMonoidalTensorUnit :
    MonoidalTensorUnit assQ where
  unit :=
    (fibLift Δ[0]).app _
      (stdSimplex.obj₀Equiv.symm 0)
  unit_transport :=
    ⟨ComposableArrows.mk₁ (show assObj 0 ⟶ assObj 1 from
        Ass.ofOrdering (m := 0) [] List.nodup_nil),
      ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      (by
        rw [monoidalι_assQ]
        exact ComposableArrows.ext₀ rfl),
      rfl,
      isCocartesianEdge_assQ _⟩
  pair := ptPair
  tensor := fibLift _
  transport_fst :=
    ⟨_, by
      rw [monoidalι_assQ, comp_objMap]
      exact transport _⟩
  transport_snd :=
    ⟨_, by
      rw [monoidalι_assQ, comp_objMap]
      exact transport _⟩
  transport_tensor :=
    ⟨_, by
      rw [monoidalι_assQ, comp_objMap]
      exact transport _⟩

/-- The full subcategory of cofibrant objects of `Pt`, which is everything. -/
abbrev PtC : Type :=
  ObjectProperty.FullSubcategory fun X : Pt ↦ IsCofibrant X

/-- Any two maps into `N(Pt^c)` are equal. -/
theorem nerve_ptC_hom_ext {K : SSet.{0}}
    (f g : K ⟶ nerve PtC) : f = g := by
  ext d x
  refine CategoryTheory.Functor.ext (fun _ ↦ ?_) fun _ _ _ ↦ ?_
  · exact ObjectProperty.FullSubcategory.ext (Subsingleton.elim _ _)
  · exact (ObjectProperty.ι _).map_injective (Subsingleton.elim _ _)

/-- The nerve `N(Pt^c)` is a terminal simplicial set. -/
def isTerminal_nerve_ptC :
    IsTerminal (nerve PtC) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ const
      (ComposableArrows.mk₀ ⟨ptObj, isCofibrant_pt _⟩))
    fun _ _ ↦ nerve_ptC_hom_ext _ _

/-- The localization map `loc : N(Pt^c) ⟶ C`; both sides are points, so it is an isomorphism. -/
def ptLoc :
    nerve PtC ⟶ monoidalUnderlying assQ :=
  fibLift _

instance : IsIso ptLoc := isIso_of_isTerminal isTerminal_nerve_ptC isTerminal_fib _

theorem isLocalizationAt_ptLoc :
    IsLocalizationAt
      (fun arr : (nerve PtC) _⦋1⦌ ↦
        weakEquivalences Pt ((ObjectProperty.ι _).map arr.hom))
      ptLoc := by
  -- all hom-sets of `Pt^c` are singletons, hence each edge of its nerve is invertible
  have allInv : ∀ arr : (nerve PtC) _⦋1⦌, (nerve PtC).IsInvertibleEdge arr := by
    intro arr
    have isoArr : IsIso (arr.map' 0 1) := by
      refine ⟨⟨(ObjectProperty.ι _).preimage (pHom _ _), ?_, ?_⟩⟩
      · exact (ObjectProperty.ι _).map_injective (Subsingleton.elim _ _)
      · exact (ObjectProperty.ι _).map_injective (Subsingleton.elim _ _)
    exact BoolModel.isInvertibleEdge_nerve arr isoArr
  refine ⟨fun arr _ ↦ BoolModel.isInvertibleEdge_map (allInv arr) _, fun T _ ↦ ?_⟩
  -- since `ptLoc` is an isomorphism, so is precomposition with it
  have preIso : IsIso ((MonoidalClosed.pre ptLoc).app T) := by
    refine ⟨⟨(MonoidalClosed.pre (inv ptLoc)).app T, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id]
      rfl
  let hoIso := hoFunctor.mapIso (asIso ((MonoidalClosed.pre ptLoc).app T))
  have hoEquiv : (hoFunctor.map ((MonoidalClosed.pre ptLoc).app T)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso hoIso).isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun _ ↦ ⟨fun _ arr _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · exact BoolModel.isInvertibleEdge_map (allInv arr) _
  · refine Functor.EssSurj.mem_essImage _ _

/-- Any two vertices of the ∞-category `C` are equal. -/
theorem fib_vertex_eq (v w : (monoidalUnderlying assQ) _⦋0⦌) :
    v = w := by
  have maps : SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm w :=
    isTerminal_fib.hom_ext _ _
  exact SSet.yonedaEquiv.symm.injective maps

end Underlying

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.PtUnderlying

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed SimplicialCategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

open Simplicial BoolModel BoolModel.Model BoolModel.NerveTools BoolModel.ThinTools PtUnderlying

/-- Objects of `Bool^⊗` over `Assoc^⊗`: pairs `(⟨n⟩, (c₁, …, cₙ))` of an arity and a tuple of
truth values. -/
structure AObj where
  /-- The number of entries. -/
  n : ℕ
  /-- The entries, as truth values. -/
  c : Fin n → Bool

/-- The same tuple, seen as an object of `Bool^{×,Fin∗}`. -/
abbrev AObj.toObj (A : AObj) : Obj :=
  ⟨A.n, A.c⟩

instance : Category AObj where
  Hom x y := {α : Ass.Hom x.n y.n // Good x.toObj y.toObj α.toFinPointed}
  id x := ⟨𝟙 (show Assoc from x.n), fun j h => h j rfl⟩
  comp f g := ⟨CategoryStruct.comp (obj := Assoc) f.1 g.1, fun k h => g.2 k fun j hj => f.2 j
    fun i hi => h i (by
      show g.1.toFinPointed.hom.toFun (ap f.1.toFinPointed i) = some k
      rw [hi]; exact hj)⟩
  id_comp f := Subtype.ext (Category.id_comp (obj := Assoc) f.1)
  comp_id f := Subtype.ext (Category.comp_id (obj := Assoc) f.1)
  assoc f g h := Subtype.ext (Category.assoc (obj := Assoc) f.1 g.1 h.1)

/-- The functor `Bool^⊗ ⥤ Assoc^⊗` forgetting the truth values. -/
def PA : AObj ⥤ Assoc where
  obj A := show Assoc from A.n
  map v := v.1

/-- The functor `Bool^⊗ ⥤ Bool^{×,Fin∗}` that drops the orderings of the fibres. -/
def Φ : AObj ⥤ Obj where
  obj A := A.toObj
  map v := ⟨v.1.toFinPointed, v.2⟩

/-- The conjunction functor, `(cᵢ) ↦ ⋀ cᵢ`. -/
def PrA : AObj ⥤ Bool :=
  Φ ⋙ Pr

/-- The projection of `Bool^⊗` to `Fin∗`, through `Assoc^⊗`. -/
abbrev PF :
    AObj ⥤ FinPointed :=
  PA ⋙ Ass.toFinPointed

/-- The map `q : Bool^⊗ ⟶ N(Assoc^⊗)` of simplicial sets. -/
abbrev qA :
    nerve AObj ⟶ assNerve.{0} :=
  nerveMap PA ≫ up (nerve Assoc)

/-- The map `Bool^⊗ ⟶ N(Fin∗)` of simplicial sets. -/
abbrev projA :
    nerve AObj ⟶ finPointedNerve.{0} :=
  nerveMap PF ≫ up (nerve FinPointed)

theorem qA_comp :
    qA ≫ assProj.{0} = projA :=
  rfl

/-- A morphism of `Bool^⊗`, as an edge of the nerve. -/
abbrev edgeA {A B : AObj} (v : A ⟶ B) :
    (nerve AObj) _⦋1⦌ :=
  ComposableArrows.mk₁ v

theorem qA_edge {A B : AObj} (v : A ⟶ B) :
    qA.app _ (edgeA v) =
      ULift.up (ComposableArrows.mk₁ (PA.map v)) :=
  congrArg ULift.up (ca1_ext' rfl)

theorem projA_edge {A B : AObj} (v : A ⟶ B) :
    projA.app _ (edgeA v) =
      ULift.up (ComposableArrows.mk₁ (PF.map v)) :=
  congrArg ULift.up <| ComposableArrows.ext₁ rfl rfl <| by
    simp
    rfl

/-- Strongly coCartesian morphisms compose along functors: if `v` is strongly coCartesian for `S`
and `S v` is so for `T`, then `v` is strongly coCartesian for `S ⋙ T`. -/
theorem isStrongCocart_comp {U V W : Type}
    [Category.{0} U] [Category.{0} V] [Category.{0} W]
    (S : U ⥤ V) (T : V ⥤ W) {a b : U} (v : a ⟶ b)
    (cocS : IsStrongCocart S v) (cocT : IsStrongCocart T (S.map v)) :
    IsStrongCocart (S ⋙ T) v := by
  intro c w β over
  obtain ⟨γ, ⟨overγ, γβ⟩, γ_unique⟩ := cocT (S.map w) β over
  obtain ⟨t, ⟨overt, tγ⟩, t_unique⟩ := cocS w γ overγ
  refine ⟨t, ⟨overt, by simp [tγ, γβ]⟩, ?_⟩
  rintro t' ⟨fac, image⟩
  have image' : S.map t' = γ :=
    γ_unique (S.map t') ⟨by rw [← S.map_comp, fac], image⟩
  exact t_unique t' ⟨fac, image'⟩

/-- A morphism is strongly coCartesian over `Assoc^⊗` as soon as its target lies below the
transport of its source. -/
theorem isStrongCocart_of_leA {A B : AObj} (v : A ⟶ B)
    (below : ∀ j, B.c j = true →
      ∀ i, ap v.1.toFinPointed i = some j → A.c i = true) :
    IsStrongCocart PA v := by
  intro C w β over
  have onBase : v.1.toFinPointed ≫ β.toFinPointed = w.1.toFinPointed :=
    congrArg Ass.Hom.toFinPointed over
  refine ⟨⟨β, fun k hyp ↦ w.2 k fun i atI ↦ ?_⟩,
    ⟨Subtype.ext over, rfl⟩, fun t cond ↦ Subtype.ext cond.2⟩
  have value : w.1.toFinPointed.hom.toFun (some i) =
      β.toFinPointed.hom.toFun (ap v.1.toFinPointed i) := by
    rw [← onBase]
    rfl
  replace atI : β.toFinPointed.hom.toFun (ap v.1.toFinPointed i) = some k :=
    value.symm.trans atI
  cases image : ap v.1.toFinPointed i with
  | some j =>
    rw [image] at atI
    exact below j (hyp j atI) i image
  | none =>
    rw [image] at atI
    have bad : (none : Option (Fin C.n)) = some k :=
      β.toFinPointed.hom.map_point.symm.trans atI
    exact absurd bad (by simp)

/-- The target `φ_! A` of the coCartesian lift of `φ` starting at `A`. -/
def pushObjA (A : AObj) {m : ℕ} (φ : Ass.Hom A.n m) : AObj where
  n := m
  c j := decide (∀ i, ap φ.toFinPointed i = some j → A.c i = true)

/-- The coCartesian lift `A ⟶ φ_! A` of `φ`. -/
def pushA (A : AObj) {m : ℕ} (φ : Ass.Hom A.n m) :
    A ⟶ pushObjA A φ :=
  ⟨φ, fun _ hyp ↦ decide_eq_true hyp⟩

theorem isStrongCocart_pushA (A : AObj) {m : ℕ} (φ : Ass.Hom A.n m) :
    IsStrongCocart PA (pushA A φ) := by
  refine isStrongCocart_of_leA _ fun j valid i atI ↦ ?_
  simp only [pushObjA, decide_eq_true_eq] at valid
  exact valid i atI

/-- If the underlying map of `f` in `Fin∗` is inert with section `sec`, then `f` is the inert lift
determined by `sec`. -/
theorem eq_inertLift {k l : ℕ} (f : Ass.Hom k l) (sec : Fin l → Fin k)
    (isSec : ∀ i z, f.toFinPointed.hom.toFun (some i) = some z ↔ i = sec z) :
    f = inertLift f.toFinPointed sec isSec := by
  refine Ass.Hom.ext rfl ?_
  funext z
  have perm : (f.fibre z).Perm [sec z] := by
    refine (List.perm_ext_iff_of_nodup (f.nodup z) (List.nodup_singleton (sec z))).2 fun i ↦ ?_
    rw [List.mem_singleton, f.mem_fibre, isSec]
  exact List.perm_singleton.1 perm

/-- Maps of `Assoc^⊗` with inert image in `Fin∗` are strongly coCartesian over `Fin∗`. -/
theorem isStrongCocart_of_inert {k l : ℕ} (f : Ass.Hom k l)
    (isInert : FinPointed.inert f.toFinPointed) :
    IsStrongCocart Ass.toFinPointed
      (show assObj k ⟶ assObj l from f) := by
  obtain ⟨sec, isSec⟩ := exists_inert_section _ isInert
  rw [eq_inertLift f sec isSec]
  exact isStrongCocart_inertLift _ sec isSec

theorem cocartesianLiftA
    (vert : (nerve AObj) _⦋0⦌) (arr : assNerve.{0} _⦋1⦌)
    (src : (assNerve.{0} : SSet.{0}).δ 1 arr = qA.app _ vert) :
    ∃ lifted : (nerve AObj) _⦋1⦌,
      (nerve AObj).δ 1 lifted = vert ∧
        qA.app _ lifted = arr ∧ IsCocartesianEdge qA lifted := by
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective vert
  obtain ⟨arr⟩ := arr
  obtain ⟨k, l, φ, rfl⟩ := ComposableArrows.mk₁_surjective arr
  have sameSrc : k = PA.obj A :=
    congrArg (fun t : assNerve.{0} _⦋0⦌ ↦ t.down.obj 0) src
  subst sameSrc
  refine ⟨edgeA (pushA A (m := l) φ), ComposableArrows.ext₀ rfl, qA_edge _, ?_⟩
  exact isCocartesianEdge_comp_up _ _ <|
    isCocartesianEdge_nerveMap _ _ <| isStrongCocart_pushA A φ

theorem isCocartesianFibration_qA :
    IsCocartesianFibration qA := by
  refine ⟨innerFibrations_nerveMap _, ?_⟩
  intro vert arr src
  exact cocartesianLiftA vert arr src

theorem pr_push_leA {A B : AObj} (v : A ⟶ B) :
    PrA.obj (pushObjA A v.1) ≤ PrA.obj B := by
  obtain ⟨w, -, -⟩ := isStrongCocart_pushA A v.1 v (𝟙 _) (Category.comp_id _)
  exact leOfHom (PrA.map w)

/-- When `v` is a coCartesian edge, its target has the same conjunction `⋀` as the transport of
its source along `v`. -/
theorem pr_targetA {A B : AObj} (v : A ⟶ B)
    (coc : IsCocartesianEdge projA (edgeA v)) :
    PrA.obj B = PrA.obj (pushObjA A v.1) := by
  suffices le : PrA.obj B ≤ PrA.obj (pushObjA A v.1) from
    le_antisymm le (pr_push_leA v)
  let p := pushA A v.1
  -- the horn with edges `v` and `p`, together with a filler of its image in `N(Fin∗)`
  have sameSrc : stdSimplex.δ 1 ≫ yonedaEquiv.symm (edgeA v) =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (edgeA p) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ <| ComposableArrows.ext₀ rfl
  let hornMap : (Λ[2, 0] : SSet.{0}) ⟶ nerve AObj :=
    horn₂₀.isPushout.desc _ _ sameSrc
  let filler : Δ[2] ⟶ finPointedNerve.{0} :=
    yonedaEquiv.symm
      (ULift.up (ComposableArrows.mk₂ (PF.map v) (𝟙 (PF.obj B))))
  have fillerFace : ∀ i, stdSimplex.δ i ≫ filler =
      SSet.yonedaEquiv.symm ((finPointedNerve.{0}).δ i
        (ULift.up (ComposableArrows.mk₂ (PF.map v) (𝟙 (PF.obj B))))) :=
    fun _ ↦ stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have square : CommSq hornMap Λ[2, 0].ι projA filler := by
    refine ⟨?_⟩
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc,
        fillerFace, yonedaEquiv_symm_comp', projA_edge]
      exact congrArg (fun t : ComposableArrows FinPointed 1 ↦
        SSet.yonedaEquiv.symm (fpSimplex t)) (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc,
        fillerFace, yonedaEquiv_symm_comp', projA_edge]
      refine congrArg (fun t : ComposableArrows FinPointed 1 ↦
        SSet.yonedaEquiv.symm (fpSimplex t)) ((nerve.δ₁_mk₂_eq _ _).trans ?_).symm
      rw [Category.comp_id]
      rfl
  have firstEdge :
      hornMap.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) =
        edgeA v := by
    rw [horn_edge_eq,
      ← comp_app_apply horn₂₀.ι₀₁ hornMap,
      horn₂₀.isPushout.inl_desc, yonedaEquiv_symm_app_id]
  -- the lift is a 2-simplex whose last edge compares the two targets
  obtain ⟨⟨fill⟩⟩ := coc 0 hornMap filler firstEdge square
  let tri : ComposableArrows AObj 2 := SSet.yonedaEquiv fill.l
  have fill_eq : fill.l = SSet.yonedaEquiv.symm tri :=
    (Equiv.symm_apply_apply _ _).symm
  have faceV : stdSimplex.δ 2 ≫ fill.l = SSet.yonedaEquiv.symm (edgeA v) := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, fill.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ sameSrc
  have faceP : stdSimplex.δ 1 ≫ fill.l = SSet.yonedaEquiv.symm (edgeA p) := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, fill.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ sameSrc
  rw [fill_eq, stdSimplex.δ_comp_yonedaEquiv_symm] at faceV faceP
  have atOne : PrA.obj B = PrA.obj (tri.obj 1) := by
    have ends := congrArg (fun t : ComposableArrows AObj 1 ↦ PrA.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective faceV)
    exact ends.symm
  have atTwo : PrA.obj (pushObjA A v.1) = PrA.obj (tri.obj 2) := by
    have ends := congrArg (fun t : ComposableArrows AObj 1 ↦ PrA.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective faceP)
    exact ends.symm
  calc PrA.obj B = PrA.obj (tri.obj 1) := atOne
    _ ≤ PrA.obj (tri.obj 2) := leOfHom (PrA.map (tri.map' 1 2))
    _ = PrA.obj (pushObjA A v.1) := atTwo.symm

/-- An object over `⟨1⟩` is determined by its conjunction. -/
theorem obj_one_extA {A B : AObj} (oneA : A.n = 1) (oneB : B.n = 1)
    (same : PrA.obj A = PrA.obj B) :
    A = B := by
  have sameObj : A.toObj = B.toObj := obj_one_ext oneA oneB same
  rcases A with ⟨k, v⟩
  rcases B with ⟨l, w⟩
  cases sameObj
  rfl

/-- An edge of `N(Bool^⊗)` is determined by its two endpoints and its image in `Assoc^⊗`. -/
theorem ca1_extA {s t : ComposableArrows AObj 1}
    (src : s.obj 0 = t.obj 0) (tgt : s.obj 1 = t.obj 1)
    (onAss : Arrow.mk (PA.map s.hom) = Arrow.mk (PA.map t.hom)) :
    s = t := by
  obtain ⟨A, B, v, rfl⟩ := ComposableArrows.mk₁_surjective s
  obtain ⟨A', B', w, rfl⟩ := ComposableArrows.mk₁_surjective t
  change A = A' at src
  change B = B' at tgt
  subst src tgt
  have same : v = w :=
    Subtype.ext (arrow_eq (p := PA.map v) (p' := PA.map w) onAss)
  rw [same]

/-- Over `Fin∗`, the legs `ρⁱ : A ⟶ Aᵢ` exhibit `A` as a relative product. -/
theorem relProdA (A : AObj) :
    IsRelProd PF
      (fun i : Fin A.n ↦ pushA A (assLeg A.n i)) := by
  intro B β legs over
  have onBase : ∀ i, (legs i).1.toFinPointed = β ≫ FinPointed.proj A.n i := over
  obtain ⟨φ, ⟨φβ, comps⟩, φ_unique⟩ := assRelProd β (fun i ↦ (legs i).1) onBase
  have isGood : Good B.toObj A.toObj φ.toFinPointed := fun j hyp ↦ by
    rw [φβ] at hyp
    have valid := (legs j).2 ⟨0, Nat.one_pos⟩ (fun l atL ↦ hyp l (proj_comp_ap β j l
      ((congrArg (fun ψ ↦ ap ψ l) (onBase j)).symm.trans atL)))
    simp only [pushObjA, decide_eq_true_eq] at valid
    exact valid j (by
      rw [show ap (assLeg A.n j).toFinPointed j = ap (FinPointed.proj A.n j) j from rfl,
        proj_ap, if_pos rfl]
      rfl)
  refine ⟨⟨φ, isGood⟩, ⟨φβ, fun i ↦ Subtype.ext (comps i)⟩, ?_⟩
  rintro w ⟨wβ, wComps⟩
  exact Subtype.ext (φ_unique w.1 ⟨wβ, fun i ↦ congrArg Subtype.val (wComps i)⟩)

theorem isInfinityOperad_projA :
    IsInfinityOperad (qA ≫ assProj.{0}) := by
  rw [qA_comp]
  refine ⟨innerFibrations_nerveMap _, ?lifts, ?products, ?families⟩
  case lifts =>
    intro vert arr isInert src
    obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective vert
    obtain ⟨arr⟩ := arr
    obtain ⟨k, l, φ, rfl⟩ := ComposableArrows.mk₁_surjective arr
    have sameSrc : k = PF.obj A :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) src
    subst sameSrc
    obtain ⟨sec, isSec⟩ := exists_inert_section φ isInert
    have coc : IsStrongCocart PF (pushA A (m := l) (inertLift φ sec isSec)) :=
      isStrongCocart_comp PA Ass.toFinPointed _
        (isStrongCocart_pushA _ _) (isStrongCocart_inertLift φ sec isSec)
    refine ⟨edgeA (pushA A (m := l) (inertLift φ sec isSec)),
      ComposableArrows.ext₀ rfl, projA_edge _, ?_⟩
    exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ coc)
  case products =>
    intro k vert legs overV isLeg
    obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective vert
    have arity : A.n = k :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) overV
    subst arity
    -- a coCartesian edge over `ρⁱ` starting at `A` can only be the standard leg
    have standard : ∀ i : Fin A.n, legs i = edgeA (pushA A (assLeg A.n i)) := by
      intro i
      obtain ⟨src, over, coc⟩ := isLeg i
      obtain ⟨B, C, v, leg_eq⟩ := ComposableArrows.mk₁_surjective (legs i)
      rw [leg_eq] at src over coc ⊢
      have sameSrc : B = A :=
        congrArg (fun t : ComposableArrows AObj 0 ↦ t.obj 0) src
      subst sameSrc
      have onNerve := (projA_edge v).symm.trans over
      have overArrow : Arrow.mk (PF.map v) = Arrow.mk (FinPointed.proj B.n i) :=
        congrArg (fun t : finPointedNerve.{0} _⦋1⦌ ↦ Arrow.mk t.down.hom) onNerve
      have tgtOne : C.n = 1 :=
        congrArg (fun t : finPointedNerve.{0} _⦋1⦌ ↦ t.down.obj 1) over
      have tgt : C = pushObjA B (assLeg B.n i) := by
        refine obj_one_extA tgtOne rfl ?_
        calc PrA.obj C = PrA.obj (pushObjA B v.1) := pr_targetA v coc
          _ = PrA.obj (pushObjA B (assLeg B.n i)) :=
            (pr_push_proj B.toObj (PF.map v) i overArrow).trans
              (pr_push_proj B.toObj _ i rfl).symm
      subst tgt
      have sameMap : v.1.toFinPointed = FinPointed.proj B.n i :=
        @arrow_eq _ _ _ _ (PF.map v) (FinPointed.proj B.n i) overArrow
      refine ca1_extA rfl rfl <| congrArg Arrow.mk ?_
      refine Ass.Hom.ext sameMap ?_
      refine funext fun (z : Fin 1) ↦ ?_
      have members : ∀ l, l ∈ v.1.fibre z ↔ l ∈ [i] := by
        intro l
        refine (v.1.mem_fibre l z).trans ?_
        rw [sameMap, Subsingleton.elim z 0]
        exact ((assLeg B.n i).mem_fibre l 0).symm
      exact List.perm_singleton.1 <|
        (List.perm_ext_iff_of_nodup (v.1.nodup z) (List.nodup_singleton i)).2 members
    rw [show legs = fun i ↦ edgeA (pushA A (assLeg A.n i)) from funext standard]
    exact isDiscreteRelativeLimit_nerve PF _ (relProdA A)
  case families =>
    intro k fam over
    let A : AObj := ⟨k, fun i ↦ PrA.obj ((fam i).obj 0)⟩
    have coc (i : Fin k) : IsStrongCocart PF (pushA A (assLeg k i)) :=
      isStrongCocart_comp PA Ass.toFinPointed _
        (isStrongCocart_pushA _ _) (isStrongCocart_assLeg k i)
    have arity (i : Fin k) : ((fam i).obj 0).n = 1 :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ ↦ t.down.obj 0) (over i)
    refine ⟨ComposableArrows.mk₀ A, fun i ↦ edgeA (pushA A (assLeg k i)), rfl, fun i ↦ ?_⟩
    refine ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ ?_, projA_edge _,
      isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (coc i))⟩
    refine obj_one_extA rfl (arity i) ?_
    change Pr.obj (pushObj A.toObj (FinPointed.proj k i)) = _
    rw [pr_push_proj A.toObj _ i rfl, Obj.val, dif_pos i.isLt]

theorem isMonoidal_qA :
    IsMonoidalInfinityCategory qA := by
  refine ⟨isCocartesianFibration_qA, isInfinityOperad_projA, ?_⟩
  intro arr inertArr
  refine ⟨inertArr.1, ?_⟩
  obtain ⟨A, B, v, rfl⟩ := ComposableArrows.mk₁_surjective arr
  have isInert : FinPointed.inert v.1.toFinPointed := inertArr.1
  have coc : IsCocartesianEdge (up (nerve Assoc) ≫ assProj.{0})
      (ComposableArrows.mk₁ (PA.map v) : (nerve Assoc) _⦋1⦌) := by
    rw [← assQ, assQ_comp]
    refine isCocartesianEdge_comp_up _ _ ?_
    exact isCocartesianEdge_nerveMap _ _ (isStrongCocart_of_inert v.1 isInert)
  rw [qA_edge]
  exact isCocartesianEdge_of_up _ _ coc

/-- The underlying ∞-category `C = C^⊗_⟨1⟩` of `qA`, which is its fibre over `⟨1⟩`. -/
abbrev FibA :
    SSet.{0} :=
  monoidalUnderlying qA

/-- The functor `Boolⁿ ⥤ Bool^⊗` identifying `Boolⁿ` with the fibre over `⟨n⟩`. -/
def inclN (k : ℕ) :
    Tup k ⥤ AObj where
  obj a := ⟨k, a⟩
  map {a b} v := ⟨𝟙 (show Assoc from k), fun z valid ↦ by
    have below := (show ∀ l, a l ≤ b l from leOfHom v) z
    rw [Bool.le_iff_imp] at below
    exact below (valid z rfl)⟩
  map_id _ := rfl
  map_comp _ _ :=
    Subtype.ext <| (Category.id_comp (obj := Assoc) _).symm

theorem assNerve_hom_ext {K : SSet.{0}} (s t : K ⟶ assNerve.{0})
    (same : s ≫ down (nerve Assoc) = t ≫ down _) :
    s = t := by
  have upstairs := congrArg (· ≫ up _) same
  simpa only [Category.assoc, down_up, Category.comp_id] using upstairs

/-- The map from `N(Bool¹)` to the fibre `C` induced by the inclusion `inclN 1`. -/
def tupToFibA :
    nerve (Tup 1) ⟶ FibA :=
  pullback.lift
    (nerveMap (inclN 1))
    (stdSimplex.isTerminalObj₀.from _)
    (assNerve_hom_ext _ _ <| nerve_hom_ext fun _ ↦ rfl)

/-- The map `C ⟶ N(Bool¹)` in the other direction, which sends `x` to the one-term tuple with
entry `⋀ xᵢ`. -/
def fibToTupA :
    FibA ⟶ nerve (Tup 1) :=
  pullback.fst _ _ ≫ nerveMap (PrA ⋙ constFun)

theorem tupToFibA_fst :
    tupToFibA ≫ pullback.fst _ _ = nerveMap (inclN 1) := pullback.lift_fst _ _ _

theorem pr_inclN_one (x : Bool) :
    PrA.obj ((inclN 1).obj (fun _ ↦ x)) = x := by
  cases x <;> rfl

theorem inclN_pr :
    inclN 1 ⋙ PrA ⋙ constFun = 𝟭 (Tup 1) := by
  refine CategoryTheory.Functor.ext (fun a ↦ funext fun z ↦ ?_)
    fun _ _ _ ↦ Subsingleton.elim _ _
  have isConst : a = fun _ ↦ a 0 := funext fun l ↦ by fin_cases l; rfl
  fin_cases z
  change PrA.obj ((inclN 1).obj a) = a 0
  rw [isConst]
  exact pr_inclN_one _

theorem tupToFibA_fibToTupA :
    tupToFibA ≫ fibToTupA = 𝟙 _ :=
  calc tupToFibA ≫ fibToTupA
    _ = nerveMap (inclN 1) ≫ nerveMap (PrA ⋙ constFun) := by
      rw [fibToTupA, ← Category.assoc, tupToFibA_fst]
    _ = nerveMap (inclN 1 ⋙ PrA ⋙ constFun) := rfl
    _ = 𝟙 _ := by
      rw [inclN_pr]
      rfl

theorem fibA_n (arr : FibA _⦋1⦌) (z : Fin 2) :
    (((pullback.fst _ _ : FibA ⟶ nerve AObj).app _ arr).obj z).n = 1 := by
  have cond := pullback_cond_app qA (const (assVertex 1)) arr
  exact congrArg (fun t : assNerve.{0} _⦋1⦌ ↦ t.down.obj z) cond

theorem fibA_edge (arr : FibA _⦋1⦌) :
    Arrow.mk (PA.map ((pullback.fst _ _ : FibA ⟶ nerve AObj).app _ arr).hom) =
      Arrow.mk (𝟙 (assObj 1)) := by
  have cond := pullback_cond_app qA (const (assVertex 1)) arr
  exact (congrArg (fun t : assNerve.{0} _⦋1⦌ ↦ Arrow.mk t.down.hom) cond).trans rfl

theorem inclN_pr_obj (A : AObj) (arity : A.n = 1) :
    (inclN 1).obj (constFun.obj (PrA.obj A)) = A := by
  refine obj_one_extA rfl arity ?_
  exact pr_inclN_one (PrA.obj A)

theorem fibToTupA_fst :
    fibToTupA ≫ nerveMap (inclN 1) = pullback.fst _ _ := by
  refine nerve_hom_ext fun arr ↦ ?_
  refine ca1_extA (inclN_pr_obj _ (fibA_n arr 0)) (inclN_pr_obj _ (fibA_n arr 1)) ?_
  exact Eq.trans rfl (fibA_edge arr).symm

instance : IsIso tupToFibA :=
  ⟨⟨fibToTupA, tupToFibA_fibToTupA, pullback.hom_ext (by
    rw [Category.assoc, tupToFibA_fst, Category.id_comp]; exact fibToTupA_fst)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

open BoolModel BoolModel.Model BoolModel.NerveTools BoolModel.ThinTools PtUnderlying

/-- What is needed to build a transport square over a map `α : ⟨n⟩ ⟶ ⟨m⟩` of `Assoc^⊗`: monotone
families of tuples over source and target, indexed by a preorder and compatible with `α`. -/
structure TrDataA (J : Type)
    [Preorder J] where
  /-- The number of entries of the source tuples. -/
  n : ℕ
  /-- The number of entries of the target tuples. -/
  m : ℕ
  /-- The map of `Assoc^⊗` over which the square lies. -/
  α : Ass.Hom n m
  /-- The source tuples. -/
  s : J → Tup n
  /-- The target tuples. -/
  t : J → Tup m
  s_mono : Monotone s
  t_mono : Monotone t
  good : ∀ p q, p ≤ q →
    Good ⟨n, s p⟩ ⟨m, t q⟩ α.toFinPointed

variable {J : Type} [Preorder J] (D : TrDataA J)

/-- The transport square on objects. -/
def gObjA : GIdx J → AObj
  | Prod.mk p ⟨0, _⟩ => ⟨D.n, D.s p⟩
  | Prod.mk p ⟨_ + 1, _⟩ => ⟨D.m, D.t p⟩

/-- The transport square on morphisms. -/
def gHomA :
    ∀ x y : GIdx J, x ≤ y → (gObjA D x ⟶ gObjA D y)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, le =>
    (inclN D.n).map (homOfLE (D.s_mono le.1))
  | Prod.mk p ⟨0, _⟩, Prod.mk q ⟨_ + 1, _⟩, le =>
    ⟨D.α, D.good p q le.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, le =>
    absurd (Fin.le_def.1 le.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, le =>
    (inclN D.m).map (homOfLE (D.t_mono le.1))

/-- The transport square as a functor from `J × [1]` to `Bool^⊗`. -/
def gFunA : GIdx J ⥤ AObj where
  obj := gObjA D
  map v := gHomA D _ _ (leOfHom v)
  map_id x := by
    rcases x with ⟨p, ⟨_ | _, _⟩⟩ <;> rfl
  map_comp {x y z} v w := by
    rcases x with ⟨p, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨q, ⟨_ | _, _⟩⟩ <;>
      rcases z with ⟨r, ⟨_ | _, _⟩⟩
    all_goals first
      | exact Subtype.ext <| (Category.id_comp (obj := Assoc) _).symm
      | exact Subtype.ext <| (Category.comp_id (obj := Assoc) _).symm
      | exact absurd (Fin.le_def.1 (leOfHom v).2) (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom w).2) (Nat.not_succ_le_zero _)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

open Simplicial BoolModel BoolModel.Model BoolModel.NerveTools BoolModel.ThinTools PtUnderlying

-- Below, `vtx` is the vertex of a simplex with which thin simplicial sets are defined.
export BoolModel.ThinTools (vtx)

variable {I : Type} [Preorder I] (d : TrDataA I)

/-- The homotopy `K × Δ[1] ⟶ Bool^⊗` obtained from a transport square by pulling it back along a
map `χ : K ⟶ N(I)`. -/
def gTransportA {K : SSet.{0}} (χ : K ⟶ nerve I) :
    K ⊗ Δ[1] ⟶ nerve AObj :=
  (thinNerve (GIdx I)).lift
    (fun x ↦ nerveEquiv.symm (gVertex χ x)) (g_mono χ) ≫ nerveMap (gFunA d)

theorem gTransportA_end {K : SSet.{0}} (χ : K ⟶ nerve I) (z : Fin 2) :
    lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm z)) ≫ gTransportA d χ =
      χ ≫ nerveMap (gι z ⋙ gFunA d) := by
  have atEnd : lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm z)) ≫
      (thinNerve (GIdx I)).lift (fun x ↦ nerveEquiv.symm (gVertex χ x)) (g_mono χ) =
      χ ≫ nerveMap (gι z) := by
    refine (thinNerve (GIdx I)).sep _ _ fun x ↦ ?_
    apply nerveEquiv.injective
    have value := (thinNerve (GIdx I)).lift_app
      (fun y ↦ nerveEquiv.symm (gVertex χ y)) (g_mono χ)
      ((lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm z))).app _ x)
    rw [comp_app_apply, value, Equiv.apply_symm_apply, comp_app_apply]
    change (nerveEquiv (χ.app _ x), stdSimplex.obj₀Equiv ((const _).app _ x)) =
      (gι z).obj (nerveEquiv (χ.app _ x))
    rw [const_app_zero,
      Equiv.apply_symm_apply]
    rfl
  rw [gTransportA, ← Category.assoc, atEnd, Category.assoc]
  rfl

theorem gFunA_PA_arrow (x y : GIdx I) (le : x ≤ y) :
    Arrow.mk (PA.map ((gFunA d).map (homOfLE le))) =
      Arrow.mk ((ComposableArrows.mk₁
        (X₀ := show Assoc from d.n) (X₁ := show Assoc from d.m)
        d.α).map (homOfLE le.2)) := by
  have isId : ∀ (z : Fin 2) (refl : z ≤ z), homOfLE refl = 𝟙 z := fun _ _ ↦ rfl
  obtain ⟨p, k⟩ := x
  obtain ⟨q, l⟩ := y
  fin_cases k <;> fin_cases l
  · exact congrArg Arrow.mk (by rw [isId, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 le.2) (Nat.not_succ_le_zero _)
  · exact congrArg Arrow.mk (by rw [isId, CategoryTheory.Functor.map_id]; rfl)

theorem gTransportA_proj {K : SSet.{0}} (χ : K ⟶ nerve I) :
    gTransportA d χ ≫ qA =
      snd _ _ ≫ SSet.yonedaEquiv.symm (assEdge d.α) := by
  refine assNerve_hom_ext _ _ <| nerve_hom_ext fun arr ↦ ca1_ext' ?_
  exact gFunA_PA_arrow d _ _ ((thinNerve_R_iff _ _).1 (g_mono χ arr))

theorem gTransportA_cocartesian {K : SSet.{0}} (χ : K ⟶ nerve I)
    (coc : ∀ p : I, IsStrongCocart PA ((gFunA d).map (homOfLE
      (show ((p, 0) : GIdx I) ≤ (p, 1) from ⟨le_rfl, Fin.zero_le _⟩))))
    (x : K _⦋0⦌) :
    IsCocartesianEdge qA
      (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ gTransportA d χ)) := by
  have ends (z : Fin 2) :
      gVertex χ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) z) =
        (nerveEquiv (χ.app _ x), z) := by
    rw [vtx_yonedaEquiv]
    have constValue := const_app_zero x
      (stdSimplex.obj₀Equiv.symm z : (Δ[1] : SSet.{0}) _⦋0⦌)
    exact Prod.ext
      (congrArg (fun y : K _⦋0⦌ ↦ nerveEquiv (χ.app _ y)) constValue)
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply z)
  have edge_eq : SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ gTransportA d χ) =
      edgeA ((gFunA d).map (homOfLE (show ((nerveEquiv (χ.app _ x), 0) : GIdx I) ≤
        (nerveEquiv (χ.app _ x), 1) from ⟨le_rfl, Fin.zero_le _⟩))) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_extA ?_ ?_ ?_
    · change gObjA d (gVertex χ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) 0)) = _
      rw [ends]
      rfl
    · change gObjA d (gVertex χ (vtx (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]))) 1)) = _
      rw [ends]
      rfl
    · exact (gFunA_PA_arrow d _ _ ((thinNerve_R_iff _ _).1 (g_mono χ _))).trans rfl
  rw [edge_eq]
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (coc _))

open HomotopicalAlgebra

/-- The function sending a vertex `(x, y)` of `C × C` to the pair `(⋀ x, ⋀ y)`. -/
def pairVertexA (x : (FibA ⊗ FibA) _⦋0⦌) :
    TT :=
  (nerveEquiv (fibToTupA.app _ x.1), nerveEquiv (fibToTupA.app _ x.2))

theorem fibA_mono (arr : (FibA ⊗ FibA) _⦋1⦌) :
    (thinNerve TT).R
      (nerveEquiv.symm (pairVertexA (vtx arr 0)))
      (nerveEquiv.symm (pairVertexA (vtx arr 1))) := by
  rw [thinNerve_R_iff]
  exact ⟨(thinNerve (Tup 1)).rel_app fibToTupA arr.1,
    (thinNerve (Tup 1)).rel_app fibToTupA arr.2⟩

/-- The extension of `pairVertexA` to a map `C × C ⟶ N(Bool¹ × Bool¹)`. -/
def ψA :
    FibA ⊗ FibA ⟶ nerve TT :=
  (thinNerve TT).lift (fun x ↦ nerveEquiv.symm (pairVertexA x)) fibA_mono

theorem ψA_fst :
    ψA ≫ nerveMap fstFun = fst _ _ ≫ fibToTupA := by
  refine (thinNerve (Tup 1)).sep _ _ fun vert ↦ ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψA]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ψA_snd :
    ψA ≫ nerveMap sndFun = snd _ _ ≫ fibToTupA := by
  refine (thinNerve (Tup 1)).sep _ _ fun vert ↦ ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψA]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ap_ofOrdering {k : ℕ} (w : List (Fin k)) (distinct : w.Nodup) (z : Fin k) :
    ap (Ass.ofOrdering w distinct).toFinPointed z =
      if z ∈ w then some 0 else none := rfl

/-- The transport square for the map `⟨2⟩ ⟶ ⟨1⟩` of `Assoc^⊗` whose ordering is `[0]`, so that
only the first entry is kept. -/
def e₀ : TrDataA TT where
  n := 2
  m := 1
  α := Ass.ofOrdering (m := 2) [0] <| List.nodup_singleton _
  s := sPair
  t x := x.1
  s_mono := sPair_mono
  t_mono _ _ le := le.1
  good p q le z hyp := by
    have atZero := hyp 0 (by fin_cases z; rw [ap_ofOrdering]; simp)
    fin_cases z
    exact bool_true_of_le (le.1 0) atZero

/-- The transport square for the map `⟨2⟩ ⟶ ⟨1⟩` of `Assoc^⊗` whose ordering is `[1]`, so that
only the second entry is kept. -/
def e₁ : TrDataA TT where
  n := 2
  m := 1
  α := Ass.ofOrdering (m := 2) [1] <| List.nodup_singleton _
  s := sPair
  t x := x.2
  s_mono := sPair_mono
  t_mono _ _ le := le.2
  good p q le z hyp := by
    have atOne := hyp 1 (by fin_cases z; rw [ap_ofOrdering]; simp)
    fin_cases z
    exact bool_true_of_le (le.2 0) atOne

/-- The transport square for the map `⟨2⟩ ⟶ ⟨1⟩` of `Assoc^⊗` whose ordering is `[0, 1]`; the
target tuple is the conjunction of the two entries. -/
def e₂ : TrDataA TT where
  n := 2
  m := 1
  α := Ass.ofOrdering (m := 2) [0, 1] <| by decide
  s := sPair
  t x := fun _ ↦ x.1 0 && x.2 0
  s_mono := sPair_mono
  t_mono _ _ le _ := and_mono (le.1 0) (le.2 0)
  good p q le z hyp := by
    have atZero := hyp 0 (by fin_cases z; rw [ap_ofOrdering]; simp)
    have atOne := hyp 1 (by fin_cases z; rw [ap_ofOrdering]; simp)
    change (q.1 0 && q.2 0) = true
    rw [Bool.and_eq_true]
    exact ⟨bool_true_of_le (le.1 0) atZero, bool_true_of_le (le.2 0) atOne⟩

theorem cocartA₀ (x : TT) :
    IsStrongCocart PA
      ((gFunA e₀).map (homOfLE (show ((x, 0) : GIdx TT) ≤ (x, 1) from
        ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_leA _ fun z top w over ↦ ?_
  fin_cases z
  fin_cases w
  · exact top
  · have dropped :
        ap (Ass.ofOrdering (m := 2) [0] (List.nodup_singleton _)).toFinPointed 1 =
          some 0 := over
    rw [ap_ofOrdering] at dropped
    simp at dropped

theorem cocartA₁ (x : TT) :
    IsStrongCocart PA
      ((gFunA e₁).map (homOfLE (show ((x, 0) : GIdx TT) ≤ (x, 1) from
        ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_leA _ fun z top w over ↦ ?_
  fin_cases z
  fin_cases w
  · have dropped :
        ap (Ass.ofOrdering (m := 2) [1] (List.nodup_singleton _)).toFinPointed 0 =
          some 0 := over
    rw [ap_ofOrdering] at dropped
    simp at dropped
  · exact top

theorem cocartA₂ (x : TT) :
    IsStrongCocart PA
      ((gFunA e₂).map (homOfLE (show ((x, 0) : GIdx TT) ≤ (x, 1) from
        ⟨le_rfl, Fin.zero_le _⟩))) := by
  refine isStrongCocart_of_leA _ fun z top w _ ↦ ?_
  obtain ⟨left, right⟩ := (Bool.and_eq_true (x.1 0) (x.2 0)).mp top
  fin_cases w
  · exact left
  · exact right

/-- The vertex `⊤` of `C`, which serves as the monoidal unit. -/
def unitVA :
    FibA _⦋0⦌ :=
  tupToFibA.app (op ⦋0⦌) (tv true)

/-- The morphism `() ⟶ (⊤)` lying over `[] : ⟨0⟩ ⟶ ⟨1⟩`, the map with empty ordering; it is
coCartesian. -/
def unitHomA :
    (⟨0, Fin.elim0⟩ : AObj) ⟶
      ⟨1, fun _ ↦ true⟩ :=
  ⟨Ass.ofOrdering (m := 0) []
    List.nodup_nil, fun _ _ ↦ rfl⟩

/-- Unit and tensor product for `Bool^⊗ ⟶ N(Assoc^⊗)`. The edge `() ⟶ (⊤)` over `[]` exhibits
`⊤` as the unit. The pairing sends `(a, b)` to the tuple `(a, b)` over `⟨2⟩`, and its coCartesian
transports along `[0]`, `[1]` and `[0, 1]` are `a`, `b` and `a ∧ b` respectively. -/
def boolAssTensorUnit :
    MonoidalTensorUnit qA where
  unit := unitVA
  unit_transport :=
    ⟨edgeA unitHomA,
      ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      by
        change _ = (pullback.fst qA (const (X := Δ[0]) (assVertex 1))).app
          (op ⦋0⦌) (tupToFibA.app (op ⦋0⦌) (tv true))
        rw [← comp_app_apply]
        rw [tupToFibA_fst]
        exact ComposableArrows.ext₀ rfl,
      qA_edge _,
      isCocartesianEdge_comp_up _ _ <|
        isCocartesianEdge_nerveMap _ _ <|
          isStrongCocart_of_leA _ fun _ _ z ↦ z.elim0⟩
  pair :=
    ψA ≫ nerveMap (gι 0 ⋙ gFunA e₀)
  tensor :=
    ψA ≫ nerveMap tensFun ≫ tupToFibA
  transport_fst :=
    ⟨gTransportA e₀ ψA,
      gTransportA_end e₀ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap fstFun ≫
          nerveMap (inclN 1) = _
        rw [← Category.assoc, ψA_fst]
        rw [Category.assoc, fibToTupA_fst],
      gTransportA_proj e₀ ψA,
      gTransportA_cocartesian e₀ ψA cocartA₀⟩
  transport_snd :=
    ⟨gTransportA e₁ ψA,
      gTransportA_end e₁ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap sndFun ≫
          nerveMap (inclN 1) = _
        rw [← Category.assoc, ψA_snd]
        rw [Category.assoc, fibToTupA_fst],
      gTransportA_proj e₁ ψA,
      gTransportA_cocartesian e₁ ψA cocartA₁⟩
  transport_tensor :=
    ⟨gTransportA e₂ ψA,
      gTransportA_end e₂ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap tensFun ≫
          nerveMap (inclN 1) = _
        rw [Category.assoc, Category.assoc]
        rw [tupToFibA_fst],
      gTransportA_proj e₂ ψA,
      gTransportA_cocartesian e₂ ψA cocartA₂⟩

/-- The localization map `loc : N(Bool^c) ⟶ C`; here it is invertible. -/
def locA :
    nerve BoolC ⟶ FibA :=
  nerveMap locFun ≫ tupToFibA

instance : IsIso locA := by
  unfold locA
  infer_instance

theorem fibToTupA_loc (b : BoolC) :
    fibToTupA.app (op ⦋0⦌)
      (locA.app (op ⦋0⦌) (cv b)) = tv b.obj := by
  have composite : locA ≫ fibToTupA = nerveMap locFun := by
    rw [locA, Category.assoc, tupToFibA_fibToTupA]
    exact Category.comp_id _
  change (locA ≫ fibToTupA).app (op ⦋0⦌) (cv b) = _
  rw [composite]
  rfl

theorem locA_vertex (b : BoolC) :
    locA.app (op ⦋0⦌) (cv b) =
      tupToFibA.app (op ⦋0⦌) (tv b.obj) := by
  unfold locA
  rw [comp_app_apply]
  exact congrArg (tupToFibA.app _) <|
    ComposableArrows.ext₀ rfl

theorem isLocalizationAt_locA :
    IsLocalizationAt
      (fun arr : (nerve BoolC) _⦋1⦌ ↦
        weakEquivalences Bool ((ObjectProperty.ι _).map arr.hom)) locA := by
  have invertible : ∀ arr : (nerve BoolC) _⦋1⦌,
      weakEquivalences Bool ((ObjectProperty.ι _).map arr.hom) →
        (nerve BoolC).IsInvertibleEdge arr := by
    intro arr weq
    have underlying : IsIso ((ObjectProperty.ι _).map arr.hom) := weq
    have isoArr : IsIso arr.hom := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    exact isInvertibleEdge_nerve arr isoArr
  refine ⟨fun arr weq ↦ isInvertibleEdge_map (invertible arr weq) _, fun E _ ↦ ?_⟩
  have isoPre : IsIso ((MonoidalClosed.pre locA).app E) := by
    refine ⟨⟨(MonoidalClosed.pre (inv locA)).app E, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id]
      rfl
  have equivPre : (hoFunctor.map
      ((MonoidalClosed.pre locA).app E)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso
      (asIso ((MonoidalClosed.pre locA).app E)))).isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun G ↦
    ⟨fun _ arr weq ↦ isInvertibleEdge_map (invertible arr weq) _, fun _ ↦ ?_⟩⟩
  refine Functor.EssSurj.mem_essImage _ _

theorem tensorA_vertex (b c : BoolC) :
    boolAssTensorUnit.tensor.app (op ⦋0⦌)
        ((locA.app (op ⦋0⦌) (cv b), locA.app (op ⦋0⦌) (cv c)) : (FibA ⊗ FibA) _⦋0⦌) =
      tupToFibA.app (op ⦋0⦌) (tv (b.obj && c.obj)) := by
  change tupToFibA.app _
    ((nerveMap tensFun).app _ (ψA.app _ _)) = _
  congr 1
  have value :
      ψA.app (op ⦋0⦌)
          ((locA.app (op ⦋0⦌) (cv b), locA.app (op ⦋0⦌) (cv c)) : (FibA ⊗ FibA) _⦋0⦌) =
        nerveEquiv.symm (pairVertexA
          ((locA.app (op ⦋0⦌) (cv b), locA.app (op ⦋0⦌) (cv c)) : (FibA ⊗ FibA) _⦋0⦌)) :=
    (thinNerve TT).lift_app (fun x ↦ nerveEquiv.symm (pairVertexA x)) fibA_mono _
  rw [value]
  refine ComposableArrows.ext₀ ?_
  change tensFun.obj
    ((nerveEquiv (fibToTupA.app (op ⦋0⦌) (locA.app (op ⦋0⦌) (cv b))),
      nerveEquiv (fibToTupA.app (op ⦋0⦌) (locA.app (op ⦋0⦌) (cv c)))) : TT) = _
  rw [fibToTupA_loc b, fibToTupA_loc c]
  rfl

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification.BoolAss

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification

noncomputable section SetModels

open Simplicial SimplicialCategory

section ListTensor

variable {κ : Type} [DecidableEq κ] (F : κ → Type)

/-- Projection of an element of the ordered product of sets `listTensor F l` to its component at
an index `k` occurring in `l`. -/
def ltGet (l : List κ) (x : listTensor F l) (k : κ) (mem : k ∈ l) : F k :=
  match l, x, mem with
  | [], _, mem => absurd mem List.not_mem_nil
  | a :: r, x, mem =>
    if e : k = a then e ▸ (x : F a × listTensor F r).1
    else ltGet r (x : F a × listTensor F r).2 k ((List.mem_cons.1 mem).resolve_left e)

/-- Assemble an element of `listTensor F l` from a family of components. -/
def ltMk (l : List κ) (fam : ∀ k, k ∈ l → F k) : listTensor F l :=
  match l, fam with
  | [], _ => (PUnit.unit : PUnit)
  | a :: r, fam =>
    ((fam a List.mem_cons_self, ltMk r fun k mem ↦ fam k (List.mem_cons_of_mem _ mem)) :
      F a × listTensor F r)

theorem ltGet_mk (l : List κ) (fam : ∀ k, k ∈ l → F k) (k : κ) (mem : k ∈ l) :
    ltGet F l (ltMk F l fam) k mem = fam k mem := by
  induction l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons a r ih =>
    by_cases same : k = a
    · subst same
      simp [ltGet, ltMk]
    · simp only [ltGet, ltMk, dif_neg same]
      apply ih

theorem ltMk_get (l : List κ) (distinct : l.Nodup) (x : listTensor F l) :
    ltMk F l (ltGet F l x) = x := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have split := List.nodup_cons.1 distinct
    have onTail : (fun k mem ↦ ltGet F (a :: r) x k (List.mem_cons_of_mem _ mem)) =
        ltGet F r (x : F a × listTensor F r).2 := by
      funext k mem
      have ne : k ≠ a := fun same ↦ split.1 (same ▸ mem)
      simp only [ltGet, dif_neg ne]
    change ((ltGet F (a :: r) x a List.mem_cons_self, ltMk F r fun k mem ↦
      ltGet F (a :: r) x k (List.mem_cons_of_mem _ mem)) : F a × listTensor F r) = x
    rw [onTail, ih split.2]
    simp only [ltGet, dite_true]
    rfl

end ListTensor

section Interpolating

/-- An index `k` occurs in the fibre list of `φ` over `l` exactly when `φ(k) = l`. -/
theorem mem_fibreList {p q : ℕ} (φ : FinPointed.of p ⟶ FinPointed.of q)
    (l : Fin q) (k : Fin p) :
    k ∈ FinPointed.fibreList φ l ↔ φ.hom.toFun (some k) = some l := by
  simp [FinPointed.fibreList]

theorem nodup_fibreList {p q : ℕ} (φ : FinPointed.of p ⟶ FinPointed.of q)
    (l : Fin q) : (FinPointed.fibreList φ l).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange p)

/-- For `Type^⊗`, whichever of the cases `i' = 0, 1` applies, the factor
`Map(⊗_{α(j)=j'} A_j, A'_{j'})` is the set of maps regarded as a discrete simplicial set. -/
theorem factor_eq (A B : InterpolatingObj Type)
    (φ : FinPointed.of A.n ⟶ FinPointed.of B.n) (l : Fin B.n) :
    A.factor B φ l =
      disc (listTensor A.obj (FinPointed.fibreList φ l) ⟶ B.obj l) := by
  unfold InterpolatingObj.factor
  split
  · rfl
  · rfl

/-- Given `K = disc V`, the element of `V` underlying a simplex of `K`. -/
def fget {K : SSet.{0}} {V : Type} (e : K = disc V)
    {d : SimplexCategoryᵒᵖ} (y : K.obj d) : V :=
  cast (congrArg (fun L : SSet.{0} ↦ L.obj d) e) y

/-- Given `K = disc V`, the simplex of `K` in degree `d` determined by an element of `V`. -/
def fmk {K : SSet.{0}} {V : Type} (e : K = disc V)
    (d : SimplexCategoryᵒᵖ) (v : V) : K.obj d :=
  cast (congrArg (fun L : SSet.{0} ↦ L.obj d) e).symm v

theorem fget_mk {K : SSet.{0}} {V : Type} (e : K = disc V)
    (d : SimplexCategoryᵒᵖ) (v : V) :
    fget e (fmk e d v) = v := by
  obtain rfl := e
  rfl

theorem fmk_get {K : SSet.{0}} {V : Type} (e : K = disc V)
    {d : SimplexCategoryᵒᵖ} (y : K.obj d) :
    fmk e d (fget e y) = y := by
  obtain rfl := e
  rfl

theorem map_fmk {K : SSet.{0}} {V : Type} (e : K = disc V)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (v : V) :
    K.map θ (fmk e d v) = fmk e d' v := by
  obtain rfl := e
  rfl

/-- Morphisms `A⃗ ⟶ A⃗'` of `Type^⊗`, described by functions: a map `α : ⟨n⟩ → ⟨n'⟩`, subject to
`i ≤ i'`, together with a function `∏_{α(j) = j'} A_j → A'_{j'}` for every `j'`. -/
abbrev IHom (A B : InterpolatingObj Type) :
    Type :=
  Σ φ : {_g : FinPointed.of A.n ⟶ FinPointed.of B.n // A.i ≤ B.i},
    ∀ l : Fin B.n,
      (∀ k : {k : Fin A.n // φ.1.hom.toFun (some k) = some l}, A.obj k.1) → B.obj l

/-- The identity morphism of an object `A⃗` of `Type^⊗`. -/
def iId (A : InterpolatingObj Type) : IHom A A :=
  ⟨⟨𝟙 _, le_rfl⟩, fun l t ↦ t ⟨l, rfl⟩⟩

/-- The composition law of `Type^⊗`. Regrouping the factors as
`∏_{βα(j)=j''} A_j = ∏_{β(j')=j''} ∏_{α(j)=j'} A_j`, the component at `j''` is
`g_{j''} ∘ ∏_{β(j')=j''} f_{j'}`. -/
def iComp {A B C : InterpolatingObj Type} (u : IHom A B) (v : IHom B C) : IHom A C :=
  ⟨⟨u.1.1 ≫ v.1.1, le_trans u.1.2 v.1.2⟩, fun r t ↦ v.2 r fun l ↦ u.2 l.1 fun k ↦
    t ⟨k.1, by
      change v.1.1.hom.toFun (u.1.1.hom.toFun (some k.1)) = some r
      rw [k.2]
      exact l.2⟩⟩

theorem iComp_assoc {A B C D : InterpolatingObj Type}
    (u : IHom A B) (v : IHom B C) (w : IHom C D) :
    iComp (iComp u v) w = iComp u (iComp v w) := by
  rfl

/-- The simplicial category `Type^⊗` (HA 4.1.7.12 for `M = Set`), all of whose mapping objects are
discrete simplicial sets. -/
instance typeInterpolatingEnriched :
    EnrichedCategory SSet.{0} (InterpolatingObj Type) where
  Hom A B := disc (IHom A B)
  id A := { app _ := ↾fun _ ↦ iId A }
  comp A B C := { app _ := ↾fun p ↦ iComp p.1 p.2 }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := by
    ext d ⟨u, v, w⟩
    exact iComp_assoc u v w

/-- Simplices of the factor `Map(⊗_{α(j)=j'} A_j, A'_{j'})` correspond to functions on the
product of the `A_j` over the fibre of `α` at `j'`. -/
def factorEquiv (A B : InterpolatingObj Type)
    (φ : FinPointed.of A.n ⟶ FinPointed.of B.n) (l : Fin B.n) (d : SimplexCategoryᵒᵖ) :
    ((∀ k : {k : Fin A.n // φ.hom.toFun (some k) = some l}, A.obj k.1) → B.obj l) ≃
      (A.factor B φ l).obj d where
  toFun u := fmk (factor_eq A B φ l) d
    (↾fun t ↦ u fun k ↦ ltGet A.obj _ t k.1 ((mem_fibreList φ l k.1).2 k.2))
  invFun y x := fget (factor_eq A B φ l) y
    (ltMk A.obj _ fun k mem ↦ x ⟨k, (mem_fibreList φ l k).1 mem⟩)
  left_inv u := by
    funext x
    simp only [ltGet_mk, fget_mk, TypeCat.ofHom_apply]
  right_inv y := by
    refine Eq.trans ?_ (fmk_get (factor_eq A B φ l) y)
    refine congrArg (fmk _ d) ?_
    ext t
    exact congrArg _ (ltMk_get A.obj _ (nodup_fibreList φ l) t)

/-- Lurie's description `∐_α ∏_{j'} Map(⊗_{α(j)=j'} A_j, A'_{j'})` of the mapping spaces, identified
with the discrete simplicial set of morphisms `A⃗ ⟶ A⃗'` of `Type^⊗` in function form. -/
def typeHomIso (S T : InterpolatingObj Type) : (disc (IHom S T) : SSet.{0}) ≅
    S.mapSpace T :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso (Equiv.sigmaCongrRight fun base ↦
      Equiv.piCongrRight fun j ↦ factorEquiv S T base.1 j d))
    fun {d d'} θ ↦ by
      ext z
      refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      exact (map_fmk (factor_eq S T _ j) θ _).symm

end Interpolating

section Assoc

/-- The full subcategory of sets that are both fibrant and cofibrant, a condition satisfied by
all sets. -/
abbrev TypeFC : Type 1 := ObjectProperty.FullSubcategory fun S : Type => IsFibrant S ∧ IsCofibrant S

/-- An ordering of `L`, given as a list in which each element of `L` occurs exactly once. -/
abbrev Ordering (L : Type) : Type :=
  { word : List L // word.Nodup ∧ ∀ c, c ∈ word }

/-- The multimorphisms `Mul^{Assoc}({U_c}, V)` of `Set°` in function form: pairs of an ordering of
the index set `L` and a function `∏_c U_c → V`. -/
abbrev TMul (L : Type) (U : L → TypeFC)
    (V : TypeFC) : Type :=
  Ordering L × ((∀ c, (U c).obj) → V.obj)

/-- Transport of a multimorphism of `Set°` along a bijection `r : L ≃ M` of input labels. -/
def tRelabel {L M : Type} {U : M → TypeFC} {V : TypeFC}
    (r : L ≃ M) (m : TMul M U V) :
    TMul L (U ∘ r) V :=
  (⟨m.1.1.map r.symm,
      m.1.2.1.map r.symm.injective,
      fun c ↦ List.mem_map.2 ⟨r c, m.1.2.2 _, r.symm_apply_apply c⟩⟩,
    fun t ↦ m.2 (Equiv.piCongrLeft (fun c ↦ (U c).obj) r t))

/-- The identity multimorphism of a color `U` of `Set°`, with a single input. -/
def tId (U : TypeFC) :
    TMul PUnit (fun _ ↦ U) U :=
  (⟨[PUnit.unit], List.nodup_singleton _, fun _ ↦ List.mem_singleton.2 rfl⟩,
    fun t ↦ t PUnit.unit)

/-- Composition of multimorphisms of `Set°`: the functions are composed, and the orderings are
combined by substituting blocks. -/
def tComp {M : Type} {L : M → Type} {U : ∀ b, L b → TypeFC}
    {V : M → TypeFC} {W : TypeFC} (f : ∀ b, TMul (L b) (U b) (V b))
    (g : TMul M V W) : TMul (Σ b, L b) (fun z ↦ U z.1 z.2) W :=
  (⟨subst g.1.1 fun b ↦ (f b).1.1,
      subst_nodup _ _ g.1.2.1 fun b ↦ (f b).1.2.1,
      mem_subst _ _ g.1.2.2 fun b ↦ (f b).1.2.2⟩,
    fun t ↦ g.2 fun b ↦ (f b).2 fun a ↦ t ⟨b, a⟩)

theorem tRelabel_refl {L : Type} {U : L → TypeFC}
    {V : TypeFC} (m : TMul L U V) :
    tRelabel (Equiv.refl L) m = m := by
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [tRelabel]

theorem tRelabel_trans {L M N : Type} {U : N → TypeFC} {V : TypeFC}
    (r : L ≃ M) (s : M ≃ N) (m : TMul N U V) :
    tRelabel r (tRelabel s m) = tRelabel (r.trans s) m := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · simp [tRelabel, Function.comp_def]
  · refine congrArg m.2 (funext fun n ↦ ?_)
    obtain ⟨c, rfl⟩ := (r.trans s).surjective n
    change Equiv.piCongrLeft (fun k ↦ (U k).obj) s _ (s (r c)) =
      Equiv.piCongrLeft (fun k ↦ (U k).obj) (r.trans s) t ((r.trans s) c)
    rw [Equiv.piCongrLeft_apply_apply _ s, Equiv.piCongrLeft_apply_apply _ r]
    exact (Equiv.piCongrLeft_apply_apply (fun k ↦ (U k).obj) (r.trans s) t c).symm

theorem tId_comp {M : Type} {V : M → TypeFC} {W : TypeFC}
    (g : TMul M V W) :
    tComp (fun b ↦ tId (V b)) g = tRelabel (Equiv.sigmaPUnit M) g := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · exact (flatMap_single g.1.1 _).trans rfl
  · refine congrArg g.2 (funext fun b ↦ ?_)
    have single := Equiv.piCongrLeft_apply_apply (fun c ↦ (V c).obj)
      (Equiv.sigmaPUnit M) t ⟨b, PUnit.unit⟩
    exact single.symm

theorem tComp_id {L : Type} {U : L → TypeFC} {W : TypeFC}
    (f : TMul L U W) :
    tComp (fun _ : PUnit ↦ f)
        (tId W) =
      tRelabel (⟨Sigma.snd, fun c ↦ ⟨⟨⟩, c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        (Σ _ : PUnit, L) ≃ L) f := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · simp [tComp, tId, tRelabel, subst]
  · refine congrArg f.2 (funext fun a ↦ ?_)
    have single := Equiv.piCongrLeft_apply_apply (fun c ↦ (U c).obj)
      (⟨Sigma.snd, fun c ↦ ⟨⟨⟩, c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : (Σ _ : PUnit, L) ≃ L) t
      ⟨PUnit.unit, a⟩
    exact single.symm

theorem tComp_assoc {N : Type} {M : N → Type} {L : ∀ c, M c → Type}
    {T : ∀ c b, L c b → TypeFC} {U : ∀ c, M c → TypeFC} {V : N → TypeFC}
    {W : TypeFC} (f : ∀ c b, TMul (L c b) (T c b) (U c b))
    (g : ∀ c, TMul (M c) (U c) (V c)) (h : TMul N V W) :
    tComp (fun c ↦ tComp (f c) (g c)) h = tRelabel (Equiv.sigmaAssoc L).symm
      (tComp (fun q ↦ f q.1 q.2) (tComp g h)) := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · exact subst_assoc h.1.1 (fun c ↦ (g c).1.1) fun c b ↦ (f c b).1.1
  · refine congrArg h.2 (funext fun c ↦ congrArg (g c).2 (funext fun b ↦
      congrArg (f c b).2 (funext fun a ↦ ?_)))
    have regroup := Equiv.piCongrLeft_apply_apply
      (fun z : Σ q : (Σ c, M c), L q.1 q.2 ↦ (T z.1.1 z.1.2 z.2).obj)
      (Equiv.sigmaAssoc L).symm t ⟨c, b, a⟩
    exact regroup.symm

theorem tComp_relabel_outer {M M' : Type} {L : M → Type}
    {U : ∀ b, L b → TypeFC} {V : M → TypeFC} {W : TypeFC}
    (r : M' ≃ M) (f : ∀ b, TMul (L b) (U b) (V b)) (g : TMul M V W) :
    tComp (fun b' ↦ f (r b')) (tRelabel r g) =
      tRelabel (Equiv.sigmaCongrLeft r) (tComp f g) := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · exact subst_relabel_outer r g.1.1 fun b ↦ (f b).1.1
  · refine congrArg g.2 (funext fun b ↦ ?_)
    obtain ⟨c, rfl⟩ := r.surjective b
    exact (Equiv.piCongrLeft_apply_apply (fun b ↦ (V b).obj) r _ c).trans
      (congrArg (f (r c)).2 (funext fun a ↦ (Equiv.piCongrLeft_apply_apply
        (fun z : Σ b, L b ↦ (U z.1 z.2).obj) (Equiv.sigmaCongrLeft r) t ⟨c, a⟩).symm))

theorem tComp_relabel_inner {M : Type} {L L' : M → Type}
    {U : ∀ b, L b → TypeFC} {V : M → TypeFC} {W : TypeFC}
    (r : ∀ b, L' b ≃ L b) (f : ∀ b, TMul (L b) (U b) (V b)) (g : TMul M V W) :
    tComp (fun b ↦ tRelabel (r b) (f b)) g =
      tRelabel (Equiv.sigmaCongrRight r) (tComp f g) := by
  refine Prod.ext (Subtype.ext ?_) (funext fun t ↦ ?_)
  · exact subst_relabel_inner r g.1.1 fun b ↦ (f b).1.1
  · refine congrArg g.2 (funext fun b ↦ congrArg (f b).2 (funext fun a ↦ ?_))
    obtain ⟨c, rfl⟩ := (r b).surjective a
    have total := Equiv.piCongrLeft_apply_apply
      (fun z : Σ b, L b ↦ (U z.1 z.2).obj) (Equiv.sigmaCongrRight r) t ⟨b, c⟩
    exact (Equiv.piCongrLeft_apply_apply (fun a ↦ (U b a).obj) (r b) _ c).trans total.symm

/-- Relabelling, identities and composition make the sets `TMul` into a colored operad, `Set°`. -/
def typeAssocStr :
    ColoredOperad.Structure TypeFC
      fun (L : Type) [Finite L] U V ↦ TMul L U V where
  relabel r m := tRelabel r m
  id := tId
  comp f g := tComp f g
  relabel_refl := tRelabel_refl
  relabel_trans := tRelabel_trans
  id_comp := tId_comp
  comp_id := tComp_id
  comp_assoc := tComp_assoc
  comp_relabel_outer :=
    tComp_relabel_outer
  comp_relabel_inner :=
    tComp_relabel_inner

/-- The simplicial colored operad obtained from `Set°` by regarding its sets of multimorphisms as
discrete simplicial sets. -/
def typeAssocSimplicial :
    SimplicialColoredOperad.{1, 0} where
  Color := TypeFC
  Mul L _ U V := disc (TMul L U V)
  level _ := typeAssocStr
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Comparison of the multimorphism spaces of `Set°` with Lurie's formula
`∐_α Map(X_{α(1)} ⊗ ⋯ ⊗ X_{α(n)}, Y)`. -/
def typeMulIso (L : Type) (U : L → TypeFC)
    (V : TypeFC) : (disc (TMul L U V) : SSet.{0}) ≅
      assocMul (fun c ↦ (U c).obj) V.obj :=
  letI := Classical.decEq L
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun m := ⟨m.1, ↾fun t ↦ m.2 fun a ↦ ltGet _ _ t a (m.1.2.2 a)⟩
      invFun z := (z.1, fun t ↦ (show listTensor (fun a ↦ (U a).obj) z.1.1 ⟶ V.obj from z.2)
        (ltMk _ _ fun a _ ↦ t a))
      left_inv m := Prod.ext rfl (funext fun t ↦ congrArg m.2 (funext fun a ↦
        ltGet_mk (fun b ↦ (U b).obj) m.1.1 (fun b _ ↦ t b) a (m.1.2.2 a)))
      right_inv z := Sigma.ext rfl (heq_of_eq (by
        change (_ : listTensor (fun a ↦ (U a).obj) z.1.1 ⟶ V.obj) = z.2
        ext t
        exact congrArg (show listTensor (fun a ↦ (U a).obj) z.1.1 ⟶ V.obj from z.2)
          (ltMk_get _ _ z.1.2.1 t))) }) fun _ ↦ rfl

end Assoc

end SetModels

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Rectification
